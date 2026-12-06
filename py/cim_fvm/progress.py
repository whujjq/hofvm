"""增量落盘与进度文件（远程长跑作业用）。

目标：任何一个算例点跑完就立刻写盘，进程被杀也只丢当前这一点；
外部随时可读 ``<out>/progress.json`` 判断进度，不必等整个模块结束。

产出（都在 out_dir 下）：
  ``<module>.csv``      逐点追加，flush + fsync，崩溃可恢复
  ``<module>.jsonl``    每点一行 JSON（含时间戳，便于事后算每点耗时）
  ``progress.json``     当前状态快照：done/total/percent/eta/当前点/最后指标
  ``progress.log``      人类可读的一行一点，供 tail
"""
import csv
import json
import os
import time


def _now():
    return time.strftime("%Y-%m-%d %H:%M:%S")


def _atomic_write_json(path, obj):
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as fh:
        json.dump(obj, fh, ensure_ascii=False, indent=2)
        fh.flush()
        os.fsync(fh.fileno())
    os.replace(tmp, path)


def _norm(v):
    """把 CSV 回读的字符串归一化，保证 key 与内存 row 一致（'' 与 None、'8' 与 8）。"""
    if v is None:
        return None
    if isinstance(v, str):
        s = v.strip()
        if s == "" or s.lower() == "none":
            return None
        try:
            f = float(s)
            return int(f) if f.is_integer() else f
        except ValueError:
            return s
    if isinstance(v, float) and v.is_integer():
        return int(v)
    return v


def _key_of(row):
    return tuple(_norm(row.get(k)) for k in
                 ("mesh", "degree", "case", "n", "lambda", "eta0", "h_sigma_mode"))


class Progress:
    """逐点增量写盘 + 进度快照。resume=True 时跳过 CSV 中已完成的点。"""

    def __init__(self, out_dir, module, total=None, resume=True):
        self.out_dir = out_dir
        self.module = module
        self.total = total
        self.resume = resume
        os.makedirs(out_dir, exist_ok=True)

        self.csv_path = os.path.join(out_dir, module + ".csv")
        self.jsonl_path = os.path.join(out_dir, module + ".jsonl")
        self.state_path = os.path.join(out_dir, "progress.json")
        self.log_path = os.path.join(out_dir, "progress.log")

        self.started_at = _now()
        self.t_start = time.time()
        self.done = 0
        self.status = "running"
        self.current = None
        self.last = None
        self._cache = {}
        self._fieldnames = None
        self._fh = None

        if self.resume and os.path.exists(self.csv_path):
            self._load_existing()

        self._write_state()

    # ---------- 恢复 ----------
    def _load_existing(self):
        try:
            with open(self.csv_path, newline="", encoding="utf-8") as fh:
                rd = csv.DictReader(fh)
                self._fieldnames = rd.fieldnames
                for row in rd:
                    self._cache[_key_of(row)] = row
            self.done = len(self._cache)
        except Exception:
            self._cache = {}
            self.done = 0

    def cached(self, row_like):
        if not self.resume:
            return None
        return self._cache.get(_key_of(row_like))

    # ---------- 写盘 ----------
    def _open(self, row):
        if self._fh is not None:
            return
        new = not os.path.exists(self.csv_path) or os.path.getsize(self.csv_path) == 0
        if new:
            self._fieldnames = list(row.keys())
        self._fh = open(self.csv_path, "a", newline="", encoding="utf-8")
        if new:
            csv.DictWriter(self._fh, fieldnames=self._fieldnames).writeheader()
            self._fh.flush()

    def start_point(self, label):
        """标记"当前正在算这一点"：写进 progress.json，便于判断是否卡住。"""
        self.current = label
        self._write_state()

    def record(self, row):
        key = _key_of(row)
        if key in self._cache:
            return
        self._open(row)
        csv.DictWriter(self._fh, fieldnames=self._fieldnames,
                       extrasaction="ignore").writerow(row)
        self._fh.flush()
        os.fsync(self._fh.fileno())

        with open(self.jsonl_path, "a", encoding="utf-8") as jf:
            jf.write(json.dumps({"ts": _now(), **row}, ensure_ascii=False) + "\n")
            jf.flush()

        self._cache[key] = row
        self.done += 1
        self.last = row
        self.current = None

        with open(self.log_path, "a", encoding="utf-8") as lf:
            lf.write(f"[{_now()}] {self.module} {self.done}"
                     + (f"/{self.total}" if self.total else "")
                     + f"  {_label(row)}"
                     + f"  L2={row.get('L2_recon', float('nan')):.3e}"
                     + f"  H1={row.get('H1_broken', float('nan')):.3e}\n")
            lf.flush()
        self._write_state()

    def finish(self, status="finished"):
        self.status = status
        self.current = None
        if self._fh is not None:
            self._fh.close()
            self._fh = None
        self._write_state()

    # ---------- 状态 ----------
    def _write_state(self):
        elapsed = time.time() - self.t_start
        rate = elapsed / self.done if self.done else None
        eta = (rate * (self.total - self.done)
               if (rate is not None and self.total) else None)
        metrics = {}
        if self.last:
            for k in ("L2_recon", "L2_avg", "H1_broken", "A2_antisym",
                      "local_residual", "global_mass_residual", "smin_rel"):
                if k in self.last:
                    metrics[k] = self.last[k]
        _atomic_write_json(self.state_path, {
            "module": self.module,
            "out_dir": os.path.abspath(self.out_dir),
            "pid": os.getpid(),
            "status": self.status,
            "started_at": self.started_at,
            "updated_at": _now(),
            "done": self.done,
            "total": self.total,
            "percent": (round(min(100.0, 100.0 * self.done / self.total), 1)
                        if self.total else None),
            "elapsed_s": round(elapsed, 1),
            "sec_per_point": round(rate, 1) if rate else None,
            "eta_s": round(eta, 1) if eta else None,
            "current": self.current,
            "last_point": ({k: self.last.get(k) for k in
                            ("mesh", "degree", "case", "n", "lambda", "eta0", "h_sigma_mode")}
                           if self.last else None),
            "last_metrics": metrics,
        })


def _label(row):
    bits = [str(row.get("mesh")), str(row.get("degree")), str(row.get("case"))]
    if row.get("lambda") is not None:
        bits.append(f"Λ={row.get('lambda')}")
    if row.get("eta0") is not None:
        bits.append(f"η0={row.get('eta0')}")
    if row.get("h_sigma_mode") is not None:
        bits.append(f"hσ={row.get('h_sigma_mode')}")
    bits.append(f"n={row.get('n')}")
    return " ".join(bits)
