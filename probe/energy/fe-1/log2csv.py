#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""log2csv.py — probe.log 的 CHECK/MUT 行 → findings.csv（phase,name,metric,value,threshold,result）"""
import csv
import re
import sys

LOG = sys.argv[1] if len(sys.argv) > 1 else "probe.log"
OUT = sys.argv[2] if len(sys.argv) > 2 else "findings.csv"

rows = []
with open(LOG, encoding="utf-8") as f:
    for line in f:
        line = line.rstrip("\n")
        m = re.match(r"^(CHECK\|[^|]+)\|([^|]+)\|(.*)$", line)
        if m:
            name, res, val = m.groups()
            name = name.split("|", 1)[1]
            thr = "见 redLight（probe.py CHECK 注释）"
            mm = re.search(r"（阈值[:：]?([^）]*)）", val)
            if mm:
                thr = mm.group(1)
            rows.append(["check", name, name, val, thr, res])
            continue
        m = re.match(r"^MUT\|([^|]+)\|([^|]+)\|(.*)$", line)
        if m:
            name, res, val = m.groups()
            thr = "改坏变体须判红（killed）"
            mm = re.search(r"（阈值[:：]?([^）]*)）", val)
            if mm:
                thr = mm.group(1)
            rows.append(["mutation", name, name, val, thr, res])
            continue
        m = re.match(r"^PREDICTED-ORDERS\|(.*)$", line)
        if m:
            rows.append(["prereg", "PREDICTED-ORDERS", "预注册收敛阶", m.group(1), "跑之前写下", "n.a."])

with open(OUT, "w", newline="", encoding="utf-8") as f:
    w = csv.writer(f)
    w.writerow(["phase", "name", "metric", "value", "threshold", "result"])
    w.writerows(rows)
print(f"wrote {len(rows)} rows -> {OUT}")
