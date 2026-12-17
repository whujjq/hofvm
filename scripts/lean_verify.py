#!/usr/bin/env python3
"""Lean 4 Mathematics Verification & Pi-Agent Gate Tool for HOFVM.

Created by Gemini (2026-12-06) to refine the pi-agent Lean verification workflow.

Capabilities:
  1. Placeholder & custom-axiom scan (`sorry`, `admit`, `axiom`, `opaque`)
  2. Automatic `#print axioms` audit for *every* theorem in a module (not only manually listed ones)
  3. Dependency, orphan, and conditional-binder audit (prevents vacuous/tautological claims)
  4. Consistency check against `docs/theorem-tree.md`
  5. Automated Lean mutation test (`mutate`: verifies broken claims fail to compile -> KILLED)
  6. Pi-agent `gate` mode emitting machine-readable JSON and concise Markdown evidence

Examples:
  python3 scripts/lean_verify.py audit --json-out /tmp/lean_audit.json
  python3 scripts/lean_verify.py check HOFVM/IntegratedFlux.lean
  python3 scripts/lean_verify.py gate
  python3 scripts/lean_verify.py mutate --file HOFVM/NstarCounterexample.lean --find integratedNormal_dot_edge --replace nstar_not_perpendicular_fake
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple

ROOT = Path(__file__).resolve().parent.parent
HOFVM_DIR = ROOT / "HOFVM"
CMATH_DIR = ROOT / "CMath"
THEOREM_TREE_PATH = ROOT / "docs" / "theorem-tree.md"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

# Common conditional/interface binders tracked in HOFVM to distinguish
# unconditional theorems from conditional templates.
CONDITIONAL_BINDER_HINTS = {
    "hcoer", "hconsist", "herr", "hgrad_ctrl", "hn", "hanti",
    "hU", "hF", "hdual", "hlin", "hreindex", "hzero", "hm",
}

DECL_RE = re.compile(r"^\s*(?:private\s+|protected\s+)?(theorem|lemma|def|structure|inductive)\s+([\w'.]+)", re.UNICODE)
IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.]+)")
NAMESPACE_RE = re.compile(r"^\s*namespace\s+([A-Za-z0-9_.]+)")
END_NS_RE = re.compile(r"^\s*end\s+([A-Za-z0-9_.]+)")
AXIOM_PRINT_RE = re.compile(
    r"'(.+?)'\s+(?:depends on axioms:\s+\[([^\]]*)\]|does not depend on any axioms)"
)


@dataclass
class DeclInfo:
    name: str
    full_name: str
    kind: str
    file: str
    line: int
    signature: str
    conditional_binders: List[str] = field(default_factory=list)
    axioms: Optional[List[str]] = None
    referenced_by_other_files: int = 0


def strip_lean_comments(text: str) -> str:
    """Strip `--` line comments and `/- ... -/` block comments for safe scanning."""
    out: List[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_str = False
    while i < n:
        ch = text[i]
        nxt = text[i : i + 2]
        if block_depth > 0:
            if nxt == "/-":
                block_depth += 1
                i += 2
            elif nxt == "-/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(text[i + 1])
                i += 2
            elif ch == '"':
                in_str = False
                i += 1
            else:
                i += 1
        else:
            if nxt == "/-":
                block_depth = 1
                i += 2
            elif nxt == "--":
                while i < n and text[i] != "\n":
                    i += 1
            elif ch == '"':
                in_str = True
                out.append(ch)
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def scan_placeholders(files: List[Path]) -> List[Dict[str, object]]:
    """Scan comment-stripped Lean files for sorry, admit, or custom axioms."""
    hits: List[Dict[str, object]] = []
    pat = re.compile(r"\b(sorry|admit|native_decide)\b|^\s*(?:axiom|opaque)\s+", re.MULTILINE)
    for path in files:
        cleaned = strip_lean_comments(path.read_text(encoding="utf-8"))
        for idx, line in enumerate(cleaned.splitlines(), start=1):
            m = pat.search(line)
            if m:
                hits.append({
                    "file": str(path.relative_to(ROOT)),
                    "line": idx,
                    "token": m.group(0).strip(),
                    "text": line.strip(),
                })
    return hits


def parse_declarations(files: List[Path]) -> Tuple[List[DeclInfo], Dict[str, str]]:
    """Parse declarations, namespaces, imports, and conditional binders."""
    decls: List[DeclInfo] = []
    file_texts: Dict[str, str] = {}

    for path in files:
        rel = str(path.relative_to(ROOT))
        raw = path.read_text(encoding="utf-8")
        cleaned = strip_lean_comments(raw)
        file_texts[rel] = cleaned
        lines = cleaned.splitlines()
        ns_stack: List[str] = []

        for idx, line in enumerate(lines, start=1):
            m_ns = NAMESPACE_RE.match(line)
            if m_ns:
                ns_stack.append(m_ns.group(1))
                continue
            m_end = END_NS_RE.match(line)
            if m_end and ns_stack and ns_stack[-1] == m_end.group(1):
                ns_stack.pop()
                continue
            m_decl = DECL_RE.match(line)
            if m_decl:
                if line.lstrip().startswith("private "):
                    continue
                kind, name = m_decl.group(1), m_decl.group(2)
                # Collect signature lines up to `:=` or `where`
                sig_parts = [line.strip()]
                j = idx
                while j < len(lines) and ":=" not in sig_parts[-1] and not sig_parts[-1].endswith("where"):
                    if len(sig_parts) >= 10:
                        break
                    sig_parts.append(lines[j].strip())
                    j += 1
                sig = " ".join(sig_parts)
                sig_head = sig.split(":=")[0]
                prefix = ".".join(ns_stack)
                full_name = f"{prefix}.{name}" if prefix else name
                binders = sorted({
                    tok for tok in re.findall(r"\b([A-Za-z0-9_]+)\s*:", sig_head)
                    if tok in CONDITIONAL_BINDER_HINTS
                })
                decls.append(DeclInfo(
                    name=name,
                    full_name=full_name,
                    kind=kind,
                    file=rel,
                    line=idx,
                    signature=sig_head.strip(),
                    conditional_binders=binders,
                ))

    # Cross-file reference count
    for d in decls:
        tok_pat = re.compile(rf"\b{re.escape(d.name)}\b")
        count = 0
        for rel, txt in file_texts.items():
            if rel != d.file and tok_pat.search(txt):
                count += 1
        d.referenced_by_other_files = count

    return decls, file_texts


def run_cmd(cmd: List[str], timeout: int = 120) -> Tuple[int, str]:
    proc = subprocess.run(
        cmd,
        cwd=str(ROOT),
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        timeout=timeout,
    )
    return proc.returncode, proc.stdout


def module_of_file(path: Path) -> str:
    rel = path.relative_to(ROOT).with_suffix("")
    return ".".join(rel.parts)


def audit_axioms_batch(files: List[Path], decls: List[DeclInfo]) -> Tuple[bool, Dict[str, List[str]], List[str], str]:
    """Run `lake env lean` ONCE on a batched temp harness calling `#print axioms`
    on EVERY theorem/lemma declared across `files`.
    """
    target_rels = {str(p.relative_to(ROOT)) for p in files}
    targets = [d for d in decls if d.file in target_rels and d.kind in ("theorem", "lemma")]
    if not targets:
        return True, {}, [], ""

    imports = sorted({module_of_file(p) for p in files})
    lines = [f"import {m}" for m in imports] + [f"#print axioms {d.full_name}" for d in targets]
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=str(ROOT), delete=False, encoding="utf-8") as tf:
        tf.write("\n".join(lines) + "\n")
        tmp_path = Path(tf.name)
    try:
        rc, out = run_cmd(["lake", "env", "lean", str(tmp_path)], timeout=600)
    finally:
        tmp_path.unlink(missing_ok=True)

    ax_map: Dict[str, List[str]] = {}
    for m in AXIOM_PRINT_RE.finditer(out):
        thm_name = m.group(1)
        raw_ax = m.group(2)
        if raw_ax is None:
            ax_list: List[str] = []
        else:
            ax_list = [a.strip() for a in raw_ax.split(",") if a.strip()]
        ax_map[thm_name] = ax_list

    for d in targets:
        if d.full_name in ax_map:
            d.axioms = ax_map[d.full_name]

    bad = any(not set(ax).issubset(ALLOWED_AXIOMS) for ax in ax_map.values())
    missing = [d.full_name for d in targets if d.full_name not in ax_map]
    ok = (rc == 0) and (not bad) and (not missing)
    return ok, ax_map, missing, out


def check_theorem_tree_sync(all_decls: List[DeclInfo]) -> Dict[str, object]:
    """Verify backticked theorem/file claims in `docs/theorem-tree.md` exist in `HOFVM/` or `CMath/`."""
    if not THEOREM_TREE_PATH.exists():
        return {"exists": False, "missing_files": [], "missing_symbols": []}
    txt = THEOREM_TREE_PATH.read_text(encoding="utf-8")
    all_names: Set[str] = {d.name for d in all_decls} | {d.full_name for d in all_decls}
    all_files: Set[str] = {d.file for d in all_decls}

    mentioned_files = sorted(set(re.findall(
        r"`(HOFVM/[A-Za-z0-9_/]+\.lean)`", txt)))
    missing_files = [f for f in mentioned_files if f not in all_files and not (ROOT / f).exists()]

    tokens = set(re.findall(r"`([A-Za-z_][A-Za-z0-9_.]*)`", txt))
    missing_symbols: List[str] = []
    # Known historical / tactic / prose identifiers mentioned in theorem-tree.md notes
    ignore_exact = {"compactness_evidence", "eval_monomial", "hgrad_ctrl", "norm_num", "reconstruct_exact"}
    ignore_prefixes = ("CMath.", "HOFVM.", "lake", "finRotate", "nstar_", "reconPk")
    for tok in sorted(tokens):
        if "_" not in tok or tok in ignore_exact:
            continue
        if any(tok.startswith(p) for p in ignore_prefixes):
            continue
        base = tok.split(".")[-1]
        if base in all_names or tok in all_names:
            continue
        if base[0].islower() and len(base) >= 8 and "/" not in tok:
            missing_symbols.append(tok)

    return {
        "exists": True,
        "mentioned_files": len(mentioned_files),
        "missing_files": missing_files,
        "unmatched_identifiers": missing_symbols,
    }


def build_report(
    files: List[Path],
    *,
    run_build: bool = False,
    sweep_axioms: bool = True,
) -> Dict[str, object]:
    t0 = time.time()
    build_ok = True
    build_out = ""
    if run_build:
        rc, build_out = run_cmd(["lake", "build"], timeout=300)
        build_ok = rc == 0

    placeholders = scan_placeholders(files)
    all_hofvm = sorted(HOFVM_DIR.rglob("*.lean"))
    all_cmath = sorted(CMATH_DIR.rglob("*.lean")) if CMATH_DIR.exists() else []
    hofvm_decls, _ = parse_declarations(all_hofvm)
    cmath_decls, _ = parse_declarations(all_cmath) if all_cmath else ([], {})

    target_rels = {str(p.relative_to(ROOT)) for p in files}
    decls = [d for d in hofvm_decls if d.file in target_rels]

    axiom_failures: List[Dict[str, object]] = []
    axiom_swept = 0
    if sweep_axioms:
        ok, ax_map, missing, out = audit_axioms_batch(files, decls)
        axiom_swept = len(ax_map)
        if not ok:
            bad_thms = {k: v for k, v in ax_map.items() if not set(v).issubset(ALLOWED_AXIOMS)}
            axiom_failures.append({
                "bad_axioms": bad_thms,
                "missing_theorems": missing,
                "raw_tail": out.splitlines()[-15:],
            })

    theorems = [d for d in decls if d.kind in ("theorem", "lemma")]
    unconditional = [d for d in theorems if not d.conditional_binders]
    conditional = [d for d in theorems if d.conditional_binders]
    orphan_theorems = [
        {"full_name": d.full_name, "file": d.file, "line": d.line, "binders": d.conditional_binders}
        for d in theorems if d.referenced_by_other_files == 0
    ]
    tree_sync = check_theorem_tree_sync(hofvm_decls + cmath_decls)

    passed = build_ok and (len(placeholders) == 0) and (len(axiom_failures) == 0)
    return {
        "tool": "scripts/lean_verify.py (Gemini)",
        "passed": passed,
        "elapsed_s": round(time.time() - t0, 2),
        "build_checked": run_build,
        "build_ok": build_ok,
        "files_checked": len(files),
        "placeholders": placeholders,
        "axiom_sweep": {
            "enabled": sweep_axioms,
            "theorems_checked": axiom_swept,
            "failures": axiom_failures,
        },
        "summary": {
            "total_decls": len(decls),
            "theorems": len(theorems),
            "unconditional_theorems": len(unconditional),
            "conditional_theorems": len(conditional),
            "orphan_theorems_count": len(orphan_theorems),
        },
        "conditional_theorems": [
            {"full_name": d.full_name, "file": d.file, "line": d.line, "binders": d.conditional_binders}
            for d in conditional
        ],
        "orphan_theorems": orphan_theorems,
        "theorem_tree_sync": tree_sync,
        "declarations": [asdict(d) for d in decls],
        "build_tail": build_out.splitlines()[-20:] if build_out else [],
    }


def print_human_summary(rep: Dict[str, object]) -> None:
    s = rep["summary"]
    ax = rep["axiom_sweep"]
    print(f"== HOFVM Lean Verification Report (Gemini) ==")
    print(f"  Overall status       : {'PASS' if rep['passed'] else 'FAIL'} ({rep['elapsed_s']}s)")
    if rep["build_checked"]:
        print(f"  lake build           : {'PASS' if rep['build_ok'] else 'FAIL'}")
    print(f"  Files audited        : {rep['files_checked']}")
    print(f"  Placeholders/axioms  : {len(rep['placeholders'])}")
    if ax["enabled"]:
        print(f"  #print axioms sweep  : {ax['theorems_checked']} theorems checked, {len(ax['failures'])} failures")
    print(f"  Theorems             : {s['theorems']} total "
          f"({s['unconditional_theorems']} unconditional, {s['conditional_theorems']} conditional)")
    print(f"  Cross-file orphans   : {s['orphan_theorems_count']} (theorems not referenced outside own file)")

    if rep["placeholders"]:
        print("\n[!] Placeholders / custom axioms:")
        for h in rep["placeholders"]:
            print(f"  - {h['file']}:{h['line']} [{h['token']}] {h['text']}")

    if ax["failures"]:
        print("\n[!] Axiom sweep failures:")
        for f in ax["failures"]:
            print(f"  - bad_axioms={f.get('bad_axioms')}, missing={f.get('missing_theorems')}")

    if rep["conditional_theorems"]:
        print("\n[i] Conditional / interface theorems (explicit hypothesis binders):")
        for c in rep["conditional_theorems"]:
            print(f"  - {c['full_name']} ({c['file']}:{c['line']}) binders={c['binders']}")

    ts = rep["theorem_tree_sync"]
    if ts.get("exists"):
        print(f"\n[i] theorem-tree.md sync: files={ts['mentioned_files']}, "
              f"missing_files={ts['missing_files']}, unmatched={ts['unmatched_identifiers']}")


def cmd_audit(args) -> int:
    files = sorted(HOFVM_DIR.rglob("*.lean"))
    rep = build_report(files, run_build=args.build, sweep_axioms=not args.no_axioms)
    print_human_summary(rep)
    if args.json_out:
        Path(args.json_out).write_text(json.dumps(rep, indent=2, ensure_ascii=False), encoding="utf-8")
        print(f"Wrote JSON report -> {args.json_out}")
    return 0 if rep["passed"] else 1


def cmd_check(args) -> int:
    target = (ROOT / args.file).resolve()
    if not target.exists():
        print(f"File not found: {args.file}", file=sys.stderr)
        return 2
    rc, out = run_cmd(["lake", "env", "lean", str(target)], timeout=300)
    if rc != 0:
        print(out)
        return rc
    rep = build_report([target], run_build=False, sweep_axioms=True)
    print_human_summary(rep)
    return 0 if rep["passed"] else 1


def cmd_gate(args) -> int:
    files = sorted(HOFVM_DIR.rglob("*.lean"))
    rep = build_report(files, run_build=True, sweep_axioms=True)
    rc_root, out_root = run_cmd(["lake", "env", "lean", str(ROOT / "HOFVM.lean")], timeout=300)
    if rc_root != 0:
        rep["passed"] = False
        rep["root_check_error"] = out_root.splitlines()[-20:]
    print_human_summary(rep)
    if args.json_out:
        Path(args.json_out).write_text(json.dumps(rep, indent=2, ensure_ascii=False), encoding="utf-8")
        print(f"Wrote JSON report -> {args.json_out}")
    return 0 if rep["passed"] else 1


def cmd_mutate(args) -> int:
    """Verify that a broken/mutated Lean claim fails to typecheck (redlight check)."""
    target = (ROOT / args.file).resolve()
    if not target.exists():
        print(f"File not found: {args.file}", file=sys.stderr)
        return 2
    src = target.read_text(encoding="utf-8")
    if args.find not in src:
        print(f"Pattern not found in {args.file}: {args.find!r}", file=sys.stderr)
        return 2
    mutated = src.replace(args.find, args.replace, 1)
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=str(ROOT), delete=False, encoding="utf-8") as tf:
        tf.write(mutated)
        tmp_path = Path(tf.name)
    try:
        rc, out = run_cmd(["lake", "env", "lean", str(tmp_path)], timeout=120)
    finally:
        tmp_path.unlink(missing_ok=True)
    if rc != 0:
        print(f"MUTATION KILLED (expected failure on broken claim): {args.file}")
        for ln in out.splitlines()[:10]:
            print("  " + ln)
        return 0
    print(f"MUTATION SURVIVED (WARNING: assertion did not turn red!): {args.file}", file=sys.stderr)
    return 1


def main() -> int:
    ap = argparse.ArgumentParser(description="Gemini Lean 4 Mathematics Verification Tool for HOFVM")
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_aud = sub.add_parser("audit", help="Audit HOFVM/*.lean placeholders, all theorem axioms, binders, and theorem-tree sync")
    p_aud.add_argument("--build", action="store_true", help="Run `lake build` before auditing")
    p_aud.add_argument("--no-axioms", action="store_true", help="Skip dynamic `#print axioms` sweep")
    p_aud.add_argument("--json-out", default="", help="Optional path to write full JSON report")

    p_chk = sub.add_parser("check", help="Fast verification of a single Lean file + full axiom sweep")
    p_chk.add_argument("file", help="Relative path to Lean file, e.g. HOFVM/IntegratedFlux.lean")

    p_gate = sub.add_parser("gate", help="Full pi-agent verification gate (lake build + HOFVM.lean + full axiom/binder audit)")
    p_gate.add_argument("--json-out", default="", help="Optional path to write full JSON report")

    p_mut = sub.add_parser("mutate", help="Run a Lean redlight mutation check (expects failure when mutated)")
    p_mut.add_argument("--file", required=True, help="Relative path to Lean file")
    p_mut.add_argument("--find", required=True, help="Exact substring to mutate")
    p_mut.add_argument("--replace", required=True, help="Broken replacement substring")

    args = ap.parse_args()
    return {
        "audit": cmd_audit,
        "check": cmd_check,
        "gate": cmd_gate,
        "mutate": cmd_mutate,
    }[args.cmd](args)


if __name__ == "__main__":
    raise SystemExit(main())
