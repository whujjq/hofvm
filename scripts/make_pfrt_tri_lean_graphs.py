#!/usr/bin/env python3
"""Build source-derived Lean dependency data and draw.io visualizations for HOFVM/PFRTTri.

Pipeline:
1. Parse HOFVM/PFRTTri/*.lean import statements -> docs/figures/pf-rt-tri-imports.json.
2. Run scripts/lean_decl_deps.lean through `lake env lean` to extract declaration
   dependencies from the loaded Lean environment -> research/lean/pf-rt-tri-decl-deps-2026-12-18.tsv.
3. Compute declaration closure for a selected root theorem -> JSON + Mermaid + drawio/PNG.
4. Render focused and full file-import DAGs -> Mermaid + drawio/PNG/SVG.

Requires: Python 3, lake/Lean workspace, draw.io desktop CLI for rendering.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import tempfile
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FIG = ROOT / "docs" / "figures"
DECL_TSV = ROOT / "research" / "lean" / "pf-rt-tri-decl-deps-2026-12-18.tsv"
DEFAULT_DECL_ROOT = "HOFVM.PFRTTri.global_coupled_kkt_exists_unique"
DEFAULT_IMPORT_ROOT = "ReferenceGlobalCoupledAssembly"

DRAWIO_CANDIDATES = [
    os.environ.get("DRAWIO_CLI", ""),
    "/Applications/draw.io.app/Contents/MacOS/draw.io",
    shutil.which("drawio") or "",
]


def run(cmd: list[str], *, env: dict[str, str] | None = None, capture: bool = False) -> str:
    e = os.environ.copy()
    e["ELECTRON_DISABLE_SANDBOX"] = "1"
    if env:
        e.update(env)
    p = subprocess.run(cmd, cwd=ROOT, env=e, text=True,
                       stdout=subprocess.PIPE if capture else None,
                       stderr=subprocess.PIPE if capture else None)
    if p.returncode != 0:
        raise RuntimeError(f"command failed ({p.returncode}): {' '.join(cmd)}\n{p.stderr or ''}")
    return p.stdout or ""


def find_drawio() -> str:
    for c in DRAWIO_CANDIDATES:
        if c and Path(c).exists():
            return c
    raise RuntimeError("draw.io desktop CLI not found; set DRAWIO_CLI")


def parse_imports() -> dict:
    files = sorted((ROOT / "HOFVM" / "PFRTTri").glob("*.lean"))
    imports: dict[str, list[str]] = defaultdict(list)
    external: dict[str, list[str]] = defaultdict(list)
    for f in files:
        for line in f.read_text().splitlines():
            s = line.strip()
            m = re.match(r"import\s+HOFVM\.PFRTTri\.(\w+)$", s)
            if m:
                imports[f.stem].append(m.group(1))
                continue
            m2 = re.match(r"import\s+(.+)$", s)
            if m2:
                external[f.stem].append(m2.group(1))
    mods = sorted(f.stem for f in files)
    return {
        "source": "HOFVM/PFRTTri/*.lean direct import statements",
        "module_count": len(mods),
        "edge_count": sum(len(v) for v in imports.values()),
        "modules": {
            m: {
                "direct_pfrttri_imports": sorted(imports[m]),
                "external_imports": sorted(external[m]),
            }
            for m in mods
        },
    }


def extract_declarations() -> str:
    out = run(["lake", "env", "lean", "scripts/lean_decl_deps.lean"], capture=True)
    DECL_TSV.parent.mkdir(parents=True, exist_ok=True)
    DECL_TSV.write_text(out)
    if not out.strip():
        raise RuntimeError("Lean declaration extraction returned no output")
    return out


def load_decl_graph(text: str):
    nodes: dict[str, tuple[str, str]] = {}
    deps: dict[str, set[str]] = defaultdict(set)
    for line in text.splitlines():
        p = line.split("\t")
        if not p:
            continue
        if p[0] == "D" and len(p) == 4:
            nodes[p[2]] = (p[1], p[3])
        elif p[0] == "E" and len(p) == 3:
            deps[p[1]].add(p[2])
    return nodes, deps


def decl_closure(nodes, deps, root: str):
    seen: set[str] = set()
    stack = [root]
    while stack:
        x = stack.pop()
        if x in seen or x not in nodes:
            continue
        seen.add(x)
        if nodes[x][1] in ("theorem", "def"):
            stack.extend(deps.get(x, ()))
    edges = sorted((a, b) for a in seen for b in deps.get(a, ()) if b in seen)
    return seen, edges


def mermaid_decl_graph(closure: dict) -> str:
    nodes = {n["name"]: n for n in closure["nodes"]}
    ids = {n: f"n{i}" for i, n in enumerate(sorted(nodes))}
    def short(n: str) -> str:
        return n.replace("HOFVM.PFRTTri.", "")
    def wrap(s: str) -> str:
        return "<br/>".join(s[i:i+30] for i in range(0, len(s), 30)) if len(s) > 32 else s
    lines = [
        "---",
        f'title: "pf-rt-tri {short(closure["root"])} — actual Lean declaration dependencies"',
        "config:",
        "  layout: elk",
        "---",
        "flowchart BT",
    ]
    for n in sorted(nodes):
        cls = "internal" if "._" in n else ("def" if nodes[n]["kind"] == "def" else "thm")
        lines.append(f'  {ids[n]}["{wrap(short(n))}"]:::{cls}')
    for e in closure["edges"]:
        if e["from"] in ids and e["to"] in ids:
            lines.append(f'  {ids[e["from"]]} --> {ids[e["to"]]}')
    lines += [
        "  classDef thm fill:#E7F6EC,stroke:#82B366,color:#1B1F24",
        "  classDef def fill:#EEF4FF,stroke:#6C8EBF,color:#1B1F24",
        "  classDef internal fill:#F2F4F7,stroke:#B8C0CC,color:#4B5563,stroke-dasharray:3 3",
    ]
    return "\n".join(lines) + "\n"


def file_closure(imports: dict, root: str, only_internal: bool = True):
    mods = imports["modules"]
    seen: set[str] = set()
    stack = [root]
    while stack:
        x = stack.pop()
        if x in seen or x not in mods:
            continue
        seen.add(x)
        stack.extend(mods[x]["direct_pfrttri_imports"])
    edges = sorted((d, s) for s in seen for d in mods[s]["direct_pfrttri_imports"] if d in seen)
    return seen, edges


def mermaid_file_graph(imports: dict, seen: set[str], root: str | None = None) -> str:
    mods = imports["modules"]
    ids = {m: f"m{i}" for i, m in enumerate(sorted(seen))}
    if root:
        title = f'{root} — actual per-file PFRTTri import closure'
    else:
        title = "HOFVM PFRTTri — full per-file direct import DAG (125 files, 237 edges)"
    lines = ["---", f'title: "{title}"', "config:", "  layout: elk", "---", "flowchart BT"]
    for m in sorted(seen):
        label = m
        if len(label) > 30:
            label = "<br/>".join(label[i:i+28] for i in range(0, len(label), 28))
        cls = "target" if root and m == root else "module"
        lines.append(f'  {ids[m]}["{label}"]:::{cls}')
    for src in sorted(seen):
        for dst in mods[src]["direct_pfrttri_imports"]:
            if dst in ids:
                lines.append(f'  {ids[dst]} --> {ids[src]}')
    lines += ["  classDef module fill:#EEF4FF,stroke:#6C8EBF,color:#1B1F24"]
    if root:
        lines += ["  classDef target fill:#FFF6E0,stroke:#D6B656,color:#1B1F24"]
    return "\n".join(lines) + "\n"


def render_mermaid(mmd: str, stem: str, *, png_scale: float = 1.5, svg: bool = True):
    drawio = find_drawio()
    with tempfile.NamedTemporaryFile("w", suffix=".mmd", delete=False) as f:
        f.write(mmd)
        mmd_path = Path(f.name)
    drawio_path = FIG / f"{stem}.drawio"
    try:
        run([drawio, "--no-sandbox", "--disable-gpu", "-x", "-f", "xml",
             "-o", str(drawio_path), str(mmd_path)])
        run([drawio, "--no-sandbox", "--disable-gpu", "-x", "-f", "png", "-e",
             "-b", "20", "-s", str(png_scale), "-o", str(drawio_path) + ".png", str(drawio_path)])
        if svg:
            run([drawio, "--no-sandbox", "--disable-gpu", "-x", "-f", "svg", "-e",
                 "-b", "20", "-o", str(drawio_path) + ".svg", str(drawio_path)])
    finally:
        mmd_path.unlink(missing_ok=True)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--skip-extraction", action="store_true", help="reuse existing declaration TSV")
    ap.add_argument("--skip-render", action="store_true", help="write data/JSON only; do not call draw.io")
    ap.add_argument("--decl-root", default=DEFAULT_DECL_ROOT)
    ap.add_argument("--import-root", default=DEFAULT_IMPORT_ROOT)
    args = ap.parse_args()

    FIG.mkdir(parents=True, exist_ok=True)
    imports = parse_imports()
    (FIG / "pf-rt-tri-imports.json").write_text(json.dumps(imports, ensure_ascii=False, indent=2))

    decl_text = DECL_TSV.read_text() if args.skip_extraction and DECL_TSV.exists() else extract_declarations()
    nodes, deps = load_decl_graph(decl_text)
    seen, edges = decl_closure(nodes, deps, args.decl_root)
    closure = {
        "source": "Lean environment extraction (scripts/lean_decl_deps.lean)",
        "root": args.decl_root,
        "nodes": [{"name": n, "module": nodes[n][0], "kind": nodes[n][1]} for n in sorted(seen)],
        "edges": [{"from": a, "to": b} for a, b in edges],
    }
    (FIG / "pf-rt-tri-global-coupled-decl-deps.json").write_text(
        json.dumps(closure, ensure_ascii=False, indent=2))

    decl_mmd = mermaid_decl_graph(closure)
    import_seen, _ = file_closure(imports, args.import_root)
    import_mmd = mermaid_file_graph(imports, import_seen, args.import_root)
    full_seen = set(imports["modules"])
    full_mmd = mermaid_file_graph(imports, full_seen, None)

    if not args.skip_render:
        render_mermaid(decl_mmd, "pf-rt-tri-global-coupled-decls", png_scale=1.5, svg=True)
        render_mermaid(import_mmd, "pf-rt-tri-global-coupled-imports", png_scale=1.5, svg=True)
        render_mermaid(full_mmd, "pf-rt-tri-imports-full", png_scale=1.2, svg=True)

    print(f"PFRTTri files: {imports['module_count']}, import edges: {imports['edge_count']}")
    print(f"declaration graph: {len(nodes)} declarations, {sum(len(v) for v in deps.values())} edges")
    print(f"declaration root closure: {len(seen)} nodes, {len(edges)} edges")
    print(f"file import closure for {args.import_root}: {len(import_seen)} files")


if __name__ == "__main__":
    main()
