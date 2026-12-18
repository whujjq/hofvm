#!/usr/bin/env python3
"""Manage root-to-leaf proof obligations for a formalized scheme.

The manifest is a machine-readable graph:
  roots: equation assumptions, format definition, mesh/spec assumptions
  intermediates: proof hubs / bridge obligations
  leaves: quality obligations (P1b moments, W SPD, P2 KKT, P3/P4, B, L, P5)
  edges: individual proof links with status, priority, evidence and next step

Commands:
  validate   check graph structure, reachability, cycles and missing fields
  report     print / write a Markdown obligation report
  next       list highest-priority open/partial links
  packet     print a self-contained subagent packet for one edge
  queue      write packets for the next N links into a directory
  mermaid    emit a Mermaid graph of nodes and links
"""
from __future__ import annotations

import argparse
import json
import sys
from collections import Counter, defaultdict, deque
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_MANIFEST = ROOT / "research" / "lean" / "pf-rt-tri-proof-obligations.json"
STATUS_ORDER = {"open": 0, "partial": 1, "assumption": 2, "defined": 2, "proved": 3}
NODE_KINDS = {"root", "intermediate", "leaf"}
EDGE_STATUSES = {"open", "partial", "proved"}


def load(manifest: Path) -> dict:
    data = json.loads(manifest.read_text())
    nodes = {n["id"]: n for n in data.get("nodes", [])}
    edges = {e["id"]: e for e in data.get("edges", [])}
    data["_nodes"] = nodes
    data["_edges"] = edges
    return data


def validate(data: dict) -> int:
    errors: list[str] = []
    warnings: list[str] = []
    nodes, edges = data["_nodes"], data["_edges"]
    if len(nodes) != len(data.get("nodes", [])):
        errors.append("duplicate node id")
    if len(edges) != len(data.get("edges", [])):
        errors.append("duplicate edge id")
    for rid in data.get("roots", []):
        if rid not in nodes:
            errors.append(f"missing root node: {rid}")
        elif nodes[rid].get("kind") != "root":
            errors.append(f"root list mismatch: {rid}")
    for lid in data.get("leaves", []):
        if lid not in nodes:
            errors.append(f"missing leaf node: {lid}")
        elif nodes[lid].get("kind") != "leaf":
            errors.append(f"leaf list mismatch: {lid}")
    for nid, n in nodes.items():
        if n.get("kind") not in NODE_KINDS:
            errors.append(f"node {nid}: invalid kind {n.get('kind')!r}")
        if "status" not in n:
            errors.append(f"node {nid}: missing status")
        if n.get("kind") == "leaf" and not n.get("acceptance"):
            warnings.append(f"leaf {nid}: no acceptance criteria")
        if n.get("status") in ("open", "partial") and n.get("kind") == "leaf":
            if not n.get("lean_files") and not n.get("acceptance"):
                warnings.append(f"open leaf {nid}: no file hint or acceptance criteria")
    adj = defaultdict(list)
    indeg = Counter()
    for eid, e in edges.items():
        for k in ("id", "from", "to", "status", "obligation"):
            if k not in e or not e[k]:
                errors.append(f"edge {eid}: missing {k}")
        if e.get("from") not in nodes:
            errors.append(f"edge {eid}: missing from {e.get('from')}")
        if e.get("to") not in nodes:
            errors.append(f"edge {eid}: missing to {e.get('to')}")
        if e.get("status") not in EDGE_STATUSES:
            errors.append(f"edge {eid}: invalid status {e.get('status')}")
        if e.get("status") != "proved":
            if not e.get("next"):
                warnings.append(f"edge {eid}: {e.get('status')} link has no next step")
            if not e.get("acceptance"):
                warnings.append(f"edge {eid}: {e.get('status')} link has no acceptance")
        if e.get("from") in nodes and e.get("to") in nodes:
            adj[e["from"]].append(e["to"])
            indeg[e["to"]] += 1
    # DAG check
    dq = deque([n for n in nodes if indeg[n] == 0])
    seen = 0
    indeg2 = indeg.copy()
    while dq:
        x = dq.popleft()
        seen += 1
        for y in adj[x]:
            indeg2[y] -= 1
            if indeg2[y] == 0:
                dq.append(y)
    if seen != len(nodes):
        errors.append("graph has a cycle")
    # reachability from roots
    reach = set()
    dq = deque(data.get("roots", []))
    while dq:
        x = dq.popleft()
        if x in reach:
            continue
        reach.add(x)
        dq.extend(adj[x])
    for lid in data.get("leaves", []):
        if lid not in reach:
            errors.append(f"leaf {lid} not reachable from roots")
    # leaf should be sink unless intentionally an intermediate with leaf kind
    for lid in data.get("leaves", []):
        if lid in adj and adj[lid]:
            warnings.append(f"leaf {lid} has outgoing edges: {adj[lid]}")
    quality = data.get("quality_obligations", [])
    for q in quality:
        if not q.get("id") or not q.get("status"):
            warnings.append(f"quality obligation missing id/status: {q}")
    status = Counter(n.get("status") for n in nodes.values())
    edge_status = Counter(e.get("status") for e in edges.values())
    print(f"nodes={len(nodes)} edges={len(edges)} quality={len(quality)}")
    print("node status:", dict(sorted(status.items())))
    print("edge status:", dict(sorted(edge_status.items())))
    print("quality status:", dict(Counter(q.get("status") for q in quality)))
    for w in warnings:
        print("WARN:", w)
    for e in errors:
        print("ERROR:", e)
    print("VALID" if not errors else "INVALID")
    return 1 if errors else 0


def edge_sort_key(e: dict):
    return (STATUS_ORDER.get(e.get("status", "open"), 9), e.get("priority", 99), e["id"])


def link_line(e: dict) -> str:
    return (f"{e['id']} [{e.get('status')}, p{e.get('priority', '?')}] "
            f"{e['from']} -> {e['to']}: {e.get('obligation', '')}")


def report(data: dict) -> str:
    nodes, edges = data["_nodes"], data["_edges"]
    def node_label(nid: str) -> str:
        return f"{nid} ({nodes[nid].get('title', '')})"
    lines = [f"# {data.get('title', data.get('project', 'proof obligations'))}", ""]
    lines += ["## Quality obligations (not convergence prerequisites)", ""]
    for q in data.get("quality_obligations", []):
        lines.append(f"- `{q.get('id')}` [{q.get('status')}] {q.get('title')}")
        if q.get("note"):
            lines.append(f"  - {q['note']}")
    lines += ["", "## Roots", ""]
    for rid in data.get("roots", []):
        n = nodes[rid]
        lines.append(f"- `{rid}` [{n.get('status')}] {n.get('title')}")
        if n.get("description"):
            lines.append(f"  - {n['description']}")
    lines += ["", "## Leaves", ""]
    for lid in data.get("leaves", []):
        n = nodes[lid]
        lines.append(f"- `{lid}` [{n.get('status')}] {n.get('title')}")
        for a in n.get("acceptance", []):
            lines.append(f"  - acceptance: {a}")
    lines += ["", "## Links (highest priority first)", ""]
    for e in sorted(edges.values(), key=edge_sort_key):
        lines.append(f"- {link_line(e)}")
        if e.get("next"):
            lines.append(f"  - next: {e['next']}")
        if e.get("acceptance"):
            lines.append(f"  - acceptance: {'; '.join(e['acceptance'])}")
        if e.get("lean_files"):
            lines.append(f"  - files: {', '.join(e['lean_files'])}")
    return "\n".join(lines) + "\n"


def next_edges(data: dict, limit: int, statuses: set[str] | None = None) -> list[dict]:
    out = []
    for e in data["_edges"].values():
        if e.get("status") == "proved":
            continue
        if statuses and e.get("status") not in statuses:
            continue
        out.append(e)
    out.sort(key=edge_sort_key)
    return out[:limit]


def packet(data: dict, e: dict) -> str:
    nodes = data["_nodes"]
    frm, to = nodes[e["from"]], nodes[e["to"]]
    lines = [f"# Proof obligation packet: {e['id']}", ""]
    lines += [f"Project: {data.get('project')}", f"Link: `{e['from']}` -> `{e['to']}`",
              f"Status: **{e.get('status')}**  Priority: {e.get('priority', '?')}", ""]
    lines += ["## Root / source context", "",
              f"- `{e['from']}` [{frm.get('status')}]: {frm.get('title')}"]
    if frm.get("description"):
        lines.append(f"  - {frm['description']}")
    lines += ["", "## Target / leaf context", "",
              f"- `{e['to']}` [{to.get('status')}]: {to.get('title')}"]
    if to.get("description"):
        lines.append(f"  - {to['description']}")
    for a in to.get("acceptance", []):
        lines.append(f"  - leaf acceptance: {a}")
    lines += ["", "## Current link obligation", "", e.get("obligation", ""), ""]
    lines += ["## Required next step", "", e.get("next", "not specified"), ""]
    lines += ["## Acceptance criteria", ""]
    for a in e.get("acceptance", []):
        lines.append(f"- [ ] {a}")
    for a in to.get("acceptance", []):
        lines.append(f"- [ ] (leaf) {a}")
    lines += ["", "## Suggested Lean files", ""]
    for f in sorted(set(e.get("lean_files", []) + frm.get("lean_files", []) + to.get("lean_files", []))):
        lines.append(f"- `{f}`")
    lines += ["", "## Guardrails", "",
              "- Do not weaken the theorem statement or swap the target operator.",
              "- Do not add tuning parameters or h-dependent constants.",
              "- Do not use sorry/admit/custom axiom/native_decide.",
              "- Distinguish local/reference-cell results from global scheme-level results.",
              "- New Lean must be checked with `lake build HOFVM`, mutation test, and full `python3 scripts/lean_verify.py gate`.",
              "- Record scope/assumption changes in theorem-tree, assumption-ledger, README and handoff.",
              "", "## Suggested verification commands", "",
              "```sh",
              "lake build HOFVM",
              "python3 scripts/lean_verify.py gate",
              "```", ""]
    return "\n".join(lines)


def mermaid(data: dict) -> str:
    nodes, edges = data["_nodes"], data["_edges"]
    def ident(nid: str) -> str:
        return "n_" + ''.join(ch if ch.isalnum() else '_' for ch in nid)
    lines = ["flowchart LR"]
    lines.append(f'  {ident("ROOT")}["{data.get("project","root")} proof obligations"]')
    for nid, n in nodes.items():
        cls = n.get("status", "partial")
        label = f"{nid}\\n{n.get('title','')}".replace('"', '&quot;')
        lines.append(f'  {ident(nid)}["{label}"]')
    lines.append(f'  {ident("ROOT")} --> {ident(data.get("roots", ["ROOT"])[0])}')
    for e in edges.values():
        lines.append(f'  {ident(e["from"])} --> {ident(e["to"])}')
    lines += [
        "  classDef proved fill:#E7F6EC,stroke:#82B366,color:#1B1F24",
        "  classDef partial fill:#FFF6E0,stroke:#D6B656,color:#1B1F24",
        "  classDef open fill:#FDECEC,stroke:#C9302C,color:#1B1F24",
        "  classDef assumption fill:#EEF4FF,stroke:#6C8EBF,color:#1B1F24",
    ]
    for nid, n in nodes.items():
        cls = n.get("status", "partial")
        if cls not in {"proved", "partial", "open", "assumption"}:
            cls = "partial"
        lines.append(f"  class {ident(nid)} {cls}")
    return "\n".join(lines) + "\n"


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--manifest", type=Path, default=DEFAULT_MANIFEST)
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("validate")
    p = sub.add_parser("report"); p.add_argument("--out", type=Path)
    p = sub.add_parser("next"); p.add_argument("--limit", type=int, default=10); p.add_argument("--status", default="open,partial")
    p = sub.add_parser("packet"); p.add_argument("--link", required=True); p.add_argument("--out", type=Path)
    p = sub.add_parser("queue"); p.add_argument("--outdir", type=Path, default=ROOT / "research" / "lean" / "obligation-packets"); p.add_argument("--limit", type=int, default=5); p.add_argument("--status", default="open,partial")
    p = sub.add_parser("mermaid"); p.add_argument("--out", type=Path)
    args = ap.parse_args()
    data = load(args.manifest)
    if args.cmd == "validate":
        sys.exit(validate(data))
    if args.cmd == "report":
        text = report(data)
        if args.out:
            args.out.write_text(text)
            print(f"wrote {args.out}")
        else:
            print(text)
    elif args.cmd == "next":
        statuses = set(args.status.split(',')) if args.status else None
        for e in next_edges(data, args.limit, statuses):
            print(link_line(e))
            if e.get("next"):
                print("  next:", e["next"])
    elif args.cmd == "packet":
        if args.link not in data["_edges"]:
            raise SystemExit(f"unknown link: {args.link}")
        text = packet(data, data["_edges"][args.link])
        if args.out:
            args.out.parent.mkdir(parents=True, exist_ok=True)
            args.out.write_text(text)
            print(f"wrote {args.out}")
        else:
            print(text)
    elif args.cmd == "queue":
        args.outdir.mkdir(parents=True, exist_ok=True)
        statuses = set(args.status.split(',')) if args.status else None
        picks = next_edges(data, args.limit, statuses)
        queue = []
        for e in picks:
            f = args.outdir / f"{e['id']}.md"
            f.write_text(packet(data, e))
            queue.append({"id": e["id"], "status": e["status"], "priority": e.get("priority"),
                          "from": e["from"], "to": e["to"], "obligation": e.get("obligation"),
                          "packet": str(f), "next": e.get("next")})
        (args.outdir / "queue.json").write_text(json.dumps(queue, ensure_ascii=False, indent=2))
        print(f"wrote {len(queue)} packets to {args.outdir}")
    elif args.cmd == "mermaid":
        text = mermaid(data)
        if args.out:
            args.out.write_text(text)
            print(f"wrote {args.out}")
        else:
            print(text)


if __name__ == "__main__":
    main()
