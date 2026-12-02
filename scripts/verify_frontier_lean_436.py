#!/usr/bin/env python3
"""Verify all standalone Lean 4.36.0 frontier modules under FrontierLean/.

Enforces on every .lean file under FrontierLean/:
  1. Zero `sorry` (comment-aware)
  2. Zero `axiom` declarations (comment-aware)
  3. Zero `Classical.choice`, `Lean.ofReduceBool`, `Lean.trustCompiler` in compiler output
  4. Clean compilation under `lean -DwarningAsError=true` (Lean 4.36.0)
"""

from __future__ import annotations

import concurrent.futures
import json
import os
import pathlib
import re
import subprocess
import sys

if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")

ROOT = pathlib.Path(__file__).resolve().parents[1]
FRONTIER_DIR = ROOT / "FrontierLean"
THM_RE = re.compile(r"^\s*(?:theorem|lemma)\s+([A-Za-z0-9_'.]+)", re.M)
AXIOM_RE = re.compile(r"^\s*axiom\b", re.M)
SORRY_RE = re.compile(r"\bsorry\b")
FORBIDDEN_OUT = ("Classical.choice", "Lean.ofReduceBool", "Lean.trustCompiler")


def strip_comments(text: str) -> str:
    out: list[str] = []
    i, n, depth = 0, len(text), 0
    while i < n:
        if depth == 0:
            if text[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif text[i : i + 2] == "--":
                nl = text.find("\n", i)
                if nl == -1:
                    break
                out.append("\n")
                i = nl + 1
            else:
                out.append(text[i])
                i += 1
        else:
            if text[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif text[i : i + 2] == "-/":
                depth -= 1
                i += 2
            elif text[i] == "\n":
                out.append("\n")
                i += 1
            else:
                i += 1
    return "".join(out)


def check_file(path: pathlib.Path) -> tuple[bool, str, int]:
    rel = path.relative_to(ROOT).as_posix()
    text = path.read_text(encoding="utf-8", errors="replace")
    clean = strip_comments(text)
    if SORRY_RE.search(clean):
        return False, f"{rel}: contains sorry", 0
    if AXIOM_RE.search(clean):
        return False, f"{rel}: contains axiom declaration", 0
    thms = len(THM_RE.findall(clean))
    env = os.environ.copy()
    env.setdefault("ELAN_TOOLCHAIN", "leanprover/lean4:v4.36.0")
    proc = subprocess.run(
        ["lean", "-DwarningAsError=true", str(path)],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        env=env,
        timeout=180,
    )
    combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
    if proc.returncode != 0:
        return False, f"{rel}: lean exit {proc.returncode}: {combined.strip()[:300]}", thms
    for bad in FORBIDDEN_OUT:
        if bad in combined:
            return False, f"{rel}: forbidden axiom/compiler readout ({bad})", thms
    return True, rel, thms


def main() -> int:
    if not FRONTIER_DIR.is_dir():
        print("ERROR: FrontierLean/ directory not found", file=sys.stderr)
        return 1
    files = sorted(FRONTIER_DIR.rglob("*.lean"))
    if not files:
        print("ERROR: No .lean files found under FrontierLean/", file=sys.stderr)
        return 1

    workers = min(8, max(2, (os.cpu_count() or 4)))
    failures: list[str] = []
    total_thms = 0
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
        for ok, info, thms in ex.map(check_file, files):
            if ok:
                total_thms += thms
            else:
                failures.append(info)

    if failures:
        print(f"FAILED: {len(failures)} / {len(files)} FrontierLean modules failed:")
        for f in failures[:30]:
            print(f"  - {f}")
        return 1

    manifest_path = FRONTIER_DIR / "MANIFEST.json"
    if manifest_path.is_file():
        m = json.loads(manifest_path.read_text(encoding="utf-8"))
        if m.get("total_modules") != len(files):
            print(
                f"WARNING: MANIFEST.json records {m.get('total_modules')} modules, "
                f"found {len(files)}"
            )

    print(
        f"OK: {len(files)}/{len(files)} FrontierLean modules verified under Lean 4.36.0 "
        f"({total_thms} theorems/lemmas, 0 sorry, 0 warnings, 0 custom axioms, 0 Classical.choice)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
