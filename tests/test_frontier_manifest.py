from __future__ import annotations

import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FRONTIER_DIR = ROOT / "FrontierLean"


def test_frontier_lean_manifest_matches_disk() -> None:
    manifest_path = FRONTIER_DIR / "MANIFEST.json"
    assert manifest_path.is_file(), "FrontierLean/MANIFEST.json missing"
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))

    lean_files = sorted(
        p.relative_to(ROOT).as_posix() for p in FRONTIER_DIR.rglob("*.lean")
    )
    assert len(lean_files) > 0
    assert manifest["total_modules"] == len(lean_files), (
        f"MANIFEST total_modules={manifest['total_modules']} != disk {len(lean_files)}"
    )

    manifest_files = sorted(entry["path"] for entry in manifest["modules"])
    assert manifest_files == lean_files, "MANIFEST module list diverges from FrontierLean/ files"

    summed_thms = sum(entry["theorem_count"] for entry in manifest["modules"])
    assert manifest["total_theorems"] == summed_thms


def test_frontier_state_json_consistency() -> None:
    state_path = ROOT / "docs" / "FRONTIER-STATE-2026-12.json"
    manifest_path = FRONTIER_DIR / "MANIFEST.json"
    assert state_path.is_file()
    state = json.loads(state_path.read_text(encoding="utf-8"))
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))

    assert state["epistemic_status"]["strict_clay_continuum_theorem"]["status"] == "OPEN"
    assert state["epistemic_status"]["strict_clay_continuum_theorem"]["proved_continuum_limit"] is False
    assert state["metrics"]["vendored_frontier_lean_436_modules"] == manifest["total_modules"]
    assert state["metrics"]["vendored_frontier_lean_436_theorems"] == manifest["total_theorems"]


def test_bibliography_and_citation_consistency() -> None:
    bib_path = ROOT / "BIBLIOGRAPHY.bib"
    cff_path = ROOT / "CITATION.cff"
    state_path = ROOT / "docs" / "FRONTIER-STATE-2026-12.json"
    assert bib_path.is_file()
    assert cff_path.is_file()

    bib_text = bib_path.read_text(encoding="utf-8")
    arr_entries = re.findall(r"@misc\{eriksson\d{4}_", bib_text)
    state = json.loads(state_path.read_text(encoding="utf-8"))
    expected = state["metrics"]["bibliography_arr_2026_entries"]
    assert len(arr_entries) == expected, (
        f"BIBLIOGRAPHY.bib has {len(arr_entries)} ARR entries, expected {expected}"
    )

    cff_text = cff_path.read_text(encoding="utf-8")
    assert "0009-0006-7494-9040" not in cff_text, "Invalid ORCID must never appear in CITATION.cff"
    assert "Barcelona" not in cff_text, "Incorrect affiliation city must not appear in CITATION.cff"


def test_no_stray_non_ym_paper_directories() -> None:
    papers_dir = ROOT / "papers"
    forbidden = {
        "acquisition-cost-certificates",
        "caidp-rank-sensitivity",
        "capital-source-omissions",
        "mangrove-monitoring",
        "neso-price-order",
        "nyc-zoning-event-dates",
        "phoenix-peak-coincidence",
        "prompt-order-certificates",
    }
    present = {p.name for p in papers_dir.iterdir() if p.is_dir()}
    assert forbidden.isdisjoint(present), f"Stray non-YM directories present: {forbidden & present}"


def test_front_door_docs_match_frontier_counters() -> None:
    manifest = json.loads((FRONTIER_DIR / "MANIFEST.json").read_text(encoding="utf-8"))
    state = json.loads((ROOT / "docs" / "FRONTIER-STATE-2026-12.json").read_text(encoding="utf-8"))
    mods = manifest["total_modules"]
    thms = f"{manifest['total_theorems']:,}"
    papers = str(state["metrics"]["bibliography_arr_2026_entries"])
    latest_ym = state["metrics"]["airr_latest_ym_number"]

    for rel in ("README.md", "NEWS.md", "ABOUT.md", "YangMills/README.md", "docs/README.md", "docs/FRONTIER-2026-12.md"):
        text = (ROOT / rel).read_text(encoding="utf-8")
        assert str(mods) in text, f"{rel} missing current module count {mods}"
        assert thms in text, f"{rel} missing current theorem count {thms}"
        assert papers in text, f"{rel} missing current AIRR paper count {papers}"
        assert latest_ym in text, f"{rel} missing latest YM deposit {latest_ym}"


def test_no_internal_hostnames_in_public_docs() -> None:
    """Public docs and FrontierLean sources must never expose internal workstation/LAN hostnames."""
    import re
    forbidden = re.compile(
        r"(\blenovo\b|lenovo-ym|\bmsi\b|pc-main|ym-rg-frontier-agent|192\.168\.)",
        re.IGNORECASE,
    )
    scan_paths = [
        ROOT / "README.md",
        ROOT / "CURRENT-STATE.md",
        ROOT / "DASHBOARD.md",
        ROOT / "HORIZON.md",
        ROOT / "NEWS.md",
        ROOT / "README-FOR-NEXT-MODEL.md",
        ROOT / "ROADMAP.md",
        ROOT / "SATELLITES.md",
        ROOT / "YangMills" / "README.md",
        ROOT / "YangMills" / "CLOSURE.md",
        ROOT / "docs" / "FRONTIER-2026-12.md",
        ROOT / "docs" / "YM-AIRR-CATALOG.md",
        ROOT / "FrontierLean" / "README.md",
    ] + sorted((ROOT / "FrontierLean").glob("*.lean"))
    leaks: list[str] = []
    for p in scan_paths:
        if not p.exists():
            continue
        m = forbidden.search(p.read_text(encoding="utf-8"))
        if m:
            leaks.append(f"{p.relative_to(ROOT).as_posix()}: {m.group(0)!r}")
    assert not leaks, f"Internal workstation/LAN hostnames leaked into public files: {leaks}"
