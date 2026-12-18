# Documentation

[Project home](../README.md) · [YangMills](../YangMills/README.md) · [News](../NEWS.md)

## Choose a reading path

| Your goal | Suggested path |
|---|---|
| **Catch up on the live December 2026 frontier** | **[December 2026 Frontier Dossier](FRONTIER-2026-12.md)** → **[453-Paper AIRR Catalog](YM-AIRR-CATALOG.md)** → **[Satellite Fleet](../SATELLITES.md)** |
| Catch up on core & branch history | [Research news](../NEWS.md) → [hRpoly status](HRPOLY-STATUS.md) |
| Understand the mathematics already in the core | [Headline results](../README.md#headline-results-all-oracle-clean-all-in-the-core) → [foundations](../FOUNDATIONS.md) → [verification ledger](VERIFICATION-LEDGER.md) |
| Work on hRpoly | [Current status](HRPOLY-STATUS.md) → [pinned completion checklist and vertical slice](HRPOLY-STATUS.md#source-snapshot) → [source database](source-db/README.md) |
| Verify a claim | [Reproducibility](../REPRODUCIBILITY.md) → the claim's exact commit and ledger entry → its Lean source and axiom transcript |
| Contribute | [Contributing](../CONTRIBUTING.md) → [repository rules](../CLAUDE.md) → [operational governance](OPERATIONAL-GOVERNANCE-CHARTER.md) |

## Reference shelf

| Resource | Purpose |
|---|---|
| **[`FrontierLean/` (`3840` Lean 4.36.0 modules)](../FrontierLean/README.md)** | **Vendored & CI-verified Lean `4.36.0` frontier suite (`14,846` theorems/lemmas, `0 sorry`, `0 warnings`, `0 Classical.choice`, compiled in `.github/workflows/frontier-lean-436.yml`)** |
| **[`BIBLIOGRAPHY.bib`](../BIBLIOGRAPHY.bib) & [`CITATION.cff`](../CITATION.cff)** | **Complete BibTeX citations for all 453 ARR-2026 YM/LGT records on AIRR.SCIENCE + `v2.0.0-frontier` software citation** |
| **[December 2026 Frontier Dossier](FRONTIER-2026-12.md)** | **Active M4 `#5`–`#10` (`9.45/10` record), 4D Wall 1A–1C (`8.90/10`) & $k$-step Balaban RG (`8.20/10`), 4D $D_4$ Cycles `#1`–`#28` (`SU(2..20) > 1/\pi^2`, direct OS-RP `4.22e-9`), Gen 4 Cycles `#32`–`#59` (Magnetic Vacuum `8.80/10`, 2D dyadic-RG LSI `8.75/10`, QNEC `8.55/10`, Dissipative LR `8.54/10`, Wilson–Dirac `8.00/10`), and remaining open walls** |
| **[Machine-readable frontier manifest](FRONTIER-STATE-2026-12.json)** | **JSON state of the `3660` `FrontierLean/` modules (`14,846` thms), `35` standalone Lean 4.36.0 YM frontier repos (`416` thms), and `453` AIRR.SCIENCE YM/LGT records** |
| **[Complete AIRR.SCIENCE YM/LGT catalog](YM-AIRR-CATALOG.md)** | **Clickable index of all 453 live Yang–Mills & Lattice Gauge Theory manuscripts on airr.science (through `YM-302`)** |
| [Hypothesis frontier](../HYPOTHESIS_FRONTIER.md) | Assumptions still carried by the main core |
| [Canonical proof-state JSON](../project-state.json) | The recorded main proof checkpoint; a documentation date does not replace it |
| [M3 dependency map](M3-FRONTIER-DEPENDENCIES.md) | The consumer and hypothesis structure |
| [Physical Wilson reflection campaign](PHYSICAL-REFLECTION-PLAN.md) | Independent physical geometry, Haar, reflection and transfer work; per-milestone evidence |
| [R2 finite physical Wilson cylinder](PHYSICAL-CYLINDER-R2-PLAN-20260906.md) | Checked geometry and normalized measure; [39 focal and 2854 global readouts](evidence/physical-cylinder-r2-20260906/README.md), preserved parser FAIL and separate log validation |
| [R3 physical positivity plan](PHYSICAL-CYLINDER-R3-PLAN-20260906.md) | Registered gauge-average/product-kernel and centered spatial-loop obligations; no new R3 proof claimed |
| [ARR 2D SU(2) reuse audit](PHYSICAL-REFLECTION-REUSE-AUDIT-20260906.md) | Exact prior source, original-edge results to reuse, removed duplication and remaining Wilson reflection requirements |
| [Reflection campaign CI baseline](PHYSICAL-REFLECTION-CI-BASELINE-20260906.md) | Nine prior Surface provenance failures reproduced by general CI; separate from Lean and dashboard validation |
| [After hRpoly: physical reconstruction and continuum audit](POST-HRPOLY-CONTINUUM-AUDIT-20260906.md) | Static source audit, independent workstream and explicit limits of the lattice-to-continuum inference |
| [Dashboard](dashboard/) | The curated main dependency picture; active-branch updates are in [hRpoly status](HRPOLY-STATUS.md) |
| [Source citations](SOURCE-CITATIONS.md) | Primary-source locators and extraction notes |
| [Source database](source-db/README.md) | Crosswalks, manifests, proof obligations and source lookup |
| [Current-state archive](../CURRENT-STATE.md) | Accumulated dated programme snapshots and publication records |
| [Roadmap](../ROADMAP.md) and [horizon](../HORIZON.md) | Broader programme dependencies and open mathematics |
| [Surface closure](SURFACE-CLOSURE-NOTES.md) | The separate surface-theorem programme |
| [Legacy documentation](legacy/) | Historical material, excluded from current claims |

## Reading status labels

**Recorded core result** means a theorem within the stated import closure and
checkpoint. **Research branch** means the work is not integrated into `main`.
**Cold-sealed** refers to the exact fresh-checkout gate cited by the research
record. **Diagnostic PASS** is limited to the diagnostic actually run.
**PRE-VALIDATION** and **open** are not proof claims.

For the live constructive-RG campaign, start with the [December 2026 Frontier Dossier](FRONTIER-2026-12.md)
and [453-Paper AIRR Catalog](YM-AIRR-CATALOG.md). For `YangMillsCore` `hRpoly`, use the [September snapshot](HRPOLY-STATUS.md) before older campaign plans.
No 4D continuum construction or Clay Millennium solution is claimed (`0%` of M4–M5 proved); the active constructive-RG frontier shorthand has advanced from the frozen archival baseline (**~0.1%**) onto **~1%–2%**.
