# Research news

[December 2026 Frontier Dossier](docs/FRONTIER-2026-12.md) · [222-Paper AIRR Catalog](docs/YM-AIRR-CATALOG.md) · [YangMills](YangMills/README.md) · [hRpoly status](docs/HRPOLY-STATUS.md) · [Documentation](docs/README.md)

Selected developments with evidence and explicit scope. This is a reader's
guide, not the complete verification ledger. Entries distinguish work in
`main` from results recorded on active frontier satellites and research branches.

## 2026-12-02 — Active Frontier Campaign: 154/154 Lean 4.36.0 Modules (`1,105` Thms), 4D $D_4$ 24-Cell OS-RP Yang–Mills, Color-0 $W_1$-Dobrushin Breaking $1/\pi^2$ (`SU(2..7)`), Constructive Balaban Collapse to `4,691.4` & `YM-156`

Active Yang–Mills research resumed across the three-node autonomous fleet
(`pc-main`, `msi`, `lenovo-ym`) following the 2026-11-22/25 archival closure
(`~0.1%`), pushing the programme onto the active **`~1%–2%` constructive-RG
frontier** while preserving the pinned `YangMillsCore` contract
([`project-state.json`](project-state.json)):

- **CI-verified `FrontierLean/` (`154/154` Lean 4.36.0 modules, `1,105` theorems/lemmas, `0 sorry`, `0 warnings`, `0` custom axioms, `0 Classical.choice`):** unites **12 original flagship bridge modules** (`UnifiedD4MasterBridge.lean`, `D4IntermediateGapAlgebra.lean`, `D4PolymerK4Tetrahedron.lean`, `D4ReflectionPositivityVext.lean`, `D4OneillCayleySylvester.lean`, `D4Index4SelfSimilarity.lean`, `D4MultihitStarGeometry.lean`, `D4HellerKarschToronAndGlueball.lean`, `79` theorems), all **13 standalone 4D $D_4$ frontier repositories** (`181` theorems through Cycle #9 [`ym-d4-parametrix-2loop-sun-w1`](https://github.com/lluiseriksson/ym-d4-parametrix-2loop-sun-w1)), and **129 post-archive ARR-2026 AIRR.SCIENCE certificates** through `YM-156` — verified on every push/PR by [`.github/workflows/frontier-lean-436.yml`](.github/workflows/frontier-lean-436.yml). See [`FrontierLean/README.md`](FrontierLean/README.md) and [`SATELLITES.md`](SATELLITES.md).
- **222 unique live Yang–Mills / Lattice Gauge Theory records on [airr.science](https://airr.science/):** including `134` post-archive deposits through **`YM-156`** ([`ARR-2026-0WQZ77CV718SSBZX`](https://airr.science/papers/ARR-2026-0WQZ77CV718SSBZX/)), fully citable via [`BIBLIOGRAPHY.bib`](BIBLIOGRAPHY.bib), [`CITATION.cff`](CITATION.cff), and [`docs/YM-AIRR-CATALOG.md`](docs/YM-AIRR-CATALOG.md).
- **Repository hygiene:** removed all 8 unrelated mid-November non-YM empirical folders from `papers/` and closed 78 stray non-YM open PRs (`#314`–`#391`), permanently guarded by `tests/test_frontier_manifest.py`.
- **Headline verified advances:**
  1. **4D $D_4$ 24-cell root-lattice Yang–Mills:** `0/4096` $O(a^2)$ interacting $SO(4)$ anisotropy residual, Optical-Mode Schur $O(k^4)$ cancellation, exact 24-mirror $W(F_4)$ OS reflection positivity (directly proved over all 24 roots & 96 triangles in `FrontierLean/D4ReflectionPositivityVext.lean`), and self-similar index-4 decimation $D_4 \to 2 D_4^* \to 2 D_4$ (`D4Index4SelfSimilarity.lean`).
  2. **11-model zero-seed Color-0 $W_1$-Dobrushin breaking Douglas–Kazakov $1/\pi^2 \approx 0.101321$:** $\gamma_c = 0.136093$ on $\mathrm{SU}(2)$ 2-link HK (`1.343x` DK, `>13x` $\mathbb{Z}^4$), $0.124040$ on $\mathrm{SU}(3)$ HK (`1.224x` DK), $0.113328$ on $\mathrm{SU}(4)$ HK (`1.119x` DK), $0.107152$ on $\mathrm{SU}(5)$ HK (zero-seed closes center minimum `0.094795`), **FIRST zero-seed $\mathrm{SU}(6)$ HK $> 1/\pi^2$ at `0.104339`**, $\mathrm{SU}(7)$ HK `0.101274`, and exact $64 \times 16$ $B_{16}$ star sensitivity halving (`168 -> 84`).
  3. **1-step constructive Balaban RG threshold collapsed `33.26x` (`156,019 -> 4,691.4`):** via Balaban overlapping-patch parametrix (`401,446x` $C_1^{\mathrm{cov}}$ crush), orbit-weighted 4D Bessel–IMS convexity (`eps_cov = 0.03819`, `7.37x` faster than $\mathbb{Z}^4$ $Q_{\mathrm{str}}$, `26.54x` faster than covariant $Q_{\mathrm{staple}}$), $\exp(-c/g)$ $K_4$ large-field suppression, and first exact 6-digit 4D $D_4$ 2-loop plaquette $c_2^{D_4}(N)$ strictly dominating $\mathbb{Z}^4$ for all $N \ge 2$ (`D4IntermediateGapAlgebra.lean`).
  4. **Center-vortex eradication & gauge-orbit curvature:** Link-RP $V_{\mathrm{ext}}(U)$ + universal Farkas no-go + heat-kernel $K_t$ escape closing $\mathrm{SU}(5)/\mathrm{SU}(6)$ center minima, O'Neill–Faddeev–Popov identity $\mathrm{Ric}_{\mathrm{BE}}^{\mathrm{phys}} \ge \mathrm{Ric}_P$, cut-locus-immune BBCG/CGWW Lyapunov bounds, and all-scale $7^{-k}$ Cayley–Sylvester isospectral RG contraction tower (`D4OneillCayleySylvester.lean`).
- **Explicit open boundary:** No 4D continuum limit ($a \to 0$) or OS/Wightman reconstruction is proved; the intermediate-coupling window between weak-coupling Balaban ($1/g_0^2 \ge 4{,}691.4$) and Color-0 strong-coupling ($\gamma_c \le 0.1361$) remains open (active Cycle #10 targets `< 1,000`, 2-step composed parametrix, and interacting $B_{16}$). [Full technical dossier →](docs/FRONTIER-2026-12.md)

## 2026-09-06 — Physical Wilson reflection campaign started

**R2 geometry and physical Wilson measure verified.** Two new standalone
modules construct a four-vertex, six-link, two-plaquette SU(2) cylinder,
its normalized product-Haar Gibbs measure and exact reflection/Fubini
identities. The focal build passed at 8171 jobs, all 39 headline oracles
passed, and the unchanged core passed at 8466 jobs. The full global Lean
run exited 0; a separate saved-log validation confirms all 2854 reports
and permitted axiom dependencies. The original wrapper's primed-name
parsing FAIL is preserved, with the successful normal/optimized validation
and 13 rejected data mutations per mode in the
[evidence record](docs/evidence/physical-cylinder-r2-20260906/README.md).
R2 remains outside `YangMillsCore` and is not terminally reproduced or
independently audited. Reflection positivity, a positive centered physical
norm, transfer construction and the 4D continuum mass gap remain open.

**R2 continuation registered:** the [finite-cylinder plan](docs/PHYSICAL-CYLINDER-R2-PLAN-20260906.md)
requires explicit oriented geometry, six physical Haar factors, a normalized
Wilson Gibbs measure and a reflected integral identity. No new R2 proof is
claimed at registration; positivity and a nonzero physical sector remain open.

**R1 local geometry compiled and its nine headline oracles passed.**
The first target is the literal four-link plaquette boundary, its reflection
and its dictionary to the existing Wilson holonomy. This precedes the
physical product-Haar identity, reflected positivity and transfer
construction. The [registered plan](docs/PHYSICAL-REFLECTION-PLAN.md) records
acceptance conditions and the fact that a half-tree alone supplies no
nonconstant gauge-invariant test observable. The initial ten-declaration
Colab diagnostic passed. The owner-requested
[ARR paper reuse audit](docs/PHYSICAL-REFLECTION-REUSE-AUDIT-20260906.md)
then identified existing original-edge gauge fixing and the exact conditioned
2D heat-kernel amplitude. R1's duplicate gauge-covariance proof was removed;
the revised source and nine headline oracles passed in a fresh Colab run.
The unchanged core rebuilt at 8466 jobs; the full **2815-command** oracle
then passed with only permitted dependencies (26 declarations are axiom-free).
The complete manifest and log hashes are retained, and the Colab runtime was
released. R1 remains outside `YangMillsCore`, and terminal reproduction and
independent audit are not claimed. No
physical reflection positivity, transfer construction or mass gap is claimed.

The existing two-free-transporter Haar projection is also part of the reuse
inventory: a centered observable can have zero reflected norm. A candidate
spatial-cylinder continuation must prove a strictly positive norm, not just
nonconstancy. The [CI baseline note](docs/PHYSICAL-REFLECTION-CI-BASELINE-20260906.md)
records nine pre-existing Surface provenance failures; general CI is not green.

The [dashboard](docs/dashboard/) now separates current research updates
from historical proof checkpoints and verified node counts. The
[post-hRpoly audit](docs/POST-HRPOLY-CONTINUUM-AUDIT-20260906.md) distinguishes
the existing fixed-spacing thermodynamic state from the open continuum
construction and records the independent inputs allowed by hRpoly's
terminal checklist.

The [hRpoly reading guide](docs/HRPOLY-STATUS.md) also refreshes its checklist
reference to PR #29 source `9bb957757b6454871eaea6e26aed8c95dc576b3c`:
scoped cold records through Addendum 1124 do not change **20/41**,
**TermSource = 0**, or the open uniform physical-bound row. This is a reading
update of that branch's records, not a reproduction or source integration.

## 2026-09-05 — hRpoly: source-flow identities and the next physical bounds

**Research branch · PR #29 remains draft.** The campaign records fresh-checkout
checks for the source-flow full-Green residue and owner identities (Addendum
1111). A hybrid amplitude diagnostic also passed (Addendum 1113), while the
full uniform amplitude and physical regional estimates remain open. Today's
signature audit identifies the spacing and fibre-norm obligations needed for
the next step.

The terminal counters remain **20/41 producers**, **0 `TermSource` inhabitants**,
and **window 15 not attained**. These are scoped construction counts, not a
percentage of the Yang–Mills problem solved.

[Read the September status, exact commits and evidence →](docs/HRPOLY-STATUS.md)

**Repository documentation.** YangMills now has a dedicated introduction,
a concise status page, this news log and a documentation index. The update
connects readers to the active branch without importing its unfinished proof
tree or changing the canonical `main` proof-state contract.

## 2026-09-04 — Full-Green foundations and transport checkpoints

**Research branch.** The verification ledger records cold seals for
arbitrary-residue bounds, owner transport, source-flow scalar foundations and
inverse uniqueness (Addenda 1107–1109). Each result has its own exact source
and audit record. These foundations support the physical-bound campaign;
they do not supply the complete uniform `B0, delta0` pair.

[Evidence and remaining limitations →](docs/HRPOLY-STATUS.md#recent-developments)

## Earlier work

| Date | Where to read | Scope |
|---|---|---|
| 2026-08-03 | [Recorded Dobrushin manuscript submission](docs/DOBRUSHIN-MATRIX-V2-SUBMISSION-20260803.md) | Submission provenance, including branch-specific verification; this entry does not establish a later publication outcome |
| 2026-07-28 | [Surface Theorem closure notes](docs/SURFACE-CLOSURE-NOTES.md) | A separate Bessel/surface result; it does not close hRpoly |
| 2026-07-16 | [hRpoly CMP116 reduction v0.3, PR #28](https://github.com/lluiseriksson/THE-ERIKSSON-PROGRAMME/pull/28) | Gaussian and physical-constraint reduction with an explicitly open interacting-Hessian frontier at that checkpoint |

For the full history, use the [main verification ledger](docs/VERIFICATION-LEDGER.md),
the [December 2026 Frontier Dossier](docs/FRONTIER-2026-12.md),
and the [pinned research-branch records](docs/HRPOLY-STATUS.md#source-snapshot).
No four-dimensional continuum limit or OS/Wightman reconstruction is claimed (`0%` of the final Clay M4–M5 theorem); the combined constructive-RG frontier shorthand has advanced from the frozen 2026-11-25 archival baseline (**~0.1%**) onto the active **~1%–2% constructive-RG frontier**.
