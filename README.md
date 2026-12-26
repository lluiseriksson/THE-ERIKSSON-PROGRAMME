# The Eriksson Programme

<!-- RESEARCH-UPDATE-2026-12-26 -->
> **Live Frontier Update · 26 December 2026:** Active Yang–Mills research continues at full scale under The Eriksson Programme's constructive lattice-RG research pipeline, advancing the programme beyond the frozen 2026-11-25 archival closure (`~0.1%`) onto an **informal `~10%–12%` lattice/RG scaffolding estimate** while keeping the stricter **`~1.5%–2.5%` (`~2.0%`) constructive-RG frontier baseline** (and **`0%` / `OPEN`** for the 4D continuum Clay theorem M4–M5): **`4170/4170` CI-verified Lean 4.36.0 modules (`17,405` theorems · `3,780` flagship bridges [`11,790` thms] + `35` standalone frontier repositories [`416` thms, 4D $D_4$ Cycles `#1`–`#28`] + `355` AIRR Lean certificates [`5,199` thms, through `YM-302`, M4 `#5`–`#28`, Wall 1A–1C & Gen 4 Cycles `#32`–`#59`])**, **`566` unique live Yang–Mills / Lattice Gauge Theory manuscripts on [airr.science](https://airr.science/)** (`147` YM-numbered through `YM-302` + the Dec 20–25 27-paper 4D Balaban / STAPLE-POP / SDCT M4 `#29`–`#69` wave, alongside five 9-star headliners up to **`9.45/10`**), and AST-pure zero-float $\mathbb{Z}/\mathbb{Q}$ **`CERT-1..400`** (`SHA-256 c195dfb71533aa62`).
> [December 2026 Frontier Dossier →](docs/FRONTIER-2026-12.md) · [Complete 566-Paper AIRR Catalog →](docs/YM-AIRR-CATALOG.md) · [Machine-Readable Frontier State →](docs/FRONTIER-STATE-2026-12.json) · [Interactive Dashboard →](https://lluiseriksson.github.io/THE-ERIKSSON-PROGRAMME/dashboard/) · [Satellite & Frontier Fleet →](SATELLITES.md)
> *(Earlier 9 September 2026 dossier: [verified source cards](research/updates/2026-09-09.md) · [JSON](research/updates/2026-09-09.json).)*

**Machine-checked lattice gauge theory — pinned `YangMillsCore` (`v4.29.0-rc6`, 8466 jobs) + active 4D $D_4$ constructive-RG frontier (`v4.36.0`, `4170/4170` modules, `17,405` theorems, `35` standalone repos, `566` AIRR papers).**

[![Lean](https://img.shields.io/badge/Lean-4.29.0--rc6_core_+_4.36.0_frontier-blue)](lean-toolchain)
[![Lean Core](https://github.com/lluiseriksson/THE-ERIKSSON-PROGRAMME/actions/workflows/lean-build.yml/badge.svg?branch=main)](https://github.com/lluiseriksson/THE-ERIKSSON-PROGRAMME/actions/workflows/lean-build.yml)
[![FrontierLean 4.36](https://github.com/lluiseriksson/THE-ERIKSSON-PROGRAMME/actions/workflows/frontier-lean-436.yml/badge.svg?branch=main)](https://github.com/lluiseriksson/THE-ERIKSSON-PROGRAMME/actions/workflows/frontier-lean-436.yml)
[![Source scan](https://github.com/lluiseriksson/THE-ERIKSSON-PROGRAMME/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/lluiseriksson/THE-ERIKSSON-PROGRAMME/actions/workflows/ci.yml)
[![AIRR Corpus](https://img.shields.io/badge/AIRR.SCIENCE-539_YM%2FLGT_papers_(YM--302)-1a7f37)](docs/YM-AIRR-CATALOG.md)
[![Frontier Theorems](https://img.shields.io/badge/FrontierLean_4.36-4170_modules_%7C_17405_theorems-1967d2)](FrontierLean/README.md)
[![License](https://img.shields.io/badge/license-AGPL--3.0-lightgrey)](LICENSE)

[December 2026 Frontier Dossier](docs/FRONTIER-2026-12.md) · [FrontierLean (`4170` modules / `17,405` thms)](FrontierLean/README.md) · [539-Paper AIRR Catalog](docs/YM-AIRR-CATALOG.md) · [BibTeX (`BIBLIOGRAPHY.bib`)](BIBLIOGRAPHY.bib) · [Cite (`CITATION.cff`)](CITATION.cff) · [Satellite Fleet](SATELLITES.md) · [Explore YangMills](YangMills/README.md) · [What's new](NEWS.md) · [Reproduce](REPRODUCIBILITY.md)

The Eriksson Programme develops Lean 4 proofs and certified exact-arithmetic
verifications for $\mathrm{SU}(N)$ lattice Yang–Mills theory: polymer cluster
expansions, Wilson-loop area laws, exponential clustering, 4D $D_4$ (24-cell)
isotropic reflection-positive lattice gauge architecture, Color-0 $W_1$-Dobrushin
mass-gap bounds, and constructive Balaban renormalization-group estimates.
The pinned core and the active research frontier each have explicit scope,
hypotheses, and evidence.

> **26 December 2026 · Constructive-RG Frontier Highlights (STAPLE-POP & SDCT M4 `#50`–`#69` · 4D Balaban Small/Large-Field `Wall 1W–1Y` & `M3A` · M4 `#5`–`#48` · 4D $D_4$ Cycles `#1`–`#28` · Gen 4 Cycles `#32`–`#59` · `YM-96`–`YM-302`)**
>
> - **Dec 20–25 4D Balaban Small/Large-Field Quartet & STAPLE-POP / SDCT Mass-Gap Series (`27` new dual-audited `0`-UMO AIRR papers, `427` Lean `4.36.0` source files on `airr.science`):**
>   - **4D Balaban Small/Large-Field, Gauge-Invariant Peierls & Iterated Axial RG (`Wall 1W–1Y` + `M3A` + `Balaban D4`):** *Small and large fields on the 4D $\mathrm{SU}(N)$ lattice* ([`ARR-2026-0VNWT0K8P484RB3D`](https://airr.science/papers/ARR-2026-0VNWT0K8P484RB3D/), `148` Lean files), *Exterior plaquettes: gauge-invariant Peierls & arbitrary-period pressure bound for all $\beta > 0$* ([`ARR-2026-5PEVFZZK799D3REQ`](https://airr.science/papers/ARR-2026-5PEVFZZK799D3REQ/), `78` Lean files), *Iterated axial reblocking with sources at every scale* ([`ARR-2026-1N7XHKF39K82NRHS`](https://airr.science/papers/ARR-2026-1N7XHKF39K82NRHS/), `77` Lean files), *Explicit strong-coupling constants & exact axial reblocking* ([`ARR-2026-2GCJFSBJ5W9GXV2Y`](https://airr.science/papers/ARR-2026-2GCJFSBJ5W9GXV2Y/), `70` Lean files), and *Capacity of straight Wilson decimation in 4D* ([`ARR-2026-6Z1TSA8QG39P9R9W`](https://airr.science/papers/ARR-2026-6Z1TSA8QG39P9R9W/), universal ratio $(16g+o(1))b$ with $4.04369 < 16g < 4.04370$ uniformly in $N$).
>   - **4D Mass-Gap Thresholds (`STAPLE-POP` M4 `#69` & Dimension-Free `SDCT` Ladders M4 `#50`, `#51`, `#57`, `#58`, `#62`):** **STAPLE-POP M4 `#69`** ([`ARR-2026-2QZ5CJKG668HA8X2`](https://airr.science/papers/ARR-2026-2QZ5CJKG668HA8X2/)) proves hypothesis-free volume- and rank-uniform 4D Osterwalder–Seiler mass-gap thresholds $u\Gamma_1 < c_* = (\sqrt{37}-5)/12$ for $\mathrm{SU}(N)$, $\mathrm{Sp}(n)$, and $\mathrm{SO}(N)$ (**`1.85x` to `~4x`** improvement over prior $\mathrm{SU}(N)$ ranges); **SDCT M4 `#50`–`#51`** ([`ARR-2026-2S9QXQ9W1499JS8D`](https://airr.science/papers/ARR-2026-2S9QXQ9W1499JS8D/), [`ARR-2026-0F4CS7BXKB8FA9Q7`](https://airr.science/papers/ARR-2026-0F4CS7BXKB8FA9Q7/)) prove dimension-free $W_1$ contraction across $\mathrm{SU}(N)$, $\mathrm{SO}(N)$, $\mathrm{Sp}(n)$, and centerless $G_2$ with zero Weyl moments and zero $e^{N^2}$ density ratios; joined by Schatten-1 / trace-reflection / Householder ladders (**M4 `#57`**, **`#58`**, **`#62`**), sharp 4D $\mathrm{SU}(3)$ ten-link lattice floor ([`ARR-2026-3JJHXZCB4A9PT89F`](https://airr.science/papers/ARR-2026-3JJHXZCB4A9PT89F/)), universal $D \ge 4$ non-Abelian gap (**M4 `#44`**), rooted staggered & projector-type (Wilson / twisted-mass / 5D domain-wall) fermion RP (**M4 `#31v2`–`#32v2`**), bipartite-decimation uniform-$N$ string tensions (**M4 `#29`**), and zero-curvature single-exponential 2D YM LSI (**M4 `#34`**).
> - **M4 `#25`–`#28` Lattice Yang–Mills, O'Neill Curvature, DLR Uniqueness Beyond $1/(8d)$ & Dec 16–20 Vendored Wave (`FrontierLean/`):** Vendored zero-`Classical.choice` certificates **M4 `#25`** ([`ARR-2026-6TP1Y9GH0F9FKVQ7`](https://airr.science/papers/ARR-2026-6TP1Y9GH0F9FKVQ7/), `20` thms), **M4 `#26`** ([`ARR-2026-2X94HAVXE689PA0K`](https://airr.science/papers/ARR-2026-2X94HAVXE689PA0K/), `19` thms; `v2` [`ARR-2026-1SYDXDNDV18H1V1G`](https://airr.science/papers/ARR-2026-1SYDXDNDV18H1V1G/)), **M4 `#28`** ([`ARR-2026-2G9AGKDCVZ8E28PF`](https://airr.science/papers/ARR-2026-2G9AGKDCVZ8E28PF/), `19` thms), **Continuous $\mathrm{SU}(N)$ Wilson Loops & Petz Horizons** ([`ARR-2026-6PJR0JQ1FF8D9A5F`](https://airr.science/papers/ARR-2026-6PJR0JQ1FF8D9A5F/), `21` thms), and **$\beta$-Deformed HCIZ Stokes Matrix** ([`ARR-2026-2AAEGRP6C58VDSYB`](https://airr.science/papers/ARR-2026-2AAEGRP6C58VDSYB/), `20` thms), alongside $\mathrm{SU}(N)$ SF global uniqueness (`8.15/10`), staggered overlap Dirac (`8.00/10`), unit-hypercube $O(a^2)$-improved LGT (`8.00/10`), and Quadricentennial **`CERT-1..400`** (`SHA-256 c195dfb71533aa62`).
> - **Five 9-Star Headliners & M4 Non-Abelian Envelope / Spectral-Quantization Series (All-Time Record `9.45/10`):** Led by **M4 `#8`** ([`ARR-2026-7TJMMEVSNE8VC8N2`](https://airr.science/papers/ARR-2026-7TJMMEVSNE8VC8N2/) · [`hexagonal-moment-body-z2star4-su3-deltoid-sos-lean4`](https://github.com/lluiseriksson/hexagonal-moment-body-z2star4-su3-deltoid-sos-lean4), **`9.45/10`** unanimous dual-provider blind record, `0` UMOs — exact hexagonal joint moment body of 4 involutions, $\mathrm{SU}(3)$ spectral-deltoid identity & breaking the 2-invariant 4D lattice $\mathrm{SU}(3)$ floor barrier), **M4 `#7`** ([`ARR-2026-6DN0P3P8QW8HK9N6`](https://airr.science/papers/ARR-2026-6DN0P3P8QW8HK9N6/), **`9.425/10`**, DOI `10.5281/zenodo.25218822`), **M4 `#5`** ([`ARR-2026-0QX7AHEHNQ9M3TDG`](https://airr.science/papers/ARR-2026-0QX7AHEHNQ9M3TDG/), **`9.30/10`**), **M4 `#6`** ([`ARR-2026-4PWK6H0XFB9BGSPA`](https://airr.science/papers/ARR-2026-4PWK6H0XFB9BGSPA/), **`9.20/10`**), **Cycle `#42`** ([`ARR-2026-7EAAAW7WP28SQBKR`](https://airr.science/papers/ARR-2026-7EAAAW7WP28SQBKR/), **`9.10/10`**), **M4 `#9`** (`7.325/10`, [`ARR-2026-4WVM1T5KSW9ZKBXR`](https://airr.science/papers/ARR-2026-4WVM1T5KSW9ZKBXR/)), and **M4 `#10`** (`8.315/10`, [`ARR-2026-7FRNZM9HPF8R1R27`](https://airr.science/papers/ARR-2026-7FRNZM9HPF8R1R27/) — polymer reblocking phase transitions, RP obstructions & 4D RG-to-Wightman).
> - **4D Constructive Wall 1A–1C, Arbitrary $k$-Step Balaban Axial RG & 4D Strong-Coupling Lean 4 Quartet (`8.90/10`, `8.40/10`, `8.20/10`):** **Wall 1A–1B** ([`ARR-2026-4QEE10FPWA86Q904`](https://airr.science/papers/ARR-2026-4QEE10FPWA86Q904/) · [`ym-wall1ab-bianchi-combes-thomas-af-rg-lean4`](https://github.com/lluiseriksson/ym-wall1ab-bianchi-combes-thomas-af-rg-lean4), **`8.90/10`** — non-Abelian 3-cell Bianchi defect bounds & volume/rank-uniform Combes–Thomas decay for 4D gauge-covariant operators), **Wall 1C** ([`ARR-2026-52B8BX2RDT90RRKG`](https://airr.science/papers/ARR-2026-52B8BX2RDT90RRKG/) — covariant heat-kernel diamagnetic & $k=4$ plaquette trace identities), **Arbitrary $k$-Step Balaban Axial RG** ([`ARR-2026-24V0MX92M79B68F3`](https://airr.science/papers/ARR-2026-24V0MX92M79B68F3/), **`8.20/10`**, DOI `10.5281/zenodo.25245399`), plus the 4D strong-coupling Lean 4 quartet: 4D Wilson Area Law (`8.40/10`, [`ARR-2026-1J66B9WCZJ9CHVJS`](https://airr.science/papers/ARR-2026-1J66B9WCZJ9CHVJS/)), 4D String Tension & Plaquette Spectrum (`8.35/10`, [`ARR-2026-0S6S760J5H85380B`](https://airr.science/papers/ARR-2026-0S6S760J5H85380B/)), 4D Torus Chessboard (`8.05/10`, [`ARR-2026-1WB4SZRASM92JBWR`](https://airr.science/papers/ARR-2026-1WB4SZRASM92JBWR/)), and Volume-Uniform $\mathrm{SU}(k)$ Mass Gap ([`ARR-2026-3D3MXHMDWF9XV8G8`](https://airr.science/papers/ARR-2026-3D3MXHMDWF9XV8G8/)).
> - **Gen 4 Cycles `#32`–`#59` — 2D All-Coupling Dyadic-RG LSI, Lattice Wilson–Dirac, Modular QFT & Rapid Mixing (`8.80/10`–`8.00/10`):** Magnetic Catalysis vs. ESD ([`ARR-2026-70ZXSDSS0W83XR99`](https://airr.science/papers/ARR-2026-70ZXSDSS0W83XR99/), `8.80/10`), King–Moser (`8.80/10`), Cycle `#34` 2D Wilson linear-exponent dyadic-RG LSI ([`ARR-2026-4YCG5SA1MT9FF94A`](https://airr.science/papers/ARR-2026-4YCG5SA1MT9FF94A/), `8.75/10`), Stabilizer Multi-Entropy (`8.75/10`), Cycle `#52` (`8.65/10`), Discrete QNEC (`8.55/10`), Cycle `#59` Dissipative Lieb–Robinson (`8.54/10`), Thermal Krylov (`8.45/10`), Murray's Frobenius/Hopf Conjecture (`8.40/10`, `68` thms), Lattice Wilson–Dirac & Overlap (`8.00/10`), Emergent Time Type $\mathrm{II}_1$ (`8.05/10`), Cycle `#55` Reeh–Schlieder (`7.75/10`), Type II GSL (`7.70/10`), and KMS–BW Minimax (`7.225/10`).
> - **4D $D_4$ 24-Cell Root-Lattice Architecture & Cycles `#1`–`#28` (`SU(2..20) > DK`):** Exact $O(a^2)$ interacting non-Abelian $SO(4)$ isotropy (`0/4096` BCH residual vs. `1/24` on $\mathbb{Z}^4$), 24-mirror $W(F_4)$ OS reflection positivity, Cycle `#28` ([`ym-d4-osrp-4p22e9-unpin-2p47e5-qsym-6p38e5-su20dk-allN-c01883-bbg06625-n7`](https://github.com/lluiseriksson/ym-d4-osrp-4p22e9-unpin-2p47e5-qsym-6p38e5-su20dk-allN-c01883-bbg06625-n7) `@ fa61a0ef`) zero-margin 4-shell OS-RP `4.22e-9`, unpinned `2.47e-5`, $L=20$ direct `D4_Qsym` `6.38e-5`, **19 consecutive groups `SU(2..20) > 1/pi^2`** zero-seed, uniform All-$N$ `C_0 = 1.883 < 1.90` ($N \ge 50$), Dual-Gauge BBG $\mathrm{SU}(3)$ Wilson `0.66250`, and $n=7$ Balaban sweep.
> - **Honest scope & estimate distinction:** No 4D continuum limit ($a \to 0$) or OS/Wightman reconstruction is proved (M4–M5 remain **`OPEN` / `0%`**). Any informal **`~10%–12%`** author estimate refers specifically to formalizing the **lattice/RG scaffolding** across `YangMillsCore` + `FrontierLean/` + companion AIRR suites (including the Dec 20–25 4D Balaban small/large-field and STAPLE-POP/SDCT mass-gap wave); `README.md`, [`HYPOTHESIS_FRONTIER.md`](HYPOTHESIS_FRONTIER.md), and [`project-state.json`](project-state.json) keep the stricter **`~1.5%–2.5%` (`~2.0%`) constructive-frontier baseline** and remain the exact source of truth for every theorem boundary. [Read full technical dossier →](docs/FRONTIER-2026-12.md)

## Progress Dashboard

| Track | Status | Explore |
|---|---|---|
| KP/Mayer cluster-expansion engine (`YangMillsCore`) | Recorded core results (`v4.29.0-rc6`, 8466 jobs) | [KP source](YangMills/KP/) |
| Strong-coupling area laws and IR clustering (`YangMillsCore`) | Recorded core results, explicit parameter windows | [Headline results](#headline-results-all-oracle-clean-all-in-the-core) |
| **4D $D_4$ 24-cell OS-RP isotropy & index-4 $Q^{\mathrm{OS}}$ RG** | **Verified standalone frontier (Lean 4.36.0 + zero-float $\mathbb{Q}$)** | [December 2026 Frontier Dossier](docs/FRONTIER-2026-12.md) |
| **`W_v16` / Color-0 $W_1$-Dobrushin breaking $1/\pi^2$ (`SU(2..20)` + $\forall N \ge 21$)** | **Zero-seed `mpmath.iv` + Lean 4.36.0 certified (`19` consecutive groups, `C_0 = 1.883`, BBG `SU(3)` `0.66250`)** | [`ym-d4-osrp-4p22e9-unpin-2p47e5-qsym-6p38e5-su20dk-allN-c01883-bbg06625-n7`](https://github.com/lluiseriksson/ym-d4-osrp-4p22e9-unpin-2p47e5-qsym-6p38e5-su20dk-allN-c01883-bbg06625-n7) |
| **Constructive Balaban RG, M4 `#5`–`#69` (STAPLE-POP/SDCT), Wall 1A–1Y & Gen 4 Cycles `#32`–`#59`** | **M4 `#8` `9.45/10` record; Wall 1A–1B `8.90/10`; Dec 20–25 4D Balaban small/large-field & Peierls (`373` Lean files on AIRR) + STAPLE-POP/SDCT mass gaps (`1.85x–4x`); 4D intermediate bridge open** | [Satellite Repositories (`35` vendored repos, `416` thms)](SATELLITES.md) |
| **AIRR.SCIENCE Yang–Mills / LGT publication corpus** | **`566` unique live papers (`147` YM-numbered through `YM-302` + five 9-star records)** | [Complete AIRR Catalog](docs/YM-AIRR-CATALOG.md) |
| Concrete physical activity bound `hRpoly` (in `YangMillsCore`) | **Open · research branch (`PR #29`)** | [20/41 terminal producers; `TermSource = 0`](docs/HRPOLY-STATUS.md) |
| Physical Wilson reflection and transfer bridge (in `YangMillsCore`) | **R1/R2 geometry and measure verified; positivity and transfer open** | [39 new headline oracles, saved-log validation and scope](docs/evidence/physical-cylinder-r2-20260906/README.md) |
| Four-dimensional continuum limit and OS/Wightman reconstruction (M4–M5) | **Open mathematics (`0%` proved)** | [Hypothesis frontier](HYPOTHESIS_FRONTIER.md) · [Horizon](HORIZON.md) |

**The counts are construction milestones, not a claim that a Millennium Problem
is solved.** No four-dimensional continuum limit or OS/Wightman mass gap is
claimed: the final Clay continuum theorem (M4–M5) remains strictly **open**.
Across the combined `YangMillsCore` + December 2026 constructive-RG frontier
(`4170` Lean 4.36.0 modules, `35` vendored repos, `566` AIRR.SCIENCE papers),
we maintain an explicit two-tier accounting: an **informal `~10%–12%` personal estimate of formalizing
the lattice/RG scaffolding**, while `README.md`, [`HYPOTHESIS_FRONTIER.md`](HYPOTHESIS_FRONTIER.md),
and [`project-state.json`](project-state.json) keep the stricter **`~1.5%–2.5%` (`~2.0%`)
constructive-RG frontier baseline** (up from the frozen 2026-11-25 archival baseline **`~0.1%`**,
with M4–M5 strictly **`OPEN` / `0%`**; [explicit accounting & open walls](docs/FRONTIER-2026-12.md)).

The [hRpoly status page](docs/HRPOLY-STATUS.md) is a dated, commit-linked guide
to the PR #29 branch. The [dependency dashboard](https://lluiseriksson.github.io/THE-ERIKSSON-PROGRAMME/dashboard/)
describes the curated main programme. The canonical recorded main proof
checkpoint remains [`project-state.json`](project-state.json); neither a
documentation date nor standalone satellite builds alter that pinned contract.

## Start with a result, then follow its evidence

- **New to the project:** [YangMills introduction and source map](YangMills/README.md).
- **Returning after a few weeks:** [research news](NEWS.md) and [current hRpoly obstacles](docs/HRPOLY-STATUS.md).
- **Checking a claim:** its exact source revision, [verification ledger](docs/VERIFICATION-LEDGER.md), and [reproduction instructions](REPRODUCIBILITY.md).
- **Looking to help:** [contribution guide](CONTRIBUTING.md) and [documentation index](docs/README.md).

The **Lean build** badge is a compilation: on every push and pull request to
`main`, [`lean-build.yml`](.github/workflows/lean-build.yml) installs the
toolchain from `lean-toolchain`, fetches Mathlib's prebuilt cache for the commit
pinned in `lake-manifest.json` (Mathlib itself is not recompiled), runs
`lake build YangMillsCore`, and requires every `#print axioms` readout of
`oracle_check.lean` to depend on nothing beyond
`[propext, Classical.choice, Quot.sound]`. The
**source-scan** badge reports textual checks only (no `sorry`, no project
axioms). The recorded core build is **8466 jobs**: the cold CI run
[38559635653](https://github.com/lluiseriksson/THE-ERIKSSON-PROGRAMME/actions/runs/38559635653)
on source checkpoint `02fae0ad`, with 2854/2854 oracle readouts clean (ledger
Addendum CI-20261014; canonical record [`project-state.json`](project-state.json)).
Mathematical verification is scoped to the exact source and
build/oracle evidence. Hard open inputs remain theorem hypotheses; the core
does not silently assume them as project axioms.

---

## Headline results (all oracle-clean, all in the core)

### 0. The volume-uniform area law — *the current flagship*

For the **normalized** Wilson-loop expectation at conjugate-pair linearized
activities (the physical `Re tr` weight, ‖c<sub>p</sub>‖ ≤ δ) in an explicit
strong-coupling window, and any rate σ ∈ [0,1] with (16d+1)²σ < 1 and
2δN<sub>c</sub>·e<sup>16d·K</sup> ≤ σ²:

$$\Bigl\lVert \frac{\int \mathrm{tr}(W_C)\cdot\prod_p (1+f_p)}{Z} \Bigr\rVert \;\le\; N_c \cdot e^{|\mathrm{loopSupp}|\cdot 4d\cdot K} \cdot \sigma^{\mathrm{Area}(C)} \cdot e^{|\mathrm{loopSupp}|\cdot 4d\cdot S(\sigma)}$$

`theorem normalized_wilson_loop_area_law` — [`YangMills/L1_GibbsMeasure/RestrictedGate.lean`](YangMills/L1_GibbsMeasure/RestrictedGate.lean)

**Every constant is volume-free** — area-law decay with a perimeter-only
prefactor, uniformly over all finite lattices. The partition function is
cancelled through a fully formalized volume-restricted cluster expansion
(loop-tagged factorization, restricted Mayer inversion, Z-ratio bounds, pinned
gas resummation — [`docs/AREA-LAW-VU-PLAN.md`](docs/AREA-LAW-VU-PLAN.md), all
bricks closed). The hypothesis window is non-empty (ledger Addendum 17t), and
the integrability inputs are theorems, not hypotheses
(`normalized_wilson_loop_area_law_unconditional`, Addendum 17u): every
remaining hypothesis is an explicit smallness or geometry condition.

The **exact-activity** version `normalized_exp_wilson_loop_area_law`
([`RestrictedGate.lean`](YangMills/L1_GibbsMeasure/RestrictedGate.lean), ledger
Addenda 18–18d) extends the same volume-uniform bound to the **true Wilson
Boltzmann factor** ∏<sub>p</sub> exp(z<sub>p</sub>) — area decay σ<sup>Area(C)</sup>
with a perimeter-only prefactor and rate (e<sup>2δN<sub>c</sub></sup>−1), again with
no integrability hypotheses. Because the volume-restricted cluster machinery is
activity-agnostic, the exact version is the linearized proof with the single
substitution 2δN<sub>c</sub> → e<sup>2δN<sub>c</sub></sup>−1. **The area-law
programme is thus complete in all four variants** (finite-volume and
volume-uniform, each linearized and exact).

**Paper.** The flagship and its formalized cluster expansion are written up in:

> *A Machine-Checked Volume-Uniform Wilson-Loop Area Law via a Formalized
> Cluster Expansion*, L. Eriksson, 2026 —
> [`paper/area-law/paper.pdf`](paper/area-law/paper.pdf).
> The repository PDF is linked above; this entry records no external preprint identifier.

A reusable repackaging `area_law_to_exp_area_decay` turns either headline into
**manifest exponential area decay** N<sub>c</sub>·e<sup>−τ·Area(C)</sup> with a
strictly positive string tension τ = (−log σ) − λ, on any loop family whose
perimeter charge is area-subdominant — making the confinement physics explicit.
Its non-vacuity is itself machine-checked
(`area_law_to_exp_area_decay_window_nonempty`: an explicit witness with positive
tension log 2 − ½, ledger Addendum 20).

### 1. The exact-activity Wilson-loop area law

For SU(N<sub>c</sub>) lattice gauge theory with the **true Wilson Boltzmann
factor** ∏<sub>p</sub> exp(z<sub>p</sub>), where
z<sub>p</sub> = c<sub>p</sub>·tr H<sub>p</sub> + c′<sub>p</sub>·conj tr H<sub>p</sub>
and ‖c<sub>p</sub>‖, ‖c′<sub>p</sub>‖ ≤ δ — with **no smallness hypothesis** (any δ ≥ 0):

$$\Bigl\lVert \int \mathrm{tr}(W_C)\cdot\prod_p e^{z_p}\, d\mu_{\mathrm{Haar}} \Bigr\rVert \;\le\; N_c \cdot 2^{|P|} \cdot \bigl(e^{2\delta N_c}-1\bigr)^{\mathrm{Area}(C)} \cdot e^{2\delta N_c\,|P|}$$

`theorem finite_volume_area_law_exp` — [`YangMills/ClayCore/WilsonLoopMonomial.lean`](YangMills/ClayCore/WilsonLoopMonomial.lean)

Here `Area(C)` is the **N-ality area** — the minimal number of plaquettes any
ℤ/N<sub>c</sub> 2-chain needs to span the loop `C`, built from a formalized
lattice chain complex ([`L0_Lattice/ChainComplex.lean`](YangMills/L0_Lattice/ChainComplex.lean)).
At Wilson coupling (2δN<sub>c</sub> = β) the bound decays exponentially in the
area for β < ln 2. Non-vacuity is itself a theorem: concrete plaquette loops
have `Area ≥ 1` (`one_le_chainAreaA_plaquette`). The linearized-activity
versions `finite_volume_area_law` / `finite_volume_area_law_re` (the physical
`Re tr` observable) bound the same integral by `N_c·2^{#P}·(2δN_c)^{Area}`.

*Honest caveat:* the constant here is finite-volume (`2^{#P}`); the
volume-uniform refinement — for both this exact factor and the linearized one —
is result 0 above (now closed).

### 2. The unconditional IR clustering bound

`theorem gibbs_truncated_correlation_bound` — exponential decay of truncated
plaquette correlations for the lattice Gibbs measure at strong coupling, with an
explicit non-empty coupling window (`clustering_window_nonempty`), proved end to
end through the weighted-gas covariance identity and the pinned-cluster
Kotecký–Preiss bound. The SU(N)-specific form is
`sun_two_plaquette_correlator_bound` ([`TwoPlaquetteCorrelator.lean`](YangMills/L1_GibbsMeasure/TwoPlaquetteCorrelator.lean)),
proved **without Peter–Weyl**.

### 3. The M3 assembly lemma (a decay bound, not a spectral gap)

`theorem lattice_mass_gap_of_exp_clustering_uniform`
([`Paper/ClusteringToGap.lean`](YangMills/Paper/ClusteringToGap.lean)) is,
despite its name, an elementary lemma about **two real sequences**: if
|covIR k| ≤ C₁·e<sup>−εk</sup> and |covUV t| ≤ C₂·e<sup>−c₀t</sup> for all k, t,
then |covIR t + covUV t| ≤ (C₁+C₂)·e<sup>−gap·t</sup> for one gap > 0
(gap = min(ε, c₀)). `covIR` and `covUV` are arbitrary `ℕ → ℝ` sequences. The
statement mentions no gauge group, Gibbs measure, Hamiltonian or transfer
matrix, and its conclusion is **not** a spectral gap of any SU(N) operator.
"Lattice mass gap" names the role the lemma plays in the planned M3 assembly
(exponential decay of a correlator, the lattice signature a gap would leave),
not what it proves.

Its IR hypothesis has the same exponential shape as result 2, but the lemma
does not itself consume `gibbs_truncated_correlation_bound`. The link to the
actual SU(N) Wilson measure is made separately in
[`RG/CorrelatorBridge.lean`](YangMills/RG/CorrelatorBridge.lean):
`wilson_correlator_mass_gap_strong_coupling` pushes the Wilson ray correlator
through the assembly in a strong-coupling window, via a trivial bridge that
carries no UV content. That is again exponential decay of a correlator at
strong coupling, not a transfer-matrix or Hamiltonian gap. The UV input
(`hUV`, the §6.3 Balaban single-scale bound) is a **carried hypothesis**: a
named hypothesis of a theorem, never an axiom. See
[`HYPOTHESIS_FRONTIER.md`](HYPOTHESIS_FRONTIER.md).

`theorem lattice_mass_gap_of_per_scale_uv` (same file, ledger Addendum 19)
sharpens that carried hypothesis to the renormalization-group level: the UV
covariance is the finite sum of per-scale RG remainders, and a **single
geometric per-scale contraction** |R<sub>t,k</sub>| ≤ (C₂·e<sup>−c₀t</sup>)·rᵏ —
exactly the form Balaban's Lemma 6.2 supplies — already yields the same
real-sequence decay bound, via the proved §6.3 summation mechanism
(`uv_geometric_summation`).

The gauge-RG branch then refines the UV obligation into a source-grounded,
oracle-clean conditional. `lattice_mass_gap_of_cluster_and_coupling`
([`YangMills/RG/UVMassGap.lean`](YangMills/RG/UVMassGap.lean), ledger
Addendum 52) handles the geometric-profile version; the later marginal-coupling
branch (`YangMills/RG/MarginalUVMassGap.lean`, Addenda 62–65) records the honest
4D correction: the Yang-Mills coupling is marginal/asymptotically free, so the
scale profile is summable rather than geometrically decaying. Around this sit
the verified RG substrates in `YangMills/RG/**`: block-spin geometry, the
averaging operator with gauge covariance and explicit l²-contraction,
near-identity logarithm estimates, Gaussian pushforward and finite-dimensional
Gaussian construction, exponential-decay kernel calculus, Schur bounds, PSD
kernel interface, animal counting, cube summability, and shell-growth
summability.

**Honest caveat.** The §6.3 branch is still conditional on the concrete
Yang-Mills **activity-decay** input `hRpoly`: the Dimock/Balaban cluster
expansion with holes plus the fluctuation-integral estimate for the actual
gauge RG operator. The scaffolding around that input is theorem-fed; the
model-specific constructive-QFT estimate is genuine, months-scale mathematics
with no Mathlib primitive. None of this is a continuum result; the Clay
distance is unchanged at ~0%.

### 4. The cluster-expansion layer

The Mayer–Ursell inversion `Ξ = exp(clusterSum)`
(`partition_eq_exp_clusterSum`, [`KP/MayerInversion.lean`](YangMills/KP/MayerInversion.lean)),
the `Z = Ξ` polymer reconstruction, a sharp Kotecký–Preiss convergence bound
with BFS-Penrose tree counting, and pinned-cluster tails — the reusable
constructive-QFT engine behind results 2 and (planned) the volume-uniform area law.

### 5. The SU(N) Haar selection-rule programme

The ℤ<sub>N</sub> grading of Haar integration, Peter–Weyl-free, from characters
up to matrix coefficients: ∫ tr U = 0, ∫ (tr U)<sup>a</sup>(conj tr U)<sup>b</sup> = 0
for N ∤ (a−b), the decorated-entry monomial kill, ∫ |tr U|² ≤ N
([`ClayCore/Schur*.lean`](YangMills/ClayCore)). These are the algebraic engine
of the area law's "kill" mechanism.

The complete machine-checked record — verbatim oracle outputs for every result
above, thirty-plus addenda — is [`docs/VERIFICATION-LEDGER.md`](docs/VERIFICATION-LEDGER.md).

---

## What is **not** proved (read this before citing anything)

* **No continuum limit ($a \to 0$), no OS/Wightman reconstruction, no continuum mass gap.**
  These are the Clay problem's actual content and remain open mathematics (`0%`
  of the final M4–M5 continuum reconstruction theorem is proved). The combined
  constructive-RG programme frontier (`YangMillsCore` + 35 standalone 4D $D_4$
  Lean 4.36.0 frontier repos + 566 AIRR.SCIENCE YM/LGT papers) has advanced
  from its historical archival baseline (**~0.1%**) onto the active
  **~1%–2% constructive-RG frontier**, with the intermediate-coupling window
  between weak-coupling Balaban (`1/g_0^2 >= 4,524.7`) and Color-0 strong-coupling
  $W_1$-Dobrushin (`gamma_c <= 0.1356` on $\mathrm{SU}(2)$ HK) explicitly open.
* **No transfer-matrix or Hamiltonian spectral gap for 4D $\mathrm{SU}(N)$ in `YangMillsCore`.**
  The `lattice_mass_gap_*` theorems inside `YangMillsCore` conclude exponential
  decay of real correlator sequences (see result 3); identifying such decay with
  a spectral gap is not formalized inside `YangMillsCore` (standalone spectral
  gap / LSI / $W_1$-Dobrushin bounds live in the December 2026 frontier repos
  cataloged in [`SATELLITES.md`](SATELLITES.md)).
* **The §6.3 Balaban UV single-scale bound (`hRpoly`) remains a carried hypothesis**
  of the `YangMillsCore` M3 assembly (`project-state.json`); standalone 1-step
  4D $D_4$ constructive Balaban thresholds (`4,524.7`) and Bessel–IMS local-patch
  convexity bounds are verified separately in Lean 4.36.0 (`ym-d4-*` repos) and
  have not yet been ported into `YangMillsCore` or extended across arbitrarily
  many non-Abelian RG scales.
* Everything proved in `YangMillsCore` is **lattice, strong-coupling
  (Osterwalder–Seiler regime)**; the December 2026 frontier satellites push
  rigorously into **4D $D_4$ weak-coupling 1-step Balaban RG** and
  **above-Douglas–Kazakov ($>1/\pi^2$) Color-0 $W_1$-Dobrushin**, without yet
  closing the intermediate-coupling window or the $a \to 0$ continuum limit.

<details>
<summary><b>Legacy disclaimer: the vacuous theorem this repo once advertised</b></summary>

An earlier era of this repository exposed a terminal theorem
`clay_millennium_yangMills : ∃ m_phys : ℝ, 0 < m_phys` — which is **vacuous**
(closed by `⟨1, one_pos⟩`; nothing about gauge theory is needed). The 2026-05-29
cleanup ([`CLEANUP_PLAN.md`](CLEANUP_PLAN.md), [`FOUNDATIONS.md`](FOUNDATIONS.md))
carved the sound core out of that sprawl: `YangMillsCore`'s import closure
contains **none** of the vacuous-target chain, none of the legacy axioms, and
zero `sorry`. The legacy status documents are archived in
[`docs/legacy/`](docs/legacy/) as a historical record of what over-claiming
looks like and how it was corrected. The legacy Lean modules still present in
the tree outside the core are scheduled for staged removal and are **not**
part of any claim this README makes.

</details>

---

## Architecture

```mermaid
graph TD
    subgraph core["YangMillsCore  (8466 jobs in CI, oracle-clean)"]
        L0["L0_Lattice<br/>geometry, gauge fields, Wilson action,<br/>chain complex + N-ality area"]
        L1["L1_GibbsMeasure<br/>Gibbs measure, polymer representation,<br/>weighted gas, exp-activity expansion"]
        KP["KP layer<br/>Ursell, Penrose-BFS, sharp KP bound,<br/>Mayer inversion Ξ = exp(clusterSum),<br/>pinned clusters"]
        SCHUR["ClayCore / Schur*<br/>SU(N) Haar selection rules,<br/>Z_N grading, entry monomials"]
        WLM["ClayCore / WilsonLoopMonomial<br/>the join + AREA LAWS"]
        PAPER["Paper layer<br/>clustering → correlator-decay assembly<br/>(real-sequence lemma; UV bound carried)"]
        P8["P8_PhysicalGap<br/>SU(N) compactness, Haar states,<br/>L log L envelope"]
    end
    L0 --> L1 --> KP
    L0 --> SCHUR --> WLM
    L1 --> WLM
    L1 --> PAPER
    KP --> PAPER
    P8 --> SCHUR
    style WLM fill:#1a7f37,color:#fff
    style PAPER fill:#9a6700,color:#fff
```

Green: unconditional flagship. Amber: conditional on the named UV hypothesis.

---

## Build & verify

Maintainer Lean/Lake builds and sustained computation run in dedicated Colab
Pro+ Linux runtimes under [repository governance](docs/OPERATIONAL-GOVERNANCE-CHARTER.md).
The commands below describe verification, not a new build performed for this
documentation update.

| Step | Command | Expected |
|---|---|---|
| **Verify FrontierLean (`v4.36.0`)** | `ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 python scripts/verify_frontier_lean_436.py` | **4170/4170 modules compiled (`-DwarningAsError=true`), 17,405 theorems/lemmas, `0 sorry`, `0` custom axioms, `0 Classical.choice`** |
| Core toolchain | `elan` picks up [`lean-toolchain`](lean-toolchain) | `leanprover/lean4:v4.29.0-rc6` |
| Mathlib cache | `lake exe cache get` | downloads the pinned-commit `.olean` cache |
| Build the core | `lake build YangMillsCore` | Exit zero (`8,466` jobs in CI) |
| Axiom oracle | `lake env lean oracle_check.lean` | Only allowed standard axioms: `propext`, `Classical.choice`, `Quot.sound` (2,854 readouts) |
| Sorry & axiom scan | `python scripts/check_consistency.py` | `0` forbidden tokens across `YangMills/`, `Lean/`, and `FrontierLean/` |
| Source citation lookup | `python scripts/source_citations.py show cmp116.eq231.p-bond-sum` | compact primary-source locator |
| Source excerpt lookup | `python scripts/source_citations.py excerpt cmp116.eq231.p-family-carrier-source-target` | line-numbered local source text |
| Source DB lookup | `python scripts/source_db.py frontier --term eq231` | source-linked frontier cards and open questions |

The default `lake build` target (`YangMills.lean`) is just an alias for the core.
**Mathlib is pinned to an exact commit** (lakefile + manifest agree), so the
verified state rebuilds exactly — see [`REPRODUCIBILITY.md`](REPRODUCIBILITY.md).

---

## Documentation map

Start with the [documentation index](docs/README.md), [research news](NEWS.md)
and [current hRpoly status](docs/HRPOLY-STATUS.md). The table below is the
established main reference collection; older campaign entries retain their
original checkpoint scope.

| Document | What it is |
|---|---|
| **[`FrontierLean/README.md`](FrontierLean/README.md)** | **Vendored & CI-Verified Lean `4.36.0` Frontier Suite:** **4170/4170 modules**, **`17,405` theorems/lemmas**, `0 sorry`, `0 warnings`, `0` custom axioms, `0 Classical.choice` ([`.github/workflows/frontier-lean-436.yml`](.github/workflows/frontier-lean-436.yml)). |
| **[`BIBLIOGRAPHY.bib`](BIBLIOGRAPHY.bib)** · **[`CITATION.cff`](CITATION.cff)** | **Complete ARR-2026 Citations:** BibTeX database of all **539 live Yang–Mills / LGT records on AIRR.SCIENCE** (through `YM-302`) + GitHub CFF `v2.0.0-frontier`. |
| **[`docs/FRONTIER-2026-12.md`](docs/FRONTIER-2026-12.md)** | **Live December 2026 Frontier Dossier:** STAPLE-POP & SDCT 4D mass-gap series (M4 `#50`–`#69`), 4D Balaban small/large-field & Peierls quartet (`Wall 1W–1Y` + `M3A` + `Balaban D4`), M4 `#5`–`#48` (`9.45/10` record + O'Neill/DLR $>1/(8d)$), 4D Wall 1A–1C (`8.90/10`), 4D $D_4$ Cycles `#1`–`#28` (`SU(2..20) > 1/\pi^2`), Gen 4 Cycles `#32`–`#59`, fermion RP, and remaining open walls. |
| **[`docs/YM-AIRR-CATALOG.md`](docs/YM-AIRR-CATALOG.md)** | **Complete 566-Paper AIRR.SCIENCE YM/LGT Catalog:** clickable index of all Yang–Mills & Lattice Gauge Theory records on [airr.science](https://airr.science/) through `YM-302` (`147` YM-numbered). |
| **[`docs/FRONTIER-STATE-2026-12.json`](docs/FRONTIER-STATE-2026-12.json)** | **Machine-Readable Frontier Manifest:** live metrics, commit SHAs, theorem counts (`416` Lean 4.36.0 theorems across `35` standalone repos, `4170` total `FrontierLean/` modules / `17,405` thms), and `566` AIRR records. |
| **[`SATELLITES.md`](SATELLITES.md)** | **Active & Historical Fleet Ledger:** all `35` December 2026 Lean 4.36.0 YM frontier repos + `frontier-knowledge-hub` + `8` historical satellites. |
| [`docs/dashboard/`](docs/dashboard/) | The static public "Distance to the Mass Gap" dashboard: curated DAG data, linked evidence, and a no-dependency GitHub Pages front end. |
| [`docs/VERIFICATION-LEDGER.md`](docs/VERIFICATION-LEDGER.md) | **The record.** Verbatim oracle outputs for every headline, earlier Addenda 1-444, date-stamped checkpoints, the 2026-07-03 Catalan/Schur series through Addendum 465, and the 2026-07-04 diamagnetic bridge Addendum 466. Start here to check any claim. |
| [`docs/M3-FRONTIER-DEPENDENCIES.md`](docs/M3-FRONTIER-DEPENDENCIES.md) | The executable M3 frontier dependency graph, mirrored for humans. |
| [`docs/SOURCE-CITATIONS.md`](docs/SOURCE-CITATIONS.md) | The compact primary-source lookup for CMP116 Lemma 3: visual anchors, blockers, and source targets without repeated OCR hunting. |
| [`docs/source-db/README.md`](docs/source-db/README.md) | The broader source-spine database: coverage, crosswalks, artifact manifests, proof obligations, and frontier queues. |
| [`HYPOTHESIS_FRONTIER.md`](HYPOTHESIS_FRONTIER.md) | The carried hypotheses, audited. Currently exactly one (§6.3 UV), now sharpened to a per-scale RG contraction. |
| [`FOUNDATIONS.md`](FOUNDATIONS.md) | What "proved" means here; the vacuity audit doctrine. |
| [`CLEANUP_PLAN.md`](CLEANUP_PLAN.md) | How the sound core was carved out of the legacy sprawl. |
| [`HORIZON.md`](HORIZON.md) | The formal dependency DAG to a real mass gap, as fill-in-the-blank Lean signatures. |
| [`ROADMAP.md`](ROADMAP.md) | The measurable plan, written against reality rather than a vacuous target. |
| [`docs/AREA-LAW-PLAN.md`](docs/AREA-LAW-PLAN.md) · [`AREA-LAW-EXACT-PLAN.md`](docs/AREA-LAW-EXACT-PLAN.md) · [`AREA-LAW-VU-PLAN.md`](docs/AREA-LAW-VU-PLAN.md) | The area-law campaigns — all **complete**: linearized, exact-activity, and volume-uniform (V0–V4 closed, both linearized and exact). |
| [`REPRODUCIBILITY.md`](REPRODUCIBILITY.md) | How to rebuild the exact verified state (pinned Mathlib commit) and re-run the oracle checks. |
| [`CURRENT-STATE.md`](CURRENT-STATE.md) | Accumulated dated programme snapshots; follow its opening link for the current hRpoly research summary. |
| [`docs/BALABAN-RG-PLAN.md`](docs/BALABAN-RG-PLAN.md) · [`UV-S2-GAUSSIAN-PLAN.md`](docs/UV-S2-GAUSSIAN-PLAN.md) · [`UV-U1-SMALL-FIELD-PLAN.md`](docs/UV-U1-SMALL-FIELD-PLAN.md) · [`BALABAN-SOURCE-BOUNDS.md`](docs/BALABAN-SOURCE-BOUNDS.md) · [`docs/FLOW-DIAMAGNETIC-PLAN.md`](docs/FLOW-DIAMAGNETIC-PLAN.md) | The **gauge-RG continuum-facing track** (`YangMills/RG/**`): the averaging/Gaussian/kernel/animal-count substrate, the flow-diamagnetic UV branch, and the faithful Balaban/Dimock source bounds; the open input is the concrete YM activity-decay bound `hRpoly`. |
| [`docs/PHYSICAL-OPERATOR-VERTICAL-SLICE.md`](docs/PHYSICAL-OPERATOR-VERTICAL-SLICE.md) | The P4 physical-operator route from Wilson action to covariance to localized activities. Deterministic bricks, source dictionaries, and component boundaries are closed; the physical Hessian/source estimates remain open. |
| [`docs/UV-SINGLE-SCALE-PLAN.md`](docs/UV-SINGLE-SCALE-PLAN.md) | The §6.3 UV-bound campaign. The logical/summability/coupling scaffolding is oracle-clean; the remaining months-scale work is the model-specific cluster-expansion-with-holes activity estimate. |
| [`docs/SHARP-KP-PLAN.md`](docs/SHARP-KP-PLAN.md) · [`kp-cluster-expansion-plan.md`](docs/kp-cluster-expansion-plan.md) · [`CLUSTER-CORRELATION-PLAN.md`](docs/CLUSTER-CORRELATION-PLAN.md) | The cluster-expansion campaigns (complete). |
| [`PETER_WEYL_ROADMAP.md`](PETER_WEYL_ROADMAP.md) | The standalone Peter–Weyl formalization plan (off the critical path). |
| [`docs/legacy/`](docs/legacy/) | Pre-cleanup era, kept as history. Nothing in it is current. |

**For AI agents:** [`CLAUDE.md`](CLAUDE.md) (hard rules, build mechanics) →
[`README-FOR-NEXT-MODEL.md`](README-FOR-NEXT-MODEL.md) (the live frontier) →
[`AGENT-ONBOARDING.md`](AGENT-ONBOARDING.md) (full brief).

---

## Complete ARR-2026 Citations & Bibliography (566 AIRR.SCIENCE Records)

Every Yang–Mills and Lattice Gauge Theory manuscript published under The Eriksson Programme on [airr.science](https://airr.science/) (**539 unique `ARR-2026` records** through **`YM-302`**) is directly indexed and citable from this repository:

- **Complete BibTeX database (`539` `ARR-2026` entries + software record):** [`BIBLIOGRAPHY.bib`](BIBLIOGRAPHY.bib)
- **GitHub / CFF citation metadata (`v2.0.0-frontier`):** [`CITATION.cff`](CITATION.cff)
- **Clickable thematic catalog of all 539 papers:** [`docs/YM-AIRR-CATALOG.md`](docs/YM-AIRR-CATALOG.md)
- **Vendored & CI-verified Lean `4.36.0` certificates (`4170` modules / `17,405` theorems):** [`FrontierLean/README.md`](FrontierLean/README.md) · [`FrontierLean/MANIFEST.json`](FrontierLean/MANIFEST.json)

*(Historical note: the earlier 2026-08-03 Dobrushin matrix submission dossier remains preserved in [`docs/DOBRUSHIN-MATRIX-V2-SUBMISSION-20260803.md`](docs/DOBRUSHIN-MATRIX-V2-SUBMISSION-20260803.md); all canonical manuscript records now live on [airr.science](https://airr.science/).)*

---

## Method

The project advances in **campaigns**: a design document with a brick ladder
(`docs/*-PLAN.md`), one brick proved per session, every brick oracle-checked
before the next, the ledger updated at every green checkpoint. Hard-won
Lean/Mathlib engineering notes (heartbeat hangs, elaboration-order traps,
instance seams) are recorded in the plan of the campaign that hit them, so they
are never paid for twice.


---

## The notes series (July 2026): the Bessel/surface track

Four short, adversarially-reviewed notes, each with completed Lean verification
(standard axiom oracle, zero `sorry`), live in [`papers/`](papers/):

| Note | Folder | Core result |
|---|---|---|
| Bessel-Amos / F-H 2D | [`papers/bessel-amos-fh`](papers/bessel-amos-fh) | unit-step order-monotonicity of (log I_nu)' via the exactly calibrated Amos bound; all 2D Wilson sector gaps strictly decreasing in beta |
| Parity Barriers | [`papers/parity-barriers`](papers/parity-barriers) | no certifying bounded-order comparison inequality exists (parametric-in-r Lean) |
| phi-lemma | [`papers/phi-lemma`](papers/phi-lemma) | weighted Turan-type monotonicity => determinant ordering c_mn < 0 of the pi-local surface expansion |
| Wronskian reduction | [`papers/wronskian-reduction`](papers/wronskian-reduction) | the surface double sum IS a Wronskian; the asterisk = global sine-series ratio monotonicity; naive route provably dead |

**Closed theorem (2026-07-28).**  The definitive 33-page manuscript
[`papers/surface-complete/surface_theorem_complete.pdf`](papers/surface-complete/surface_theorem_complete.pdf)
proves the global ratio-monotonicity statement
`F_B(t)>0` and `(F_A/F_B)'(t)<0` for every `beta>0` and `0<t<pi`.
Its exact bridge identities, interval certificates, production/replay
transcripts, and executable terminal seal are archived in this repository.
The executable gate state is summarized in
[`docs/SURFACE-CLOSURE-GATES.md`](docs/SURFACE-CLOSURE-GATES.md).
The T1 zero-scan incident and its permanent executable repair are recorded in
[`docs/incidents/INC-T1-ZERO-SCAN.md`](docs/incidents/INC-T1-ZERO-SCAN.md).
The older [`surface-theorem/`](surface-theorem/) material is the historical
partial-stage record and is superseded for theorem status by
[`papers/surface-complete/`](papers/surface-complete/).  This is a
two-dimensional Bessel/surface result; it is not a claim of a
four-dimensional continuum Yang--Mills mass gap.

Warning for numerical work: the parity-mirror cancellation is approximately
`exp(-2.1 beta)`; use at least `2.2 beta + 20` working digits or the sign is
rounding noise.
## License

GNU Affero General Public License v3.0 — see [`LICENSE`](LICENSE). © 2026 Lluis Eriksson.

<!-- papers-index:start -->
## Papers

This repository accompanies the following papers by Lluis Eriksson.
AIRR status is the archive's own label for the record; it is not peer review.

| Title | AIRR | AIRR status |
|---|---|---|
| A Machine-Checked Volume-Uniform Wilson-Loop Area Law via a Formalized Cluster Expansion | [ARR-2026-2ZQ6F57N2H8MG91V](https://airr.science/papers/ARR-2026-2ZQ6F57N2H8MG91V/) | archived |
| Recurrence-Amos Proof of the Unit-Step Order-Monotonicity of (log I_nu)', with a Feynman-Hellmann Application to Two-Dimensional Lattice Gauge Theory | [ARR-2026-5PXDYNR2ER89HTQG](https://airr.science/papers/ARR-2026-5PXDYNR2ER89HTQG/) | archived |
| Machine-Checked Rooted-Tree Majorants for Polymer Expansions with Holes | [ARR-2026-505NQZHR7P9TQ8SA](https://airr.science/papers/ARR-2026-505NQZHR7P9TQ8SA/) | archived |
| One Amos Bound, Three Consumer Sites: Machine-Checked Bessel-Ratio Calculus for Lattice Gauge Expansions | [ARR-2026-6DP8SDRZ678H9AY9](https://airr.science/papers/ARR-2026-6DP8SDRZ678H9AY9/) | archived |
| A Machine-Checked Proof of the Amos Bound for Modified Bessel Function Ratios | [ARR-2026-17K7KRR6NH9ZVAEJ](https://airr.science/papers/ARR-2026-17K7KRR6NH9ZVAEJ/) | archived |
| A Machine-Checked Proof of an Amos-Type Bound for Modified Bessel Ratios at Real Order | [ARR-2026-3AJ7W5BS3N9VR8KM](https://airr.science/papers/ARR-2026-3AJ7W5BS3N9VR8KM/) | archived |
| The Diagonal Amos-Type Family at Real Order: a Machine-Checked Quantitative Crossing Classification | [ARR-2026-39Y0F83F4Z9JK90G](https://airr.science/papers/ARR-2026-39Y0F83F4Z9JK90G/) | archived |
| A Mechanized, Non-Circular Renormalization-Group Interface for Wilson Lattice Gauge Correlators | [ARR-2026-0WG9YDY5BA9S3RF4](https://airr.science/papers/ARR-2026-0WG9YDY5BA9S3RF4/) | archived |
| A Weighted Turan Unit-Step Inequality for Modified Bessel Functions and Its Determinant Corollary | [ARR-2026-72G1SSCNNG8YDVC2](https://airr.science/papers/ARR-2026-72G1SSCNNG8YDVC2/) | archived |
| Ratio Monotonicity for a Killed von Mises Bridge: Exact Bridge Structure, Certified Negative Results, a Single-Bessel Reduction, and a Two-Scale Closure Map for a Surface Expansion in Two-Dimensional Lattice Gauge Theory | [ARR-2026-1FPFA1TSMY9M3T9S](https://airr.science/papers/ARR-2026-1FPFA1TSMY9M3T9S/) | archived |
| Global Ratio Monotonicity for a Killed von Mises Bridge | [ARR-2026-3CEWH763KG84B8TM](https://airr.science/papers/ARR-2026-3CEWH763KG84B8TM/) | archived |
| A Wronskian Identity for Antisymmetrized Sine Sums: unconditional denominator positivity via circular convolution, sharp monotonicity distinctions, and counterexamples to naive sine-series principles | [ARR-2026-5FKM2GGK348CPTE9](https://airr.science/papers/ARR-2026-5FKM2GGK348CPTE9/) | working_paper |
| Congruence Rigidity and the Fusion Bound: What a Positive Weight Can and Cannot do to the Spectrum of a Transfer Kernel | [ARR-2026-7S1XA3PZEB9QM8FQ](https://airr.science/papers/ARR-2026-7S1XA3PZEB9QM8FQ/) | archived |
| Strictly Positive Parity Laws and the Limits of Marginal Certificates: Exact Heat-Bath Spectrum and Optimal Variance Tensorization | [ARR-2026-5HRC3PS9HZ9WDAA5](https://airr.science/papers/ARR-2026-5HRC3PS9HZ9WDAA5/) | archived |
| Strictly Positive Parity Laws and the Limits of Marginal Certificates: Exact Heat-Bath Spectrum and Optimal Variance Tensorization | [ARR-2026-5HRC3PS9HZ9WDAA5](https://airr.science/papers/ARR-2026-5HRC3PS9HZ9WDAA5/) | archived |
| Product Marginals and Density-Moment Thresholds for Ising Transfer Kernels | [ARR-2026-7KV9Y9ASX48H7A7N](https://airr.science/papers/ARR-2026-7KV9Y9ASX48H7A7N/) | working_paper |
| Stationary marginals and bottleneck restrictions for Boolean Doob kernels | [ARR-2026-1AS15VP0199VZ847](https://airr.science/papers/ARR-2026-1AS15VP0199VZ847/) | working_paper |
| Moment transfer and spectral bounds for Boolean Doob kernels | [ARR-2026-4T35VQ6MZB8F99F4](https://airr.science/papers/ARR-2026-4T35VQ6MZB8F99F4/) | working_paper |
| Rectangular observations for finite matrix gradients: observation classes and critical endpoints | [ARR-2026-7EPM3V3DP796BBRR](https://airr.science/papers/ARR-2026-7EPM3V3DP796BBRR/) | archived |
| Canonical and unrestricted observations in a finite checkerboard gradient model | [ARR-2026-597T88D7WZ98HR0Z](https://airr.science/papers/ARR-2026-597T88D7WZ98HR0Z/) | working_paper |
| Coverage and coexactness in checkerboard slice observations | [ARR-2026-451FW8N5MC8KYV5S](https://airr.science/papers/ARR-2026-451FW8N5MC8KYV5S/) | working_paper |
| Canonical rectangle observations for matrix gradients: fixed weak spaces and checkerboard counterexamples | [ARR-2026-5XANPRA7E891Q9FZ](https://airr.science/papers/ARR-2026-5XANPRA7E891Q9FZ/) | working_paper |
| What does a materials prediction target cost? Distinct labels and error certificates on a common test population | [ARR-2026-2FDKAKD7CC9G4BNQ](https://airr.science/papers/ARR-2026-2FDKAKD7CC9G4BNQ/) | working_paper |
| Weight sensitivity of leadership in the CAIDP AI Index | [ARR-2026-7S4DYK6VRE8A9RF8](https://airr.science/papers/ARR-2026-7S4DYK6VRE8A9RF8/) | working_paper |
| What would establish a lower cost per surviving mangrove? A finite-population audit of a restoration plan | [ARR-2026-6DPRKPKVYA9PN89M](https://airr.science/papers/ARR-2026-6DPRKPKVYA9PN89M/) | working_paper |
| Prices and unused volume in Britain's demand flexibility auctions | [ARR-2026-30XJ0Y39DG886RFP](https://airr.science/papers/ARR-2026-30XJ0Y39DG886RFP/) | working_paper |
| When did a rezoning happen? Coverage and event dates in two New York City administrative records | [ARR-2026-4HG7ET9WKP8ZJ8R9](https://airr.science/papers/ARR-2026-4HG7ET9WKP8ZJ8R9/) | working_paper |
| How much power did an AI cluster draw at the grid peak? A two-date reconstruction of the Phoenix field trial | [ARR-2026-719P30AK2R9AGVKP](https://airr.science/papers/ARR-2026-719P30AK2R9AGVKP/) | working_paper |
| Prompt-order dominance and question-weight sensitivity in published language-model evaluations | [ARR-2026-1EFJS8JXH08Q5SF8](https://airr.science/papers/ARR-2026-1EFJS8JXH08Q5SF8/) | working_paper |
| Clustering and the Transfer-Operator Gap: A Machine-Checked Dense-Family Criterion | [ARR-2026-31ED4MTKC18JPSDE](https://airr.science/papers/ARR-2026-31ED4MTKC18JPSDE/) | archived |
| From the Gibbs Weight to the Spectral Gap: A Machine-Checked Transfer-Matrix Identification and Spectral-Gap Chain for the Open Z_2 Ising Spin Chain | [ARR-2026-7PRDH0DHH280HRKH](https://airr.science/papers/ARR-2026-7PRDH0DHH280HRKH/) | working_paper |
| Finite Source-Weighted Kernels: Strict Peripheral Separation and an Explicit Shrinking-Gap Family | [ARR-2026-1A608PTGTC9XX9JZ](https://airr.science/papers/ARR-2026-1A608PTGTC9XX9JZ/) | archived |
| Blind to the Coupling: a Second Machine-Checked Obstruction at Spatial Extent | [ARR-2026-6M8PMVHTMH8YZ9ND](https://airr.science/papers/ARR-2026-6M8PMVHTMH8YZ9ND/) | archived |
| The Measure the Spectral Results Were About: a Machine-Checked Transfer Bridge for the Spatial Z_2 Slice | [ARR-2026-2TTA0WSQBT89X964](https://airr.science/papers/ARR-2026-2TTA0WSQBT89X964/) | archived |
| The Collapse: Machine-Checked Bond Reflection Positivity and a Site Reflection Form for the Coupled Z_2 Slice | [ARR-2026-223XBWQ8PQ8Z2RDS](https://airr.science/papers/ARR-2026-223XBWQ8PQ8Z2RDS/) | archived |
| The Weight That Could Not Break It: Machine-Checked Endpoint Reflection Positivity for the Coupled Z_2 Slice | [ARR-2026-02YRWX53DG9M3R0R](https://airr.science/papers/ARR-2026-02YRWX53DG9M3R0R/) | archived |
| The Modulus: a Machine-Checked Operator Bound on the Fluctuation Sector of the Coupled Z_2 Slice | [ARR-2026-1A7WS4SDF0894BPS](https://airr.science/papers/ARR-2026-1A7WS4SDF0894BPS/) | archived |
| A Machine-Checked Reflection-Positivity Framework for Z_N Lattice Gauge Theory, with the Z_2 Wilson Instance | [ARR-2026-10JJK0VCCS87VTQH](https://airr.science/papers/ARR-2026-10JJK0VCCS87VTQH/) | archived |
| The Volume-Uniform Poincaré Walls: Machine-Checked Obstructions for Flat and Fluctuation-Sector Block-Poincaré Routes to Combes—Thomas Coercivity in Lattice Yang—Mills | [ARR-2026-3Q0VH7PMNV8C9VQE](https://airr.science/papers/ARR-2026-3Q0VH7PMNV8C9VQE/) | archived |
| The Eriksson Programme (Yang-Mills): Auditable Claim-to-Theorem Manifest, Certified Obstructions, and Continuation Frontier (Release yang-mills-archive-v1.0) | [ARR-2026-7DYZAEKGJP8FPTJ1](https://airr.science/papers/ARR-2026-7DYZAEKGJP8FPTJ1/) | working_paper |
| The Quotient That Is Not the Identity: A Machine-Checked Degenerate Reflection Pairing and Its Gelfand-Naimark-Segal Quotient | [ARR-2026-2TBRDN2DE598KSXD](https://airr.science/papers/ARR-2026-2TBRDN2DE598KSXD/) | archived |
| The Vacuum Was Never Absent: A Machine-Checked Perron Theorem for Strictly Positive Kernels, and the Coupled-Slice Vacuum at Every Spatial Extent | [ARR-2026-2YDE42KFDY8Y3AA0](https://airr.science/papers/ARR-2026-2YDE42KFDY8Y3AA0/) | archived |
| Where the Elementary Reconstruction Stops: Spatial Coupling Breaks the Uniform Vacuum, Machine-Checked | [ARR-2026-4X084GVAYF87PB3F](https://airr.science/papers/ARR-2026-4X084GVAYF87PB3F/) | archived |
| The Rate Without the Extent: a Machine-Checked Uniform Spectral Modulus for the Decoupled Z_2 Slice | [ARR-2026-3EXXMXJD119J1R6R](https://airr.science/papers/ARR-2026-3EXXMXJD119J1R6R/) | archived |
| The Row Sums Were the Method, Not the Theorem: a Machine-Checked Chain from a Positive Weight to Exponential Decay of Correlations, and a Misattributed Uniformity Wall | [ARR-2026-3BQ8ENXN868SKV43](https://airr.science/papers/ARR-2026-3BQ8ENXN868SKV43/) | archived |
<!-- papers-index:end -->
