# Yang–Mills in Lean 4

**From pinned `YangMillsCore` (`v4.29.0-rc6` + Mathlib, 8,466 jobs) to the live 4D $D_4$ Constructive-RG Frontier (`FrontierLean/` `v4.36.0`: `4181/4181` modules, `17,702` theorems, `0 sorry`, `0 Classical.choice`).**

[December 2026 Frontier Dossier](../docs/FRONTIER-2026-12.md) · [FrontierLean (`4181` modules)](../FrontierLean/README.md) · [539-Paper AIRR Catalog](../docs/YM-AIRR-CATALOG.md) · [BibTeX (`BIBLIOGRAPHY.bib`)](../BIBLIOGRAPHY.bib) · [Cite (`CITATION.cff`)](../CITATION.cff) · [Archival Closure (`v1.0`)](CLOSURE.md) · [Latest developments](../NEWS.md) · [hRpoly status](../docs/HRPOLY-STATUS.md) · [Reproduce](../REPRODUCIBILITY.md)

> **Live Frontier Status · 28 December 2026**
>
> Active Yang-Mills research continues under The Eriksson Programme's constructive lattice-RG research pipeline, advancing beyond the `yang-mills-archive-v1.0` baseline (`~0.1%`) onto the active **`~2.0%` (`1.5%-2.5%`) constructive-RG frontier**:
> - **Pinned Core (`YangMillsCore`, Lean `v4.29.0-rc6`):** 8,466 jobs, 2,854 oracle readouts (`[propext, Classical.choice, Quot.sound]`, `0 sorry`, `0` project axioms): canonical contract in [`project-state.json`](../project-state.json).
> - **Vendored & CI-Verified Frontier (`FrontierLean/`, Lean `v4.36.0`):** **`4181/4181` modules** (`17,702` theorems/lemmas, `0 sorry`, `0 warnings`, `0` custom axioms, `0 Classical.choice`, plus AST-pure zero-float `CERT-1..400` [`SHA-256 c195dfb71533aa62`]). Honest breakdown: 3,780 bridges (3,462 legacy D4DiscreteDiscrete* + 191 other D4Discrete* + 127 D4*; 11,790 thms) + 35 YM repos (416 thms) + 366 audited AIRR certs (5,496 thms: 244 active YM, 10 P0-quarantined YM, 22 borderline, 80 legacy non-YM, 10 withdrawn).
> - **AIRR Literature & Citations:** **`583` bibliography entries** on [airr.science](https://airr.science/) (`566` active + `17` withdrawn retained for provenance; legacy tags through `YM-302` flagged where non-YM) indexed in [`docs/YM-AIRR-CATALOG.md`](../docs/YM-AIRR-CATALOG.md) and [`BIBLIOGRAPHY.bib`](../BIBLIOGRAPHY.bib).

This is the mathematical source tree of **The Eriksson Programme**. It brings
together $\mathrm{SU}(N)$ lattice gauge theory, polymer cluster expansions, Wilson-loop
area laws, 4D $D_4$ (24-cell) isotropic reflection-positive lattice gauge theory,
Color-0 $W_1$-Dobrushin mass-gap bounds, constructive Balaban RG estimates, and
the `hRpoly` campaign. Each claim is tied to its exact hypotheses, commit, and
verification record.

> **Research update · 6 September 2026**
>
> hRpoly development continues in [draft PR #29](https://github.com/lluiseriksson/THE-ERIKSSON-PROGRAMME/pull/29).
> The refreshed checklist retains the open uniform physical bounds and
> regional transport obligations. Independently, R2's finite Wilson cylinder
> geometry and measure passed 39 headline oracles and the unchanged core build;
> all 2854 global reports were validated from the saved logs. It remains
> outside the core root. Physical reflection positivity and transfer are open.
> [Read the evidence and remaining gates →](../NEWS.md)

## Start here

| If you want to… | Open |
|---|---|
| See what changed recently | [Research news](../NEWS.md) |
| Understand hRpoly in a few minutes | [Current status and next milestones](../docs/HRPOLY-STATUS.md) |
| Read the established lattice results | [Headline results](../README.md#headline-results-all-oracle-clean-all-in-the-core) |
| Inspect the actual verified import closure | [`YangMillsCore.lean`](../YangMillsCore.lean) |
| Check a theorem's assumptions and evidence | [Hypothesis frontier](../HYPOTHESIS_FRONTIER.md) and [verification ledger](../docs/VERIFICATION-LEDGER.md) |
| Contribute a proof, source correction or documentation fix | [Contributing](../CONTRIBUTING.md) |

## Where the work stands

| Layer | Status | Scope |
|---|---|---|
| KP/Mayer cluster expansion | Recorded core results | Sharp bounds, partition identities and summability |
| Wilson-loop area laws and IR clustering | Recorded core results | Lattice statements with explicit coupling and geometry conditions |
| Physical hRpoly activity estimate | **Open · active research branch** | 20/41 terminal producers recorded; `TermSource = 0` at the [September snapshot](../docs/HRPOLY-STATUS.md) |
| Physical Wilson reflection and transfer | **R1/R2 geometry and measure verified; positivity and transfer open** | [R2 evidence and preserved parser failure](../docs/evidence/physical-cylinder-r2-20260906/README.md); no core-root import or terminal audit |
| Four-dimensional continuum limit and reconstruction | **Open** | No continuum mass-gap or Clay solution claimed |

The 20/41 count measures one `YangMillsCore` construction checklist, not a
fraction of the Clay Millennium Problem solved. Across the combined
`YangMillsCore` + `FrontierLean` (`4181` Lean 4.36.0 modules, `17,702` theorems)
+ 539-paper AIRR.SCIENCE programme, the constructive-RG frontier shorthand has
advanced from the historical archival baseline (**~0.1%**) onto the active
**~1%–2% constructive-RG frontier**; the final 4D continuum limit ($a \to 0$)
and OS/Wightman reconstruction (M4–M5) remain strictly **open (`0%` proved)**.

## Explore the source tree

| Directory | What to look for |
|---|---|
| [`L0_Lattice/`](L0_Lattice/) | Lattice geometry and chain complexes |
| [`L1_GibbsMeasure/`](L1_GibbsMeasure/) | Wilson activities, Gibbs expectations, correlations and area-law consumers |
| [`KP/`](KP/) | The reusable polymer and cluster-expansion engine |
| [`RG/`](RG/) | Block maps, Gaussian and kernel estimates, source dictionaries and hRpoly consumers |
| [`Paper/`](Paper/) | Conditional assembly and clustering-to-gap statements |
| [`OS/`](OS/) | Lattice reflection/reconstruction-related infrastructure; scope is theorem-specific |
| [`ClayCore/`](ClayCore/) | A mixture of core modules and historical material; [read its status](ClayCore/CLAY_CORE_STATUS.md) |
| [`Experimental/`](Experimental/) | Research work outside the verified-core claim |

A directory name does not certify all its contents. The import closure of
[`YangMillsCore.lean`](../YangMillsCore.lean) and the exact checkpoint's ledger
determine the verified scope. PR #29 has its own source tree and evidence;
its results have not been integrated by this documentation update.

## Reproduce a claim

Start with [reproducibility instructions](../REPRODUCIBILITY.md), select the
commit cited by the claim, then inspect the build and axiom transcript for
that same revision. The [canonical main proof-state record](../project-state.json)
and [active branch snapshot](../docs/HRPOLY-STATUS.md#source-snapshot) serve
different purposes. A documentation date or passing source scan is not a new
Lean build.

To follow future work, use the [news log](../NEWS.md) and
[PR #29](https://github.com/lluiseriksson/THE-ERIKSSON-PROGRAMME/pull/29).
