# Repository description (GitHub "About") - current text (`2026-12-29`)

The GitHub **About** field and every external description must reflect the live
December 2026 constructive-RG frontier while never claiming an unconditional
4D continuum limit, OS/Wightman reconstruction, or Clay Millennium Prize proof.

## Live About text (<= 350 chars)

> Constructive 4D Yang-Mills & LGT (Lean 4.36.0): 4,206 modules / 18,794 thms (3,462 legacy D4 bridges + 318 other bridges + 35 YM repos + 391 audited AIRR certs: 275 active YM, 1 P0-quar., 10 withdrawn, 80 non-YM, 25 borderline), CERT-1..400, 585 bib entries. M4-M5 Clay OPEN (0%).

## Recommended GitHub topics

`lean4`, `mathlib`, `formal-verification`, `mathematical-physics`,
`lattice-gauge-theory`, `yang-mills`, `renormalization-group`,
`constructive-qft`, `d4-lattice`, `airr-science`.

## Epistemic invariants every description must preserve

* **Verified core (`YangMillsCore`, Lean `v4.29.0-rc6` + Mathlib):** 8,466 jobs, 2,854 oracle readouts restricted to `[propext, Classical.choice, Quot.sound]`, `0 sorry`, `0` project axioms (`project-state.json`).
* **Verified frontier (`FrontierLean/`, Lean `v4.36.0`):** `4206` (`4,206`) standalone modules (`18,794` theorems/lemmas), compiled with `-DwarningAsError=true`, `0 sorry`, `0 warnings`, `0` custom axioms, `0 Classical.choice` (`.github/workflows/frontier-lean-436.yml`), plus AST-pure zero-float `CERT-1..400` (`SHA-256 c195dfb71533aa62`). Transparent breakdown (audit `2026-12-28`):
  * **Legacy/structural bridges:** `3,780` modules (`11,790` thms) = `3,462` finite/combinatorial `D4DiscreteDiscrete*` arithmetic parameter bridges (`10,408` thms) + `191` other `D4Discrete*` bridges (`721` thms) + `127` non-`D4Discrete` structural `D4*` bridges (`661` thms). Never conflated with continuum physics.
  * **Standalone YM frontier repos:** `35` modules (`416` thms).
  * **AIRR certificates:** `391` modules (`6,588` thms) = `275` active genuine YM/LGT certs (`3,644` thms) + `1` genuine YM/LGT certs quarantined pending P0 v2 repair (`31` thms) + `25` borderline math-physics (`551` thms) + `80` legacy non-YM contamination (`2,193` thms) + `10` withdrawn in `arr-research` (`169` thms); `21` local snapshots have `v2+` versions in the AIRR registry.
* **Bibliography & catalog (`BIBLIOGRAPHY.bib` / `docs/YM-AIRR-CATALOG.md`):** `585` total entries (`568` active + `17` withdrawn retained for provenance with superseding links, `138` upgraded `v2+`), including `63` active Dec 20-28 genuine YM/LGT/Balaban/Luscher/Ginzburg-Landau working papers (`641` Lean 4.36.0 files in `airr.science`). Legacy numbered tags `147` through `YM-302` include pure-math non-YM records flagged during the `2026-12-28` honesty audit. Automated multi-model assessments (`ARR-ASSESS-2.0` / `ARR-SCREEN-1.0`) are never peer review.
* **Honest boundary:** No 4D continuum limit (`a -> 0`), OS/Wightman reconstruction, or Clay Millennium Prize proof is claimed (`M4-M5` remain `OPEN` / `0%`). External descriptions distinguish explicitly between the **informal lattice/RG scaffolding estimate (`~10%-12%`)**, the stricter **constructive-RG frontier baseline (`~1.5%-2.5%` / `~2.0%`)**, and the **open 4D continuum Clay problem (`0%`)**.
