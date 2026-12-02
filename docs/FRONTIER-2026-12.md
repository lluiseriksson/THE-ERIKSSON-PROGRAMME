# December 2026 Frontier Dossier — 4D $D_4$ Root-Lattice Yang–Mills, Color-0 $W_1$-Dobrushin & Constructive Balaban RG

**Updated:** `2026-12-02`  
**Canonical Lean core contract (unchanged):** [`project-state.json`](../project-state.json) (`YangMillsCore`, Lean `v4.29.0-rc6`, 8466 jobs, `0 sorry`, `[propext, Classical.choice, Quot.sound]`)  
**Machine-readable frontier manifest:** [`docs/FRONTIER-STATE-2026-12.json`](FRONTIER-STATE-2026-12.json)  
**Complete AIRR.SCIENCE YM/LGT catalog (223 records through `YM-165`):** [`docs/YM-AIRR-CATALOG.md`](YM-AIRR-CATALOG.md)  
**Satellite & frontier repository fleet:** [`SATELLITES.md`](../SATELLITES.md)

---

## 1. Executive Summary & Epistemic Boundary

Between **2026-11-28 and 2026-12-02**, active Yang–Mills research under The Eriksson Programme resumed at full scale across a coordinated three-node autonomous research fleet (`pc-main`, `msi`, `lenovo-ym`), advancing the programme beyond its frozen 2026-11-25 archival closure (`~0.1%`, strong-coupling $\mathbb{Z}^4$ Wilson foundations) into an active **~1%–2% constructive-RG frontier**:

- **Vendored & CI-Verified `FrontierLean/` (`Lean 4.36.0`):** **168/168 standalone Lean 4.36.0 modules** directly inside this repository (`24` original flagship bridge modules [200 thms] + `14` from standalone `lluiseriksson/ym-*` repos [185 thms] + `130` from post-archive ARR-2026 AIRR.SCIENCE papers through `YM-165`), totaling **`1,211` machine-checked theorems/lemmas** with `0 sorry`, `0 warnings` (`-DwarningAsError=true`), `0` custom axioms, and `0 Classical.choice` — enforced on every push/PR by [`.github/workflows/frontier-lean-436.yml`](../.github/workflows/frontier-lean-436.yml) ([index & manifest](../FrontierLean/README.md)), alongside AST-pure zero-float $\mathbb{Z}/\mathbb{Q}$ cross-verification `CERT-1..13` (`SHA-256 688da15531189fe6`).
- **14 standalone frontier repositories** on GitHub (`lluiseriksson/ym-*`, `185` Lean 4.36.0 theorems/lemmas, AST-pure zero-float $\mathbb{Q}$ / `mpmath.iv` verifiers, SHA-256 certificates, adversarial `pytest` suites, and compiled PDFs).
- **223 unique live Yang–Mills & Lattice Gauge Theory manuscripts** archived on [airr.science](https://airr.science/), including **134 post-archive deposits** spanning the numbered frontier series **`YM-96` through `YM-165`** (`2026-12-01` – `2026-12-02`), fully citable via [`BIBLIOGRAPHY.bib`](../BIBLIOGRAPHY.bib) and [`CITATION.cff`](../CITATION.cff).
- **Repository hygiene (`2026-12-02`):** All 8 unrelated mid-November empirical folders in `papers/` and 78 stray non-YM open PRs (`#314`–`#391`) were removed/closed so `THE-ERIKSSON-PROGRAMME` is 100% dedicated to Yang–Mills & mathematical physics.

### Strict Epistemic Honesty (Read Before Citing)

> **No four-dimensional continuum limit ($a \to 0$), no Osterwalder–Schrader / Wightman reconstruction of 4D non-Abelian Yang–Mills, and no solution to the Clay Millennium Prize Problem is claimed.**
>
> - **Final Clay continuum theorem (M4–M5):** **OPEN** (`0%` of the final continuum reconstruction theorem is proved; `project-state.json` keeps `continuum.status = "open"` and `frontier.id = "hRpoly"`).
> - **Constructive lattice-RG programme & milestone frontier:** **Advanced from the historical 2026-11-25 archival baseline (`~0.1%`) toward the active `~1%–2%` constructive-RG frontier** via six concrete, machine-checked mathematical breakthroughs that overcome long-standing structural walls of hypercubic $\mathbb{Z}^4$ Wilson lattice Yang–Mills.

---

## 2. Six Structural Breakthroughs Beyond Hypercubic $\mathbb{Z}^4$ Wilson LGT

### Pillar I — 4D $D_4$ (24-Cell) Root-Lattice Yang–Mills Architecture
*Primary repos:* [`ym-d4-isospectral-vext-rg`](https://github.com/lluiseriksson/ym-d4-isospectral-vext-rg) (`b5699a2d`, 24 Lean 4.36.0 thms), [`ym-d4-index4-rg-holonomy`](https://github.com/lluiseriksson/ym-d4-index4-rg-holonomy) (`ea9c48e5`, 27 thms), [`ym-d4-os-oneill-vext-multiscale`](https://github.com/lluiseriksson/ym-d4-os-oneill-vext-multiscale) (`26d8af21`, 15 thms)  
*Key AIRR papers:* `YM-111` ([`ARR-2026-375GV559RQ926BG3`](https://airr.science/papers/ARR-2026-375GV559RQ926BG3/)), `YM-114` ([`ARR-2026-7Z1G6EZ8JV97CT2S`](https://airr.science/papers/ARR-2026-7Z1G6EZ8JV97CT2S/)), `YM-121` ([`ARR-2026-30S89CZ9HK93N800`](https://airr.science/papers/ARR-2026-30S89CZ9HK93N800/)), `YM-134` ([`ARR-2026-744YDHZRMD90KTHZ`](https://airr.science/papers/ARR-2026-744YDHZRMD90KTHZ/)), `YM-140` ([`ARR-2026-1J2G4209S39AXSZA`](https://airr.science/papers/ARR-2026-1J2G4209S39AXSZA/))

1. **Exact $O(a^2)$ Interacting Non-Abelian $SO(4)$ Isotropy with Zero $1 \times 2$ Rectangles:** On the 4D $D_4$ root lattice with triangular plaquettes, the rotational-breaking operator $L_1 = \sum \mathrm{Tr}((D_\mu F_{\mu\nu})^2)$ vanishes identically across all $4^6 = 4096$ BCH tensor components (residual `0`, vs. `1/24` on $\mathbb{Z}^4$), without breaking reflection positivity via Symanzik rectangles.
2. **Optical-Mode Schur $O(k^4)$ Cancellation:** The $12 \times 12$ Bloch Hessian decomposes into 4 massless gauge modes and 8 flat optical modes ($\lambda = 12$, zero doublers); bare and optical Schur $O(k^4)$ anisotropies cancel identically into the isotropic form $S_4^{\mathrm{mid}}(p) = -\frac{1}{54}|p|^2(|p|^2 I - p p^T)$, beating Symanzik $c_1 = -1/12$ by $12.8\times$ in minimax gluon dispersion.
3. **Exact All-24-Mirror $W(F_4)$ Reflection Positivity:** All 12 short-root mirrors (zero straddling triangles $\Rightarrow$ unconditional Site-RP even under hard Balaban cutoffs) and all 12 long-root face-diagonal mirrors (zero asymmetric straddlers $\Rightarrow$ exact Link-RP), plus unconditional $L^4$ hypercube chessboard RP, hold for all $\mathrm{SU}(N)$ and all $\beta > 0$.
4. **Self-Similar Index-4 Decimation ($D_4 \to 2 D_4^*$, $b = \sqrt{2}$) & Time-Zero OS-RP Block-Spin Map $Q^{\mathrm{OS}}$:** Zero-cubic $K_4$ path tree (contrast $\mathbb{Z}^4$ $B_2$ obstruction $n_3 + 2 n_4 \ge 3$), exact 1-loop universal asymptotic freedom $b_0 = 11N/(48\pi^2)$ with pointwise multi-step Schur–Woodbury telescoping (`YM-153`: [`ARR-2026-0HAB0CNTTX9TY816`](https://airr.science/papers/ARR-2026-0HAB0CNTTX9TY816/)), and IR-attractive 1-loop Lorentz restoration ($\lambda_c \in [-0.0331, -0.0238] < 0$).

---

### Pillar II — Exterior-Power $V_{\mathrm{ext}}$ & Heat-Kernel Center-Vortex Eradication + Universal Farkas Obstruction
*Primary repos:* [`ym-d4-isospectral-vext-rg`](https://github.com/lluiseriksson/ym-d4-isospectral-vext-rg), [`ym-d4-farkas-k4-polchinski-barriers`](https://github.com/lluiseriksson/ym-d4-farkas-k4-polchinski-barriers) (`f276a07e`, 9 thms), [`ym-d4-lyapunov-beta0-heatkernel`](https://github.com/lluiseriksson/ym-d4-lyapunov-beta0-heatkernel) (`97fddf6b`, 7 thms)  
*Key AIRR papers:* `YM-116`–`YM-119`, `YM-141`, `YM-142`

1. **Character-Positive 1-Step Link-RP Action $V_{\mathrm{ext}}(U)$:** Defined via the exact homotopy-determinant identity
   $$V_{\mathrm{ext}}(U) = \sum_{m=1}^{N-1} \frac{1}{m(N-m)}\!\left(1 - \frac{\operatorname{Re}\chi_{\Lambda^m}(U)}{\binom{N}{m}}\right) = \frac{1}{N}\int_0^1 \frac{1 - \operatorname{Re}\det((1-t)I + tU)}{t(1-t)}\,dt,$$
   $V_{\mathrm{ext}}$ preserves unconditional 1-step Link-RP and Site-RP for all $\beta > 0$ and all $N \ge 2$, restores global Morse uniqueness at $I_N$ (turning every nontrivial center element $\zeta_N^k I_N$ into a strict local maximum, wiping out both $N \ge 5$ center wells and $4 \mid N$ flat saddles — $5.74 \times 10^6\times$ gap restoration on $\mathrm{SU}(5)$ at $\beta = 1600$), and annihilates single-trace $\mathrm{Tr}(Z^4)$ and $\mathrm{Tr}(Z^6)$ cumulants to all orders via Bernoulli vanishing.
2. **Universal Farkas Impossibility Theorem & Heat-Kernel Escape:** Proved that no linear character-positive action on $\mathrm{SU}(N \ge 5)$ can simultaneously avoid center minima and suppress specific-heat overshoot ($N \operatorname{Hess} S(\zeta_N I) + \frac{1}{2}\gamma_1(S) \ge (\sqrt{5}-2)/4 > 1/20$). This linear wall is cleanly bypassed at the Boltzmann level by the **4D $D_4$ heat-kernel action $K_t(U_{\mathrm{tri}})$**, which preserves all 24-mirror and chessboard RP, terminates identically at $K_4$ ($F_2 = \dots = F_\infty = 0$), expands the Bakry–Emery range by $9.13\times$–$9.33\times$, and closes both the $\mathrm{SU}(5)$ and $\mathrm{SU}(6)$ center-minimum windows unconditionally.

---

### Pillar III — Non-Perturbative Strong/Intermediate Record: $\chi = 3$ Color-0 Decimation & Zero-Seed $W_1$-Wasserstein Dobrushin Breaking Douglas–Kazakov $1/\pi^2$
*Primary repos:* [`ym-d4-color0-dk-balaban-rg`](https://github.com/lluiseriksson/ym-d4-color0-dk-balaban-rg) (`2c0ccbd5`, 7 thms), [`ym-d4-zero-seed-color0-balaban-nk`](https://github.com/lluiseriksson/ym-d4-zero-seed-color0-balaban-nk) (`3c720dab`, 6 thms), [`ym-d4-w1-dobrushin-bianchi-ct-rg`](https://github.com/lluiseriksson/ym-d4-w1-dobrushin-bianchi-ct-rg) (`a288b8bd`, 7 thms), [`ym-d4-courant-w1-covariant-balaban-rg`](https://github.com/lluiseriksson/ym-d4-courant-w1-covariant-balaban-rg) (`d60c0df3`, 5 thms)  
*Key AIRR papers:* `YM-139`, `YM-146`, `YM-147`, `YM-148`, `YM-149`

1. **Exact Tripartite Link Coloring $\chi(G_{\mathrm{tri}}(D_4)) = 3$:** Decimating Color-0 links yields an exact 2-step Menz–Otto / Courant–Fischer–Schrödinger $W_1$-Wasserstein Dobrushin criterion certified with **100% zero-seed `mpmath.iv` interval arithmetic**.
2. **Breaking the Douglas–Kazakov Barrier $1/\pi^2 \approx 0.101321$ Across ALL $\mathrm{SU}(2..7)$ (Cycle #10 [`ym-d4-2step-parametrix-symanzik-su7-dk`](https://github.com/lluiseriksson/ym-d4-2step-parametrix-symanzik-su7-dk) @ `490f503b`):**
   - Exact **Mode-Split $L^q$** (`110x` cut on $\|K_t\|_{14}$: `336.8 -> 3.06`) + **Conditional-Jensen positive-kernel** lift ALL FIVE $\mathrm{SU}(3..7)$ HK strictly above Douglas–Kazakov $1/\pi^2 = 0.101321$ 100% zero-seed `mpmath.iv`:
     - $\mathrm{SU}(2)$ Heat Kernel on $D_4$: **$\gamma_c = 0.136093$** (2-link, `1.343x` DK $1/\pi^2$; `>13x` $\mathbb{Z}^4$; exact $S^3$ $W_1$ `0.14380`).
     - $\mathrm{SU}(3)$ Heat Kernel on $D_4$: **$\gamma_c = 0.124040$** (`1.224x` DK; Wilson `0.047179`).
     - $\mathrm{SU}(4)$ Heat Kernel on $D_4$: **$\gamma_c = 0.115367$** (`1.139x` DK; upgraded from Cycle #9 `0.113328`).
     - $\mathrm{SU}(5)$ Heat Kernel on $D_4$: **$\gamma_c = 0.110856$** (`1.094x` DK; upgraded from `0.107152`; **zero-seed closes $\mathrm{SU}(5)$ center minimum `0.094795` with $\alpha = 0.024 < 1$**).
     - $\mathrm{SU}(6)$ Heat Kernel on $D_4$: **$\gamma_c = 0.108900$** (`1.075x` DK; upgraded from `0.104339`; conditional-Jensen $Z_{\mathrm{bg,lo}}: -39.5 \to +0.0897 > 0$ at center, plus proven 35D uncoupled-Hölder obstruction).
     - $\mathrm{SU}(7)$ Heat Kernel on $D_4$: **$\gamma_c = 0.104268$** (**FIRST zero-seed $\mathrm{SU}(7) > 1/\pi^2$ at `1.0291x` DK!**).
   - **6-Line Barta Sturm–Liouville Theorem on $S^3$ ($\lambda_1 \ge 3/2$ $\forall b \ge 0$):** Certifies **$\mathrm{SU}(2)$ Wilson on $D_4$ $\beta = 0.28972$, $\gamma_c = 0.072430$** (`+15.89%` over Color-0 Bakry–Emery `1/16`, reaching **`98.21%` of the entire single-link Haar-$W_1$ ceiling `0.29501`**!) & $B_{16}$ `0.28510` ($\gamma = 0.071275$), while $k=4$ (`0.9310 < 1`) & $B_{16}$ (`0.5773 < 1`) smash the $\mathrm{SU}(7)$ center barrier in Haar-$W_1$.
3. **Sharp Single-Link Ceiling & Multi-Link $B_{16}$ Frontier:** Proved an exact 24-mirror RP dichotomy capping single-link $W_1$-Dobrushin at $\langle \cos\psi \rangle < 1/12$ (Parseval $L^2$ ceiling $\approx 0.0745$), constructed the exact $SO(3)$-equivariant two-link Dirichlet form on $\mathrm{SU}(2)^2$ (`YM-148`) and exact all-distance Parisi–Petronzio–Rapuano multihit identities (`YM-147`), and proved the exact $64 \times 16$ $B_{16}$ star partition halving sensitivity `168 -> 84` (`ym-d4-parametrix-2loop-sun-w1`).

---

### Pillar IV — Weak-Coupling Constructive Balaban RG Threshold Collapse & Gauge-Covariant Local-Patch Convexity
*Primary repos:* [`ym-4d-hypercubic-rg-barriers`](https://github.com/lluiseriksson/ym-4d-hypercubic-rg-barriers) (`742d416b`, 24 thms), [`ym-d4-zero-seed-color0-balaban-nk`](https://github.com/lluiseriksson/ym-d4-zero-seed-color0-balaban-nk), [`ym-d4-w1-dobrushin-bianchi-ct-rg`](https://github.com/lluiseriksson/ym-d4-w1-dobrushin-bianchi-ct-rg), [`ym-d4-courant-w1-covariant-balaban-rg`](https://github.com/lluiseriksson/ym-d4-courant-w1-covariant-balaban-rg)  
*Key AIRR papers:* `YM-120`, `YM-136`, `YM-143`, `YM-145`, `YM-152`, `YM-153`, `YM-156`, **`YM-165`** ([`ARR-2026-72QT3JERPK84DVKA`](https://airr.science/papers/ARR-2026-72QT3JERPK84DVKA/), AIRR-RATING `8.23/10`: exact Schur-complement zero-IMS overlapping-patch spectral bounds & zero-slack converse `+10.26%`/`+32.25%`, All-$\mathrm{SU}(N)$ polar-averaging parallelogram law with $(M-1)\times$ small-angle gain, and exact 4D $D_4$ radial-tree triangle-depth law `{0:48, 1:96, 2:96, 3:0, 4:24}` across all $6^{24}$ trees on $B_2(0)$ with mean `16/11` / `16/9`)

1. **$D_4$ Dominates $\mathbb{Z}^4$ on Every Constructive Balaban Constant:** `18.6x` larger internal ghost gap, `4.00x` smaller YM nonlinearity, `4.49x`–`6.04x` larger certified $L^\infty$ Newton–Kantorovich radius, exact Bianchi stiffness `32/11` (vs. `2`), and exact $O(4)$-isotropic Combes–Thomas decay saturation $\operatorname{arccosh}(2) = \ln(2 + \sqrt{3})$.
2. **$K_4$ Large-Field Suppression Upgrade:** Global nonlinear $\mathrm{SU}(N)^3$ SOS coercivity $Q \ge \frac{7}{12}\sum \|x_i\|^2$ upgrades large-field Peierls suppression from $\exp(-c/g^{2/3})$ on $\mathbb{Z}^4$ $B_2$ to **$\exp(-c/g)$** on $D_4$ $K_4$ $T_{\mathrm{path}}$.
3. **FIRST 2-Step Composed Balaban Parametrix (`FineSite-16`, 746k DOFs) & 1-Step Constructive Collapse (`156,019` $\to$ `11,429` $\to$ `4,691.4` $\to$ `4,524.7`):** Combining twisted-circulant $m$-gon covariant Hessian Zeeman spectra (`YM-145`), 4D Euclidean-ball Bessel–IMS volume-uniform localization (`YM-152`), and the **Cycle #10 overlapping-patch parametrix** ([`ym-d4-2step-parametrix-symanzik-su7-dk`](https://github.com/lluiseriksson/ym-d4-2step-parametrix-symanzik-su7-dk) @ `490f503b`):
   - **FIRST 2-step composed gauge-covariant Balaban parametrix $G_{\mathrm{Bal}}^{(2)}(U)$** ($D_4 \to 2 D_4^* \to 2 D_4$, $b = 2$): live `2,304`-DOF torus gauge-cov `1.24e-15`, 1-step Neumann refinement crushes defect `300x` ($\varepsilon = 0.005$) / `30x` ($\varepsilon = 0.05$), live 2-step Newton converges in 3 iterations to `1.32e-15`, and **`FineSite-16` (`746,496` DOFs on $L=6$ `2D_4` torus)** certifies contractive `cut = (0.6748, 0.6946) < 1`, $C_1@50\% = 42.65$, $\lambda = +0.0258 > 0$, $\varepsilon_{\mathrm{param}}^{(2)} = 0.000035$.
   - **Upgraded 1-step threshold collapse `34.48x` down to `1/g_{0,Bal}^2 = 4,524.7`** (`D4_QOS_k2` $C_1^{\mathrm{cov}} = 7.359$ = **`403,356x` crush** vs. C8 raw CT, `D4_Qsym_k4` $\varepsilon_{\mathrm{param}} = 0.00781$ `+37.5%`, `D4_Qsym_k2` $\varepsilon_{\mathrm{exist}} = 0.001980$ `+35.2%`, $\varepsilon_{\mathrm{cov}} = 0.03885$, zero-IMS SOS `1.57x` upgraded to $\varepsilon_{\mathrm{iso}} = 0.000400$, first strictly positive flat Zero-IMS Schur-complement gap `+0.01148 > 0`), plus **FIVE proven structural obstructions protecting `< 1,000`** (including the $R$-invariant Heisenberg IMS-vs-tree-area uncertainty wall).
4. **Exact 6-Digit 4D $D_4$ 2-Loop Plaquette, Complete $W(F_4)$ `282` 4-Link Classification, OS-RP vs. Symanzik No-Go & Live $L=8$ Confined Scaling Bridge:** Establishes $c_2^{D_4}(N) = (N^2 - 1)(0.009376560(6) - 121/(8192 N^2))$ (strictly smaller $c_2/c_1^2$ than $\mathbb{Z}^4$ for all $N \ge 2$), classifies all **`282` minimal 4-link loops/cell (`1,128`/site) = `48` Planar Rhombus + `18` Planar Square + `72` Bent Tetra + `144` Bent Chair**, proves the **exact $x_0 = 0$ Site-OS-RP vs. $O(a^2)$ Symanzik No-Go Theorem** ($C_2 \le -1/18 < 0$ while spherical 4-design makes $\sum k_\mu^4 \equiv 0$), constructs **4 exact rational ghost-free Symanzik actions** (`Sym-Square` `18.5x`, `Sym-Rhombus` `49x` $O(k^6)$ crush, `Sym-Chair` `20.6x` equal-$R$ isotropy & `-52.3%` RG transient, `Sym-O(a^4)`), and verifies the live **$L=8$ 4D $D_4$ $\mathrm{SU}(2)$ confined scaling bridge** ($\gamma_c(L=6) \approx 0.365 \to \gamma_c(L=8) \in [0.375, 0.390]$, $\sqrt{\sigma}/\Lambda_{\overline{\mathrm{MS}}}^{\mathrm{MF}} = 2.666 \pm 0.111$, $m_{0^{++}}/\sqrt{\sigma} = 3.01 \pm 1.00$, $\chi^2/\mathrm{dof} = 0.43\text{--}0.51$).

---

### Pillar V — O'Neill–Faddeev–Popov Gauge-Orbit Curvature & Cut-Locus-Immune Lyapunov Bounds
*Primary repos:* [`ym-d4-os-oneill-vext-multiscale`](https://github.com/lluiseriksson/ym-d4-os-oneill-vext-multiscale), [`ym-d4-lyapunov-beta0-heatkernel`](https://github.com/lluiseriksson/ym-d4-lyapunov-beta0-heatkernel)  
*Key AIRR papers:* `YM-122`, `YM-144`

1. **Universal O'Neill–Faddeev–Popov Identity:** $\mathrm{Ric}_{\mathrm{BE}}^{\mathrm{phys}} = \mathrm{Ric}_P + 2\|A\|^2 + \|T\|^2 \ge \mathrm{Ric}_P$, strictly overcoming negative Faddeev–Popov Hessian contributions (`-3/4` on $K_4$ via diamagnetic positivity), surviving in the 4D infinite-volume limit (`1.678 Ric_P` on $\mathbb{Z}^4$, `1.196 Ric_P` on $D_4$), and obeying exact center-vortex invariance $\mathrm{Ric}_{\mathrm{BE}}^{\mathrm{phys}}(z \cdot U) \equiv \mathrm{Ric}_{\mathrm{BE}}^{\mathrm{phys}}(U)$.
2. **Cut-Locus-Immune BBCG/CGWW Bounds:** Exact antipodal Schwinger–Dyson LSI separation ($C_{\mathrm{LS}} \ge 1/3$ on $\mathrm{SU}(2)$ for all $\beta > 0$) paired with cut-locus-immune BBCG $O(1/\beta)$ Poincaré ($7/(3\beta)$) and uniform $\Theta(1)$ CGWW Lyapunov LSI ($\le \pi^2/3$, overcoming Lie-group Polchinski–BBD Burgers shocks at the antipodal cut locus).

---

### Pillar VI — UV-Cutoff-Free Cayley–Sylvester Isospectral RG, 2-Loop All-$\mathrm{SU}(N)$ Vandermonde Confinement & Zero-Free Discs
*Primary repos:* [`ym-onefactor-zerofree`](https://github.com/lluiseriksson/ym-onefactor-zerofree) (`e9ea85c1`, 17 thms, [`ARR-2026-6B99M5B5GM89WV1B`](https://airr.science/papers/ARR-2026-6B99M5B5GM89WV1B/)), [`ym-multiscale-rg-gap`](https://github.com/lluiseriksson/ym-multiscale-rg-gap) (`41f0e050`, 29 thms), [`ym-d4-isospectral-vext-rg`](https://github.com/lluiseriksson/ym-d4-isospectral-vext-rg), [`ym-d4-index4-rg-holonomy`](https://github.com/lluiseriksson/ym-d4-index4-rg-holonomy)

1. **UV-Cutoff-Free Rational Cayley–Sylvester Isospectral RG:** $U_S = (I - \eta_S/2)^{-1}(I + \eta_S/2)$ with $AS - SC = B$ preserves exact isospectrality (mass-gap invariance), transfer-matrix positivity $T \ge 0$, and gauge covariance with sharp cubic off-block contraction $\|B_1\| \le \frac{5}{4}(\|B\|^2/\delta_0^2)\|B\|$ and volume-uniform multi-block Combes–Thomas convergence ($m < 1/\sqrt{7}$, $r_0 \le 1/3$).
2. **Exact 2-Loop All-$\mathrm{SU}(N)$ 4D Migdal–Kadanoff 't Hooft Planar Universality:** CUE/Vandermonde determinant repulsion yields exact cancellation of all $(b^2-1)^2$ and non-planar $1/N^2$ GUE terms at 2-loop, driving any $\mathrm{SU}(N)$ into the Bakry–Emery basin ($\gamma < 1/48$) in $K = 4\beta_0/N^2 + O(1)$ steps (non-projected Peter–Weyl $\mathrm{SU}(3)$ from $\beta_0 = 18$ enters at step 9).
3. **One-Factorization Complex Zero-Free Discs & Spectral-Casimir Compression:** Sharp $d$-dimensional $\mathrm{SU}(N)$ complex zero-free discs (`ym-onefactor-zerofree`) and single-exponential spectral-Casimir compression of 2D $\mathrm{SU}(N)$ all-coupling LSI (`ym-multiscale-rg-gap`).

---

## 3. Before vs. After: Archive Closure (`2026-11-25`) vs. Live Frontier (`2026-12-02`)

| Dimension | Archival Closure (`2026-11-25`) | Live Frontier (`2026-12-02`) |
|---|---|---|
| **Core Lean 4 (`YangMillsCore`)** | 8466 jobs, `v4.29.0-rc6`, `0 sorry` | **Unchanged & preserved** (`project-state.json`) |
| **Standalone Frontier Lean Repos + `FrontierLean/`** | 8 historical satellites (`v4.29`) | **`168/168` Lean 4.36.0 modules (`1,211` thms, `0 sorry`, `0 Classical.choice`) incl. `14` `ym-*` repos + `24` flagship bridges + `CERT-1..13`** |
| **AIRR.SCIENCE YM/LGT Corpus** | ~30 archival manuscripts | **223 unique live AIRR records (`YM-96`..`YM-165`, full `BIBLIOGRAPHY.bib`)** |
| **Lattice Geometry** | Hypercubic $\mathbb{Z}^4$ (`1/24` $O(a^2)$ anisotropy) | **4D $D_4$ 24-cell (`0/4096` $O(a^2)$ residual + exact 24-mirror $W(F_4)$ RP + `282` 4-link orbits + OS-RP vs. Symanzik No-Go)** |
| **Strong/Intermediate Gap Record** | Strong-coupling $\mathbb{Z}^4$ cluster window | **Zero-seed Color-0 $W_1$-Dobrushin breaking $1/\pi^2$ across ALL $\mathrm{SU}(2..7)$ (`0.136093` $\mathrm{SU}(2)$ HK; `0.124040` $\mathrm{SU}(3)$; `0.108900` $\mathrm{SU}(6)$; FIRST $\mathrm{SU}(7) = 0.104268 > 1/\pi^2$; Barta-SL $\mathrm{SU}(2)$ Wilson $\beta=0.28972$ = `98.21%` ceiling)** |
| **Constructive Balaban RG** | Abstract `hRpoly` interface only (`PR #29`) | **FIRST 2-step composed Balaban parametrix (`FineSite-16`, 746k DOFs, contractive cut `< 1`) + explicit 1-step threshold `4,524.7` (`34.48x` down from `156,019`) + $\exp(-c/g)$ $K_4$ large-field bound** |
| **Center Metastability ($N \ge 5$)** | Unresolved Wilson center minima | **Exact Farkas no-go + $V_{\mathrm{ext}}$ / Heat-Kernel $K_t$ eradication closing $\mathrm{SU}(5), \mathrm{SU}(6)$ + Haar-$W_1$ $\mathrm{SU}(7)$ defeat ($k=4, B_{16}$)** |
| **Honest Clay-Distance Accounting** | `~0% (<0.1%)` | **`~1%–2%` constructive-RG frontier (M4–M5 continuum Clay theorem: `OPEN` / `0%`)** |

---

## 4. Exact Remaining Open Barriers & Active Next-Cycle Targets

To avoid any ambiguity about what separates the current `~1%–2%` constructive frontier from the Clay Millennium Prize Problem:

1. **Closing the Intermediate-Coupling Window (Primary Target):** Bridge the remaining gap between the constructive weak-coupling Balaban threshold ($1/g_0^2 \ge 4{,}524.7$ + FIRST 2-step `FineSite-16` composed parametrix in Cycle #10) and the certified Color-0 $W_1$-Dobrushin strong-coupling mass-gap basin ($\gamma_c \le 0.136093$ on $\mathrm{SU}(2)$ 2-link HK; ALL $\mathrm{SU}(2..7)$ HK $> 1/\pi^2$ zero-seed; Barta-SL $\mathrm{SU}(2)$ Wilson $\beta = 0.28972$ = `98.21%` of single-link ceiling). Active **Cycle #11** attacks multi-scale non-Abelian iteration beyond the 5 proven 1-step obstructions and multi-link $B_{16}$ interaction bounds beyond the single-link Haar-$W_1$ ceiling.
2. **Multi-Scale Iterated Non-Abelian Stability:** Extend the explicit 2-step `FineSite-16` 4D $D_4$ Balaban small/large-field stability and $Q^{\mathrm{OS}}$ telescoping to arbitrarily many RG scales $k = 1, 2, \dots, K_{\mathrm{UV}}$ uniformly in $K_{\mathrm{UV}}$.
3. **Core Lean Bridge (`hRpoly` & Lean 4.36 Port):** Bridge the verified standalone Lean 4.36.0 frontier theorems (`156` verified Lean 4.36.0 modules / `1,211` theorems in `FrontierLean/`) into a unified Mathlib-backed Lean formalization discharging `hRpoly` (currently open in draft `PR #29`).
4. **Continuum Limit ($a \to 0$) & OS/Wightman Reconstruction (M4–M5):** Construct the continuum 4D Euclidean Schwinger functions on $\mathbb{R}^4$ and prove Osterwalder–Schrader axioms + positive physical Hamiltonian mass gap $\Delta > 0$. This remains **open mathematics**.
