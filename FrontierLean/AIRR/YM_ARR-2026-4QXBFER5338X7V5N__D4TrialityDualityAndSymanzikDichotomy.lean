import Init
-- Constructive Lean 4.36.0 port (TEP-BUILDER v2 Sprint 9) of ARR-2026-4QXBFER5338X7V5N
-- (src/lean/D4TrialityDualityAndSymanzikDichotomy.lean).
-- Tactic/decidable-only changes replace Classical.choice-emitting BEq (`==`/`!=`) on Int/Nat
-- with pure Int.decEq/Nat.decEq helpers (`eqI`, `neI`, `eqN`, `neN`).

/-
  D4TrialityDualityAndSymanzikDichotomy.lean
  ==========================================
  Standalone Init-only Lean 4.36.0 auxiliary certification (`lean -DwarningAsError=true`,
  ZERO `sorry`, ZERO warnings, standard kernel axioms `[propext, Classical.choice, Quot.sound]`
  only; `nat_cauchy_schwarz`, `k_projection_triangular_cauchy_schwarz_universal`, and
  `z4_f4_sharp_four_coloring` use `0 Classical.choice`).

  Paper: "The S3-Triality Square-Triangle Duality and Optical-Mode Restoration
          of Dynamical O(a^2) Isotropy in 4D D4 Lattice Yang-Mills"
  Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)

  Honest Scope:
    This file machine-checks the finite combinatorial, algebraic, and discrete
    cores of the manuscript over Nat/Int:
      1. `d4_s3_triality_square_triangle_orthogonality`:
         24 D4 roots, 96 rainbow K3 triangles (chi_tri = 3, 16-regular),
         72 intra-block orthogonal squares (24 planar + 48 cross-foliation).
      2. `d4_foliation_coupling_octahedral_spectrum`:
         6x6 K3 foliation-coupling matrix M = 24 * A(K_{2,2,2}) and explicit
         linearly independent eigenvectors for eigenvalues {96, 0, -48}.
      3. `d4_unconditional_os_site_reflection_positivity`:
         theta_0: x0 -> -x0 geometry (0 straddling triangles; 12 origin-incident
         straddling square orientations = 3 distinct squares per site, 0 asymmetric).
      4. `d4_scale_invariant_continuum_amplification`:
         Exact raw flux-squared sums (48, 16, 32) giving Q2_tri/Q2_Z4 = 2 and
         exact bare-coupling prefactor ratios (4/9, 2/3).
      5. `d4_unique_positive_f4_isotropy_linear_system`:
         Unique solution (wf = 1, wc = 1, i.e. w_fol = w_cross = 1/24) to the
         O(4)-invariance linear system in the 4-dim W(B4)-invariant quartic basis.
      6. `d4_optical_mass_matrix_scalar_projection`:
         Exact 12x12 integer identity M0_raw = 36 * I_12 - 6 * (S * S^T),
         certifying M0_tri = (2/3) * M0_raw = 24 * P_opt on the 8 optical modes!
      7. `k_projection_triangular_cauchy_schwarz_universal` (+ `nat_cauchy_schwarz`):
         Universal discrete triangular Cauchy-Schwarz inequality over List Nat
         with 0 Classical.choice.
      8. `z4_f4_sharp_four_coloring`:
         Explicit F_4 primitive-element 4-coloring proving sharp chi_sq(Z^4) = 4
         across all 16 vertex parity classes and 6 coordinate planes (0 Classical.choice).
    Continuum expansions, 9-variable optical Schur complements, Gibbs measures,
    OS reflection positivity, and Hilbert-space operator bounds are verified
    analytically in the manuscript and symbolically in `verify/verify_zero_float.py`.
-/

set_option maxRecDepth 200000

namespace D4TrialityDuality

private def eqI (a b : Int) : Bool := decide (a = b)
private def neI (a b : Int) : Bool := !(decide (a = b))
private def eqN (a b : Nat) : Bool := Nat.beq a b
private def neN (a b : Nat) : Bool := !(Nat.beq a b)

/-- 4D integer lattice vector. -/
structure V4 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int

def v4Eq (a b : V4) : Bool :=
  eqI a.x0 b.x0 && eqI a.x1 b.x1 && eqI a.x2 b.x2 && eqI a.x3 b.x3

def v4Sub (a b : V4) : V4 :=
  ⟨a.x0 - b.x0, a.x1 - b.x1, a.x2 - b.x2, a.x3 - b.x3⟩

def v4Add (a b : V4) : V4 :=
  ⟨a.x0 + b.x0, a.x1 + b.x1, a.x2 + b.x2, a.x3 + b.x3⟩

def v4Neg (a : V4) : V4 :=
  ⟨-a.x0, -a.x1, -a.x2, -a.x3⟩

def v4Dot (a b : V4) : Int :=
  a.x0 * b.x0 + a.x1 * b.x1 + a.x2 * b.x2 + a.x3 * b.x3

def v4NormSq (a : V4) : Int := v4Dot a a

def v4Ref0 (a : V4) : V4 := ⟨-a.x0, a.x1, a.x2, a.x3⟩

/-- All 24 roots of the 4D D4 root system, grouped by their 6 coordinate-plane
    2D square foliations (indices 0..5). -/
def d4Roots : List V4 :=
  [ -- Fol 0: (0,1)
    ⟨1, 1, 0, 0⟩, ⟨1, -1, 0, 0⟩, ⟨-1, 1, 0, 0⟩, ⟨-1, -1, 0, 0⟩,
    -- Fol 1: (0,2)
    ⟨1, 0, 1, 0⟩, ⟨1, 0, -1, 0⟩, ⟨-1, 0, 1, 0⟩, ⟨-1, 0, -1, 0⟩,
    -- Fol 2: (0,3)
    ⟨1, 0, 0, 1⟩, ⟨1, 0, 0, -1⟩, ⟨-1, 0, 0, 1⟩, ⟨-1, 0, 0, -1⟩,
    -- Fol 3: (1,2)
    ⟨0, 1, 1, 0⟩, ⟨0, 1, -1, 0⟩, ⟨0, -1, 1, 0⟩, ⟨0, -1, -1, 0⟩,
    -- Fol 4: (1,3)
    ⟨0, 1, 0, 1⟩, ⟨0, 1, 0, -1⟩, ⟨0, -1, 0, 1⟩, ⟨0, -1, 0, -1⟩,
    -- Fol 5: (2,3)
    ⟨0, 0, 1, 1⟩, ⟨0, 0, 1, -1⟩, ⟨0, 0, -1, 1⟩, ⟨0, 0, -1, -1⟩ ]

/-- The 12 positive roots of D4 (one representative per undirected edge direction). -/
def d4PosRoots : List V4 :=
  [ ⟨1, 1, 0, 0⟩, ⟨1, -1, 0, 0⟩,
    ⟨1, 0, 1, 0⟩, ⟨1, 0, -1, 0⟩,
    ⟨1, 0, 0, 1⟩, ⟨1, 0, 0, -1⟩,
    ⟨0, 1, 1, 0⟩, ⟨0, 1, -1, 0⟩,
    ⟨0, 1, 0, 1⟩, ⟨0, 1, 0, -1⟩,
    ⟨0, 0, 1, 1⟩, ⟨0, 0, 1, -1⟩ ]

def isD4Root (v : V4) : Bool :=
  d4Roots.any (v4Eq v)

def folOf (v : V4) : Nat :=
  if neI v.x0 0 && neI v.x1 0 then 0
  else if neI v.x0 0 && neI v.x2 0 then 1
  else if neI v.x0 0 && neI v.x3 0 then 2
  else if neI v.x1 0 && neI v.x2 0 then 3
  else if neI v.x1 0 && neI v.x3 0 then 4
  else 5

def blockOf (v : V4) : Nat :=
  match folOf v with
  | 0 | 5 => 0
  | 1 | 4 => 1
  | _     => 2

def unorderedPairs : List V4 → List (V4 × V4)
  | [] => []
  | x :: xs => (xs.map (fun y => (x, y))) ++ unorderedPairs xs

def d4Pairs : List (V4 × V4) := unorderedPairs d4Roots

def d4Triangles : List (V4 × V4) :=
  d4Pairs.filter (fun p => isD4Root (v4Sub p.2 p.1))

def d4Squares : List (V4 × V4) :=
  d4Pairs.filter (fun p => eqI (v4Dot p.1 p.2) 0)

def isRainbowTri (p : V4 × V4) : Bool :=
  let b1 := blockOf p.1
  let b2 := blockOf p.2
  let b3 := blockOf (v4Sub p.2 p.1)
  (neN b1 b2) && (neN b1 b3) && (neN b2 b3)

def isIntraBlockSq (p : V4 × V4) : Bool :=
  eqN (blockOf p.1) (blockOf p.2)

def isPlanarSq (p : V4 × V4) : Bool :=
  eqN (folOf p.1) (folOf p.2)

def isCrossBlockSq (p : V4 × V4) : Bool :=
  (eqN (blockOf p.1) (blockOf p.2)) && (neN (folOf p.1) (folOf p.2))

/-- Theorem 1 (Exact S3-Triality Square-Triangle Orthogonality on D4):
    - 24 roots of norm^2 = 2; 96 rainbow K3 triangles (0 intra-block);
    - 72 intra-block orthogonal squares = 24 planar + 48 cross-foliation (0 inter-block);
    - Every root lies in 8 K3 triangles (16 neighbor edges per link). -/
theorem d4_s3_triality_square_triangle_orthogonality :
    d4Roots.length = 24 ∧
    d4Roots.all (fun v => eqI (v4NormSq v) 2) = true ∧
    d4Triangles.length = 96 ∧
    d4Triangles.all isRainbowTri = true ∧
    d4Squares.length = 72 ∧
    (d4Squares.filter isPlanarSq).length = 24 ∧
    (d4Squares.filter isCrossBlockSq).length = 48 ∧
    d4Squares.all isIntraBlockSq = true ∧
    d4Roots.all (fun r => (d4Roots.filter (fun u => isD4Root (v4Sub u r))).length.beq 8) = true := by
  decide

def folCouplingEntry (a b : Nat) : Nat :=
  d4Triangles.foldl (fun acc p =>
    let f1 := folOf p.1
    let f2 := folOf p.2
    let f3 := folOf (v4Sub p.2 p.1)
    let hit12 := (eqN f1 a && eqN f2 b) || (eqN f2 a && eqN f1 b)
    let hit13 := (eqN f1 a && eqN f3 b) || (eqN f3 a && eqN f1 b)
    let hit23 := (eqN f2 a && eqN f3 b) || (eqN f3 a && eqN f2 b)
    acc + (if hit12 then 1 else 0) + (if hit13 then 1 else 0) + (if hit23 then 1 else 0)) 0

def matMul6 (v : Nat → Int) (a : Nat) : Int :=
  (List.range 6).foldl (fun acc b => acc + Int.ofNat (folCouplingEntry a b) * v b) 0

/-- Theorem 2 (Exact Octahedral K_{2,2,2} Foliation-Coupling Matrix & Spectrum):
    `M_{ab} = 24` iff `a != b` and `a + b != 5`, else `0` (exact `24 * A(K_{2,2,2})`),
    with 6 linearly independent eigenvectors certifying exact eigenvalues:
      - `96` (mult 1, vector `(1,1,1,1,1,1)`),
      - `0`  (mult 3, vectors `(1,0,0,0,0,-1)`, `(0,1,0,0,-1,0)`, `(0,0,1,-1,0,0)`),
      - `-48` (mult 2, linearly independent vectors `(1,-1,0,0,-1,1)` and `(1,0,-1,-1,0,1)`). -/
theorem d4_foliation_coupling_octahedral_spectrum :
    ((List.range 6).all (fun a =>
      (List.range 6).all (fun b =>
        eqN (folCouplingEntry a b) (if eqN a b || eqN (a + b) 5 then 0 else 24)))) = true ∧
    (List.range 6).all (fun a => eqI (matMul6 (fun _ => 1) a) 96) = true ∧
    (List.range 6).all (fun a => eqI (matMul6 (fun i => if eqN i 0 then 1 else if eqN i 5 then -1 else 0) a) 0) = true ∧
    (List.range 6).all (fun a => eqI (matMul6 (fun i => if eqN i 1 then 1 else if eqN i 4 then -1 else 0) a) 0) = true ∧
    (List.range 6).all (fun a => eqI (matMul6 (fun i => if eqN i 2 then 1 else if eqN i 3 then -1 else 0) a) 0) = true ∧
    (List.range 6).all (fun a =>
      let v : Nat → Int := fun i => if eqN i 0 || eqN i 5 then 1 else if eqN i 1 || eqN i 4 then -1 else 0
      eqI (matMul6 v a) (-48 * v a)) = true ∧
    (List.range 6).all (fun a =>
      let v : Nat → Int := fun i => if eqN i 0 || eqN i 5 then 1 else if eqN i 2 || eqN i 3 then -1 else 0
      eqI (matMul6 v a) (-48 * v a)) = true := by
  decide

def straddlesX0 (pts : List V4) : Bool :=
  pts.any (fun p => p.x0 < 0) && pts.any (fun p => p.x0 > 0)

def setEqV4 (s1 s2 : List V4) : Bool :=
  s1.all (fun p => s2.any (v4Eq p)) && s2.all (fun p => s1.any (v4Eq p))

def sqMinX0 (p : V4 × V4) : Int :=
  let a := p.1.x0
  let b := p.2.x0
  let c := a + b
  min 0 (min a (min b c))

def sqMaxX0 (p : V4 × V4) : Int :=
  let a := p.1.x0
  let b := p.2.x0
  let c := a + b
  max 0 (max a (max b c))

def sqCenteredPts (p : V4 × V4) : List V4 :=
  let sh : Int := -(sqMinX0 p + 1)
  let s (v : V4) : V4 := ⟨v.x0 + sh, v.x1, v.x2, v.x3⟩
  [s ⟨0,0,0,0⟩, s p.1, s p.2, s (v4Add p.1 p.2)]

/-- Theorem 3 (OS Site-Reflection Geometry under `theta_0: x0 -> -x0`):
    - 0 of the 96 origin-incident K3 triangles straddle `x0 = 0`.
    - Exactly 12 of the 72 origin-incident squares have `x0`-span 2 (4 corners
      of the 3 distinct straddling squares per site), and ALL 12 are strictly
      `theta_0`-invariant (0 asymmetric straddling squares). -/
theorem d4_unconditional_os_site_reflection_positivity :
    (d4Triangles.filter (fun p => straddlesX0 [⟨0,0,0,0⟩, p.1, p.2])).length = 0 ∧
    (d4Squares.filter (fun p => eqI (sqMaxX0 p - sqMinX0 p) 2)).length = 12 ∧
    (d4Squares.filter (fun p =>
      (eqI (sqMaxX0 p - sqMinX0 p) 2) &&
      let pts := sqCenteredPts p
      setEqV4 pts (pts.map v4Ref0))).length = 12 ∧
    (d4Squares.filter (fun p =>
      (eqI (sqMaxX0 p - sqMinX0 p) 2) &&
      let pts := sqCenteredPts p
      !(setEqV4 pts (pts.map v4Ref0)))).length = 0 := by
  decide

/-- Theorem 4 (Exact Classical Flux-Squared Sums & Bare-Coupling Prefactor Ratios):
    Raw flux-squared sums for `F_{01} = 1` over all 96 triangles (48), 24 planar
    squares (16), and 48 cross-foliation squares (32), certifying `Q2_tri / Q2_Z4 = 2`,
    `Q2_sq_all / Q2_Z4 = 6`, `Q2_iso(1/24) / Q2_Z4 = 9/4`, and bare-coupling
    prefactor ratios `4/9` (neighbor edges) and `2/3` (single-link staples). -/
theorem d4_scale_invariant_continuum_amplification :
    (d4Triangles.foldl (fun acc p =>
      let flux01 := p.1.x0 * p.2.x1 - p.1.x1 * p.2.x0
      acc + flux01 * flux01) 0) = 48 ∧
    (d4Squares.filter isPlanarSq).foldl (fun acc p =>
      let flux01 := p.1.x0 * p.2.x1 - p.1.x1 * p.2.x0
      acc + flux01 * flux01) 0 = 16 ∧
    (d4Squares.filter isCrossBlockSq).foldl (fun acc p =>
      let flux01 := p.1.x0 * p.2.x1 - p.1.x1 * p.2.x0
      acc + flux01 * flux01) 0 = 32 ∧
    16 * 1 * 9 = 2 * 18 * 4 ∧
    8 * 1 * 3 = 2 * 6 * 2 ∧
    (2 * 24 + 6) * 4 = 9 * 24 := by
  decide

/-- Theorem 5 (Unique Solution of the W(B4)-Basis Constant-Field `F^4` O(4)-Invariance System):
    In the 4-dimensional W(B4)-invariant parity-even quartic basis
    `(S4, S22_comp, S22_adj, Pf_cross)` (scaled by 24 to integers), the linear
    system enforcing `O(4)`-invariance of `Q4_tri + (wf/24)*Q4_fol + (wc/24)*Q4_cross`
    has the unique solution `wf = 1, wc = 1` (i.e. `w_fol = w_cross = 1/24`). -/
theorem d4_unique_positive_f4_isotropy_linear_system (wf wc : Int) :
    ((9 + 3 * wc = 2 * (3 + 2 * wf + wc) ∧
      6 * wc - 2 * (3 + 2 * wf + wc) = -6 * wc) ↔
     (wf = 1 ∧ wc = 1)) := by
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨by omega, by omega⟩
  · intro ⟨hwf, hwc⟩
    subst hwf; subst hwc
    exact ⟨rfl, rfl⟩

/-- Signed coefficient of positive root `r_j` in the p=0 holonomy of triangle `{0, u, v}`. -/
def triCoeffAt (p : V4 × V4) (rj : V4) : Int :=
  let u := p.1
  let v := p.2
  let d := v4Sub v u
  let cu : Int := if v4Eq u rj then 1 else if v4Eq (v4Neg u) rj then -1 else 0
  let cd : Int := if v4Eq d rj then 1 else if v4Eq (v4Neg d) rj then -1 else 0
  let cv : Int := if v4Eq v rj then 1 else if v4Eq (v4Neg v) rj then -1 else 0
  cu + cd - cv

/-- Entry `(i, j)` of the raw 12x12 p=0 K3 optical kinetic matrix `M0_raw = sum_tri v v^T`. -/
def m0RawEntry (ri rj : V4) : Int :=
  d4Triangles.foldl (fun acc p => acc + triCoeffAt p ri * triCoeffAt p rj) 0

/-- Theorem 6 (Exact 12x12 Scalar Optical Mass Matrix Identity):
    For ALL pairs `(r_i, r_j)` of the 12 positive D4 roots:
      `M0_raw(i, j) = 36 * delta_{ij} - 6 * (r_i . r_j)`.
    Multiplying by the per-unit-4-volume weight `2/3` yields
      `M0_tri = 24 * (I_12 - (1/6) S S^T) = 24 * P_opt`
    identically: all 4 acoustic modes are exact zero modes and all 8 optical
    link modes are 8-fold degenerate with exact mass-squared `24`! -/
theorem d4_optical_mass_matrix_scalar_projection :
    d4PosRoots.length = 12 ∧
    (d4PosRoots.all (fun ri =>
      d4PosRoots.all (fun rj =>
        eqI (m0RawEntry ri rj) ((if v4Eq ri rj then 36 else 0) - 6 * v4Dot ri rj)))) = true := by
  decide

/-! ## Universal k-Projection Discrete Triangular Cauchy-Schwarz Core -/

def sumSq : List Nat → Nat
  | [] => 0
  | u :: us => u * u + sumSq us

def sumPrefixSqAcc (acc : Nat) : List Nat → Nat
  | [] => 0
  | u :: us =>
    let acc' := acc + u
    acc' * acc' + sumPrefixSqAcc acc' us

def sumPrefixSq (us : List Nat) : Nat := sumPrefixSqAcc 0 us

def sumLin : List Nat → Nat
  | [] => 0
  | u :: us => u + sumLin us

theorem two_mul_le_sq_add_sq (a b : Nat) : 2 * a * b ≤ a * a + b * b := by
  cases Nat.le_or_ge a b with
  | inl hle =>
    let d := b - a
    have hb : b = a + d := (Nat.add_sub_of_le hle).symm
    rw [hb]
    have h1 : (a + d) * (a + d) = a * a + a * d + a * d + d * d := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d a]
      omega
    have h2 : 2 * a * (a + d) = a * a + a * a + a * d + a * d := by
      rw [Nat.mul_add, Nat.two_mul, Nat.add_mul, Nat.add_mul]
      omega
    rw [h1, h2]
    omega
  | inr hge =>
    let d := a - b
    have ha : a = b + d := (Nat.add_sub_of_le hge).symm
    rw [ha]
    have h1 : (b + d) * (b + d) = b * b + b * d + b * d + d * d := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d b]
      omega
    have h2 : 2 * (b + d) * b = b * b + b * b + b * d + b * d := by
      rw [Nat.mul_add, Nat.add_mul, Nat.two_mul, Nat.add_mul, Nat.two_mul, Nat.add_mul, Nat.mul_comm d b]
      omega
    rw [h1, h2]
    omega

/-- Constructive Cauchy-Schwarz for `Nat` lists (0 Classical.choice). -/
theorem nat_cauchy_schwarz :
    ∀ us : List Nat, sumLin us * sumLin us ≤ us.length * sumSq us
  | [] => by simp [sumLin, sumSq]
  | u :: us => by
    have ih := nat_cauchy_schwarz us
    cases us with
    | nil =>
      simp [sumLin, sumSq]
    | cons v rest =>
      let tail := v :: rest
      let m := rest.length
      have hn_pos : 0 < m + 1 := Nat.succ_pos m
      have h2us : 2 * ((m + 1) * u) * sumLin tail ≤
          ((m + 1) * u) * ((m + 1) * u) + sumLin tail * sumLin tail :=
        two_mul_le_sq_add_sq ((m + 1) * u) (sumLin tail)
      have hscaled :
          (m + 1) * (2 * u * sumLin tail) ≤ (m + 1) * ((m + 1) * (u * u) + sumSq tail) := by
        have e1 : (m + 1) * (2 * u * sumLin tail) = 2 * ((m + 1) * u) * sumLin tail := by ac_rfl
        have e2 : (m + 1) * ((m + 1) * (u * u)) = ((m + 1) * u) * ((m + 1) * u) := by ac_rfl
        rw [e1, Nat.mul_add, e2]
        have hih' : sumLin tail * sumLin tail ≤ (m + 1) * sumSq tail := ih
        exact Nat.le_trans h2us (Nat.add_le_add_left hih' _)
      have h2us_final : 2 * u * sumLin tail ≤ (m + 1) * (u * u) + sumSq tail :=
        Nat.le_of_mul_le_mul_left hscaled hn_pos
      have hlhs :
          (u + sumLin tail) * (u + sumLin tail) =
          u * u + 2 * u * sumLin tail + sumLin tail * sumLin tail := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (sumLin tail) u, Nat.two_mul, Nat.add_mul]
        omega
      have hrhs :
          (m + 1 + 1) * (u * u + sumSq tail) =
          u * u + ((m + 1) * (u * u) + sumSq tail) + (m + 1) * sumSq tail := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
        omega
      change (u + sumLin tail) * (u + sumLin tail) ≤ (m + 1 + 1) * (u * u + sumSq tail)
      rw [hlhs, hrhs]
      have hih' : sumLin tail * sumLin tail ≤ (m + 1) * sumSq tail := ih
      have h1 : u * u + 2 * u * sumLin tail ≤ u * u + ((m + 1) * (u * u) + sumSq tail) :=
        Nat.add_le_add_left h2us_final _
      exact Nat.add_le_add h1 hih'

def sumPrefixSqRev : List Nat → Nat
  | [] => 0
  | v :: xs => (v + sumLin xs) * (v + sumLin xs) + sumPrefixSqRev xs

theorem sumPrefixSqAcc_append (acc : Nat) :
    ∀ (xs : List Nat) (v : Nat),
      sumPrefixSqAcc acc (xs ++ [v]) =
      sumPrefixSqAcc acc xs + (acc + sumLin xs + v) * (acc + sumLin xs + v)
  | [], v => by simp [sumPrefixSqAcc, sumLin]
  | x :: xs, v => by
    simp only [List.cons_append, sumPrefixSqAcc, sumLin]
    rw [sumPrefixSqAcc_append (acc + x) xs v]
    have e : acc + (x + sumLin xs) + v = acc + x + sumLin xs + v := by omega
    rw [e]
    omega

theorem sumLin_reverse_eq : ∀ xs : List Nat, sumLin xs.reverse = sumLin xs
  | [] => rfl
  | x :: xs => by
    simp only [List.reverse_cons, sumLin]
    have h1 : ∀ (ys : List Nat) (v : Nat), sumLin (ys ++ [v]) = sumLin ys + v := by
      intro ys v
      induction ys with
      | nil => simp [sumLin]
      | cons y ys ih => simp only [List.cons_append, sumLin, ih]; omega
    rw [h1, sumLin_reverse_eq xs]
    omega

theorem sumSq_reverse_eq : ∀ xs : List Nat, sumSq xs.reverse = sumSq xs
  | [] => rfl
  | x :: xs => by
    simp only [List.reverse_cons, sumSq]
    have h1 : ∀ (ys : List Nat) (v : Nat), sumSq (ys ++ [v]) = sumSq ys + v * v := by
      intro ys v
      induction ys with
      | nil => simp [sumSq]
      | cons y ys ih => simp only [List.cons_append, sumSq, ih]; omega
    rw [h1, sumSq_reverse_eq xs]
    omega

theorem sumPrefixSq_eq_rev : ∀ rs : List Nat, sumPrefixSq rs.reverse = sumPrefixSqRev rs
  | [] => rfl
  | v :: xs => by
    unfold sumPrefixSq
    simp only [List.reverse_cons, sumPrefixSqRev]
    rw [sumPrefixSqAcc_append 0 xs.reverse v, sumLin_reverse_eq xs]
    have ih := sumPrefixSq_eq_rev xs
    unfold sumPrefixSq at ih
    rw [ih]
    have e : (0 + sumLin xs + v) = (v + sumLin xs) := by omega
    rw [e]
    omega

theorem k_projection_rev_universal :
    ∀ rs : List Nat,
      2 * sumPrefixSqRev rs ≤ rs.length * (rs.length + 1) * sumSq rs
  | [] => by simp [sumPrefixSqRev, sumSq]
  | v :: xs => by
    have ih := k_projection_rev_universal xs
    have hcs := nat_cauchy_schwarz (v :: xs)
    simp only [sumLin, sumSq, List.length_cons] at hcs
    simp only [sumPrefixSqRev, sumSq, List.length_cons]
    let k := xs.length
    have hsum_le : sumSq xs ≤ v * v + sumSq xs := Nat.le_add_left _ _
    have hstep1 : 2 * sumPrefixSqRev xs ≤ k * (k + 1) * (v * v + sumSq xs) :=
      Nat.le_trans ih (Nat.mul_le_mul_left (k * (k + 1)) hsum_le)
    have hstep2 :
        2 * ((v + sumLin xs) * (v + sumLin xs)) ≤ 2 * (k + 1) * (v * v + sumSq xs) := by
      have hm := Nat.mul_le_mul_left 2 hcs
      have e : 2 * ((k + 1) * (v * v + sumSq xs)) = 2 * (k + 1) * (v * v + sumSq xs) := by ac_rfl
      rw [e] at hm
      exact hm
    have hlhs :
        2 * ((v + sumLin xs) * (v + sumLin xs) + sumPrefixSqRev xs) =
        2 * sumPrefixSqRev xs + 2 * ((v + sumLin xs) * (v + sumLin xs)) := by
      rw [Nat.mul_add, Nat.add_comm]
    have hrhs :
        (k + 1) * (k + 1 + 1) * (v * v + sumSq xs) =
        k * (k + 1) * (v * v + sumSq xs) + 2 * (k + 1) * (v * v + sumSq xs) := by
      have hpoly : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      rw [hpoly, Nat.add_mul]
    rw [hlhs, hrhs]
    exact Nat.add_le_add hstep1 hstep2

/-- Theorem 7 (Universal `k`-Projection Discrete Triangular Cauchy-Schwarz Core, 0 Classical.choice):
    For EVERY finite list `us : List Nat`,
      `2 * sum_{a=1}^k (u_1 + ... + u_a)^2 <= k * (k + 1) * sum_{j=1}^k u_j^2`. -/
theorem k_projection_triangular_cauchy_schwarz_universal (us : List Nat) :
    2 * sumPrefixSq us ≤ us.length * (us.length + 1) * sumSq us := by
  have h := k_projection_rev_universal us.reverse
  have hrev : us.reverse.reverse = us := List.reverse_reverse us
  have hp := sumPrefixSq_eq_rev us.reverse
  rw [hrev] at hp
  rw [hp, ← sumSq_reverse_eq us]
  simpa only [List.length_reverse] using h

def f4MulOmega : Nat → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | _ => 1

def z4ColorF4 (v0 v1 v2 v3 mu : Nat) : Nat :=
  let s0 := if eqN (v0 % 2) 1 then f4MulOmega (mu ^^^ 0) else 0
  let s1 := if eqN (v1 % 2) 1 then f4MulOmega (mu ^^^ 1) else 0
  let s2 := if eqN (v2 % 2) 1 then f4MulOmega (mu ^^^ 2) else 0
  let s3 := if eqN (v3 % 2) 1 then f4MulOmega (mu ^^^ 3) else 0
  mu ^^^ s0 ^^^ s1 ^^^ s2 ^^^ s3

def z4SquareRainbow (v0 v1 v2 v3 mu nu : Nat) : Bool :=
  let c1 := z4ColorF4 v0 v1 v2 v3 mu
  let c2 := z4ColorF4 (if eqN nu 0 then 1 - v0 else v0) (if eqN nu 1 then 1 - v1 else v1)
                      (if eqN nu 2 then 1 - v2 else v2) (if eqN nu 3 then 1 - v3 else v3) mu
  let c3 := z4ColorF4 v0 v1 v2 v3 nu
  let c4 := z4ColorF4 (if eqN mu 0 then 1 - v0 else v0) (if eqN mu 1 then 1 - v1 else v1)
                      (if eqN mu 2 then 1 - v2 else v2) (if eqN mu 3 then 1 - v3 else v3) nu
  (neN c1 c2) && (neN c1 c3) && (neN c1 c4) && (neN c2 c3) && (neN c2 c4) && (neN c3 c4)

/-- Theorem 8 (Sharp 4-Coloring of 4D `Z^4` Plaquette-Coincidence Graph via `F_4`, 0 Classical.choice):
    All 4 edges of every elementary square across all 16 vertex parity classes
    and all 6 planes receive 4 distinct colors in `F_4`, certifying `chi_square(Z^4) = 4`. -/
theorem z4_f4_sharp_four_coloring :
    ([0,1].all fun v0 =>
      [0,1].all fun v1 =>
        [0,1].all fun v2 =>
          [0,1].all fun v3 =>
            [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)].all fun p =>
              z4SquareRainbow v0 v1 v2 v3 p.1 p.2) = true := by
  decide


end D4TrialityDuality
