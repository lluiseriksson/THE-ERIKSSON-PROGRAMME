-- Vendored pure-Init Lean 4.36.0 (TEP-BUILDER v2 Sprint 8) from ARR-2026-0JC6S3X42S873R91 (papers/2026/12/0J/ARR-2026-0JC6S3X42S873R91/src/lean/GroupBianchi.lean).

/-
  Non-Abelian Group Algebra with Partial Conjugation-Equivariant Fractional Powers:
  Formal proofs of Luscher/AMOST dual interpolation, 2-factor splitting, exact 3-cube
  non-Abelian Bianchi forward/boundary/dual factorizations, and 2-face twisted
  cocycle invariance over an abstract PartialPowGroup whose domain predicate Dom
  models exp(i D) subset SU(N) (instantiable by SU(N) for every N >= 2 without the
  total-power obstruction at central elements such as -I in SU(2)).
  Pure Init. See AuditAxioms.lean for dependency checks.
-/

namespace LuscherFinsler

/-- Abstract (non-Abelian) group G equipped with a conjugation- and inversion-closed
    domain predicate Dom : G -> Prop (modeling exp(i D) subset SU(N)) and a partial
    conjugation-equivariant fractional power map pow : (g : G) -> Dom g -> R -> G
    over an abelian additive exponent group R. -/
structure PartialPowGroup (G : Type u) (R : Type v) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  mul_left_inv : ∀ a : G, mul (inv a) a = one
  mul_right_inv : ∀ a : G, mul a (inv a) = one
  radd : R → R → R
  rneg : R → R
  rzero : R
  rone : R
  radd_assoc : ∀ x y z : R, radd (radd x y) z = radd x (radd y z)
  radd_comm : ∀ x y : R, radd x y = radd y x
  radd_zero : ∀ x : R, radd x rzero = x
  rzero_add : ∀ x : R, radd rzero x = x
  radd_neg : ∀ x : R, radd x (rneg x) = rzero
  rneg_add : ∀ x : R, radd (rneg x) x = rzero
  Dom : G → Prop
  dom_one : Dom one
  dom_inv : ∀ {g : G}, Dom g → Dom (inv g)
  dom_conj : ∀ (c : G) {g : G}, Dom g → Dom (mul (mul c g) (inv c))
  pow : (g : G) → Dom g → R → G
  pow_zero : ∀ (g : G) (hg : Dom g), pow g hg rzero = one
  pow_one : ∀ (g : G) (hg : Dom g), pow g hg rone = g
  pow_add : ∀ (g : G) (hg : Dom g) (x y : R),
    pow g hg (radd x y) = mul (pow g hg x) (pow g hg y)
  pow_inv : ∀ (g : G) (hg : Dom g) (y : R),
    pow (inv g) (dom_inv hg) y = pow g hg (rneg y)
  pow_conj : ∀ (c g : G) (hg : Dom g) (y : R),
    pow (mul (mul c g) (inv c)) (dom_conj c hg) y = mul (mul c (pow g hg y)) (inv c)

section GroupTheorems

variable {G : Type u} {R : Type v} (pg : PartialPowGroup G R)

local infixl:70 " ⋆ " => pg.mul
local prefix:100 "ι" => pg.inv
local notation "e" => pg.one
local infixl:65 " ⊞ " => pg.radd
local prefix:90 "⊖" => pg.rneg
local notation "r0" => pg.rzero
local notation "r1" => pg.rone

theorem inv_unique_right (a b : G) (h : a ⋆ b = e) : b = ι a := by
  have h1 : ι a ⋆ (a ⋆ b) = ι a ⋆ e := congrArg (pg.mul (ι a)) h
  rw [← pg.mul_assoc, pg.mul_left_inv, pg.one_mul, pg.mul_one] at h1
  exact h1

theorem inv_inv (a : G) : ι (ι a) = a := by
  symm
  exact inv_unique_right pg (ι a) a (pg.mul_left_inv a)

theorem mul_inv_rev (a b : G) : ι (a ⋆ b) = ι b ⋆ ι a := by
  symm
  apply inv_unique_right pg (a ⋆ b) (ι b ⋆ ι a)
  rw [pg.mul_assoc, ← pg.mul_assoc b (ι b) (ι a), pg.mul_right_inv, pg.one_mul, pg.mul_right_inv]

theorem pow_dom_irrel (g : G) (h1 h2 : pg.Dom g) (y : R) :
    pg.pow g h1 y = pg.pow g h2 y := rfl

theorem pow_eq_of_eq {a b : G} (h : a = b) (ha : pg.Dom a) (hb : pg.Dom b) (y : R) :
    pg.pow a ha y = pg.pow b hb y := by
  subst h
  rfl

theorem pow_neg_eq_inv_pow (g : G) (hg : pg.Dom g) (y : R) :
    pg.pow g hg (⊖ y) = ι (pg.pow g hg y) := by
  apply inv_unique_right pg (pg.pow g hg y) (pg.pow g hg (⊖ y))
  rw [← pg.pow_add, pg.radd_neg, pg.pow_zero]

theorem pow_inv_eq_inv_pow (g : G) (hg : pg.Dom g) (y : R) :
    pg.pow (ι g) (pg.dom_inv hg) y = ι (pg.pow g hg y) := by
  rw [pg.pow_inv, pow_neg_eq_inv_pow]

theorem pow_one_sub_mul_pow (g : G) (hg : pg.Dom g) (y : R) :
    (pg.pow g hg (r1 ⊞ (⊖ y))) ⋆ (pg.pow g hg y) = g := by
  rw [← pg.pow_add, pg.radd_assoc, pg.rneg_add, pg.radd_zero, pg.pow_one]

theorem pow_mul_pow_one_sub (g : G) (hg : pg.Dom g) (y : R) :
    (pg.pow g hg y) ⋆ (pg.pow g hg (r1 ⊞ (⊖ y))) = g := by
  rw [← pg.pow_add, pg.radd_comm y (r1 ⊞ (⊖ y)), pg.radd_assoc, pg.rneg_add, pg.radd_zero, pg.pow_one]

theorem pow_mul_inv_eq_inv_pow_one_sub (g : G) (hg : pg.Dom g) (y : R) :
    (pg.pow g hg y) ⋆ ι g = ι (pg.pow g hg (r1 ⊞ (⊖ y))) := by
  have h2 : (pg.pow g hg (r1 ⊞ (⊖ y))) ⋆ ((pg.pow g hg y) ⋆ ι g) = e := by
    rw [← pg.mul_assoc, pow_one_sub_mul_pow, pg.mul_right_inv]
  exact inv_unique_right pg (pg.pow g hg (r1 ⊞ (⊖ y))) ((pg.pow g hg y) ⋆ ι g) h2

/-- Helper: Q = U2^{-1} U1^{-1} U4 U3 is conjugate to P^{-1}, hence automatically lies in Dom
    whenever P = U1 U2 U3^{-1} U4^{-1} lies in Dom. -/
theorem dom_luscher_dual_Q (U1 U2 U3 U4 : G)
    (hP : pg.Dom (((U1 ⋆ U2) ⋆ ι U3) ⋆ ι U4)) :
    pg.Dom (((ι U2 ⋆ ι U1) ⋆ U4) ⋆ U3) := by
  have hPinv : ι (((U1 ⋆ U2) ⋆ ι U3) ⋆ ι U4) = U4 ⋆ (U3 ⋆ (ι U2 ⋆ ι U1)) := by
    rw [mul_inv_rev, inv_inv, mul_inv_rev, inv_inv, mul_inv_rev]
  have hQ : (((ι U2 ⋆ ι U1) ⋆ U4) ⋆ U3)
      = (ι (U1 ⋆ U2) ⋆ ι (((U1 ⋆ U2) ⋆ ι U3) ⋆ ι U4)) ⋆ ι (ι (U1 ⋆ U2)) := by
    rw [inv_inv, hPinv, mul_inv_rev]
    simp only [pg.mul_assoc]
    rw [← pg.mul_assoc (ι U1) U1 U2, pg.mul_left_inv, pg.one_mul, pg.mul_left_inv, pg.mul_one]
  rw [hQ]
  exact pg.dom_conj (ι (U1 ⋆ U2)) (pg.dom_inv hP)

/-- Theorem (Exact Luscher/AMOST Dual Interpolation Identity in any PartialPowGroup):
    For U1, U3, P in Dom (with Q automatically in Dom by dom_luscher_dual_Q),
    U1^{-y} (U1 U2 U3^{-1} U4^{-1})^y U4 U3^y
      = U1^{1-y} U2 (U2^{-1} U1^{-1} U4 U3)^{1-y} U3^{-(1-y)}. -/
theorem luscher_dual_rep (U1 U2 U3 U4 : G) (y : R)
    (h1 : pg.Dom U1) (h3 : pg.Dom U3)
    (hP : pg.Dom (((U1 ⋆ U2) ⋆ ι U3) ⋆ ι U4)) :
    let P := ((U1 ⋆ U2) ⋆ ι U3) ⋆ ι U4
    let Q := ((ι U2 ⋆ ι U1) ⋆ U4) ⋆ U3
    let om := r1 ⊞ (⊖ y)
    let hQ : pg.Dom Q := dom_luscher_dual_Q pg U1 U2 U3 U4 hP
    (((pg.pow U1 h1 (⊖ y)) ⋆ (pg.pow P hP y)) ⋆ U4) ⋆ (pg.pow U3 h3 y)
      = (((pg.pow U1 h1 om) ⋆ U2) ⋆ (pg.pow Q hQ om)) ⋆ (pg.pow U3 h3 (⊖ om)) := by
  intro P Q om hQ
  have hPinv : ι P = U4 ⋆ (U3 ⋆ (ι U2 ⋆ ι U1)) := by
    simp only [P]
    rw [mul_inv_rev, inv_inv, mul_inv_rev, inv_inv, mul_inv_rev]
  have hQeq : Q = (ι (U1 ⋆ U2) ⋆ ι P) ⋆ ι (ι (U1 ⋆ U2)) := by
    rw [inv_inv, hPinv, mul_inv_rev]
    simp only [Q, pg.mul_assoc]
    rw [← pg.mul_assoc (ι U1) U1 U2, pg.mul_left_inv, pg.one_mul, pg.mul_left_inv, pg.mul_one]
  have hQpow : pg.pow Q hQ om
      = (ι (U1 ⋆ U2) ⋆ (pg.pow (ι P) (pg.dom_inv hP) om)) ⋆ (U1 ⋆ U2) := by
    rw [pow_eq_of_eq pg hQeq hQ (pg.dom_conj (ι (U1 ⋆ U2)) (pg.dom_inv hP)) om]
    rw [pg.pow_conj (ι (U1 ⋆ U2)) (ι P) (pg.dom_inv hP) om, inv_inv]
  have hU1 : pg.pow U1 h1 om = (pg.pow U1 h1 (⊖ y)) ⋆ U1 := by
    simp only [om]
    rw [pg.radd_comm, pg.pow_add, pg.pow_one]
  have hU3 : pg.pow U3 h3 (⊖ om) = ι U3 ⋆ (pg.pow U3 h3 y) := by
    rw [pow_neg_eq_inv_pow]
    have hcomm : ι U3 ⋆ (pg.pow U3 h3 y) = (pg.pow U3 h3 y) ⋆ ι U3 := by
      have h1a : ι U3 = pg.pow U3 h3 (⊖ r1) := by rw [pow_neg_eq_inv_pow, pg.pow_one]
      rw [h1a, ← pg.pow_add, pg.radd_comm, pg.pow_add]
    have h3a : (pg.pow U3 h3 om) ⋆ (ι U3 ⋆ (pg.pow U3 h3 y)) = e := by
      rw [hcomm, ← pg.mul_assoc, pow_one_sub_mul_pow, pg.mul_right_inv]
    symm
    exact inv_unique_right pg (pg.pow U3 h3 om) (ι U3 ⋆ (pg.pow U3 h3 y)) h3a
  have hPpow : pg.pow (ι P) (pg.dom_inv hP) om = (pg.pow P hP y) ⋆ ι P := by
    rw [pow_inv_eq_inv_pow]
    symm
    exact pow_mul_inv_eq_inv_pow_one_sub pg P hP y
  have hPcancel : ι P ⋆ ((U1 ⋆ U2) ⋆ ι U3) = U4 := by
    rw [hPinv]
    simp only [pg.mul_assoc]
    rw [← pg.mul_assoc (ι U1) U1, pg.mul_left_inv, pg.one_mul,
        ← pg.mul_assoc (ι U2) U2, pg.mul_left_inv, pg.one_mul,
        pg.mul_right_inv, pg.mul_one]
  rw [hQpow, hU1, hU3, hPpow]
  calc
    (((pg.pow U1 h1 (⊖ y)) ⋆ (pg.pow P hP y)) ⋆ U4) ⋆ (pg.pow U3 h3 y)
        = (((pg.pow U1 h1 (⊖ y)) ⋆ (pg.pow P hP y)) ⋆ (ι P ⋆ ((U1 ⋆ U2) ⋆ ι U3))) ⋆ (pg.pow U3 h3 y) := by
          rw [hPcancel]
    _   = (((pg.pow U1 h1 (⊖ y)) ⋆ (((U1 ⋆ U2) ⋆ ι (U1 ⋆ U2)) ⋆ ((pg.pow P hP y) ⋆ ι P))) ⋆ ((U1 ⋆ U2) ⋆ ι U3)) ⋆ (pg.pow U3 h3 y) := by
          rw [pg.mul_right_inv, pg.one_mul]
          simp only [pg.mul_assoc]
    _   = ((((pg.pow U1 h1 (⊖ y)) ⋆ U1) ⋆ U2) ⋆ ((ι (U1 ⋆ U2) ⋆ ((pg.pow P hP y) ⋆ ι P)) ⋆ (U1 ⋆ U2))) ⋆ (ι U3 ⋆ (pg.pow U3 h3 y)) := by
          simp only [pg.mul_assoc]

/-- Theorem (Exact 2-Factor Splitting of Luscher Face Interpolator in any PartialPowGroup):
    U1^{-y} P^y U4 U3^y = (U1^{-y} P^y U1^y) (U1^{-y} (U4 U3 U4^{-1})^y) U4. -/
theorem luscher_two_factor_splitting (U1 U3 U4 P : G) (y : R)
    (h1 : pg.Dom U1) (h3 : pg.Dom U3) (hP : pg.Dom P) :
    (((pg.pow U1 h1 (⊖ y)) ⋆ (pg.pow P hP y)) ⋆ U4) ⋆ (pg.pow U3 h3 y)
      = (((pg.pow U1 h1 (⊖ y)) ⋆ (pg.pow P hP y)) ⋆ (pg.pow U1 h1 y))
        ⋆ ((pg.pow U1 h1 (⊖ y)) ⋆ (pg.pow ((U4 ⋆ U3) ⋆ ι U4) (pg.dom_conj U4 h3) y))
        ⋆ U4 := by
  rw [pg.pow_conj]
  simp only [pg.mul_assoc]
  rw [← pg.mul_assoc (pg.pow U1 h1 y) (pg.pow U1 h1 (⊖ y)), pow_neg_eq_inv_pow, pg.mul_right_inv, pg.one_mul,
      pg.mul_left_inv, pg.mul_one]

/-- Theorem (Exact 2-Factor Endpoint Identity):
    For P = U1 U2 U3^{-1} U4^{-1}, U1^{-1} (U4 U3 U4^{-1}) = (U1^{-1} P^{-1} U1) U2 U4^{-1}. -/
theorem luscher_two_factor_endpoint (U1 U2 U3 U4 : G) :
    let P := ((U1 ⋆ U2) ⋆ ι U3) ⋆ ι U4
    ι U1 ⋆ ((U4 ⋆ U3) ⋆ ι U4) = (((ι U1 ⋆ ι P) ⋆ U1) ⋆ U2) ⋆ ι U4 := by
  intro P
  have hPinv : ι P = U4 ⋆ (U3 ⋆ (ι U2 ⋆ ι U1)) := by
    simp only [P]
    rw [mul_inv_rev, inv_inv, mul_inv_rev, inv_inv, mul_inv_rev]
  rw [hPinv]
  simp only [pg.mul_assoc]
  rw [← pg.mul_assoc (ι U1) U1, pg.mul_left_inv, pg.one_mul,
      ← pg.mul_assoc (ι U2) U2, pg.mul_left_inv, pg.one_mul]

/-- Theorem (Exact Non-Abelian 3-Cube Bianchi Forward Factorization in any PartialPowGroup):
    All internal axial-gauge edges cancel identically in f * k * g^{-1} * h^{-1},
    leaving a 5-plaquette product conjugated by u03^{-y}; the conjugated plaquettes
    Pk_hat and Pg_hat lie automatically in Dom via dom_conj. -/
theorem three_cube_bianchi_forward
    (u03 u37 u27 u02 u15 u54 u64 u16 u35 u01 u74 u26 : G) (y : R)
    (h_u03 : pg.Dom u03) (h_u27 : pg.Dom u27) (h_u15 : pg.Dom u15) (h_u64 : pg.Dom u64)
    (h_Pf : pg.Dom (((u03 ⋆ u37) ⋆ ι u27) ⋆ ι u02))
    (h_Pg : pg.Dom (((u15 ⋆ u54) ⋆ ι u64) ⋆ ι u16))
    (h_Ph : pg.Dom (((u03 ⋆ u35) ⋆ ι u15) ⋆ ι u01))
    (h_Pk : pg.Dom (((u27 ⋆ u74) ⋆ ι u64) ⋆ ι u26)) :
    let Pf := ((u03 ⋆ u37) ⋆ ι u27) ⋆ ι u02
    let Pg := ((u15 ⋆ u54) ⋆ ι u64) ⋆ ι u16
    let Ph := ((u03 ⋆ u35) ⋆ ι u15) ⋆ ι u01
    let Pk := ((u27 ⋆ u74) ⋆ ι u64) ⋆ ι u26
    let Pbot := ((u02 ⋆ u26) ⋆ ι u16) ⋆ ι u01
    let Pk_hat := (u02 ⋆ Pk) ⋆ ι u02
    let Pg_hat := (u01 ⋆ Pg) ⋆ ι u01
    let f := (((pg.pow u03 h_u03 (⊖ y)) ⋆ (pg.pow Pf h_Pf y)) ⋆ u02) ⋆ (pg.pow u27 h_u27 y)
    let g := (((pg.pow u15 h_u15 (⊖ y)) ⋆ (pg.pow Pg h_Pg y)) ⋆ u16) ⋆ (pg.pow u64 h_u64 y)
    let h := (((pg.pow u03 h_u03 (⊖ y)) ⋆ (pg.pow Ph h_Ph y)) ⋆ u01) ⋆ (pg.pow u15 h_u15 y)
    let k := (((pg.pow u27 h_u27 (⊖ y)) ⋆ (pg.pow Pk h_Pk y)) ⋆ u26) ⋆ (pg.pow u64 h_u64 y)
    ((f ⋆ k) ⋆ ι g) ⋆ ι h
      = ((pg.pow u03 h_u03 (⊖ y))
          ⋆ (((((pg.pow Pf h_Pf y)
              ⋆ (pg.pow Pk_hat (pg.dom_conj u02 h_Pk) y))
              ⋆ Pbot)
              ⋆ (pg.pow Pg_hat (pg.dom_conj u01 h_Pg) (⊖ y)))
              ⋆ (pg.pow Ph h_Ph (⊖ y))))
          ⋆ (pg.pow u03 h_u03 y) := by
  intro Pf Pg Ph Pk Pbot Pk_hat Pg_hat f g h k
  have hgi : ι g = (pg.pow u64 h_u64 (⊖ y)) ⋆ (ι u16 ⋆ ((pg.pow Pg h_Pg (⊖ y)) ⋆ (pg.pow u15 h_u15 y))) := by
    simp only [g]
    rw [mul_inv_rev, mul_inv_rev, mul_inv_rev,
        ← pow_neg_eq_inv_pow, ← pow_neg_eq_inv_pow,
        pow_neg_eq_inv_pow pg u15 h_u15 y, inv_inv]
  have hhi : ι h = (pg.pow u15 h_u15 (⊖ y)) ⋆ (ι u01 ⋆ ((pg.pow Ph h_Ph (⊖ y)) ⋆ (pg.pow u03 h_u03 y))) := by
    simp only [h]
    rw [mul_inv_rev, mul_inv_rev, mul_inv_rev,
        ← pow_neg_eq_inv_pow, ← pow_neg_eq_inv_pow,
        pow_neg_eq_inv_pow pg u03 h_u03 y, inv_inv]
  have hPk_conj : pg.pow Pk_hat (pg.dom_conj u02 h_Pk) y = (u02 ⋆ (pg.pow Pk h_Pk y)) ⋆ ι u02 :=
    pg.pow_conj u02 Pk h_Pk y
  have hPg_conj : pg.pow Pg_hat (pg.dom_conj u01 h_Pg) (⊖ y) = (u01 ⋆ (pg.pow Pg h_Pg (⊖ y))) ⋆ ι u01 :=
    pg.pow_conj u01 Pg h_Pg (⊖ y)
  rw [hgi, hhi, hPk_conj, hPg_conj]
  simp only [f, k, Pbot]
  simp only [pg.mul_assoc]
  rw [← pg.mul_assoc (pg.pow u27 h_u27 y) (pg.pow u27 h_u27 (⊖ y)),
      pow_neg_eq_inv_pow pg u27 h_u27 y, pg.mul_right_inv, pg.one_mul]
  rw [← pg.mul_assoc (pg.pow u64 h_u64 y) (pg.pow u64 h_u64 (⊖ y)),
      pow_neg_eq_inv_pow pg u64 h_u64 y, pg.mul_right_inv, pg.one_mul]
  rw [← pg.mul_assoc (pg.pow u15 h_u15 y) (pg.pow u15 h_u15 (⊖ y)),
      pow_neg_eq_inv_pow pg u15 h_u15 y, pg.mul_right_inv, pg.one_mul]
  rw [← pg.mul_assoc (ι u02) u02, pg.mul_left_inv, pg.one_mul]
  rw [← pg.mul_assoc (ι u01) u01, pg.mul_left_inv, pg.one_mul]

/-- Theorem (Exact 3-Cube Non-Abelian Bianchi Boundary Identity at y = 1):
    Pf * Pk_hat * Pbot * Pg_hat^{-1} * Ph^{-1} = Ptop_hat. -/
theorem three_cube_bianchi_boundary
    (u03 u37 u27 u02 u15 u54 u64 u16 u35 u01 u74 u26 : G) :
    let Pf := ((u03 ⋆ u37) ⋆ ι u27) ⋆ ι u02
    let Pg := ((u15 ⋆ u54) ⋆ ι u64) ⋆ ι u16
    let Ph := ((u03 ⋆ u35) ⋆ ι u15) ⋆ ι u01
    let Pk := ((u27 ⋆ u74) ⋆ ι u64) ⋆ ι u26
    let Pbot := ((u02 ⋆ u26) ⋆ ι u16) ⋆ ι u01
    let Pk_hat := (u02 ⋆ Pk) ⋆ ι u02
    let Pg_hat := (u01 ⋆ Pg) ⋆ ι u01
    let Ptop_hat := (u03 ⋆ (((u37 ⋆ u74) ⋆ ι u54) ⋆ ι u35)) ⋆ ι u03
    ((((Pf ⋆ Pk_hat) ⋆ Pbot) ⋆ ι Pg_hat) ⋆ ι Ph) = Ptop_hat := by
  intro Pf Pg Ph Pk Pbot Pk_hat Pg_hat Ptop_hat
  have hPg_hat_inv : ι Pg_hat = (u01 ⋆ (u16 ⋆ (u64 ⋆ (ι u54 ⋆ ι u15)))) ⋆ ι u01 := by
    simp only [Pg_hat, Pg]
    rw [mul_inv_rev, inv_inv, mul_inv_rev, mul_inv_rev, mul_inv_rev, mul_inv_rev, inv_inv, inv_inv]
    simp only [pg.mul_assoc]
  have hPh_inv : ι Ph = u01 ⋆ (u15 ⋆ (ι u35 ⋆ ι u03)) := by
    simp only [Ph]
    rw [mul_inv_rev, inv_inv, mul_inv_rev, inv_inv, mul_inv_rev]
  rw [hPg_hat_inv, hPh_inv]
  simp only [Pf, Pk_hat, Pk, Pbot, Ptop_hat]
  simp only [pg.mul_assoc]
  rw [← pg.mul_assoc (ι u02) u02, pg.mul_left_inv, pg.one_mul,
      ← pg.mul_assoc (ι u27) u27, pg.mul_left_inv, pg.one_mul,
      ← pg.mul_assoc (ι u02) u02, pg.mul_left_inv, pg.one_mul,
      ← pg.mul_assoc (ι u26) u26, pg.mul_left_inv, pg.one_mul,
      ← pg.mul_assoc (ι u01) u01, pg.mul_left_inv, pg.one_mul,
      ← pg.mul_assoc (ι u16) u16, pg.mul_left_inv, pg.one_mul,
      ← pg.mul_assoc (ι u64) u64, pg.mul_left_inv, pg.one_mul,
      ← pg.mul_assoc (ι u01) u01, pg.mul_left_inv, pg.one_mul]
  rw [← pg.mul_assoc (ι u15) u15, pg.mul_left_inv, pg.one_mul]

/-- Theorem (Exact Complementary (1-y) 3-Cube Bianchi Dual Factorization in any PartialPowGroup): -/
theorem three_cube_bianchi_dual
    (Pf Pk_hat Pbot Pg_hat Ph Ptop_hat : G) (y : R)
    (h_Pf : pg.Dom Pf) (h_Pk : pg.Dom Pk_hat) (h_Pg : pg.Dom Pg_hat) (h_Ph : pg.Dom Ph)
    (hB : ((((Pf ⋆ Pk_hat) ⋆ Pbot) ⋆ ι Pg_hat) ⋆ ι Ph) = Ptop_hat) :
    let om := r1 ⊞ (⊖ y)
    ((((pg.pow Pf h_Pf y) ⋆ (pg.pow Pk_hat h_Pk y)) ⋆ Pbot)
        ⋆ (pg.pow Pg_hat h_Pg (⊖ y))) ⋆ (pg.pow Ph h_Ph (⊖ y))
      = ((((pg.pow Pf h_Pf y) ⋆ (pg.pow Pk_hat h_Pk (⊖ om))) ⋆ (pg.pow Pf h_Pf (⊖ y)))
          ⋆ (pg.pow Pf h_Pf (⊖ om)))
          ⋆ Ptop_hat
          ⋆ (pg.pow Ph h_Ph om)
          ⋆ (((pg.pow Ph h_Ph y) ⋆ (pg.pow Pg_hat h_Pg om)) ⋆ (pg.pow Ph h_Ph (⊖ y))) := by
  intro om
  rw [← hB]
  have h_neg_add : (⊖ y) ⊞ (⊖ om) = ⊖ r1 := by
    have hsum : y ⊞ om = r1 := by
      simp only [om]
      rw [pg.radd_comm, pg.radd_assoc, pg.rneg_add, pg.radd_zero]
    have h0 : r1 ⊞ ((⊖ y) ⊞ (⊖ om)) = r0 := by
      rw [← hsum]
      calc (y ⊞ om) ⊞ ((⊖ y) ⊞ (⊖ om))
          = (y ⊞ (⊖ y)) ⊞ (om ⊞ (⊖ om)) := by
            rw [pg.radd_assoc, ← pg.radd_assoc om (⊖ y) (⊖ om),
                pg.radd_comm om (⊖ y), pg.radd_assoc (⊖ y) om (⊖ om), ← pg.radd_assoc]
      _   = r0 ⊞ r0 := by rw [pg.radd_neg, pg.radd_neg]
      _   = r0 := pg.radd_zero r0
    calc (⊖ y) ⊞ (⊖ om)
        = (⊖ r1) ⊞ (r1 ⊞ ((⊖ y) ⊞ (⊖ om))) := by
          rw [← pg.radd_assoc, pg.rneg_add, pg.rzero_add]
    _   = (⊖ r1) ⊞ r0 := by rw [h0]
    _   = ⊖ r1 := pg.radd_zero (⊖ r1)
  have hPf_cancel : ((pg.pow Pf h_Pf (⊖ y)) ⋆ (pg.pow Pf h_Pf (⊖ om))) ⋆ Pf = e := by
    rw [← pg.pow_add, h_neg_add, pow_neg_eq_inv_pow, pg.pow_one, pg.mul_left_inv]
  have hPk_cancel : (pg.pow Pk_hat h_Pk (⊖ om)) ⋆ Pk_hat = pg.pow Pk_hat h_Pk y := by
    rw [pow_neg_eq_inv_pow]
    conv => lhs; rhs; rw [← pow_one_sub_mul_pow pg Pk_hat h_Pk y]
    rw [← pg.mul_assoc, pg.mul_left_inv, pg.one_mul]
  have hPh_cancel : ι Ph ⋆ ((pg.pow Ph h_Ph om) ⋆ (pg.pow Ph h_Ph y)) = e := by
    rw [pow_one_sub_mul_pow, pg.mul_left_inv]
  have hPg_cancel : ι Pg_hat ⋆ (pg.pow Pg_hat h_Pg om) = pg.pow Pg_hat h_Pg (⊖ y) := by
    conv => lhs; lhs; rw [← pow_one_sub_mul_pow pg Pg_hat h_Pg y]
    rw [mul_inv_rev, pg.mul_assoc, pg.mul_left_inv, pg.mul_one, ← pow_neg_eq_inv_pow]
  symm
  calc ((((pg.pow Pf h_Pf y) ⋆ (pg.pow Pk_hat h_Pk (⊖ om))) ⋆ (pg.pow Pf h_Pf (⊖ y)))
          ⋆ (pg.pow Pf h_Pf (⊖ om)))
          ⋆ ((((Pf ⋆ Pk_hat) ⋆ Pbot) ⋆ ι Pg_hat) ⋆ ι Ph)
          ⋆ (pg.pow Ph h_Ph om)
          ⋆ (((pg.pow Ph h_Ph y) ⋆ (pg.pow Pg_hat h_Pg om)) ⋆ (pg.pow Ph h_Ph (⊖ y)))
      = ((pg.pow Pf h_Pf y) ⋆ ((pg.pow Pk_hat h_Pk (⊖ om))
          ⋆ ((((pg.pow Pf h_Pf (⊖ y)) ⋆ (pg.pow Pf h_Pf (⊖ om))) ⋆ Pf) ⋆ Pk_hat)))
          ⋆ (Pbot ⋆ (ι Pg_hat ⋆ ((ι Ph ⋆ ((pg.pow Ph h_Ph om) ⋆ (pg.pow Ph h_Ph y)))
              ⋆ ((pg.pow Pg_hat h_Pg om) ⋆ (pg.pow Ph h_Ph (⊖ y)))))) := by
        simp only [pg.mul_assoc]
  _   = ((pg.pow Pf h_Pf y) ⋆ ((pg.pow Pk_hat h_Pk (⊖ om)) ⋆ Pk_hat))
          ⋆ (Pbot ⋆ ((ι Pg_hat ⋆ (pg.pow Pg_hat h_Pg om)) ⋆ (pg.pow Ph h_Ph (⊖ y)))) := by
        rw [hPf_cancel, pg.one_mul, hPh_cancel, pg.one_mul]
        simp only [pg.mul_assoc]
  _   = ((((pg.pow Pf h_Pf y) ⋆ (pg.pow Pk_hat h_Pk y)) ⋆ Pbot)
          ⋆ (pg.pow Pg_hat h_Pg (⊖ y))) ⋆ (pg.pow Ph h_Ph (⊖ y)) := by
        rw [hPk_cancel, hPg_cancel]
        simp only [pg.mul_assoc]

/-- Theorem (Exact 2-Face Twisted Cocycle Algebra):
    Given the corner twisted cocycle identity with central twist z, conjugation by
    the 2-face boundary interpolators preserves z identically at every interior point. -/
theorem luscher_twisted_cocycle_reduction
    (P0 P1 P2 P12 v_n_mu v_n_nu v_n_nu_mu v_n_mu_nu z : G)
    (h_central : ∀ g : G, g ⋆ z = z ⋆ g)
    (h_corner : ((v_n_nu_mu ⋆ v_n_nu) ⋆ ι v_n_mu) ⋆ ι v_n_mu_nu = z) :
    let tv_n_mu := (ι P1 ⋆ v_n_mu) ⋆ P0
    let tv_n_nu := (ι P2 ⋆ v_n_nu) ⋆ P0
    let tv_n_nu_mu := (ι P12 ⋆ v_n_nu_mu) ⋆ P2
    let tv_n_mu_nu := (ι P12 ⋆ v_n_mu_nu) ⋆ P1
    ((tv_n_nu_mu ⋆ tv_n_nu) ⋆ ι tv_n_mu) ⋆ ι tv_n_mu_nu = z := by
  intro tv_n_mu tv_n_nu tv_n_nu_mu tv_n_mu_nu
  have hinv_mu : ι tv_n_mu = (ι P0 ⋆ ι v_n_mu) ⋆ P1 := by
    simp only [tv_n_mu]
    rw [mul_inv_rev, mul_inv_rev, inv_inv, pg.mul_assoc]
  have hinv_mu_nu : ι tv_n_mu_nu = (ι P1 ⋆ ι v_n_mu_nu) ⋆ P12 := by
    simp only [tv_n_mu_nu]
    rw [mul_inv_rev, mul_inv_rev, inv_inv, pg.mul_assoc]
  rw [hinv_mu, hinv_mu_nu]
  simp only [tv_n_nu_mu, tv_n_nu]
  calc
    ((((ι P12 ⋆ v_n_nu_mu) ⋆ P2) ⋆ ((ι P2 ⋆ v_n_nu) ⋆ P0)) ⋆ ((ι P0 ⋆ ι v_n_mu) ⋆ P1)) ⋆ ((ι P1 ⋆ ι v_n_mu_nu) ⋆ P12)
        = (ι P12 ⋆ (v_n_nu_mu ⋆ ((P2 ⋆ ι P2) ⋆ (v_n_nu ⋆ ((P0 ⋆ ι P0) ⋆ (ι v_n_mu ⋆ ((P1 ⋆ ι P1) ⋆ ι v_n_mu_nu))))))) ⋆ P12 := by
          simp only [pg.mul_assoc]
    _   = (ι P12 ⋆ (((v_n_nu_mu ⋆ v_n_nu) ⋆ ι v_n_mu) ⋆ ι v_n_mu_nu)) ⋆ P12 := by
          rw [pg.mul_right_inv, pg.one_mul, pg.mul_right_inv, pg.one_mul, pg.mul_right_inv, pg.one_mul]
          simp only [pg.mul_assoc]
    _   = (ι P12 ⋆ z) ⋆ P12 := by rw [h_corner]
    _   = (z ⋆ ι P12) ⋆ P12 := by rw [h_central (ι P12)]
    _   = z := by rw [pg.mul_assoc, pg.mul_left_inv, pg.mul_one]

end GroupTheorems

/-- Non-vacuity witness: Z2 (Bool under xor) admits a PartialPowGroup with strictly
    proper domain Dom := fun b => b = false (modeling exclusion of the central
    element -I from exp(i D) in SU(2)), avoiding the total-power obstruction. -/
def z2ProperDomainModel : PartialPowGroup Bool Int where
  mul := xor
  one := false
  inv := id
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_one := by intro a; cases a <;> rfl
  mul_left_inv := by intro a; cases a <;> rfl
  mul_right_inv := by intro a; cases a <;> rfl
  radd := Int.add
  rneg := Int.neg
  rzero := 0
  rone := 1
  radd_assoc := Int.add_assoc
  radd_comm := Int.add_comm
  radd_zero := Int.add_zero
  rzero_add := Int.zero_add
  radd_neg := Int.add_right_neg
  rneg_add := Int.add_left_neg
  Dom := fun b => b = false
  dom_one := rfl
  dom_inv := by intro g hg; exact hg
  dom_conj := by intro c g hg; subst hg; cases c <;> rfl
  pow := fun _ _ _ => false
  pow_zero := by intro g hg; rfl
  pow_one := by intro g hg; exact hg.symm
  pow_add := by intro g hg x y; rfl
  pow_inv := by intro g hg y; rfl
  pow_conj := by intro c g hg y; cases c <;> rfl

theorem z2_model_has_excluded_element : ∃ g : Bool, ¬ z2ProperDomainModel.Dom g :=
  ⟨true, fun h => Bool.noConfusion h⟩

end LuscherFinsler
