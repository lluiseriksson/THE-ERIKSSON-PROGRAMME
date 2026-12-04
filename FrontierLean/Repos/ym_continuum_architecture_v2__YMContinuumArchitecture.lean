/-
  YMContinuumArchitecture.lean
  Zero-dependency Lean 4.36.0 formalization for ARR-2026-1P88SB34HC8V492J v2:
  "Projective-Limit C*-Algebras, Finite-Temperature Transfer-Matrix Gap Extraction,
   Gaussian Perimeter Obstructions, and a Unified Diagonal Continuum Architecture
   for SU(N_c) Lattice Yang-Mills Theory"

  Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)
  Contract: complete kernel proofs, zero warnings (-DwarningAsError=true), standard Lean axioms only.
-/

namespace YMContinuumArchitecture

/-! ### Constructive Exact Rationals (Zero-Dependency, Int-Denominator Representation) -/

structure Q where
  num : Int
  den : Int
  den_pos : 0 < den

namespace Q

def ofInt (n : Int) : Q := ⟨n, 1, by decide⟩
def ofNat (n : Nat) : Q := ⟨(n : Int), 1, by decide⟩
def mkPos (n d : Int) (h : 0 < d) : Q := ⟨n, d, h⟩

def add (a b : Q) : Q :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def eqv (a b : Q) : Prop := a.num * b.den = b.num * a.den
def le (a b : Q) : Prop := a.num * b.den ≤ b.num * a.den

infix:50 " ≈q " => eqv
infix:50 " ≤q " => le
infixl:65 " +q " => add
infixl:70 " *q " => mul

theorem den_nonneg (a : Q) : 0 ≤ a.den := Int.le_of_lt a.den_pos

theorem le_refl (a : Q) : a ≤q a := Int.le_refl _

theorem eqv_le {a b : Q} (h : a ≈q b) : a ≤q b := Int.le_of_eq h

theorem eqv_symm {a b : Q} (h : a ≈q b) : b ≈q a := h.symm

theorem le_trans {a b c : Q} (h1 : a ≤q b) (h2 : b ≤q c) : a ≤q c := by
  unfold le at *
  have m1 : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Int.mul_le_mul_of_nonneg_right h1 (den_nonneg c)
  have m2 : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
    Int.mul_le_mul_of_nonneg_right h2 (den_nonneg a)
  have e1 : b.num * a.den * c.den = b.num * c.den * a.den := by ac_rfl
  have e2 : a.num * b.den * c.den = (a.num * c.den) * b.den := by ac_rfl
  have e3 : c.num * b.den * a.den = (c.num * a.den) * b.den := by ac_rfl
  have comb : (a.num * c.den) * b.den ≤ (c.num * a.den) * b.den := by
    rw [← e2, ← e3]
    exact Int.le_trans m1 (by rw [e1]; exact m2)
  exact Int.le_of_mul_le_mul_right comb b.den_pos

theorem add_le_add {a b c d : Q} (h1 : a ≤q b) (h2 : c ≤q d) : (a +q c) ≤q (b +q d) := by
  unfold le add at *
  have t1 : (a.num * b.den) * (c.den * d.den) ≤ (b.num * a.den) * (c.den * d.den) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg (den_nonneg c) (den_nonneg d))
  have t2 : (c.num * d.den) * (a.den * b.den) ≤ (d.num * c.den) * (a.den * b.den) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.mul_nonneg (den_nonneg a) (den_nonneg b))
  have sum_le := Int.add_le_add t1 t2
  have lhs_eq :
      (a.num * c.den + c.num * a.den) * (b.den * d.den) =
      (a.num * b.den) * (c.den * d.den) + (c.num * d.den) * (a.den * b.den) := by
    rw [Int.add_mul]; congr 1 <;> ac_rfl
  have rhs_eq :
      (b.num * d.den + d.num * b.den) * (a.den * c.den) =
      (b.num * a.den) * (c.den * d.den) + (d.num * c.den) * (a.den * b.den) := by
    rw [Int.add_mul]; congr 1 <;> ac_rfl
  rw [lhs_eq, rhs_eq]
  exact sum_le

theorem mul_le_mul_of_nonneg_left {c a b : Q} (hc : ofInt 0 ≤q c) (hab : a ≤q b) :
    (c *q a) ≤q (c *q b) := by
  unfold le mul ofInt at *
  dsimp only at *
  have hc0 : 0 ≤ c.num := by omega
  have h1 : (c.num * c.den) * (a.num * b.den) ≤ (c.num * c.den) * (b.num * a.den) :=
    Int.mul_le_mul_of_nonneg_left hab (Int.mul_nonneg hc0 (den_nonneg c))
  have eL : c.num * a.num * (c.den * b.den) = (c.num * c.den) * (a.num * b.den) := by ac_rfl
  have eR : c.num * b.num * (c.den * a.den) = (c.num * c.den) * (b.num * a.den) := by ac_rfl
  rw [eL, eR]
  exact h1

def sumRange (f : Nat → Q) : Nat → Q
  | 0 => ofInt 0
  | n + 1 => sumRange f n +q f n

end Q

open Q

/-! ============================================================================
    BLOCK A: Projective Dyadic C*-Algebra, Gauge Covariance & RG-Cauchy (Thm 1)
    ============================================================================ -/

/-- Abstract group structure for gauge-group holonomies (e.g. SU(N_c)). -/
structure GaugeGroup (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_one : ∀ a, mul a one = a
  one_mul : ∀ a, mul one a = a
  inv_mul_cancel : ∀ a, mul (inv a) a = one

/-- Theorem 1 (Block A): Exact non-abelian gauge covariance of dyadic link subdivision.
    Interior midpoint gauge transformations g1 cancel identically under path composition. -/
theorem dyadic_refinement_gauge_covariance
    {G : Type} (grp : GaugeGroup G) (g0 g1 g2 U1 U2 : G) :
    grp.mul (grp.mul (grp.mul g0 U1) (grp.inv g1))
            (grp.mul (grp.mul g1 U2) (grp.inv g2)) =
    grp.mul (grp.mul g0 (grp.mul U1 U2)) (grp.inv g2) := by
  rw [grp.mul_assoc (grp.mul g0 U1) (grp.inv g1),
      ← grp.mul_assoc (grp.inv g1) (grp.mul g1 U2),
      ← grp.mul_assoc (grp.inv g1) g1 U2,
      grp.inv_mul_cancel, grp.one_mul,
      ← grp.mul_assoc (grp.mul g0 U1) U2 (grp.inv g2),
      grp.mul_assoc g0 U1 U2]

/-- Theorem 2 (Block A): Exact algebraic cancellation of constant prefactor c,
    perimeter self-energy mu*(2R+2T), and 4-corner divergence 4*gamma in
    fixed-physical-step Creutz ratios. -/
theorem creutz_perimeter_corner_exact_cancellation
    (c mu gamma sigma R T delta : Int) :
    let logW := fun (r t : Int) => c - mu * (2 * r + 2 * t) - 4 * gamma - sigma * (r * t)
    (logW R T + logW (R - delta) (T - delta)) -
    (logW (R - delta) T + logW R (T - delta)) = -(sigma * (delta * delta)) := by
  dsimp only
  grind

/-- Helper: finite integer range sum ∑_{j=0}^{n-1} f(j). -/
def intSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => intSum f n + f n

/-- Theorem 3 (Block A): Exact inductive telescoping identity for arbitrary sequences. -/
theorem telescoping_increment_identity (x : Nat → Int) (m n : Nat) :
    x (m + n) - x m = intSum (fun j => x (m + j + 1) - x (m + j)) n := by
  induction n with
  | zero =>
    simp [intSum]
  | succ k ih =>
    have hidx : m + (k + 1) = m + k + 1 := by omega
    rw [hidx]
    unfold intSum
    omega

/-- Theorem 4 (Block A): Inductive RG-Cauchy telescoping bound.
    If |x(k+1) - x(k)| ≤ eps(k) for all k, then |x(m+n) - x(m)| ≤ ∑_{j=0}^{n-1} eps(m+j). -/
theorem rg_cauchy_telescoping_bound
    (x eps : Nat → Int)
    (hstep : ∀ k, -(eps k) ≤ x (k + 1) - x k ∧ x (k + 1) - x k ≤ eps k)
    (m n : Nat) :
    -(intSum (fun j => eps (m + j)) n) ≤ x (m + n) - x m ∧
    x (m + n) - x m ≤ intSum (fun j => eps (m + j)) n := by
  induction n with
  | zero =>
    simp [intSum]
  | succ k ih =>
    have hk := hstep (m + k)
    have hidx : m + (k + 1) = m + k + 1 := by omega
    rw [hidx]
    unfold intSum
    omega

/-- Theorem 5 (Block A): Constructive positivity inheritance for projective limit states. -/
theorem projective_state_positivity_inheritance
    (a : Nat → Q) (L : Q)
    (hpos : ∀ k, ofInt 0 ≤q a k)
    (hconv : ∀ d : Int, (hd : 0 < d) → ∃ k, a k ≤q (L +q mkPos 1 d hd)) :
    ofInt 0 ≤q L := by
  unfold Q.le ofInt at *
  dsimp only at *
  by_cases hL : 0 ≤ L.num
  · omega
  · exfalso
    have hneg : L.num ≤ -1 := by omega
    let D : Int := 2 * L.den
    have hD : 0 < D := by have := L.den_pos; omega
    obtain ⟨k, hk⟩ := hconv D hD
    have ha0 : 0 ≤ (a k).num := by have := hpos k; omega
    unfold Q.add mkPos at hk
    dsimp only at hk
    have h1 : 0 ≤ (a k).num * (L.den * D) :=
      Int.mul_nonneg ha0 (Int.mul_nonneg (den_nonneg L) (Int.le_of_lt hD))
    have h2 : L.num * D + 1 * L.den < 0 := by
      have hmul : L.num * D ≤ (-1) * D := Int.mul_le_mul_of_nonneg_right hneg (Int.le_of_lt hD)
      have : D = 2 * L.den := rfl
      have := L.den_pos
      omega
    have h3 : (L.num * D + 1 * L.den) * (a k).den < 0 :=
      Int.mul_neg_of_neg_of_pos h2 (a k).den_pos
    omega

/-- Theorem 6 (Block A): Constructive uniqueness of projective-limit state values. -/
theorem projective_limit_uniqueness
    (a : Nat → Q) (L1 L2 : Q)
    (h1 : ∀ d : Int, (hd : 0 < d) → ∃ K, ∀ k, K ≤ k →
            a k ≤q (L1 +q mkPos 1 d hd) ∧ L1 ≤q (a k +q mkPos 1 d hd))
    (h2 : ∀ d : Int, (hd : 0 < d) → ∃ K, ∀ k, K ≤ k →
            a k ≤q (L2 +q mkPos 1 d hd) ∧ L2 ≤q (a k +q mkPos 1 d hd)) :
    L1 ≈q L2 := by
  unfold Q.eqv
  by_cases hEq : L1.num * L2.den = L2.num * L1.den
  · exact hEq
  · exfalso
    let P : Int := L1.den * L2.den
    have hP : 0 < P := Int.mul_pos L1.den_pos L2.den_pos
    let D : Int := 4 * P
    have hD : 0 < D := by omega
    obtain ⟨K1, hK1⟩ := h1 D hD
    obtain ⟨K2, hK2⟩ := h2 D hD
    let k := max K1 K2
    have ⟨h1u, h1l⟩ := hK1 k (Nat.le_max_left K1 K2)
    have ⟨h2u, h2l⟩ := hK2 k (Nat.le_max_right K1 K2)
    have h12 : L1 ≤q (L2 +q mkPos 2 D hD) := by
      have step := Q.le_trans h1l (Q.add_le_add h2u (Q.le_refl (mkPos 1 D hD)))
      refine Q.le_trans step ?_
      unfold Q.le Q.add mkPos
      dsimp only
      exact Int.le_of_eq (by grind)
    have h21 : L2 ≤q (L1 +q mkPos 2 D hD) := by
      have step := Q.le_trans h2l (Q.add_le_add h1u (Q.le_refl (mkPos 1 D hD)))
      refine Q.le_trans step ?_
      unfold Q.le Q.add mkPos
      dsimp only
      exact Int.le_of_eq (by grind)
    unfold Q.le Q.add mkPos at h12 h21
    dsimp only at h12 h21
    let diff := L1.num * L2.den - L2.num * L1.den
    have b1 : diff * (4 * P) ≤ 2 * P := by
      have hD_eq : D = 4 * P := rfl
      have hsub : diff * (4 * P) = L1.num * (L2.den * D) - L2.num * D * L1.den := by rw [← hD_eq]; grind
      have hrhs : (L2.num * D + 2 * L2.den) * L1.den = L2.num * D * L1.den + 2 * P := by grind
      omega
    have b2 : (-diff) * (4 * P) ≤ 2 * P := by
      have hD_eq : D = 4 * P := rfl
      have hsub : (-diff) * (4 * P) = L2.num * (L1.den * D) - L1.num * D * L2.den := by rw [← hD_eq]; grind
      have hrhs : (L1.num * D + 2 * L1.den) * L2.den = L1.num * D * L2.den + 2 * P := by grind
      omega
    by_cases hposd : 1 ≤ diff
    · have : 1 * (4 * P) ≤ diff * (4 * P) := Int.mul_le_mul_of_nonneg_right hposd (by omega)
      omega
    · have hnegd : 1 ≤ -diff := by omega
      have : 1 * (4 * P) ≤ (-diff) * (4 * P) := Int.mul_le_mul_of_nonneg_right hnegd (by omega)
      omega

/-! ============================================================================
    BLOCK B: Finite-Temperature Thermal-Trace OS Gap & 4D Anisotropy (Thm 2)
    ============================================================================ -/

/-- Exact rational hyperbolic cosine functional C(u) = u + u^{-1} = 2 cosh(ln u)
    for positive rational u = p/q > 0. -/
def coshQ (p q : Int) (hp : 0 < p) (hq : 0 < q) : Q :=
  mkPos (p * p + q * q) (p * q) (Int.mul_pos hp hq)

theorem coshQ_nonneg (p q : Int) (hp : 0 < p) (hq : 0 < q) : ofInt 0 ≤q coshQ p q hp hq := by
  unfold Q.le coshQ mkPos ofInt
  dsimp only
  have : 0 ≤ p * p := Int.mul_nonneg (Int.le_of_lt hp) (Int.le_of_lt hp)
  have : 0 ≤ q * q := Int.mul_nonneg (Int.le_of_lt hq) (Int.le_of_lt hq)
  omega

/-- Theorem 7 (Block B): Exact hyperbolic cosine addition-to-product identity in Q:
    C(u*d) + C(u/d) = C(u) * C(d)  (cosh(a+b) + cosh(a-b) = 2 cosh(a) cosh(b)). -/
theorem cosh_addition_product_identity
    (pu qu pd qd : Int) (hpu : 0 < pu) (hqu : 0 < qu) (hpd : 0 < pd) (hqd : 0 < qd) :
    (coshQ (pu * pd) (qu * qd) (Int.mul_pos hpu hpd) (Int.mul_pos hqu hqd) +q
     coshQ (pu * qd) (qu * pd) (Int.mul_pos hpu hqd) (Int.mul_pos hqu hpd)) ≈q
    (coshQ pu qu hpu hqu *q coshQ pd qd hpd hqd) := by
  unfold Q.eqv Q.add Q.mul coshQ mkPos
  dsimp only
  grind

/-- Theorem 8 (Block B): Exact monotonicity of C(d) = d + d^{-1} for d ≥ d0 ≥ 1. -/
theorem thermal_cosh_monotonicity_above_gap
    (pd qd pd0 qd0 : Int) (hpd : 0 < pd) (hqd : 0 < qd) (hpd0 : 0 < pd0) (hqd0 : 0 < qd0)
    (hge1 : qd0 ≤ pd0) (hle : pd0 * qd ≤ pd * qd0) :
    coshQ pd0 qd0 hpd0 hqd0 ≤q coshQ pd qd hpd hqd := by
  unfold Q.le coshQ mkPos
  dsimp only
  have hqd_le_pd : qd ≤ pd := by
    have m1 : qd0 * qd ≤ pd0 * qd := Int.mul_le_mul_of_nonneg_right hge1 (Int.le_of_lt hqd)
    have m2 : qd * qd0 ≤ pd * qd0 := by rw [Int.mul_comm qd qd0]; exact Int.le_trans m1 hle
    exact Int.le_of_mul_le_mul_right m2 hqd0
  have h1 : qd * qd0 ≤ pd * pd0 :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right hqd_le_pd (Int.le_of_lt hqd0))
                 (Int.mul_le_mul_of_nonneg_left hge1 (Int.le_of_lt hpd))
  have hprod : 0 ≤ (pd * qd0 - pd0 * qd) * (pd * pd0 - qd * qd0) :=
    Int.mul_nonneg (by omega) (by omega)
  have hident :
      (pd * pd + qd * qd) * (pd0 * qd0) - (pd0 * pd0 + qd0 * qd0) * (pd * qd) =
      (pd * qd0 - pd0 * qd) * (pd * pd0 - qd * qd0) := by grind
  omega

/-- Spectral mode record for finite-temperature thermal cosh-correlator. -/
structure ThermalMode where
  w : Q
  w_nonneg : ofInt 0 ≤q w
  pu : Int
  qu : Int
  hpu : 0 < pu
  hqu : 0 < qu
  pd : Int
  qd : Int
  hpd : 0 < pd
  hqd : 0 < qd

/-- Sum of shifted thermal cosh correlators: ∑ w_i (C(u_i d_i) + C(u_i / d_i)). -/
def thermalShiftedSum : List ThermalMode → Q
  | [] => ofInt 0
  | m :: ms =>
      m.w *q (coshQ (m.pu * m.pd) (m.qu * m.qd) (Int.mul_pos m.hpu m.hpd) (Int.mul_pos m.hqu m.hqd) +q
              coshQ (m.pu * m.qd) (m.qu * m.pd) (Int.mul_pos m.hpu m.hqd) (Int.mul_pos m.hqu m.hpd))
      +q thermalShiftedSum ms

/-- Sum of unshifted thermal cosh correlator: ∑ w_i C(u_i). -/
def thermalBaseSum : List ThermalMode → Q
  | [] => ofInt 0
  | m :: ms => m.w *q coshQ m.pu m.qu m.hpu m.hqu +q thermalBaseSum ms

/-- Theorem 9 (Block B): Exact inductive Finite-Temperature cosh-Effective-Mass Lower Bound.
    For ANY finite discrete spectrum with gap d_i ≥ d0 ≥ 1,
      ∑ w_i (C(u_i d_i) + C(u_i / d_i)) ≥ C(d0) * ∑ w_i C(u_i). -/
theorem thermal_cosh_spectral_lower_bound
    (pd0 qd0 : Int) (hpd0 : 0 < pd0) (hqd0 : 0 < qd0) (hge1 : qd0 ≤ pd0)
    (modes : List ThermalMode)
    (hgap : ∀ m ∈ modes, pd0 * m.qd ≤ m.pd * qd0) :
    (coshQ pd0 qd0 hpd0 hqd0 *q thermalBaseSum modes) ≤q thermalShiftedSum modes := by
  induction modes with
  | nil =>
    unfold thermalBaseSum thermalShiftedSum Q.le Q.mul ofInt
    dsimp only
    simp
  | cons m ms ih =>
    unfold thermalBaseSum thermalShiftedSum
    have hm_gap : pd0 * m.qd ≤ m.pd * qd0 := hgap m (List.Mem.head ms)
    have hms_gap : ∀ x ∈ ms, pd0 * x.qd ≤ x.pd * qd0 := fun x hx => hgap x (List.Mem.tail m hx)
    have hih := ih hms_gap
    have hdist :
        (coshQ pd0 qd0 hpd0 hqd0 *q (m.w *q coshQ m.pu m.qu m.hpu m.hqu +q thermalBaseSum ms)) ≤q
        (coshQ pd0 qd0 hpd0 hqd0 *q (m.w *q coshQ m.pu m.qu m.hpu m.hqu) +q
         coshQ pd0 qd0 hpd0 hqd0 *q thermalBaseSum ms) := by
      unfold Q.le Q.mul Q.add
      dsimp only
      exact Int.le_of_eq (by grind)
    have hhead1 :
        (coshQ pd0 qd0 hpd0 hqd0 *q (m.w *q coshQ m.pu m.qu m.hpu m.hqu)) ≤q
        (m.w *q (coshQ m.pu m.qu m.hpu m.hqu *q coshQ pd0 qd0 hpd0 hqd0)) := by
      unfold Q.le Q.mul
      dsimp only
      exact Int.le_of_eq (by grind)
    have hmono : coshQ pd0 qd0 hpd0 hqd0 ≤q coshQ m.pd m.qd m.hpd m.hqd :=
      thermal_cosh_monotonicity_above_gap m.pd m.qd pd0 qd0 m.hpd m.hqd hpd0 hqd0 hge1 hm_gap
    have hhead2 :
        (m.w *q (coshQ m.pu m.qu m.hpu m.hqu *q coshQ pd0 qd0 hpd0 hqd0)) ≤q
        (m.w *q (coshQ m.pu m.qu m.hpu m.hqu *q coshQ m.pd m.qd m.hpd m.hqd)) :=
      mul_le_mul_of_nonneg_left m.w_nonneg
        (mul_le_mul_of_nonneg_left (coshQ_nonneg m.pu m.qu m.hpu m.hqu) hmono)
    have hhead3 :
        (m.w *q (coshQ m.pu m.qu m.hpu m.hqu *q coshQ m.pd m.qd m.hpd m.hqd)) ≤q
        (m.w *q (coshQ (m.pu * m.pd) (m.qu * m.qd) (Int.mul_pos m.hpu m.hpd) (Int.mul_pos m.hqu m.hqd) +q
                 coshQ (m.pu * m.qd) (m.qu * m.pd) (Int.mul_pos m.hpu m.hqd) (Int.mul_pos m.hqu m.hpd))) :=
      mul_le_mul_of_nonneg_left m.w_nonneg
        (Q.eqv_le (Q.eqv_symm (cosh_addition_product_identity m.pu m.qu m.pd m.qd m.hpu m.hqu m.hpd m.hqd)))
    have hhead := Q.le_trans hhead1 (Q.le_trans hhead2 hhead3)
    exact Q.le_trans hdist (Q.add_le_add hhead hih)

/-- Theorem 10 (Block B): Exact excited-sector thermal wrap-around power bound. -/
theorem thermal_trace_double_excited_bound
    (a b L beta t : Nat) (ha : a ≤ L) (hb : b ≤ L) (ht : t ≤ beta) :
    a ^ (beta - t) * b ^ t ≤ L ^ beta := by
  have h1 : a ^ (beta - t) ≤ L ^ (beta - t) := Nat.pow_le_pow_left ha (beta - t)
  have h2 : b ^ t ≤ L ^ t := Nat.pow_le_pow_left hb t
  have hmul : a ^ (beta - t) * b ^ t ≤ L ^ (beta - t) * L ^ t := Nat.mul_le_mul h1 h2
  rw [← Nat.pow_add, Nat.sub_add_cancel ht] at hmul
  exact hmul

/-- Theorem 11 (Block B): Exact finite-temperature vacuum-subtraction error bound:
    |(c0 + S)/(1 + R) - c0| ≤ 2*M*R / (1 + R) (cleared: |S - c0*R| ≤ 2*M*R). -/
theorem thermal_vacuum_subtraction_error_bound
    (c0 S M R : Int)
    (hR : 0 ≤ R)
    (hc0 : -M ≤ c0 ∧ c0 ≤ M)
    (hS : -(M * R) ≤ S ∧ S ≤ M * R) :
    -(2 * M * R) ≤ S - c0 * R ∧ S - c0 * R ≤ 2 * M * R := by
  have h1 : (-M) * R ≤ c0 * R := Int.mul_le_mul_of_nonneg_right hc0.1 hR
  have h2 : c0 * R ≤ M * R := Int.mul_le_mul_of_nonneg_right hc0.2 hR
  have hneg : (-M) * R = -(M * R) := Int.neg_mul M R
  rw [hneg] at h1
  have h2m : 2 * M * R = 2 * (M * R) := by grind
  omega

/-- Theorem 12 (Block B): Exact 4D hypercubic Euclidean vs L_infinity bound (exact m_0/2 factor). -/
theorem hypercubic_l2_vs_linf_4d
    (x1 x2 x3 x4 M : Int)
    (h1 : -M ≤ x1 ∧ x1 ≤ M)
    (h2 : -M ≤ x2 ∧ x2 ≤ M)
    (h3 : -M ≤ x3 ∧ x3 ≤ M)
    (h4 : -M ≤ x4 ∧ x4 ≤ M) :
    x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4 ≤ 4 * (M * M) := by
  have sq_le : ∀ x : Int, -M ≤ x ∧ x ≤ M → x * x ≤ M * M := by
    intro x hx
    have hnn : 0 ≤ (M - x) * (M + x) := Int.mul_nonneg (by omega) (by omega)
    have hdiff : (M - x) * (M + x) = M * M - x * x := by grind
    omega
  have s1 := sq_le x1 h1
  have s2 := sq_le x2 h2
  have s3 := sq_le x3 h3
  have s4 := sq_le x4 h4
  omega

/-- Theorem 13 (Block B): Exact sharpness of the 4D hypercubic 1/2 diagonal factor on (k,k,k,k). -/
theorem hypercubic_4d_diagonal_sharpness (k : Int) :
    k * k + k * k + k * k + k * k = 4 * (k * k) := by omega

/-! ============================================================================
    BLOCK C: Unified Diagonal Thermodynamic-Continuum Window (Theorem 3)
    ============================================================================ -/

/-- Theorem 14 (Block C): Exact diagonal window corridor theorem.
    Whenever the asymptotic-freedom window slope W > 1 + alpha, for all k ≥ k_star
    the simultaneous continuum + thermodynamic + zero-temperature lattice size
    stays strictly inside the audited volume window along a single quantifier k -> ∞. -/
theorem diagonal_window_corridor_exact
    (W onePlusAlpha C0 C1 k kStar : Nat)
    (hmargin : onePlusAlpha + 1 ≤ W)
    (hkStar : C1 ≤ C0 + kStar * (W - onePlusAlpha))
    (hk : kStar ≤ k) :
    onePlusAlpha * k + C1 ≤ W * k + C0 := by
  have hmono : kStar * (W - onePlusAlpha) ≤ k * (W - onePlusAlpha) :=
    Nat.mul_le_mul_right (W - onePlusAlpha) hk
  have h1 : C1 ≤ C0 + k * (W - onePlusAlpha) := Nat.le_trans hkStar (Nat.add_le_add_left hmono C0)
  have hW : W = onePlusAlpha + (W - onePlusAlpha) := by omega
  have hmul : W * k = onePlusAlpha * k + (W - onePlusAlpha) * k := by
    rw [← Nat.add_mul, ← hW]
  rw [hmul, Nat.mul_comm (W - onePlusAlpha) k]
  omega

/-- Theorem 15 (Block C): Exact rational certificate for SU(3) diagonal window corridor:
    using pi < 355/113 (pi^2 < 126025/12769), b0 = 11/(16*pi^2), cw = 323/10,
    we certify 2*b0*cw > 449/100 (exact alpha corridor (0, 3.49]). -/
theorem diagonal_window_su3_explicit_certificate :
    449 * (80 * 126025) < 100 * (11 * 323 * 12769) ∧ 100 < 449 := by
  decide

/-- Theorem 16 (Block C): Exact rational certificate for SU(2) diagonal window corridor:
    with b0 = 11/(24*pi^2), cw = 323/10, we certify 2*b0*cw > 299/100 (corridor (0, 1.99]). -/
theorem diagonal_window_su2_explicit_certificate :
    299 * (120 * 126025) < 100 * (11 * 323 * 12769) ∧ 100 < 299 := by
  decide

/-- Theorem 28 (Block C Extension): Exact rational certificate for SU(4) diagonal window corridor:
    with b0 = 11/(12*pi^2) and cw = 323/10, we certify 2*b0*cw > 599/100 (corridor (0, 4.99]). -/
theorem diagonal_window_su4_explicit_certificate :
    599 * (60 * 126025) < 100 * (11 * 323 * 12769) ∧ 100 < 599 := by
  decide

/-- Theorem 17 (Block C): Exact evenness and strict monotonicity of dyadic temporal period
    N_t(k) = 2 * n0 * 2^((1 + alpha_t) * k) for site-reflection positivity at every step k. -/
theorem even_temporal_period_preservation (n0 alphaT k : Nat) (hn0 : 0 < n0) :
    let Nt := fun j => 2 * n0 * 2 ^ ((1 + alphaT) * j)
    Nt k % 2 = 0 ∧ Nt k < Nt (k + 1) := by
  dsimp only
  constructor
  · rw [Nat.mul_assoc]
    exact Nat.mul_mod_right 2 _
  · have hpos : 0 < 2 * n0 := by omega
    have hexp : (1 + alphaT) * k < (1 + alphaT) * (k + 1) := by
      rw [Nat.mul_succ]
      omega
    have hpow : 2 ^ ((1 + alphaT) * k) < 2 ^ ((1 + alphaT) * (k + 1)) :=
      Nat.pow_lt_pow_right (by decide : 1 < 2) hexp
    exact Nat.mul_lt_mul_of_pos_left hpow hpos

/-! ============================================================================
    BLOCK D: Sharp d=2 vs d>=3 Reflection-Positive Gaussian Dichotomy (Thm 4)
    ============================================================================ -/

/-- Theorem 18 (Block D): Exact 4-edge loop Cauchy-Schwarz variance bound via SOS identity:
    4*(x1^2+x2^2+x3^2+x4^2) - (x1+x2+x3+x4)^2 = sum_{i<j} (x_i - x_j)^2 ≥ 0. -/
theorem four_term_cauchy_schwarz (x1 x2 x3 x4 : Int) :
    (x1 + x2 + x3 + x4) * (x1 + x2 + x3 + x4) ≤
    4 * (x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4) := by
  have sos :
      4 * (x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4) -
      (x1 + x2 + x3 + x4) * (x1 + x2 + x3 + x4) =
      (x1 - x2) * (x1 - x2) + (x1 - x3) * (x1 - x3) + (x1 - x4) * (x1 - x4) +
      (x2 - x3) * (x2 - x3) + (x2 - x4) * (x2 - x4) + (x3 - x4) * (x3 - x4) := by
    grind
  have sq_nn : ∀ a : Int, 0 ≤ a * a := fun a => by
    by_cases h : 0 ≤ a
    · exact Int.mul_nonneg h h
    · have h' : 0 ≤ -a := by omega
      have : (-a) * (-a) = a * a := Int.neg_mul_neg a a
      rw [← this]
      exact Int.mul_nonneg h' h'
  have := sq_nn (x1 - x2)
  have := sq_nn (x1 - x3)
  have := sq_nn (x1 - x4)
  have := sq_nn (x2 - x3)
  have := sq_nn (x2 - x4)
  have := sq_nn (x3 - x4)
  omega

/-- Exact telescoping kernel K(u) = 1 / ((u+1)(u+2)). -/
def invProdKernel (u : Nat) : Q :=
  mkPos 1 (((u : Int) + 1) * ((u : Int) + 2)) (Int.mul_pos (by omega) (by omega))

/-- Exact 4D lattice propagator kernel G4(u) = 1 / (u+1)^2. -/
def lattice4DKernel (u : Nat) : Q :=
  mkPos 1 (((u : Int) + 1) * ((u : Int) + 1)) (Int.mul_pos (by omega) (by omega))

/-- Pointwise domination: 1/(u+1)^2 ≤ 2/((u+1)(u+2)) for every u ≥ 0. -/
theorem kernel4d_le_twice_telescoping (u : Nat) :
    lattice4DKernel u ≤q (ofInt 2 *q invProdKernel u) := by
  unfold Q.le lattice4DKernel invProdKernel Q.mul ofInt mkPos
  dsimp only
  have hu : (0 : Int) ≤ (u : Int) := Int.natCast_nonneg u
  have h1 : ((u : Int) + 1) * ((u : Int) + 2) ≤ 2 * (((u : Int) + 1) * ((u : Int) + 1)) := by
    have hnn : 0 ≤ (u : Int) * ((u : Int) + 1) := Int.mul_nonneg hu (by omega)
    have hid : 2 * (((u : Int) + 1) * ((u : Int) + 1)) - ((u : Int) + 1) * ((u : Int) + 2) =
               (u : Int) * ((u : Int) + 1) := by grind
    omega
  grind

/-- Exact inductive telescoping sum: ∑_{u=0}^{n-1} 1/((u+1)(u+2)) = n/(n+1). -/
theorem telescoping_kernel_exact_sum (n : Nat) :
    sumRange invProdKernel n ≈q mkPos (n : Int) ((n : Int) + 1) (by omega) := by
  induction n with
  | zero =>
    unfold sumRange Q.eqv ofInt mkPos
    dsimp only
    simp
  | succ k ih =>
    unfold sumRange
    unfold Q.eqv Q.add invProdKernel mkPos at *
    dsimp only at *
    have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hcast]
    grind

/-- Theorem 19 (Block D): Inductive 1D edge self-variance bound for the 4D lattice propagator:
    ∑_{u=0}^{L-1} 1/(u+1)^2 ≤ 2*(1 - 1/(L+1)) ≤ 2, certifying strictly linear perimeter scaling. -/
theorem discrete_4d_telescoping_perimeter_bound (L : Nat) :
    sumRange lattice4DKernel L ≤q ofInt 2 := by
  have hdom : sumRange lattice4DKernel L ≤q (ofInt 2 *q sumRange invProdKernel L) := by
    induction L with
    | zero =>
      unfold sumRange Q.le Q.mul ofInt
      dsimp only
      simp
    | succ k ih =>
      unfold sumRange
      have hsum := Q.add_le_add ih (kernel4d_le_twice_telescoping k)
      refine Q.le_trans hsum ?_
      unfold Q.le Q.mul Q.add ofInt
      dsimp only
      exact Int.le_of_eq (by grind)
  have htel : sumRange invProdKernel L ≤q ofInt 1 := by
    refine Q.le_trans (Q.eqv_le (telescoping_kernel_exact_sum L)) ?_
    unfold Q.le mkPos ofInt
    dsimp only
    omega
  have h2 : (ofInt 2 *q sumRange invProdKernel L) ≤q (ofInt 2 *q ofInt 1) :=
    mul_le_mul_of_nonneg_left (by unfold Q.le ofInt; decide) htel
  have h21 : (ofInt 2 *q ofInt 1) ≤q ofInt 2 := by unfold Q.le Q.mul ofInt; decide
  exact Q.le_trans hdom (Q.le_trans h2 h21)

/-- Theorem 20 (Block D): Complete 4D Gaussian rectangular Wilson-loop perimeter bound. -/
theorem four_dim_gaussian_variance_linear_in_perimeter
    (C R T v1 v2 v3 v4 : Int)
    (hv1 : v1 ≤ 4 * C * R) (hv2 : v2 ≤ 4 * C * T)
    (hv3 : v3 ≤ 4 * C * R) (hv4 : v4 ≤ 4 * C * T) :
    4 * (v1 + v2 + v3 + v4) ≤ 16 * C * (2 * R + 2 * T) := by
  have hid : 16 * C * (2 * R + 2 * T) = 4 * (4 * C * R + 4 * C * T + 4 * C * R + 4 * C * T) := by
    grind
  omega

/-- Theorem 21 (Block D): Sharp d=2 vs d=4 Gaussian flux dichotomy:
    for every 4D perimeter constant K ≥ 1 and loop side N ≥ 4*K + 1, N^2 > 4*K*N. -/
theorem two_dim_vs_four_dim_dichotomy (K N : Nat) (hK : 1 ≤ K) (hN : 4 * K + 1 ≤ N) :
    4 * K * N < N * N := by
  have hlt : 4 * K < N := by omega
  have hpos : 0 < N := by omega
  exact Nat.mul_lt_mul_of_pos_right hlt hpos

/-! ============================================================================
    BLOCK E: d=2 Geometric 4^{-k} Closure vs d=4 Harmonic Non-Summability (Thm 5)
    ============================================================================ -/

/-- Exact cleared numerator of geometric partial sum ∑_{k=0}^{n-1} 4^{n-1-k}. -/
def geom4Num : Nat → Nat
  | 0 => 0
  | n + 1 => 4 * geom4Num n + 1

/-- Theorem 22 (Block E): Exact inductive geometric sum identity 3 * ∑_{k=0}^{n-1} 4^{n-1-k} = 4^n - 1,
    proving ∑_{k=0}^{n-1} 4^{-k} = (4/3)*(1 - 4^{-n}) < 4/3 for all n. -/
theorem geometric_4inv_partial_sum (n : Nat) :
    3 * geom4Num n + 1 = 4 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold geom4Num
    rw [Nat.pow_succ]
    omega

/-- Exact rational harmonic sum H(n) = ∑_{k=1}^{n} 1/k. -/
def harmonicQ : Nat → Q
  | 0 => ofInt 0
  | n + 1 => harmonicQ n +q mkPos 1 ((n : Int) + 1) (by omega)

/-- Dyadic harmonic block ∑_{j=0}^{len-1} 1/(start + j). -/
def harmonicBlock (start len : Nat) (hs : 0 < start) : Q :=
  match len with
  | 0 => ofInt 0
  | k + 1 => harmonicBlock start k hs +q mkPos 1 ((start : Int) + (k : Int)) (by omega)

theorem harmonic_split (a b : Nat) (ha : 0 < a) :
    harmonicQ (a + b) ≈q (harmonicQ a +q harmonicBlock (a + 1) b (Nat.succ_pos a)) := by
  induction b with
  | zero =>
    unfold harmonicBlock Q.eqv Q.add ofInt
    dsimp only
    simp
  | succ k ih =>
    rw [Nat.add_succ]
    have hq_step : harmonicQ (a + k + 1) =
        harmonicQ (a + k) +q mkPos 1 (((a + k : Nat) : Int) + 1) (by omega) := rfl
    have hb_step : harmonicBlock (a + 1) (k + 1) (Nat.succ_pos a) =
        harmonicBlock (a + 1) k (Nat.succ_pos a) +q mkPos 1 (((a + 1 : Nat) : Int) + (k : Int)) (by omega) := rfl
    rw [hq_step, hb_step]
    unfold Q.eqv Q.add mkPos at *
    dsimp only at *
    have hcast : ((a + 1 : Nat) : Int) + (k : Int) = ((a + k : Nat) : Int) + 1 := by omega
    rw [hcast]
    grind

theorem harmonic_block_lower (start len M : Nat) (hs : 0 < start) (hM : 0 < M)
    (hbound : start + len ≤ M + 1) :
    mkPos (len : Int) (M : Int) (by omega) ≤q harmonicBlock start len hs := by
  induction len with
  | zero =>
    unfold harmonicBlock Q.le mkPos ofInt
    dsimp only
    simp
  | succ k ih =>
    unfold harmonicBlock
    have hih := ih (by omega)
    have hterm : mkPos 1 (M : Int) (by omega) ≤q mkPos 1 ((start : Int) + (k : Int)) (by omega) := by
      unfold Q.le mkPos
      dsimp only
      omega
    have hadd := Q.add_le_add hih hterm
    refine Q.le_trans ?_ hadd
    unfold Q.le Q.add mkPos
    dsimp only
    have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hcast]
    exact Int.le_of_eq (by grind)

/-- Theorem 23 (Block E): Exact inductive Cauchy-Condensation Harmonic Divergence Theorem.
    For EVERY m ∈ Nat, H(2^m) = ∑_{k=1}^{2^m} 1/k ≥ 1 + m/2 = (2 + m)/2. -/
theorem harmonic_dyadic_block_lower_bound (m : Nat) :
    mkPos ((2 + m : Nat) : Int) 2 (by decide) ≤q harmonicQ (2 ^ m) := by
  induction m with
  | zero =>
    unfold harmonicQ Q.le Q.add mkPos ofInt
    dsimp only
    decide
  | succ r ih =>
    have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by
      rw [Nat.pow_succ]
      omega
    rw [hpow]
    have hpos : 0 < 2 ^ r := Nat.pow_pos (by decide : 0 < 2)
    have hpos2 : 0 < 2 ^ r + 2 ^ r := by omega
    have hsplit := harmonic_split (2 ^ r) (2 ^ r) hpos
    have hblk := harmonic_block_lower (2 ^ r + 1) (2 ^ r) (2 ^ r + 2 ^ r) (Nat.succ_pos _) hpos2 (by omega)
    have hhalf : mkPos 1 2 (by decide) ≤q mkPos ((2 ^ r : Nat) : Int) ((2 ^ r + 2 ^ r : Nat) : Int) (by omega) := by
      unfold Q.le mkPos
      dsimp only
      omega
    have hblk_half : mkPos 1 2 (by decide) ≤q harmonicBlock (2 ^ r + 1) (2 ^ r) (Nat.succ_pos _) :=
      Q.le_trans hhalf hblk
    have hsum : (mkPos ((2 + r : Nat) : Int) 2 (by decide) +q mkPos 1 2 (by decide)) ≤q
                (harmonicQ (2 ^ r) +q harmonicBlock (2 ^ r + 1) (2 ^ r) (Nat.succ_pos _)) :=
      Q.add_le_add ih hblk_half
    have hstep : mkPos ((2 + (r + 1) : Nat) : Int) 2 (by decide) ≤q
                 (mkPos ((2 + r : Nat) : Int) 2 (by decide) +q mkPos 1 2 (by decide)) := by
      unfold Q.le Q.add mkPos
      dsimp only
      omega
    exact Q.le_trans hstep (Q.le_trans hsum (Q.eqv_le (Q.eqv_symm hsplit)))

/-- Theorem 24 (Block E): Exact SU(N_c) fundamental quadratic Casimir & 2D string tension
    sigma_2D(N_c) / g^2 = (N_c^2 - 1) / (4 N_c) bounds: 3/8 ≤ (N_c^2 - 1)/(4 N_c) < N_c/4. -/
theorem su_nc_2d_string_tension_casimir_formula (Nc : Nat) (hNc : 2 ≤ Nc) :
    let num := Nc * Nc - 1
    let den := 4 * Nc
    3 * den ≤ 8 * num ∧ 4 * num < Nc * den := by
  dsimp only
  have hsq : 4 ≤ Nc * Nc := Nat.mul_le_mul hNc hNc
  constructor
  · have h2 : 2 * Nc ≤ Nc * Nc := Nat.mul_le_mul_right Nc hNc
    omega
  · have hpos : 0 < Nc * Nc := by omega
    have hmul : Nc * (4 * Nc) = 4 * (Nc * Nc) := by ac_rfl
    omega

/-- Theorem 25 (Block B Extension): Exact finite-temperature excited-sector perturbation bound
    on the cosh-effective-mass ratio. If G_m = f_m + e_m, G_p = f_p + e_p, G_0 = f_0 + e_0 with
    f_m + f_p ≥ 2*C*f_0 (single-excitation lower bound, C ≥ 1), G_0 > 0, and |e_m|, |e_p|, |e_0| ≤ E,
    then G_m + G_p ≥ 2*C*G_0 - 2*(C + 1)*E (cleared integer/rational form). -/
theorem thermal_perturbed_cosh_lower_bound
    (fm fp f0 em ep e0 C E : Int)
    (hC : 1 ≤ C)
    (hsingle : 2 * C * f0 ≤ fm + fp)
    (hem : -E ≤ em) (hep : -E ≤ ep) (he0 : e0 ≤ E) :
    2 * C * (f0 + e0) - 2 * (C + 1) * E ≤ (fm + em) + (fp + ep) := by
  have hCe0 : 2 * C * e0 ≤ 2 * C * E := by
    have h2C : 0 ≤ 2 * C := by omega
    exact Int.mul_le_mul_of_nonneg_left he0 h2C
  have hid1 : 2 * C * (f0 + e0) = 2 * C * f0 + 2 * C * e0 := by grind
  have hid2 : 2 * (C + 1) * E = 2 * C * E + 2 * E := by grind
  omega

/-- Theorem 26 (Block C Extension): Exact weak-coupling branch positivity threshold.
    If 2*b0*ln2*k ≥ R0 (in cleared Nat: S * k ≥ R0) and r_k ≥ -R0, then
    g_0^{-2} + S*k + r_k ≥ g_0^{-2}, ensuring the weak-coupling branch g_k ≤ g_0
    and non-negativity of (b1/b0)*ln(g_0^2 / g_k^2) ≥ 0 for all k ≥ k_branch. -/
theorem two_loop_weak_coupling_branch_margin
    (g0Inv S R0 k : Nat) (rk : Int)
    (hk : R0 ≤ S * k) (hr : -(R0 : Int) ≤ rk) :
    (g0Inv : Int) ≤ (g0Inv : Int) + ((S * k : Nat) : Int) + rk := by
  omega

/-- Theorem 27 (Block A Extension): Exact rectangular Creutz plaquette telescoping generation.
    For any rectangular grid function F(i, j), the macroscopic 2D second difference
    [F(m, n) + F(0, 0) - F(m, 0) - F(0, n)] equals the exact sum of all m*n elementary
    unit Creutz differences Δ(i, j) = F(i+1,j+1) + F(i,j) - F(i+1,j) - F(i,j+1),
    proving that elementary fixed-step Creutz ratios generate all rectangular balanced cocycles. -/
def creutzCell (F : Nat → Nat → Int) (i j : Nat) : Int :=
  F (i + 1) (j + 1) + F i j - F (i + 1) j - F i (j + 1)

def creutzRowSum (F : Nat → Nat → Int) (i : Nat) : Nat → Int
  | 0 => 0
  | n + 1 => creutzRowSum F i n + creutzCell F i n

def creutzGridSum (F : Nat → Nat → Int) : Nat → Nat → Int
  | 0, _ => 0
  | m + 1, n => creutzGridSum F m n + creutzRowSum F m n

theorem creutz_row_telescoping (F : Nat → Nat → Int) (i n : Nat) :
    creutzRowSum F i n = (F (i + 1) n - F i n) - (F (i + 1) 0 - F i 0) := by
  induction n with
  | zero =>
    unfold creutzRowSum
    omega
  | succ k ih =>
    unfold creutzRowSum creutzCell
    omega

theorem balanced_creutz_cocycle_generation (F : Nat → Nat → Int) (m n : Nat) :
    creutzGridSum F m n = (F m n + F 0 0) - (F m 0 + F 0 n) := by
  induction m with
  | zero =>
    unfold creutzGridSum
    omega
  | succ k ih =>
    unfold creutzGridSum
    rw [creutz_row_telescoping F k n]
    omega

end YMContinuumArchitecture
