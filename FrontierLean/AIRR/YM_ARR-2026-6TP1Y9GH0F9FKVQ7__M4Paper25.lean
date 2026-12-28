-- Upgraded to immutable v2 (TEP-BUILDER v2 Sprint 5) from ARR-2026-6TP1Y9GH0F9FKVQ7 (papers/2026/12/6T/ARR-2026-6TP1Y9GH0F9FKVQ7/versions/v2/src/lean/M4Paper25.lean).

/-
  M4 Paper #25: Pure-Init Lean 4.36.0 Formalization
  "Gauge-Invariant O'Neill Curvature, Covariant Green's Function Bounds, and
   Non-Abelian Bakry-Emery Thresholds Beyond 1/(8d) for Lattice Yang-Mills Theory"

  Pure Init certificates for the integer identities, inequalities and finite
  matrices listed in AuditAxioms.lean. For the Wilson witness this file proves
  the pair sum. Appendix A gives the link geometry and the two Hessian signs.
-/

namespace M4Paper25

-- =============================================================================
-- Part 0: Constructive Univariate Polynomial Reflection Ring Z[x]
--         (Subtraction-free Nat x Nat coefficients -> fast kernel GMP reduction)
-- =============================================================================

structure DN where
  p : Nat
  n : Nat

def DN.val (z : DN) : Int := (z.p : Int) - (z.n : Int)

def DN.ofInt : Int → DN
  | Int.ofNat k => ⟨k, 0⟩
  | Int.negSucc k => ⟨0, k + 1⟩

def DN.add (a b : DN) : DN := ⟨a.p + b.p, a.n + b.n⟩
def DN.neg (a : DN) : DN := ⟨a.n, a.p⟩
def DN.mul (a b : DN) : DN := ⟨a.p * b.p + a.n * b.n, a.p * b.n + a.n * b.p⟩
def DN.beq (a b : DN) : Bool := (a.p + b.n) == (b.p + a.n)

private theorem DN.val_ofInt : ∀ k : Int, (DN.ofInt k).val = k
  | Int.ofNat _ => by simp [DN.ofInt, DN.val]
  | Int.negSucc _ => rfl

private theorem DN.val_add (a b : DN) : (DN.add a b).val = a.val + b.val := by
  simp only [DN.add, DN.val]; omega

private theorem DN.val_neg (a : DN) : (DN.neg a).val = -a.val := by
  simp only [DN.neg, DN.val]; omega

private theorem DN.val_mul (a b : DN) : (DN.mul a b).val = a.val * b.val := by
  simp only [DN.mul, DN.val]
  have h1 : ((a.p * b.p + a.n * b.n : Nat) : Int) = (a.p : Int) * (b.p : Int) + (a.n : Int) * (b.n : Int) := by
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul]
  have h2 : ((a.p * b.n + a.n * b.p : Nat) : Int) = (a.p : Int) * (b.n : Int) + (a.n : Int) * (b.p : Int) := by
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul]
  have h3 : ((a.p : Int) - (a.n : Int)) * ((b.p : Int) - (b.n : Int)) =
      (a.p : Int) * (b.p : Int) - (a.p : Int) * (b.n : Int) - ((a.n : Int) * (b.p : Int) - (a.n : Int) * (b.n : Int)) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  omega

private theorem DN.val_eq_of_beq {a b : DN} (h : DN.beq a b = true) : a.val = b.val := by
  have heq : a.p + b.n = b.p + a.n := Nat.eq_of_beq_eq_true h
  simp only [DN.val]; omega

abbrev Poly := List DN

def evalP (x : Int) : Poly → Int
  | [] => 0
  | c :: cs => c.val + x * evalP x cs

def addP : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => DN.add a b :: addP as bs

def negP : Poly → Poly
  | [] => []
  | a :: as => DN.neg a :: negP as

def scaleP (c : DN) : Poly → Poly
  | [] => []
  | a :: as => DN.mul c a :: scaleP c as

def mulP : Poly → Poly → Poly
  | [], _ => []
  | a :: as, q => addP (scaleP a q) (⟨0, 0⟩ :: mulP as q)

def allZeroP : Poly → Bool
  | [] => true
  | a :: as => DN.beq a ⟨0, 0⟩ && allZeroP as

def eqP : Poly → Poly → Bool
  | [], q => allZeroP q
  | a :: as, [] => DN.beq a ⟨0, 0⟩ && allZeroP as
  | a :: as, b :: bs => DN.beq a b && eqP as bs

theorem evalP_add (x : Int) : ∀ p q : Poly, evalP x (addP p q) = evalP x p + evalP x q
  | [], q => by simp [addP, evalP]
  | a :: as, [] => by simp [addP, evalP]
  | a :: as, b :: bs => by
    simp only [addP, evalP, DN.val_add, evalP_add x as bs, Int.mul_add]; omega

theorem evalP_neg (x : Int) : ∀ p : Poly, evalP x (negP p) = -evalP x p
  | [] => rfl
  | a :: as => by
    simp only [negP, evalP, DN.val_neg, evalP_neg x as, Int.mul_neg]; omega

theorem evalP_scale (x : Int) (c : DN) : ∀ p : Poly, evalP x (scaleP c p) = c.val * evalP x p
  | [] => by simp [scaleP, evalP]
  | a :: as => by
    simp only [scaleP, evalP, DN.val_mul, evalP_scale x c as, Int.mul_add]
    have h1 : x * (c.val * evalP x as) = c.val * (x * evalP x as) := by ac_rfl
    omega

theorem evalP_mul (x : Int) : ∀ p q : Poly, evalP x (mulP p q) = evalP x p * evalP x q
  | [], _ => by simp [mulP, evalP]
  | a :: as, q => by
    simp only [mulP, evalP_add, evalP_scale, evalP, evalP_mul x as q, DN.val]
    have h1 : x * (evalP x as * evalP x q) = (x * evalP x as) * evalP x q := by ac_rfl
    rw [Int.add_mul, h1]; omega

private theorem evalP_zero_of_allZero (x : Int) : ∀ p : Poly, allZeroP p = true → evalP x p = 0
  | [], _ => rfl
  | a :: as, h => by
    simp only [allZeroP, Bool.and_eq_true] at h
    have ha : a.val = 0 := DN.val_eq_of_beq h.1
    have has := evalP_zero_of_allZero x as h.2
    simp [evalP, ha, has]

theorem evalP_eq_of_eqP (x : Int) : ∀ p q : Poly, eqP p q = true → evalP x p = evalP x q
  | [], q, h => by simp [evalP, evalP_zero_of_allZero x q h]
  | a :: as, [], h => by
    simp only [eqP, Bool.and_eq_true] at h
    have ha : a.val = 0 := DN.val_eq_of_beq h.1
    have has := evalP_zero_of_allZero x as h.2
    simp [evalP, ha, has]
  | a :: as, b :: bs, h => by
    simp only [eqP, Bool.and_eq_true] at h
    have hab : a.val = b.val := DN.val_eq_of_beq h.1
    have htail := evalP_eq_of_eqP x as bs h.2
    simp [evalP, hab, htail]

inductive PExpr where
  | const : Int → PExpr
  | var : PExpr
  | add : PExpr → PExpr → PExpr
  | sub : PExpr → PExpr → PExpr
  | mul : PExpr → PExpr → PExpr

def PExpr.eval (x : Int) : PExpr → Int
  | .const c => c
  | .var => x
  | .add a b => a.eval x + b.eval x
  | .sub a b => a.eval x - b.eval x
  | .mul a b => a.eval x * b.eval x

def PExpr.norm : PExpr → Poly
  | .const c => [DN.ofInt c]
  | .var => [⟨0, 0⟩, ⟨1, 0⟩]
  | .add a b => addP a.norm b.norm
  | .sub a b => addP a.norm (negP b.norm)
  | .mul a b => mulP a.norm b.norm

theorem PExpr.eval_norm (x : Int) : ∀ e : PExpr, evalP x e.norm = e.eval x
  | .const c => by simp [PExpr.norm, PExpr.eval, evalP, DN.val_ofInt]
  | .var => by simp [PExpr.norm, PExpr.eval, evalP, DN.val]
  | .add a b => by simp [PExpr.norm, PExpr.eval, evalP_add, PExpr.eval_norm x a, PExpr.eval_norm x b]
  | .sub a b => by
    simp only [PExpr.norm, PExpr.eval, evalP_add, evalP_neg, PExpr.eval_norm x a, PExpr.eval_norm x b]
    omega
  | .mul a b => by simp [PExpr.norm, PExpr.eval, evalP_mul, PExpr.eval_norm x a, PExpr.eval_norm x b]

theorem pexpr_eq_of_norm (x : Int) (e1 e2 : PExpr) (h : eqP e1.norm e2.norm = true) :
    e1.eval x = e2.eval x := by
  rw [← PExpr.eval_norm x e1, ← PExpr.eval_norm x e2]
  exact evalP_eq_of_eqP x e1.norm e2.norm h

private theorem sq_nonneg_int (z : Int) : 0 ≤ z * z := by
  cases z with
  | ofNat k => exact Int.mul_nonneg (Int.natCast_nonneg k) (Int.natCast_nonneg k)
  | negSucc k =>
    rw [Int.negSucc_mul_negSucc]
    exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

-- =============================================================================
-- Part 1: Theorem 2 - Universal Variational Complete-the-Square Optimality,
--         Strict Green's Function Hierarchy, O(d^{-4}) Sandwich & Kernel Loss
-- =============================================================================

/-- Theorem 2(b) (Universal Variational Complete-the-Square Identity, all d >= 2):
    For every dimension d >= 2 and every homogenized 1-step weights (a, b, S) representing
    alpha = a/S (orthogonal neighbors) and beta = b/S (collinear neighbors), the exact worst-case
    1-step Dirichlet energy E_d(a, b, S) satisfies the exact complete-the-square identity proving
    E_d(a, b, S) >= ((8d^3 - 4d^2 - 1)/(d(2d+1))) * S^2. -/
theorem one_step_variational_complete_square (d a b S : Int) (hd : 2 ≤ d) :
    let E := 2 * (S - b) * (S - b) + 2 * (2 * d - 1) * b * b +
             2 * (d - 1) * (2 * (S - a) * (S - a) + 4 * d * a * a)
    d * (2 * d + 1) * E - (8 * d * d * d - 4 * d * d - 1) * S * S =
      (2 * d + 1) * (2 * d * b - S) * (2 * d * b - S) +
      4 * d * (d - 1) * ((2 * d + 1) * a - S) * ((2 * d + 1) * a - S) ∧
    (8 * d * d * d - 4 * d * d - 1) * S * S ≤ d * (2 * d + 1) * E := by
  have hsq : ∀ u v : Int, (u - v) * (u - v) = u * u - 2 * (u * v) + v * v := by
    intro u v
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm v u]
    omega
  -- Step 1: exact collinear completion of square:
  have hcol : d * (2 * (S - b) * (S - b) + 2 * (2 * d - 1) * b * b) - (2 * d - 1) * S * S =
      (2 * d * b - S) * (2 * d * b - S) := by
    have a0 : 2 * (S - b) * (S - b) = 2 * ((S - b) * (S - b)) := Int.mul_assoc _ _ _
    rw [a0, hsq S b, hsq (2 * d * b) S]
    simp only [Int.mul_add, Int.mul_sub, Int.sub_mul]
    have u1 : d * (2 * (S * S)) = 2 * d * S * S := by ac_rfl
    have u2 : d * (2 * (2 * (S * b))) = 2 * (2 * d * b * S) := by ac_rfl
    have u3 : d * (2 * (b * b)) = 2 * d * b * b := by ac_rfl
    have u4 : d * (2 * (2 * d) * b * b) = 2 * d * b * (2 * d * b) := by ac_rfl
    have u5 : d * (2 * 1 * b * b) = 2 * d * b * b := by ac_rfl
    have u6 : 1 * S * S = S * S := by simp
    rw [u1, u2, u3, u4, u5, u6]; omega
  -- Step 2: exact orthogonal completion of square:
  have horth : (2 * d + 1) * (2 * (S - a) * (S - a) + 4 * d * a * a) - 4 * d * S * S =
      2 * ((2 * d + 1) * a - S) * ((2 * d + 1) * a - S) := by
    have a0 : 2 * (S - a) * (S - a) = 2 * ((S - a) * (S - a)) := Int.mul_assoc _ _ _
    have a1 : 2 * ((2 * d + 1) * a - S) * ((2 * d + 1) * a - S) =
              2 * (((2 * d + 1) * a - S) * ((2 * d + 1) * a - S)) := Int.mul_assoc _ _ _
    rw [a0, a1, hsq S a, hsq ((2 * d + 1) * a) S]
    have m1 : 2 * (S * S - 2 * (S * a) + a * a) + 4 * d * a * a =
              2 * (S * S) - 4 * (S * a) + 2 * (2 * d + 1) * (a * a) := by
      simp only [Int.mul_add, Int.mul_sub, Int.add_mul]
      have w1 : 2 * (2 * (S * a)) = 4 * (S * a) := by
        have k4 : (4 : Int) = 2 * 2 := rfl; rw [k4]; ac_rfl
      have w2 : 2 * (2 * d) * (a * a) = 4 * d * a * a := by
        have k4 : (4 : Int) = 2 * 2 := rfl; rw [k4]; ac_rfl
      have w3 : 2 * 1 * (a * a) = 2 * (a * a) := by simp
      rw [w1, w2, w3]; omega
    rw [m1]
    generalize hM : 2 * d + 1 = M
    rw [Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub]
    have z1 : M * (2 * (S * S)) = 4 * d * S * S + 2 * (S * S) := by
      rw [← hM, Int.add_mul]
      have p : 2 * d * (2 * (S * S)) = 4 * d * S * S := by
        have k4 : (4 : Int) = 2 * 2 := rfl; rw [k4]; ac_rfl
      have q : 1 * (2 * (S * S)) = 2 * (S * S) := by simp
      rw [p, q]
    have z2 : M * (4 * (S * a)) = 2 * (2 * (M * a * S)) := by
      have k4 : (4 : Int) = 2 * 2 := rfl; rw [k4]; ac_rfl
    have z3 : M * (2 * M * (a * a)) = 2 * (M * a * (M * a)) := by ac_rfl
    rw [z1, z2, z3]; omega
  -- Step 3: combine (2d+1)*hcol + 2*d*(d-1)*horth and polynomial identity
  have hpoly : (2 * d + 1) * (2 * d - 1) + 2 * d * (d - 1) * (4 * d) = 8 * d * d * d - 4 * d * d - 1 := by
    have hp := pexpr_eq_of_norm d
      (.add (.mul (.add (.mul (.const 2) .var) (.const 1)) (.sub (.mul (.const 2) .var) (.const 1)))
            (.mul (.mul (.mul (.const 2) .var) (.sub .var (.const 1))) (.mul (.const 4) .var)))
      (.sub (.sub (.mul (.mul (.mul (.const 8) .var) .var) .var) (.mul (.mul (.const 4) .var) .var)) (.const 1))
      rfl
    simpa [PExpr.eval] using hp
  let C1 := 2 * (S - b) * (S - b) + 2 * (2 * d - 1) * b * b
  let C2 := 2 * (S - a) * (S - a) + 4 * d * a * a
  have hcomb : d * (2 * d + 1) * (C1 + 2 * (d - 1) * C2) - (8 * d * d * d - 4 * d * d - 1) * S * S =
      (2 * d + 1) * (2 * d * b - S) * (2 * d * b - S) +
      4 * d * (d - 1) * ((2 * d + 1) * a - S) * ((2 * d + 1) * a - S) := by
    have step1 : (2 * d + 1) * (d * C1 - (2 * d - 1) * S * S) +
                 2 * d * (d - 1) * ((2 * d + 1) * C2 - 4 * d * S * S) =
                 (2 * d + 1) * ((2 * d * b - S) * (2 * d * b - S)) +
                 2 * d * (d - 1) * (2 * ((2 * d + 1) * a - S) * ((2 * d + 1) * a - S)) := by
      rw [hcol, horth]
    have step2 : (2 * d + 1) * (d * C1 - (2 * d - 1) * S * S) +
                 2 * d * (d - 1) * ((2 * d + 1) * C2 - 4 * d * S * S) =
                 d * (2 * d + 1) * (C1 + 2 * (d - 1) * C2) -
                 ((2 * d + 1) * (2 * d - 1) + 2 * d * (d - 1) * (4 * d)) * S * S := by
      have lhs1 : (2 * d + 1) * (d * C1 - (2 * d - 1) * S * S) =
                  (2 * d + 1) * (d * C1) - (2 * d + 1) * ((2 * d - 1) * S * S) := Int.mul_sub _ _ _
      have lhs2 : 2 * d * (d - 1) * ((2 * d + 1) * C2 - 4 * d * S * S) =
                  2 * d * (d - 1) * ((2 * d + 1) * C2) - 2 * d * (d - 1) * (4 * d * S * S) := Int.mul_sub _ _ _
      have rhs1 : d * (2 * d + 1) * (C1 + 2 * (d - 1) * C2) =
                  d * (2 * d + 1) * C1 + d * (2 * d + 1) * (2 * (d - 1) * C2) := Int.mul_add _ _ _
      have rhs2 : ((2 * d + 1) * (2 * d - 1) + 2 * d * (d - 1) * (4 * d)) * S * S =
                  (2 * d + 1) * (2 * d - 1) * S * S + 2 * d * (d - 1) * (4 * d) * S * S := by
        rw [Int.add_mul, Int.add_mul]
      have a1 : (2 * d + 1) * (d * C1) = d * (2 * d + 1) * C1 := by ac_rfl
      have a2 : 2 * d * (d - 1) * ((2 * d + 1) * C2) = d * (2 * d + 1) * (2 * (d - 1) * C2) := by ac_rfl
      have a3 : (2 * d + 1) * ((2 * d - 1) * S * S) = (2 * d + 1) * (2 * d - 1) * S * S := by ac_rfl
      have a4 : 2 * d * (d - 1) * (4 * d * S * S) = 2 * d * (d - 1) * (4 * d) * S * S := by ac_rfl
      rw [lhs1, lhs2, rhs1, rhs2, a1, a2, a3, a4]; omega
    have step3 : (2 * d + 1) * ((2 * d * b - S) * (2 * d * b - S)) =
                 (2 * d + 1) * (2 * d * b - S) * (2 * d * b - S) := by ac_rfl
    have step4 : 2 * d * (d - 1) * (2 * ((2 * d + 1) * a - S) * ((2 * d + 1) * a - S)) =
                 4 * d * (d - 1) * ((2 * d + 1) * a - S) * ((2 * d + 1) * a - S) := by
      have k4 : (4 : Int) = 2 * 2 := rfl; rw [k4]; ac_rfl
    rw [hpoly] at step2
    rw [step2, step3, step4] at step1
    exact step1
  constructor
  · exact hcomb
  · have hs1 : 0 ≤ (2 * d * b - S) * (2 * d * b - S) := sq_nonneg_int _
    have hs2 : 0 ≤ ((2 * d + 1) * a - S) * ((2 * d + 1) * a - S) := sq_nonneg_int _
    have ht1 : 0 ≤ (2 * d + 1) * ((2 * d * b - S) * (2 * d * b - S)) :=
      Int.mul_nonneg (by omega) hs1
    have ht2 : 0 ≤ 4 * d * (d - 1) * (((2 * d + 1) * a - S) * ((2 * d + 1) * a - S)) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) hs2
    have hq1 : (2 * d + 1) * (2 * d * b - S) * (2 * d * b - S) =
               (2 * d + 1) * ((2 * d * b - S) * (2 * d * b - S)) := by ac_rfl
    have hq2 : 4 * d * (d - 1) * ((2 * d + 1) * a - S) * ((2 * d + 1) * a - S) =
               4 * d * (d - 1) * (((2 * d + 1) * a - S) * ((2 * d + 1) * a - S)) := by ac_rfl
    have hnonneg : 0 ≤ (2 * d + 1) * (2 * d * b - S) * (2 * d * b - S) +
                       4 * d * (d - 1) * ((2 * d + 1) * a - S) * ((2 * d + 1) * a - S) := by
      rw [hq1, hq2]; exact Int.add_nonneg ht1 ht2
    rw [← hcomb] at hnonneg
    exact Int.le_of_sub_nonneg hnonneg

/-- Theorem 2(b) (N_Lambda = 4 Torus Symmetric 1-Step Complete-the-Square Identity, all d >= 2):
    On an N_Lambda = 4 periodic torus, the collinear pair (u - e_mu, v + e_mu) shares a
    wrap-around edge closing a length-4 Polyakov cycle, giving 2d - 1 identical pairs of
    worst-case energy 2(S - a)^2 + 4d a^2 and exact minimum E_sym >= 4d(2d-1)/(2d+1) * S^2
    with kernel constant S_d^sym = 8d/(2d+1) < 4^d. -/
theorem one_step_torus_L4_symmetric_complete_square (d a S : Int) (hd : 2 ≤ d) :
    let E_sym := (2 * d - 1) * (2 * (S - a) * (S - a) + 4 * d * a * a)
    (2 * d + 1) * E_sym - 4 * d * (2 * d - 1) * S * S =
      2 * (2 * d - 1) * ((2 * d + 1) * a - S) * ((2 * d + 1) * a - S) ∧
    4 * d * (2 * d - 1) * S * S ≤ (2 * d + 1) * E_sym ∧
    2 * (2 * d + 1) + (4 * d - 2) = 8 * d := by
  have hsq : ∀ u v : Int, (u - v) * (u - v) = u * u - 2 * (u * v) + v * v := by
    intro u v
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm v u]
    omega
  have horth : (2 * d + 1) * (2 * (S - a) * (S - a) + 4 * d * a * a) - 4 * d * S * S =
      2 * ((2 * d + 1) * a - S) * ((2 * d + 1) * a - S) := by
    have a0 : 2 * (S - a) * (S - a) = 2 * ((S - a) * (S - a)) := Int.mul_assoc _ _ _
    have a1 : 2 * ((2 * d + 1) * a - S) * ((2 * d + 1) * a - S) =
              2 * (((2 * d + 1) * a - S) * ((2 * d + 1) * a - S)) := Int.mul_assoc _ _ _
    rw [a0, a1, hsq S a, hsq ((2 * d + 1) * a) S]
    have m1 : 2 * (S * S - 2 * (S * a) + a * a) + 4 * d * a * a =
              2 * (S * S) - 4 * (S * a) + 2 * (2 * d + 1) * (a * a) := by
      simp only [Int.mul_add, Int.mul_sub, Int.add_mul]
      have w1 : 2 * (2 * (S * a)) = 4 * (S * a) := by
        have k4 : (4 : Int) = 2 * 2 := rfl; rw [k4]; ac_rfl
      have w2 : 2 * (2 * d) * (a * a) = 4 * d * a * a := by
        have k4 : (4 : Int) = 2 * 2 := rfl; rw [k4]; ac_rfl
      have w3 : 2 * 1 * (a * a) = 2 * (a * a) := by simp
      rw [w1, w2, w3]; omega
    rw [m1]
    generalize hM : 2 * d + 1 = M
    rw [Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub]
    have z1 : M * (2 * (S * S)) = 4 * d * S * S + 2 * (S * S) := by
      rw [← hM, Int.add_mul]
      have p : 2 * d * (2 * (S * S)) = 4 * d * S * S := by
        have k4 : (4 : Int) = 2 * 2 := rfl; rw [k4]; ac_rfl
      have q : 1 * (2 * (S * S)) = 2 * (S * S) := by simp
      rw [p, q]
    have z2 : M * (4 * (S * a)) = 2 * (2 * (M * a * S)) := by
      have k4 : (4 : Int) = 2 * 2 := rfl; rw [k4]; ac_rfl
    have z3 : M * (2 * M * (a * a)) = 2 * (M * a * (M * a)) := by ac_rfl
    rw [z1, z2, z3]; omega
  let C2 := 2 * (S - a) * (S - a) + 4 * d * a * a
  have hcomb : (2 * d + 1) * ((2 * d - 1) * C2) - 4 * d * (2 * d - 1) * S * S =
      2 * (2 * d - 1) * ((2 * d + 1) * a - S) * ((2 * d + 1) * a - S) := by
    have hmul := congrArg (fun z => (2 * d - 1) * z) horth
    have hl : (2 * d - 1) * ((2 * d + 1) * C2 - 4 * d * S * S) =
              (2 * d + 1) * ((2 * d - 1) * C2) - 4 * d * (2 * d - 1) * S * S := by
      rw [Int.mul_sub]
      have p1 : (2 * d - 1) * ((2 * d + 1) * C2) = (2 * d + 1) * ((2 * d - 1) * C2) := by ac_rfl
      have p2 : (2 * d - 1) * (4 * d * S * S) = 4 * d * (2 * d - 1) * S * S := by ac_rfl
      rw [p1, p2]
    have hr : (2 * d - 1) * (2 * ((2 * d + 1) * a - S) * ((2 * d + 1) * a - S)) =
              2 * (2 * d - 1) * ((2 * d + 1) * a - S) * ((2 * d + 1) * a - S) := by ac_rfl
    rw [hl, hr] at hmul
    exact hmul
  refine ⟨hcomb, ?_, by omega⟩
  have hs : 0 ≤ ((2 * d + 1) * a - S) * ((2 * d + 1) * a - S) := sq_nonneg_int _
  have hc : 0 ≤ 2 * (2 * d - 1) := by omega
  have hnn : 0 ≤ 2 * (2 * d - 1) * (((2 * d + 1) * a - S) * ((2 * d + 1) * a - S)) :=
    Int.mul_nonneg hc hs
  have hq : 2 * (2 * d - 1) * ((2 * d + 1) * a - S) * ((2 * d + 1) * a - S) =
            2 * (2 * d - 1) * (((2 * d + 1) * a - S) * ((2 * d + 1) * a - S)) := by ac_rfl
  rw [← hq, ← hcomb] at hnn
  exact Int.le_of_sub_nonneg hnn

/-- Theorem 2(c) and Proposition 4.1 (all d >= 2).
    2/(2d-1) < (2d+1)/(d(2d-1)) < c1*(d) = 4d(2d+1)/(8d^3 - 4d^2 - 1)
             < (2d+1)/(d(2d-1)) + 2/(d(2d-1)^3) < 1/(d-1).
    (The transcendental Harper-Hofstadter constant g_pi(d) lies strictly between
    the last two rational terms, proved analytically in Theorem 2(c).)
    The last two conjuncts insert the straight two-step bound C_2 strictly
    between c1* and the n=1 truncation, after clearing denominators. -/
theorem midpoint_green_hierarchy_all_d (d : Int) (hd : 2 ≤ d) :
    -- 1. 0-step < symmetric 1-step: 2d < 2d + 1
    (2 * d < 2 * d + 1) ∧
    -- 2. symmetric 1-step < optimal 1-step c1*(d): (2d+1)(8d^3 - 4d^2 - 1) < 4d^2(2d-1)(2d+1)
    ((2 * d + 1) * (8 * d * d * d - 4 * d * d - 1) < 4 * d * d * (2 * d - 1) * (2 * d + 1)) ∧
    -- 3. optimal 1-step c1*(d) < n=1 Harper-Hofstadter truncation
    (4 * d * d * (2 * d + 1) * (2 * d - 1) * (2 * d - 1) * (2 * d - 1) <
      ((2 * d + 1) * (2 * d - 1) * (2 * d - 1) + 2) * (8 * d * d * d - 4 * d * d - 1)) ∧
    -- 4. n=1 Harper-Hofstadter truncation < Bethe lattice 1/(d-1)
    ((d - 1) * ((2 * d + 1) * (2 * d - 1) * (2 * d - 1) + 2) <
      d * (2 * d - 1) * (2 * d - 1) * (2 * d - 1)) ∧
    -- c1* < C_2 < truncation
    ((4*d*(2*d+1))*(16*d*d*d*d*d-12*d*d*d+d-1) <
      (4*d*(d+1)*(2*d-1)*(2*d+1))*(8*d*d*d-4*d*d-1)) ∧
    ((4*d*(d+1)*(2*d-1)*(2*d+1))*(d*(2*d-1)*(2*d-1)*(2*d-1)) <
      ((2*d+1)*(2*d-1)*(2*d-1)+2)*(16*d*d*d*d*d-12*d*d*d+d-1)) := by
  have hd2 : 0 ≤ d - 2 := by omega
  have hp2 : 4 * d * d * (2 * d - 1) * (2 * d + 1) - (2 * d + 1) * (8 * d * d * d - 4 * d * d - 1) =
      2 * d + 1 := by
    have h := pexpr_eq_of_norm d
      (.sub (.mul (.mul (.mul (.mul (.const 4) .var) .var) (.sub (.mul (.const 2) .var) (.const 1)))
                  (.add (.mul (.const 2) .var) (.const 1)))
            (.mul (.add (.mul (.const 2) .var) (.const 1))
                  (.sub (.sub (.mul (.mul (.mul (.const 8) .var) .var) .var) (.mul (.mul (.const 4) .var) .var)) (.const 1))))
      (.add (.mul (.const 2) .var) (.const 1)) rfl
    simpa [PExpr.eval] using h
  -- Gap for (3) in terms of u = d - 2 >= 0:
  -- RHS - LHS = 8d^3 - 4d^2 + 2d - 3 = 8u^3 + 44u^2 + 82u + 49 > 0!
  have hp3 : ((2 * d + 1) * (2 * d - 1) * (2 * d - 1) + 2) * (8 * d * d * d - 4 * d * d - 1) -
      4 * d * d * (2 * d + 1) * (2 * d - 1) * (2 * d - 1) * (2 * d - 1) =
      8 * (d - 2) * (d - 2) * (d - 2) + 44 * (d - 2) * (d - 2) + 82 * (d - 2) + 49 := by
    have h := pexpr_eq_of_norm d
      (.sub (.mul (.add (.mul (.mul (.add (.mul (.const 2) .var) (.const 1)) (.sub (.mul (.const 2) .var) (.const 1)))
                              (.sub (.mul (.const 2) .var) (.const 1))) (.const 2))
                  (.sub (.sub (.mul (.mul (.mul (.const 8) .var) .var) .var) (.mul (.mul (.const 4) .var) .var)) (.const 1)))
            (.mul (.mul (.mul (.mul (.mul (.mul (.const 4) .var) .var) (.add (.mul (.const 2) .var) (.const 1)))
                              (.sub (.mul (.const 2) .var) (.const 1))) (.sub (.mul (.const 2) .var) (.const 1)))
                  (.sub (.mul (.const 2) .var) (.const 1))))
      (.add (.add (.add (.mul (.mul (.mul (.const 8) (.sub .var (.const 2))) (.sub .var (.const 2))) (.sub .var (.const 2)))
                        (.mul (.mul (.const 44) (.sub .var (.const 2))) (.sub .var (.const 2))))
                  (.mul (.const 82) (.sub .var (.const 2)))) (.const 49)) rfl
    simpa [PExpr.eval] using h
  -- Gap for (4) in terms of u = d - 2 >= 0:
  -- RHS - LHS = 4d^2 - 6d + 3 = 4u^2 + 10u + 7 > 0!
  have hp4 : d * (2 * d - 1) * (2 * d - 1) * (2 * d - 1) -
      (d - 1) * ((2 * d + 1) * (2 * d - 1) * (2 * d - 1) + 2) =
      4 * (d - 2) * (d - 2) + 10 * (d - 2) + 7 := by
    have h := pexpr_eq_of_norm d
      (.sub (.mul (.mul (.mul .var (.sub (.mul (.const 2) .var) (.const 1)))
                        (.sub (.mul (.const 2) .var) (.const 1))) (.sub (.mul (.const 2) .var) (.const 1)))
            (.mul (.sub .var (.const 1))
                  (.add (.mul (.mul (.add (.mul (.const 2) .var) (.const 1)) (.sub (.mul (.const 2) .var) (.const 1)))
                              (.sub (.mul (.const 2) .var) (.const 1))) (.const 2))))
      (.add (.add (.mul (.mul (.const 4) (.sub .var (.const 2))) (.sub .var (.const 2)))
                  (.mul (.const 10) (.sub .var (.const 2)))) (.const 7)) rfl
    simpa [PExpr.eval] using h
  have hu2 : 0 ≤ (d - 2) * (d - 2) := Int.mul_nonneg hd2 hd2
  have hu3 : 0 ≤ (d - 2) * (d - 2) * (d - 2) := Int.mul_nonneg hu2 hd2
  have h3pos : 0 < 8 * (d - 2) * (d - 2) * (d - 2) + 44 * (d - 2) * (d - 2) + 82 * (d - 2) + 49 := by
    have a1 : 0 ≤ 8 * ((d - 2) * (d - 2) * (d - 2)) := Int.mul_nonneg (by omega) hu3
    have a2 : 0 ≤ 44 * ((d - 2) * (d - 2)) := Int.mul_nonneg (by omega) hu2
    have a3 : 8 * (d - 2) * (d - 2) * (d - 2) = 8 * ((d - 2) * (d - 2) * (d - 2)) := by ac_rfl
    have a4 : 44 * (d - 2) * (d - 2) = 44 * ((d - 2) * (d - 2)) := by ac_rfl
    omega
  have h4pos : 0 < 4 * (d - 2) * (d - 2) + 10 * (d - 2) + 7 := by
    have a2 : 0 ≤ 4 * ((d - 2) * (d - 2)) := Int.mul_nonneg (by omega) hu2
    have a4 : 4 * (d - 2) * (d - 2) = 4 * ((d - 2) * (d - 2)) := by ac_rfl
    omega
  have gain : (4*d*(d+1)*(2*d-1)*(2*d+1))*(8*d*d*d-4*d*d-1) -
      (4*d*(2*d+1))*(16*d*d*d*d*d-12*d*d*d+d-1) = 8*d*(2*d+1)*(d*(d-1)+1) := by
    have h := pexpr_eq_of_norm d
      (.sub (.mul (.mul (.mul (.mul (.mul (.const 4) .var) (.add .var (.const 1))) (.sub (.mul (.const 2)
        .var) (.const 1))) (.add (.mul (.const 2) .var) (.const 1))) (.sub (.sub (.mul (.mul (.mul
        (.const 8) .var) .var) .var) (.mul (.mul (.const 4) .var) .var)) (.const 1))) (.mul (.mul (.mul
        (.const 4) .var) (.add (.mul (.const 2) .var) (.const 1))) (.sub (.add (.sub (.mul (.mul (.mul
        (.mul (.mul (.const 16) .var) .var) .var) .var) .var) (.mul (.mul (.mul (.const 12) .var) .var)
        .var)) .var) (.const 1))))
      (.mul (.mul (.mul (.const 8) .var) (.add (.mul (.const 2) .var) (.const 1))) (.add (.mul .var (.sub
        .var (.const 1))) (.const 1))) rfl
    simpa [PExpr.eval] using h
  have gap : ((2*d+1)*(2*d-1)*(2*d-1)+2)*(16*d*d*d*d*d-12*d*d*d+d-1) -
      (4*d*(d+1)*(2*d-1)*(2*d+1))*(d*(2*d-1)*(2*d-1)*(2*d-1)) =
      (((24*(d-2)+164)*(d-2)+406)*(d-2)+429)*(d-2)+159 := by
    have h := pexpr_eq_of_norm d
      (.sub (.mul (.add (.mul (.mul (.add (.mul (.const 2) .var) (.const 1)) (.sub (.mul (.const 2) .var)
        (.const 1))) (.sub (.mul (.const 2) .var) (.const 1))) (.const 2)) (.sub (.add (.sub (.mul (.mul
        (.mul (.mul (.mul (.const 16) .var) .var) .var) .var) .var) (.mul (.mul (.mul (.const 12) .var)
        .var) .var)) .var) (.const 1))) (.mul (.mul (.mul (.mul (.mul (.const 4) .var) (.add .var (.const
        1))) (.sub (.mul (.const 2) .var) (.const 1))) (.add (.mul (.const 2) .var) (.const 1))) (.mul
        (.mul (.mul .var (.sub (.mul (.const 2) .var) (.const 1))) (.sub (.mul (.const 2) .var) (.const
        1))) (.sub (.mul (.const 2) .var) (.const 1)))))
      (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.const 24) (.sub .var (.const 2))) (.const 164))
        (.sub .var (.const 2))) (.const 406)) (.sub .var (.const 2))) (.const 429)) (.sub .var (.const
        2))) (.const 159)) rfl
    simpa [PExpr.eval] using h
  have gainPos : 0 < 8*d*(2*d+1)*(d*(d-1)+1) := by
    have h := Int.mul_pos (show 0 < d by omega) (show 0 < d-1 by omega)
    exact Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
  have horner (a b : Int) (ha : 0 < a) (hb : 0 < b) : 0 < a*(d-2)+b := by
    have h := Int.mul_nonneg (Int.le_of_lt ha) hd2
    omega
  have gapPos : 0 < (((24*(d-2)+164)*(d-2)+406)*(d-2)+429)*(d-2)+159 := by
    apply horner _ _ _ (by omega)
    apply horner _ _ _ (by omega)
    apply horner _ _ _ (by omega)
    exact horner _ _ (by omega) (by omega)
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Theorem 2(b) & 3 (Exact Kernel-Projection Constant S_d and Strict Positivity for All Tori N >= 4):
    Proves S_d = 2 + 1/d + 4(d-1)/(2d+1) = (8d^2 + 1)/(d(2d+1)) and 8d^2 + 1 < d(2d+1)*4^d for all d >= 2. -/
theorem kernel_projection_constant_and_positivity_all_d :
    (∀ d : Int, 2 * d * (2 * d + 1) + (2 * d + 1) + 4 * d * (d - 1) = 8 * d * d + 1) ∧
    (∀ n : Nat, 2 ≤ n → 8 * n * n + 1 < n * (2 * n + 1) * (4 ^ n)) := by
  constructor
  · intro d
    have h := pexpr_eq_of_norm d
      (.add (.add (.mul (.mul (.const 2) .var) (.add (.mul (.const 2) .var) (.const 1)))
                  (.add (.mul (.const 2) .var) (.const 1)))
            (.mul (.mul (.const 4) .var) (.sub .var (.const 1))))
      (.add (.mul (.mul (.const 8) .var) .var) (.const 1)) rfl
    simpa [PExpr.eval] using h
  · intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 1
      · subst hk; decide
      · have hk2 : 2 ≤ k := by omega
        have ihk := ih hk2
        have hpow : 4 ^ (k + 1) = 4 * (4 ^ k) := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow]
        have hstep1 : k * (2 * k + 1) ≤ (k + 1) * (2 * (k + 1) + 1) := by
          exact Nat.mul_le_mul (by omega) (by omega)
        have hstep2 : 4 * (8 * k * k + 1) < 4 * (k * (2 * k + 1) * 4 ^ k) :=
          Nat.mul_lt_mul_of_pos_left ihk (by decide)
        have hstep3 : 4 * (k * (2 * k + 1) * 4 ^ k) ≤ (k + 1) * (2 * (k + 1) + 1) * (4 * 4 ^ k) := by
          have eq1 : 4 * (k * (2 * k + 1) * 4 ^ k) = k * (2 * k + 1) * (4 * 4 ^ k) := by ac_rfl
          rw [eq1]
          exact Nat.mul_le_mul_right (4 * 4 ^ k) hstep1
        have hquad : 8 * (k + 1) * (k + 1) + 1 ≤ 4 * (8 * k * k + 1) := by
          have h1 : 8 * (k + 1) * (k + 1) = 8 * (k * k) + 16 * k + 8 := by
            simp only [Nat.mul_add, Nat.add_mul]
            have a : 8 * k * k = 8 * (k * k) := by ac_rfl
            omega
          have h8 : 8 * k * k = 8 * (k * k) := by ac_rfl
          have hk_sq : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk2
          omega
        exact Nat.lt_of_le_of_lt hquad (Nat.lt_of_lt_of_le hstep2 hstep3)

/-- Theorem 3 (Strict Expansion Beyond the 1/(8d) Link-Space Ceiling & Exact SZZ23 Ratio Identity, all d >= 2):
    Proves 1 + c1*(d) = (8d^3 + 4d^2 + 4d - 1)/(8d^3 - 4d^2 - 1) > 1 and
    (2(d-1)/d)*(1 + c1*(d)) = 2 - (8d - 2)/(d*(8d^3 - 4d^2 - 1)) for all d >= 2. -/
theorem gauge_inv_exceeds_link_space_and_szz23_ratio_all_d (d : Int) (hd : 2 ≤ d) :
    ((8 * d * d * d - 4 * d * d - 1) + 4 * d * (2 * d + 1) = 8 * d * d * d + 4 * d * d + 4 * d - 1) ∧
    (0 < 8 * d * d * d - 4 * d * d - 1) ∧
    (0 < 4 * d * (2 * d + 1)) ∧
    (2 * (d - 1) * (8 * d * d * d + 4 * d * d + 4 * d - 1) =
      2 * d * (8 * d * d * d - 4 * d * d - 1) - (8 * d - 2)) := by
  have hd2 : 0 ≤ d - 2 := by omega
  have h1 : (8 * d * d * d - 4 * d * d - 1) + 4 * d * (2 * d + 1) =
      8 * d * d * d + 4 * d * d + 4 * d - 1 := by
    have h := pexpr_eq_of_norm d
      (.add (.sub (.sub (.mul (.mul (.mul (.const 8) .var) .var) .var) (.mul (.mul (.const 4) .var) .var)) (.const 1))
            (.mul (.mul (.const 4) .var) (.add (.mul (.const 2) .var) (.const 1))))
      (.sub (.add (.add (.mul (.mul (.mul (.const 8) .var) .var) .var) (.mul (.mul (.const 4) .var) .var))
                  (.mul (.const 4) .var)) (.const 1)) rfl
    simpa [PExpr.eval] using h
  have hden : 8 * d * d * d - 4 * d * d - 1 =
      8 * (d - 2) * (d - 2) * (d - 2) + 44 * (d - 2) * (d - 2) + 80 * (d - 2) + 47 := by
    have h := pexpr_eq_of_norm d
      (.sub (.sub (.mul (.mul (.mul (.const 8) .var) .var) .var) (.mul (.mul (.const 4) .var) .var)) (.const 1))
      (.add (.add (.add (.mul (.mul (.mul (.const 8) (.sub .var (.const 2))) (.sub .var (.const 2))) (.sub .var (.const 2)))
                        (.mul (.mul (.const 44) (.sub .var (.const 2))) (.sub .var (.const 2))))
                  (.mul (.const 80) (.sub .var (.const 2)))) (.const 47)) rfl
    simpa [PExpr.eval] using h
  have h4 : 2 * (d - 1) * (8 * d * d * d + 4 * d * d + 4 * d - 1) =
      2 * d * (8 * d * d * d - 4 * d * d - 1) - (8 * d - 2) := by
    have h := pexpr_eq_of_norm d
      (.mul (.mul (.const 2) (.sub .var (.const 1)))
            (.sub (.add (.add (.mul (.mul (.mul (.const 8) .var) .var) .var) (.mul (.mul (.const 4) .var) .var))
                        (.mul (.const 4) .var)) (.const 1)))
      (.sub (.mul (.mul (.const 2) .var)
                  (.sub (.sub (.mul (.mul (.mul (.const 8) .var) .var) .var) (.mul (.mul (.const 4) .var) .var)) (.const 1)))
            (.sub (.mul (.const 8) .var) (.const 2))) rfl
    simpa [PExpr.eval] using h
  have hu2 : 0 ≤ (d - 2) * (d - 2) := Int.mul_nonneg hd2 hd2
  have hu3 : 0 ≤ (d - 2) * (d - 2) * (d - 2) := Int.mul_nonneg hu2 hd2
  have hden_pos : 0 < 8 * d * d * d - 4 * d * d - 1 := by
    have a1 : 0 ≤ 8 * ((d - 2) * (d - 2) * (d - 2)) := Int.mul_nonneg (by omega) hu3
    have a2 : 0 ≤ 44 * ((d - 2) * (d - 2)) := Int.mul_nonneg (by omega) hu2
    have a3 : 8 * (d - 2) * (d - 2) * (d - 2) = 8 * ((d - 2) * (d - 2) * (d - 2)) := by ac_rfl
    have a4 : 44 * (d - 2) * (d - 2) = 44 * ((d - 2) * (d - 2)) := by ac_rfl
    omega
  have hnum_pos : 0 < 4 * d * (2 * d + 1) := Int.mul_pos (by omega) (by omega)
  exact ⟨h1, hden_pos, hnum_pos, h4⟩

-- =============================================================================
-- Part 2: Theorem 4(a) - Exact Algebraic Single-Loop Cotangent Identities
--         K_VV^(L)(alpha) = L*cot^2(alpha) + (L-1) for L = 4 (Q_2) and L = 3
-- =============================================================================

/-- Theorem 4(a) (L = 4 single-plaquette Q_2 exact cotangent identity):
    With t = tan(alpha/4), clearing denominators proves universally over Z[t] that
    (1/4) * [1/t^2 + ((1-t)/(1+t))^2 + t^2 + ((1+t)/(t-1))^2] = 4*cot^2(alpha) + 3,
    where cot(alpha) = (1 - 6t^2 + t^4) / (4t(1 - t^2)). -/
theorem single_loop_L4_cotangent_algebraic_identity (t : Int) :
    let t2 := t * t
    let t4 := t2 * t2
    let d1 := 1 - t2
    -- LHS * 4 * t^2 * (1 - t^2)^2:
    (d1 * d1 + t2 * (1 - t) * (1 - t) * (1 - t) * (1 - t) +
      t4 * d1 * d1 + t2 * (1 + t) * (1 + t) * (1 + t) * (1 + t)) =
    -- RHS * 4 * t^2 * (1 - t^2)^2 = (1 - 6t^2 + t^4)^2 + 12 * t^2 * (1 - t^2)^2:
    ((1 - 6 * t2 + t4) * (1 - 6 * t2 + t4) + 12 * t2 * d1 * d1) := by
  have h := pexpr_eq_of_norm t
    (.add (.add (.add
      (.mul (.sub (.const 1) (.mul .var .var)) (.sub (.const 1) (.mul .var .var)))
      (.mul (.mul (.mul (.mul (.mul .var .var) (.sub (.const 1) .var)) (.sub (.const 1) .var))
                  (.sub (.const 1) .var)) (.sub (.const 1) .var)))
      (.mul (.mul (.mul (.mul .var .var) (.mul .var .var)) (.sub (.const 1) (.mul .var .var)))
            (.sub (.const 1) (.mul .var .var))))
      (.mul (.mul (.mul (.mul (.mul .var .var) (.add (.const 1) .var)) (.add (.const 1) .var))
                  (.add (.const 1) .var)) (.add (.const 1) .var)))
    (.add
      (.mul (.add (.sub (.const 1) (.mul (.const 6) (.mul .var .var))) (.mul (.mul .var .var) (.mul .var .var)))
            (.add (.sub (.const 1) (.mul (.const 6) (.mul .var .var))) (.mul (.mul .var .var) (.mul .var .var))))
      (.mul (.mul (.mul (.const 12) (.mul .var .var)) (.sub (.const 1) (.mul .var .var)))
            (.sub (.const 1) (.mul .var .var)))) rfl
  simpa [PExpr.eval] using h

/-- Theorem 4(a) (L = 3 single-triangle reduced cotangent polynomial identity):
    With t = tan(alpha/3), after the conjugate-pair reduction over sqrt(3)
    ((1 - sqrt(3)*t)/(t + sqrt(3)))^2 + ((1 + sqrt(3)*t)/(t - sqrt(3)))^2 = 2*(3 + 22*t^2 + 3*t^4)/(3 - t^2)^2
    (verified symbolically in Layer 3), clearing denominators proves for all t in Z that
    (3 - t^2)^2 + 2*t^2*(3 + 22*t^2 + 3*t^4) = 9*(1 - 3*t^2)^2 + 6*t^2*(3 - t^2)^2. -/
theorem single_loop_L3_cotangent_algebraic_identity (t : Int) :
    let t2 := t * t
    let d3 := 3 - t2
    (d3 * d3 + 2 * t2 * (3 + 22 * t2 + 3 * t2 * t2)) =
    (9 * (1 - 3 * t2) * (1 - 3 * t2) + 6 * t2 * d3 * d3) := by
  have h := pexpr_eq_of_norm t
    (.add
      (.mul (.sub (.const 3) (.mul .var .var)) (.sub (.const 3) (.mul .var .var)))
      (.mul (.mul (.const 2) (.mul .var .var))
            (.add (.add (.const 3) (.mul (.const 22) (.mul .var .var)))
                  (.mul (.mul (.const 3) (.mul .var .var)) (.mul .var .var)))))
    (.add
      (.mul (.mul (.const 9) (.sub (.const 1) (.mul (.const 3) (.mul .var .var))))
            (.sub (.const 1) (.mul (.const 3) (.mul .var .var))))
      (.mul (.mul (.mul (.const 6) (.mul .var .var)) (.sub (.const 3) (.mul .var .var)))
            (.sub (.const 3) (.mul .var .var)))) rfl
  simpa [PExpr.eval] using h

-- =============================================================================
-- Part 3: First-Principles Exact Matrix Verification of Covariant Laplacians
--         & Midpoint Green's Operators on Q_2, Q_3, and (Z/4Z)^2 (Free & pi-Flux)
-- =============================================================================

private def dotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotInt as bs

private def transposeMat (nCols : Nat) (M : List (List Int)) : List (List Int) :=
  (List.range nCols).map fun j => M.map fun row => row.getD j 0

private def matMul (A B : List (List Int)) : List (List Int) :=
  let Bt := transposeMat (B.headD []).length B
  A.map fun rowA => Bt.map fun colB => dotInt rowA colB

private def diagEntries (M : List (List Int)) : List Int :=
  (List.range M.length).map fun i => (M.getD i []).getD i 0

private def scaledProjMat (n sDiag sOff : Int) : List (List Int) :=
  (List.range n.toNat).map fun i =>
    (List.range n.toNat).map fun j => if i == j then sDiag else sOff

private def rowSums (M : List (List Int)) : List Int :=
  M.map fun row => row.foldl (· + ·) 0

private def buildIncidence (nV : Nat) (edges : List (Nat × Nat × Int)) (midSign : Int) : List (List Int) :=
  edges.map fun (u, v, s) =>
    (List.range nV).map fun x =>
      (if x == u then (1 : Int) else 0) + (if x == v then midSign * s else 0)

-- 3a. Q_2 (4 vertices, 4 edges, free Laplacian)
def edgesQ2 : List (Nat × Nat × Int) := [(0, 1, 1), (1, 2, 1), (2, 3, 1), (3, 0, 1)]
def D_Q2 : List (List Int) := buildIncidence 4 edgesQ2 (-1)
def A_Q2 : List (List Int) := buildIncidence 4 edgesQ2 1
def Delta_Q2 : List (List Int) := matMul (transposeMat 4 D_Q2) D_Q2
def G_Q2 : List (List Int) :=
  [[5, -1, -3, -1], [-1, 5, -1, -3], [-3, -1, 5, -1], [-1, -3, -1, 5]]

/-- First-principles Q_2 Moore-Penrose certificate:
    Delta_Q2 * (G_Q2/16) = (G_Q2/16) * Delta_Q2 = I - (1/4)J, G_Q2^T = G_Q2, G_Q2 * 1 = 0
    (uniquely identifying G_Q2/16 = Delta_Q2^+), and A_e Delta_Q2^+ A_e^* = 8/16 = 1/2 on all 4 edges. -/
theorem q2_first_principles_laplacian_and_green :
    matMul Delta_Q2 G_Q2 = scaledProjMat 4 12 (-4) ∧
    matMul G_Q2 Delta_Q2 = scaledProjMat 4 12 (-4) ∧
    transposeMat 4 G_Q2 = G_Q2 ∧
    rowSums G_Q2 = List.replicate 4 0 ∧
    diagEntries (matMul (matMul A_Q2 G_Q2) (transposeMat 4 A_Q2)) = List.replicate 4 8 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

-- 3b. Q_3 (8 vertices, 12 edges, free Laplacian)
def edgesQ3 : List (Nat × Nat × Int) :=
  [(0, 4, 1), (0, 2, 1), (0, 1, 1),
   (1, 5, 1), (1, 3, 1),
   (2, 6, 1), (2, 3, 1),
   (3, 7, 1),
   (4, 6, 1), (4, 5, 1),
   (5, 7, 1),
   (6, 7, 1)]
def D_Q3 : List (List Int) := buildIncidence 8 edgesQ3 (-1)
def A_Q3 : List (List Int) := buildIncidence 8 edgesQ3 1
def Delta_Q3 : List (List Int) := matMul (transposeMat 8 D_Q3) D_Q3
def G_Q3 : List (List Int) :=
  [[ 29,   1,   1,  -7,   1,  -7,  -7, -11],
   [  1,  29,  -7,   1,  -7,   1, -11,  -7],
   [  1,  -7,  29,   1,  -7, -11,   1,  -7],
   [ -7,   1,   1,  29, -11,  -7,  -7,   1],
   [  1,  -7,  -7, -11,  29,   1,   1,  -7],
   [ -7,   1, -11,  -7,   1,  29,  -7,   1],
   [ -7, -11,   1,  -7,   1,  -7,  29,   1],
   [-11,  -7,  -7,   1,  -7,   1,   1,  29]]

/-- First-principles Q_3 Moore-Penrose certificate:
    Delta_Q3 * (G_Q3/96) = (G_Q3/96) * Delta_Q3 = I - (1/8)J, G_Q3^T = G_Q3, G_Q3 * 1 = 0
    (uniquely identifying G_Q3/96 = Delta_Q3^+), and A_e Delta_Q3^+ A_e^* = 60/96 = 5/8 on all 12 edges. -/
theorem q3_first_principles_laplacian_and_green :
    D_Q3.length = 12 ∧
    matMul Delta_Q3 G_Q3 = scaledProjMat 8 84 (-12) ∧
    matMul G_Q3 Delta_Q3 = scaledProjMat 8 84 (-12) ∧
    transposeMat 8 G_Q3 = G_Q3 ∧
    rowSums G_Q3 = List.replicate 8 0 ∧
    diagEntries (matMul (matMul A_Q3 G_Q3) (transposeMat 8 A_Q3)) = List.replicate 12 60 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- 3c. Periodic torus (Z/4Z)^2 (16 vertices, 32 edges): FREE and STAGGERED Z_2 PI-FLUX
def edgesT2L4 (piFlux : Bool) : List (Nat × Nat × Int) :=
  (List.range 4).flatMap fun x =>
    (List.range 4).flatMap fun y =>
      let u := 4 * x + y
      let v0 := 4 * ((x + 1) % 4) + y
      let v1 := 4 * x + ((y + 1) % 4)
      let s1 : Int := if piFlux && (x % 2 == 1) then -1 else 1
      [(u, v0, 1), (u, v1, s1)]

def D_T2_pi : List (List Int) := buildIncidence 16 (edgesT2L4 true) (-1)
def A_T2_pi : List (List Int) := buildIncidence 16 (edgesT2L4 true) 1
def Delta_T2_pi : List (List Int) := matMul (transposeMat 16 D_T2_pi) D_T2_pi
def G_T2_pi : List (List Int) :=
  [[17, 5, 3, 5, 5, 0, 1, 0, 3, 1, 1, 1, 5, 0, 1, 0],
   [5, 17, 5, 3, 0, 5, 0, 1, 1, 3, 1, 1, 0, 5, 0, 1],
   [3, 5, 17, 5, 1, 0, 5, 0, 1, 1, 3, 1, 1, 0, 5, 0],
   [5, 3, 5, 17, 0, 1, 0, 5, 1, 1, 1, 3, 0, 1, 0, 5],
   [5, 0, 1, 0, 17, -5, 3, -5, 5, 0, 1, 0, 3, -1, 1, -1],
   [0, 5, 0, 1, -5, 17, -5, 3, 0, 5, 0, 1, -1, 3, -1, 1],
   [1, 0, 5, 0, 3, -5, 17, -5, 1, 0, 5, 0, 1, -1, 3, -1],
   [0, 1, 0, 5, -5, 3, -5, 17, 0, 1, 0, 5, -1, 1, -1, 3],
   [3, 1, 1, 1, 5, 0, 1, 0, 17, 5, 3, 5, 5, 0, 1, 0],
   [1, 3, 1, 1, 0, 5, 0, 1, 5, 17, 5, 3, 0, 5, 0, 1],
   [1, 1, 3, 1, 1, 0, 5, 0, 3, 5, 17, 5, 1, 0, 5, 0],
   [1, 1, 1, 3, 0, 1, 0, 5, 5, 3, 5, 17, 0, 1, 0, 5],
   [5, 0, 1, 0, 3, -1, 1, -1, 5, 0, 1, 0, 17, -5, 3, -5],
   [0, 5, 0, 1, -1, 3, -1, 1, 0, 5, 0, 1, -5, 17, -5, 3],
   [1, 0, 5, 0, 1, -1, 3, -1, 1, 0, 5, 0, 3, -5, 17, -5],
   [0, 1, 0, 5, -1, 1, -1, 3, 0, 1, 0, 5, -5, 3, -5, 17]]

/-- First-principles (Z/4Z)^2 staggered Z_2 pi-flux certificate:
    Delta_pi * (G_pi/48) = I_16 (strictly invertible), and A_e Delta_pi^{-1} A_e^* = 44/48 = 11/12
    on all 32 edges, matching the exact Harper-Hofstadter L=4 Bloch sum. -/
theorem t2_L4_pi_flux_first_principles_exact :
    D_T2_pi.length = 32 ∧
    matMul Delta_T2_pi G_T2_pi = scaledProjMat 16 48 0 ∧
    diagEntries (matMul (matMul A_T2_pi G_T2_pi) (transposeMat 16 A_T2_pi)) = List.replicate 32 44 := by
  exact ⟨rfl, rfl, rfl⟩

def D_T2_free : List (List Int) := buildIncidence 16 (edgesT2L4 false) (-1)
def A_T2_free : List (List Int) := buildIncidence 16 (edgesT2L4 false) 1
def Delta_T2_free : List (List Int) := matMul (transposeMat 16 D_T2_free) D_T2_free
def G_T2_free : List (List Int) :=
  [[103, 13, -9, 13, 13, -9, -19, -9, -9, -19, -25, -19, 13, -9, -19, -9],
   [13, 103, 13, -9, -9, 13, -9, -19, -19, -9, -19, -25, -9, 13, -9, -19],
   [-9, 13, 103, 13, -19, -9, 13, -9, -25, -19, -9, -19, -19, -9, 13, -9],
   [13, -9, 13, 103, -9, -19, -9, 13, -19, -25, -19, -9, -9, -19, -9, 13],
   [13, -9, -19, -9, 103, 13, -9, 13, 13, -9, -19, -9, -9, -19, -25, -19],
   [-9, 13, -9, -19, 13, 103, 13, -9, -9, 13, -9, -19, -19, -9, -19, -25],
   [-19, -9, 13, -9, -9, 13, 103, 13, -19, -9, 13, -9, -25, -19, -9, -19],
   [-9, -19, -9, 13, 13, -9, 13, 103, -9, -19, -9, 13, -19, -25, -19, -9],
   [-9, -19, -25, -19, 13, -9, -19, -9, 103, 13, -9, 13, 13, -9, -19, -9],
   [-19, -9, -19, -25, -9, 13, -9, -19, 13, 103, 13, -9, -9, 13, -9, -19],
   [-25, -19, -9, -19, -19, -9, 13, -9, -9, 13, 103, 13, -19, -9, 13, -9],
   [-19, -25, -19, -9, -9, -19, -9, 13, 13, -9, 13, 103, -9, -19, -9, 13],
   [13, -9, -19, -9, -9, -19, -25, -19, 13, -9, -19, -9, 103, 13, -9, 13],
   [-9, 13, -9, -19, -19, -9, -19, -25, -9, 13, -9, -19, 13, 103, 13, -9],
   [-19, -9, 13, -9, -25, -19, -9, -19, -19, -9, 13, -9, -9, 13, 103, 13],
   [-9, -19, -9, 13, -19, -25, -19, -9, -9, -19, -9, 13, 13, -9, 13, 103]]

/-- First-principles (Z/4Z)^2 free Laplacian Moore-Penrose certificate:
    Delta_free * (G_free/384) = (G_free/384) * Delta_free = I_16 - (1/16)J, G_free^T = G_free,
    G_free * 1 = 0 (uniquely identifying G_free/384 = Delta_free^+), and
    A_e Delta_free^+ A_e^* = 232/384 = 29/48 on all 32 edges. -/
theorem t2_L4_free_first_principles_exact :
    matMul Delta_T2_free G_T2_free = scaledProjMat 16 360 (-24) ∧
    matMul G_T2_free Delta_T2_free = scaledProjMat 16 360 (-24) ∧
    transposeMat 16 G_T2_free = G_T2_free ∧
    rowSums G_T2_free = List.replicate 16 0 ∧
    diagEntries (matMul (matMul A_T2_free G_T2_free) (transposeMat 16 A_T2_free)) = List.replicate 32 232 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

-- =============================================================================
-- Part 4: Lemma 2.2 and Theorem 4(b) - Wilson and improved actions
--         (Derived Directly from Symbolic M_naive & M_imp Definitions)
-- =============================================================================

/-- Naive per-loop Hessian upper bound 8(d-1)|c0| + 36(d-1)|c1| (cleared common denominator). -/
def mNaive (d ac0 ac1 : Int) : Int :=
  8 * (d - 1) * ac0 + 36 * (d - 1) * ac1

/-- Divergence-corrected O(a^2)-improved Hessian upper bound M_imp(d; c0, c1). -/
def mImp (d ac0 ac1 : Int) : Int :=
  if 2 * (d - 2) * ac1 ≤ ac0 then
    4 * d * ac0 + (20 * d - 12) * ac1
  else
    4 * (d - 1) * ac0 + 28 * (d - 1) * ac1

/-- Exact 4D O'Neill boost factor 1 + c1*(4) = 197 / 149. -/
def boost4Num : Int := 8 * 4 * 4 * 4 + 4 * 4 * 4 + 4 * 4 - 1
def boost4Den : Int := 8 * 4 * 4 * 4 - 4 * 4 * 4 - 1

/-- Sum over unordered pairs of directions, with one term per plaquette orientation. -/
def pairEnergy : List Int → Int
  | [] => 0
  | a :: cs => (cs.map fun b => (a - b) * (a - b)).sum + pairEnergy cs

private theorem pairEnergy_row (a : Int) (cs : List Int) :
    (cs.map fun b => (a - b) * (a - b)).sum =
    (cs.length : Int) * (a * a) + (cs.map fun b => b * b).sum - 2 * a * cs.sum := by
  induction cs with
  | nil => simp
  | cons b cs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add,
      Int.natCast_one, ih]
    simp only [Int.add_mul, Int.one_mul, Int.mul_add, Int.sub_mul,
      Int.mul_sub, Int.mul_comm b a, Int.mul_assoc 2]
    omega

/-- Appendix A, Step 4(a). The coefficient identity for the horizontal
    checkerboard, before imposing zero sum. This is integer algebra only. -/
theorem wilson_checkerboard_pair_identity (cs : List Int) :
    pairEnergy cs = (cs.length : Int) * (cs.map fun a => a * a).sum - cs.sum * cs.sum := by
  induction cs with
  | nil => simp [pairEnergy]
  | cons a cs ih =>
    simp only [pairEnergy, pairEnergy_row, ih, List.map_cons, List.sum_cons,
      List.length_cons, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul,
      Int.mul_add, Int.mul_comm cs.sum a, Int.mul_assoc 2]
    omega

/-- Lemma 2.2 / Appendix A (Exact L = 6 Rectangle Circulant Polynomial Identity, all x in Z):
    With x = sin^2(alpha) and y = 1 - x = cos^2(alpha), the Chebyshev inequality
    (6 - 4x)^2 - (1 - x) U_5(sqrt(1 - x))^2 >= 0 follows from the exact polynomial identity
    (6 - 4x)^2 - 4 y^2 (16 y^2 - 16 y + 3)^2 = 4 x (16 y^2 + 1) (6 y^4 + 3 x y^3 + 5 x^2 y^2 + 9 x^3 y + x^4),
    certified universally over Z[x] (and hence over R[x]) by normalized polynomial reflection. -/
theorem lemma22_rectangle_L6_polynomial_identity (x : Int) :
    let y := 1 - x
    (6 - 4 * x) * (6 - 4 * x) -
      4 * (y * y) * ((16 * (y * y) - 16 * y + 3) * (16 * (y * y) - 16 * y + 3)) =
    4 * x * (16 * (y * y) + 1) *
      (6 * (y * y * y * y) + 3 * x * (y * y * y) + 5 * (x * x) * (y * y) +
       9 * (x * x * x) * y + x * x * x * x) := by
  dsimp only
  have hx : x = 1 - (1 - x) := by omega
  generalize hy : 1 - x = y
  rw [hy] at hx
  rw [hx]
  have h64 : 6 - 4 * (1 - y) = 2 + 4 * y := by omega
  rw [h64]
  let ey : PExpr := .var
  let ex : PExpr := .sub (.const 1) .var
  let ey2 : PExpr := .mul ey ey
  let ey3 : PExpr := .mul ey2 ey
  let ey4 : PExpr := .mul ey3 ey
  let ex2 : PExpr := .mul ex ex
  let ex3 : PExpr := .mul ex2 ex
  let ex4 : PExpr := .mul ex3 ex
  -- Step 1: 6y^4 + 3(1-y)y^3 + 5(1-y)^2 y^2 + 9(1-y)^3 y + (1-y)^4 = 16y^3 - 16y^2 + 5y + 1
  let f2 : PExpr :=
    .add (.add (.add (.add (.mul (.const 6) ey4)
                           (.mul (.mul (.const 3) ex) ey3))
                     (.mul (.mul (.const 5) ex2) ey2))
               (.mul (.mul (.const 9) ex3) ey))
         ex4
  let f2s : PExpr :=
    .add (.add (.sub (.mul (.const 16) ey3) (.mul (.const 16) ey2)) (.mul (.const 5) ey)) (.const 1)
  have h1 : 6 * (y * y * y * y) + 3 * (1 - y) * (y * y * y) + 5 * ((1 - y) * (1 - y)) * (y * y) +
            9 * ((1 - y) * (1 - y) * (1 - y)) * y + (1 - y) * (1 - y) * (1 - y) * (1 - y) =
            16 * (y * y * y) - 16 * (y * y) + 5 * y + 1 := by
    have hp := pexpr_eq_of_norm y f2 f2s rfl
    simpa [PExpr.eval, ey, ex, ey2, ey3, ey4, ex2, ex3, ex4, f2, f2s] using hp
  rw [h1]
  -- Step 2: difference of squares (1+2y)^2 - (y*(16y^2-16y+3))^2 = (1-y)(16y^2+1)(16y^3-16y^2+5y+1)
  have hdiff : ∀ u v : Int, u * u - v * v = (u - v) * (u + v) := by
    intro u v
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm v u]
    omega
  have hL : (2 + 4 * y) * (2 + 4 * y) -
            4 * (y * y) * ((16 * (y * y) - 16 * y + 3) * (16 * (y * y) - 16 * y + 3)) =
            4 * ((1 + 2 * y) * (1 + 2 * y) -
                 (y * (16 * (y * y) - 16 * y + 3)) * (y * (16 * (y * y) - 16 * y + 3))) := by
    have a1 : (2 + 4 * y) * (2 + 4 * y) = 4 * ((1 + 2 * y) * (1 + 2 * y)) := by
      have k : 2 + 4 * y = 2 * (1 + 2 * y) := by omega
      have k4 : (4 : Int) = 2 * 2 := rfl
      rw [k, k4]; ac_rfl
    have a2 : 4 * (y * y) * ((16 * (y * y) - 16 * y + 3) * (16 * (y * y) - 16 * y + 3)) =
              4 * ((y * (16 * (y * y) - 16 * y + 3)) * (y * (16 * (y * y) - 16 * y + 3))) := by ac_rfl
    rw [a1, a2, Int.mul_sub]
  have hyA : y * (16 * (y * y) - 16 * y + 3) = 16 * (y * y * y) - 16 * (y * y) + 3 * y := by
    simp only [Int.mul_add, Int.mul_sub]
    have u1 : y * (16 * (y * y)) = 16 * (y * y * y) := by ac_rfl
    have u2 : y * (16 * y) = 16 * (y * y) := by ac_rfl
    have u3 : y * 3 = 3 * y := by ac_rfl
    rw [u1, u2, u3]
  have hf1 : (1 - y) * (16 * (y * y) + 1) = 1 + 2 * y - (16 * (y * y * y) - 16 * (y * y) + 3 * y) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    have u1 : 1 * (16 * (y * y)) = 16 * (y * y) := by simp
    have u2 : y * (16 * (y * y)) = 16 * (y * y * y) := by ac_rfl
    rw [u1, u2]; omega
  have hf2 : 1 + 2 * y + (16 * (y * y * y) - 16 * (y * y) + 3 * y) =
             16 * (y * y * y) - 16 * (y * y) + 5 * y + 1 := by omega
  rw [hL, hdiff, hyA, ← hf1, hf2]
  ac_rfl

/-- Theorem 4(b): Derived directly from `mNaive`, `mImp`, `boost4Num`, and `boost4Den`,
    proving that gauge-invariant O'Neill Bakry-Emery strictly exceeds 2x the direct per-loop
    link-space baseline `mNaive` for 4D tree-level Symanzik (5/3, -1/12), Iwasaki (3.648, -0.331),
    and canonical QCD-TARO DBW2 (12.2704, -1.4088). -/
theorem improved_4d_breaks_2x_naive_from_defs :
    boost4Num = 591 ∧ boost4Den = 447 ∧
    -- Symanzik: c0 = 20/12, |c1| = 1/12
    (2 * boost4Den * mImp 4 20 1 < boost4Num * mNaive 4 20 1) ∧
    -- Iwasaki: c0 = 3648/1000, |c1| = 331/1000
    (2 * boost4Den * mImp 4 3648 331 < boost4Num * mNaive 4 3648 331) ∧
    -- DBW2 (QCD-TARO): c0 = 122704/10000, |c1| = 14088/10000
    (2 * boost4Den * mImp 4 122704 14088 < boost4Num * mNaive 4 122704 14088) := by
  decide

end M4Paper25
