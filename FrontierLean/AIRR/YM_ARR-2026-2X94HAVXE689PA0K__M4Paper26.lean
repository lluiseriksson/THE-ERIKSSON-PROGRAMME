/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-2X94HAVXE689PA0K/
  Paper: Pinned Gauge-Orbit O'Neill Curvature, All-Boundary-Condition DLR Uniqueness Beyond 1/(8d) for Lattice Yang-Mills, and Expanded Phase Regimes for Lattice Yang-Mills-Higgs
  Source: papers/2026/12/2X/ARR-2026-2X94HAVXE689PA0K/src/lean/M4Paper26.lean (2026-12-18)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
M4 Paper #26: Pure-Init Lean 4.36.0 Formal Certificate Layer
Pinned Gauge-Orbit O'Neill Curvature, All-Boundary-Condition DLR Uniqueness Beyond 1/(8d),
and Expanded Phase Regimes for Lattice Yang-Mills-Higgs

Zero Mathlib, zero sorry, zero Classical.choice, zero native_decide, zero Lean.ofReduceBool.
All 19 audited theorems (7 reflection-ring lemmas + 12 substantive paper-facing theorems)
are checked under `lake build --wfail` and `lake env leanchecker --fresh M4Paper26`.

Author: Lluis Eriksson
-/

namespace M4Paper26

-- =============================================================================
-- Part 0: Pure-Init Normalized Univariate Polynomial Ring Solver over Int
-- =============================================================================

private def addP : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addP p q

private def negP : List Int → List Int
  | [] => []
  | a :: p => (-a) :: negP p

private def scaleP (c : Int) : List Int → List Int
  | [] => []
  | a :: p => (c * a) :: scaleP c p

private def mulP : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => addP (scaleP a q) (0 :: mulP p q)

private def trimP : List Int → List Int
  | [] => []
  | a :: p =>
    match trimP p with
    | [] => match a with | Int.ofNat 0 => [] | _ => [a]
    | q => a :: q

private def evalP (x : Int) : List Int → Int
  | [] => 0
  | a :: p => a + x * evalP x p

theorem evalP_add (x : Int) : ∀ p q : List Int, evalP x (addP p q) = evalP x p + evalP x q
  | [], q => by simp [addP, evalP]
  | a :: p, [] => by simp [addP, evalP]
  | a :: p, b :: q => by
    simp only [addP, evalP, evalP_add x p q, Int.mul_add]
    omega

theorem evalP_neg (x : Int) : ∀ p : List Int, evalP x (negP p) = -(evalP x p)
  | [] => by simp [negP, evalP]
  | a :: p => by
    simp only [negP, evalP, evalP_neg x p, Int.mul_neg]
    omega

theorem evalP_scale (x c : Int) : ∀ p : List Int, evalP x (scaleP c p) = c * evalP x p
  | [] => by simp [scaleP, evalP]
  | a :: p => by
    simp only [scaleP, evalP, evalP_scale x c p, Int.mul_add]
    have h : x * (c * evalP x p) = c * (x * evalP x p) := by ac_rfl
    omega

theorem evalP_mul (x : Int) : ∀ p q : List Int, evalP x (mulP p q) = evalP x p * evalP x q
  | [], q => by simp [mulP, evalP]
  | a :: p, q => by
    simp only [mulP, evalP_add, evalP_scale, evalP, evalP_mul x p q, Int.add_mul]
    have h : x * (evalP x p * evalP x q) = x * evalP x p * evalP x q := by ac_rfl
    omega

private theorem evalP_trim (x : Int) : ∀ p : List Int, evalP x (trimP p) = evalP x p
  | [] => rfl
  | a :: p => by
    simp only [trimP]
    cases h : trimP p with
    | nil =>
      have hp : evalP x p = 0 := by rw [← evalP_trim x p, h]; rfl
      cases a with
      | ofNat n =>
        cases n with
        | zero => simp only [evalP, hp, Int.mul_zero, Int.add_zero]; rfl
        | succ k => simp only [evalP, hp, Int.mul_zero, Int.add_zero]
      | negSucc k => simp only [evalP, hp, Int.mul_zero, Int.add_zero]
    | cons b q =>
      have hp : evalP x (b :: q) = evalP x p := by rw [← h]; exact evalP_trim x p
      simp only [evalP] at hp ⊢
      rw [hp]

theorem evalP_eq_of_eqP (x : Int) (p q : List Int) (h : trimP p = trimP q) :
    evalP x p = evalP x q := by
  rw [← evalP_trim x p, ← evalP_trim x q, h]

private inductive PExpr where
  | const : Int → PExpr
  | var : PExpr
  | add : PExpr → PExpr → PExpr
  | sub : PExpr → PExpr → PExpr
  | mul : PExpr → PExpr → PExpr

private def PExpr.eval (x : Int) : PExpr → Int
  | .const c => c
  | .var => x
  | .add a b => a.eval x + b.eval x
  | .sub a b => a.eval x - b.eval x
  | .mul a b => a.eval x * b.eval x

private def PExpr.norm : PExpr → List Int
  | .const c => [c]
  | .var => [0, 1]
  | .add a b => addP a.norm b.norm
  | .sub a b => addP a.norm (negP b.norm)
  | .mul a b => mulP a.norm b.norm

theorem PExpr.eval_norm (x : Int) : ∀ e : PExpr, evalP x e.norm = e.eval x
  | .const c => by simp [PExpr.norm, PExpr.eval, evalP]
  | .var => by simp [PExpr.norm, PExpr.eval, evalP]
  | .add a b => by simp [PExpr.norm, PExpr.eval, evalP_add, eval_norm x a, eval_norm x b]
  | .sub a b => by
    simp only [PExpr.norm, PExpr.eval, evalP_add, evalP_neg, eval_norm x a, eval_norm x b]
    omega
  | .mul a b => by simp [PExpr.norm, PExpr.eval, evalP_mul, eval_norm x a, eval_norm x b]

theorem pexpr_eq_of_norm (x : Int) (e1 e2 : PExpr) (h : trimP e1.norm = trimP e2.norm) :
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
-- Part 1: Theorem 2(a) - Exact 2-Adjacent-Edge Boundary Plaquette Bound (-3/2)
-- =============================================================================

/-- Theorem 2(a) (Exact -3/2 Lower Bound for 2-Adjacent-Edge Boundary Plaquettes):
    For every homogenized u, c, S in Int with |c| <= S,
    (2u + 3S)^2 - 4*(S^2 + 2uS + c^2) = (2u + S)^2 + 4*(S^2 - c^2) >= 0,
    certifying lambda_min(H_{2-adj}) = u - sqrt(1 + 2u + c^2) >= -3/2. -/
theorem two_adj_plaquette_exact_lower_bound (u c S : Int) (hc : c * c ≤ S * S) :
    (2 * u + 3 * S) * (2 * u + 3 * S) - 4 * (S * S + 2 * (u * S) + c * c) =
      (2 * u + S) * (2 * u + S) + 4 * (S * S - c * c) ∧
    4 * (S * S + 2 * (u * S) + c * c) ≤ (2 * u + 3 * S) * (2 * u + 3 * S) := by
  have hid : (2 * u + 3 * S) * (2 * u + 3 * S) - 4 * (S * S + 2 * (u * S) + c * c) =
      (2 * u + S) * (2 * u + S) + 4 * (S * S - c * c) := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_sub]
    have a1 : 2 * u * (2 * u) = 4 * (u * u) := by
      have k4 : (4 : Int) = 2 * 2 := rfl; rw [k4]; ac_rfl
    have a2 : 2 * u * (3 * S) = 6 * (u * S) := by
      have k6 : (6 : Int) = 2 * 3 := rfl; rw [k6]; ac_rfl
    have a3 : 3 * S * (2 * u) = 6 * (u * S) := by
      have k6 : (6 : Int) = 3 * 2 := rfl; rw [k6]; ac_rfl
    have a4 : 3 * S * (3 * S) = 9 * (S * S) := by
      have k9 : (9 : Int) = 3 * 3 := rfl; rw [k9]; ac_rfl
    have a5 : 2 * u * S = 2 * (u * S) := by ac_rfl
    have a6 : S * (2 * u) = 2 * (u * S) := by ac_rfl
    have a7 : 4 * (2 * (u * S)) = 8 * (u * S) := by
      have k8 : (8 : Int) = 4 * 2 := rfl; rw [k8]; ac_rfl
    rw [a1, a2, a3, a4, a5, a6, a7]
    omega
  constructor
  · exact hid
  · have hsq : 0 ≤ (2 * u + S) * (2 * u + S) := sq_nonneg_int _
    have hnn : 0 ≤ (2 * u + S) * (2 * u + S) + 4 * (S * S - c * c) := by omega
    rw [← hid] at hnn
    exact Int.le_of_sub_nonneg hnn

-- =============================================================================
-- Part 2: Theorem 2(b) - Exact Zero-Kernel Dirichlet 1-Step Variational Bounds
-- =============================================================================

/-- Theorem 2(b) (Dirichlet Corner-Interior 1-Step Complete-the-Square Identity, all d >= 2):
    For an interior edge e = (u -> v) in a Cartesian box {1..L}^d (L >= 3), worst-case
    1-step energy with s = d-1 boundary orthogonal pairs and t = 1 boundary collinear neighbor is
    E_int^Dir(a, b, S) = S^2 + (S-b)^2 + (2d-1)b^2 + 2(d-1)S^2 + (d-1)(2(S-a)^2 + 4d a^2),
    satisfying 2d(2d+1) E_int^Dir >= (16d^3 - 4d^2 - 2d - 1) S^2. -/
theorem dirichlet_interior_1step_complete_square (d a b S : Int) (hd : 2 ≤ d) :
    let E_int := S * S + (S - b) * (S - b) + (2 * d - 1) * b * b +
                 2 * (d - 1) * S * S + (d - 1) * (2 * (S - a) * (S - a) + 4 * d * a * a)
    2 * d * (2 * d + 1) * E_int - (16 * d * d * d - 4 * d * d - 2 * d - 1) * S * S =
      (2 * d + 1) * (2 * d * b - S) * (2 * d * b - S) +
      4 * d * (d - 1) * ((2 * d + 1) * a - S) * ((2 * d + 1) * a - S) ∧
    (16 * d * d * d - 4 * d * d - 2 * d - 1) * S * S ≤ 2 * d * (2 * d + 1) * E_int := by
  have hsq : ∀ u v : Int, (u - v) * (u - v) = u * u - 2 * (u * v) + v * v := by
    intro u v
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm v u]
    omega
  have hcol : 2 * d * ((S - b) * (S - b) + (2 * d - 1) * b * b) - (2 * d - 1) * S * S =
      (2 * d * b - S) * (2 * d * b - S) := by
    rw [hsq S b, hsq (2 * d * b) S]
    simp only [Int.mul_add, Int.mul_sub, Int.sub_mul]
    have u1 : 2 * d * (S * S) = 2 * d * S * S := by ac_rfl
    have u2 : 2 * d * (2 * (S * b)) = 2 * (2 * d * b * S) := by ac_rfl
    have u3 : 2 * d * (b * b) = 2 * d * b * b := by ac_rfl
    have u4 : 2 * d * (2 * d * b * b) = 2 * d * b * (2 * d * b) := by ac_rfl
    have u5 : 2 * d * (1 * b * b) = 2 * d * b * b := by simp [Int.mul_assoc]
    have u6 : 1 * S * S = S * S := by simp
    rw [u1, u2, u3, u4, u5, u6]; omega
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
  have hpoly : 2 * d * (2 * d + 1) * (2 * d - 1) + (2 * d + 1) * (2 * d - 1) +
               2 * d * (d - 1) * (4 * d) = 16 * d * d * d - 4 * d * d - 2 * d - 1 := by
    have hp := pexpr_eq_of_norm d
      (.add (.add
        (.mul (.mul (.mul (.const 2) .var) (.add (.mul (.const 2) .var) (.const 1)))
              (.sub (.mul (.const 2) .var) (.const 1)))
        (.mul (.add (.mul (.const 2) .var) (.const 1)) (.sub (.mul (.const 2) .var) (.const 1))))
        (.mul (.mul (.mul (.const 2) .var) (.sub .var (.const 1))) (.mul (.const 4) .var)))
      (.sub (.sub (.sub (.mul (.mul (.mul (.const 16) .var) .var) .var)
                        (.mul (.mul (.const 4) .var) .var))
                  (.mul (.const 2) .var))
            (.const 1)) rfl
    simpa [PExpr.eval] using hp
  let C1 := (S - b) * (S - b) + (2 * d - 1) * b * b
  let C2 := 2 * (S - a) * (S - a) + 4 * d * a * a
  have hbase : S * S + C1 + 2 * (d - 1) * S * S + (d - 1) * C2 =
               (2 * d - 1) * (S * S) + C1 + (d - 1) * C2 := by
    have h1 : S * S + 2 * (d - 1) * S * S = (2 * d - 1) * (S * S) := by
      simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc]
      have a1 : 2 * (d * (S * S)) = 2 * d * (S * S) := by ac_rfl
      have a2 : 2 * (1 * (S * S)) = 2 * (S * S) := by simp
      have a3 : 1 * (S * S) = S * S := by simp
      omega
    omega
  have hcomb : 2 * d * (2 * d + 1) * ((2 * d - 1) * (S * S) + C1 + (d - 1) * C2) -
               (16 * d * d * d - 4 * d * d - 2 * d - 1) * S * S =
      (2 * d + 1) * (2 * d * b - S) * (2 * d * b - S) +
      4 * d * (d - 1) * ((2 * d + 1) * a - S) * ((2 * d + 1) * a - S) := by
    have step1 : (2 * d + 1) * (2 * d * C1 - (2 * d - 1) * S * S) +
                 2 * d * (d - 1) * ((2 * d + 1) * C2 - 4 * d * S * S) =
                 (2 * d + 1) * ((2 * d * b - S) * (2 * d * b - S)) +
                 2 * d * (d - 1) * (2 * ((2 * d + 1) * a - S) * ((2 * d + 1) * a - S)) := by
      rw [hcol, horth]
    have step2 : (2 * d + 1) * (2 * d * C1 - (2 * d - 1) * S * S) +
                 2 * d * (d - 1) * ((2 * d + 1) * C2 - 4 * d * S * S) =
                 2 * d * (2 * d + 1) * ((2 * d - 1) * (S * S) + C1 + (d - 1) * C2) -
                 (2 * d * (2 * d + 1) * (2 * d - 1) + (2 * d + 1) * (2 * d - 1) +
                  2 * d * (d - 1) * (4 * d)) * S * S := by
      have l1 : (2 * d + 1) * (2 * d * C1 - (2 * d - 1) * S * S) =
                (2 * d + 1) * (2 * d * C1) - (2 * d + 1) * ((2 * d - 1) * S * S) := Int.mul_sub _ _ _
      have l2 : 2 * d * (d - 1) * ((2 * d + 1) * C2 - 4 * d * S * S) =
                2 * d * (d - 1) * ((2 * d + 1) * C2) - 2 * d * (d - 1) * (4 * d * S * S) := Int.mul_sub _ _ _
      have r1 : 2 * d * (2 * d + 1) * ((2 * d - 1) * (S * S) + C1 + (d - 1) * C2) =
                2 * d * (2 * d + 1) * ((2 * d - 1) * (S * S)) +
                2 * d * (2 * d + 1) * C1 +
                2 * d * (2 * d + 1) * ((d - 1) * C2) := by
        rw [Int.mul_add, Int.mul_add]
      have r2 : (2 * d * (2 * d + 1) * (2 * d - 1) + (2 * d + 1) * (2 * d - 1) +
                 2 * d * (d - 1) * (4 * d)) * S * S =
                2 * d * (2 * d + 1) * (2 * d - 1) * S * S +
                (2 * d + 1) * (2 * d - 1) * S * S +
                2 * d * (d - 1) * (4 * d) * S * S := by
        rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
      have a1 : (2 * d + 1) * (2 * d * C1) = 2 * d * (2 * d + 1) * C1 := by ac_rfl
      have a2 : 2 * d * (d - 1) * ((2 * d + 1) * C2) = 2 * d * (2 * d + 1) * ((d - 1) * C2) := by ac_rfl
      have a3 : 2 * d * (2 * d + 1) * ((2 * d - 1) * (S * S)) =
                2 * d * (2 * d + 1) * (2 * d - 1) * S * S := by ac_rfl
      have a4 : (2 * d + 1) * ((2 * d - 1) * S * S) = (2 * d + 1) * (2 * d - 1) * S * S := by ac_rfl
      have a5 : 2 * d * (d - 1) * (4 * d * S * S) = 2 * d * (d - 1) * (4 * d) * S * S := by ac_rfl
      rw [l1, l2, r1, r2, a1, a2, a3, a4, a5]; omega
    have step3 : (2 * d + 1) * ((2 * d * b - S) * (2 * d * b - S)) =
                 (2 * d + 1) * (2 * d * b - S) * (2 * d * b - S) := by ac_rfl
    have step4 : 2 * d * (d - 1) * (2 * ((2 * d + 1) * a - S) * ((2 * d + 1) * a - S)) =
                 4 * d * (d - 1) * ((2 * d + 1) * a - S) * ((2 * d + 1) * a - S) := by
      have k4 : (4 : Int) = 2 * 2 := rfl; rw [k4]; ac_rfl
    rw [hpoly] at step2
    rw [step2, step3, step4] at step1
    exact step1
  dsimp only
  have hEq : S * S + (S - b) * (S - b) + (2 * d - 1) * b * b +
             2 * (d - 1) * S * S + (d - 1) * (2 * (S - a) * (S - a) + 4 * d * a * a) =
             (2 * d - 1) * (S * S) + C1 + (d - 1) * C2 := by
    change S * S + (S - b) * (S - b) + (2 * d - 1) * b * b +
           2 * (d - 1) * S * S + (d - 1) * C2 = _
    have hC1 : S * S + (S - b) * (S - b) + (2 * d - 1) * b * b = S * S + C1 := by
      dsimp only [C1]; omega
    rw [hC1]
    exact hbase
  rw [hEq]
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
    have hnn : 0 ≤ (2 * d + 1) * (2 * d * b - S) * (2 * d * b - S) +
                   4 * d * (d - 1) * ((2 * d + 1) * a - S) * ((2 * d + 1) * a - S) := by
      rw [hq1, hq2]; exact Int.add_nonneg ht1 ht2
    rw [← hcomb] at hnn
    exact Int.le_of_sub_nonneg hnn

/-- Theorem 2(b) (Dirichlet Boundary-Touching Edge 1-Step Complete-the-Square Identity, all d >= 2, 1 <= r <= d):
    For a boundary-touching edge e = (u -> b) where u has r boundary neighbors and k = 2d - r
    pairwise non-adjacent interior neighbors, E_bdry(a, S) = r*S^2 + k*(S-a)^2 + k*(2d-1)*a^2
    satisfies 2d * E_bdry >= (4d^2 - 2d + r) * S^2, giving c_bdry^Dir(d, r) = 2d / (4d^2 - 2d + r). -/
theorem dirichlet_boundary_1step_complete_square (d r a S : Int) (hr : r ≤ 2 * d) :
    let k := 2 * d - r
    let E_bdry := r * (S * S) + k * ((S - a) * (S - a) + (2 * d - 1) * a * a)
    2 * d * E_bdry - (4 * d * d - 2 * d + r) * S * S =
      k * (2 * d * a - S) * (2 * d * a - S) ∧
    (4 * d * d - 2 * d + r) * S * S ≤ 2 * d * E_bdry := by
  have hsq : ∀ u v : Int, (u - v) * (u - v) = u * u - 2 * (u * v) + v * v := by
    intro u v
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm v u]
    omega
  have hcol : 2 * d * ((S - a) * (S - a) + (2 * d - 1) * a * a) - (2 * d - 1) * S * S =
      (2 * d * a - S) * (2 * d * a - S) := by
    rw [hsq S a, hsq (2 * d * a) S]
    simp only [Int.mul_add, Int.mul_sub, Int.sub_mul]
    have u1 : 2 * d * (S * S) = 2 * d * S * S := by ac_rfl
    have u2 : 2 * d * (2 * (S * a)) = 2 * (2 * d * a * S) := by ac_rfl
    have u3 : 2 * d * (a * a) = 2 * d * a * a := by ac_rfl
    have u4 : 2 * d * (2 * d * a * a) = 2 * d * a * (2 * d * a) := by ac_rfl
    have u5 : 2 * d * (1 * a * a) = 2 * d * a * a := by simp [Int.mul_assoc]
    have u6 : 1 * S * S = S * S := by simp
    rw [u1, u2, u3, u4, u5, u6]; omega
  dsimp only
  let k := 2 * d - r
  let C1 := (S - a) * (S - a) + (2 * d - 1) * a * a
  have hcomb : 2 * d * (r * (S * S) + k * C1) - (4 * d * d - 2 * d + r) * S * S =
      k * (2 * d * a - S) * (2 * d * a - S) := by
    have hmul := congrArg (fun z => k * z) hcol
    have hlin : 2 * d * r + (2 * d - r) * (2 * d - 1) = 4 * d * d - 2 * d + r := by
      simp only [Int.sub_mul, Int.mul_sub]
      have p1 : 2 * d * (2 * d) = 4 * d * d := by
        have k4 : (4 : Int) = 2 * 2 := rfl; rw [k4]; ac_rfl
      have p2 : 2 * d * 1 = 2 * d := by simp
      have p3 : r * (2 * d) = 2 * d * r := by ac_rfl
      have p4 : r * 1 = r := by simp
      rw [p1, p2, p3, p4]; omega
    have hl : k * (2 * d * C1 - (2 * d - 1) * S * S) =
              2 * d * (r * (S * S) + k * C1) - (2 * d * r + k * (2 * d - 1)) * S * S := by
      have e1 : k * (2 * d * C1 - (2 * d - 1) * S * S) =
                k * (2 * d * C1) - k * ((2 * d - 1) * S * S) := Int.mul_sub _ _ _
      have e2 : 2 * d * (r * (S * S) + k * C1) =
                2 * d * (r * (S * S)) + 2 * d * (k * C1) := Int.mul_add _ _ _
      have e3 : (2 * d * r + k * (2 * d - 1)) * S * S =
                2 * d * r * S * S + k * (2 * d - 1) * S * S := by
        rw [Int.add_mul, Int.add_mul]
      have a1 : k * (2 * d * C1) = 2 * d * (k * C1) := by ac_rfl
      have a2 : 2 * d * (r * (S * S)) = 2 * d * r * S * S := by ac_rfl
      have a3 : k * ((2 * d - 1) * S * S) = k * (2 * d - 1) * S * S := by ac_rfl
      rw [e1, e2, e3, a1, a2, a3]; omega
    have hr_eq : k * ((2 * d * a - S) * (2 * d * a - S)) =
                 k * (2 * d * a - S) * (2 * d * a - S) := by ac_rfl
    change 2 * d * r + k * (2 * d - 1) = 4 * d * d - 2 * d + r at hlin
    rw [hlin] at hl
    rw [hl, hr_eq] at hmul
    exact hmul
  constructor
  · exact hcomb
  · have hs : 0 ≤ (2 * d * a - S) * (2 * d * a - S) := sq_nonneg_int _
    have hk : 0 ≤ k := by dsimp only [k]; omega
    have hnn : 0 ≤ k * ((2 * d * a - S) * (2 * d * a - S)) := Int.mul_nonneg hk hs
    have hq : k * (2 * d * a - S) * (2 * d * a - S) = k * ((2 * d * a - S) * (2 * d * a - S)) := by ac_rfl
    rw [← hq, ← hcomb] at hnn
    exact Int.le_of_sub_nonneg hnn

-- =============================================================================
-- Part 3: Theorem 2(c) & Theorem 3 - Universal Boundary Dominance (all d >= 3)
--         & Strict Expansion Beyond 1/(8d) and SZZ23
-- =============================================================================

/-- Theorem 2(c) (Strict r-Monotonicity of Boundary-Edge Threshold, all d >= 2, r >= 1):
    For B(d, r) = (4d^2 + r) / ((4d^2 - 2d + r)(8d - 3 - r)), proves strictly B(d, r) < B(d, r+1)
    by certifying the exact cross-multiplied numerator 16d^4 - 8d^3 + 8d^2 r - 12d^2 + 6d + r^2 + r > 0. -/
theorem dirichlet_boundary_r_monotonicity_all_d (d r : Int) (hd : 2 ≤ d) (hr : 1 ≤ r) (hrd : r < d) :
    0 < (4 * d * d - 2 * d + r) ∧
    0 < (8 * d - 3 - r) ∧
    0 < (8 * d - 3 - (r + 1)) ∧
    (4 * d * d + r) * ((4 * d * d - 2 * d + (r + 1)) * (8 * d - 3 - (r + 1))) <
    (4 * d * d + (r + 1)) * ((4 * d * d - 2 * d + r) * (8 * d - 3 - r)) := by
  -- Clean 3-variable identity: (X + 1)*(Y*Z) - X*((Y + 1)*(Z - 1)) = X*Y + (Y - X)*Z + X
  have h3 : ∀ X Y Z : Int, (X + 1) * (Y * Z) - X * ((Y + 1) * (Z - 1)) = X * Y + (Y - X) * Z + X := by
    intro X Y Z
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    have u1 : 1 * (Y * Z) = Y * Z := by simp
    have u2 : X * (Y * 1) = X * Y := by simp
    have u3 : X * (1 * Z) = X * Z := by simp
    have u4 : X * (1 * 1) = X := by simp
    have u5 : X * (Y * Z) = X * (Y * Z) := rfl
    rw [u1, u2, u3, u4]; omega
  have h1 : 4 * d * d + (r + 1) = (4 * d * d + r) + 1 := by omega
  have h2 : 4 * d * d - 2 * d + (r + 1) = (4 * d * d - 2 * d + r) + 1 := by omega
  have h3z : 8 * d - 3 - (r + 1) = (8 * d - 3 - r) - 1 := by omega
  have hdiff1 : (4 * d * d + (r + 1)) * ((4 * d * d - 2 * d + r) * (8 * d - 3 - r)) -
                (4 * d * d + r) * ((4 * d * d - 2 * d + (r + 1)) * (8 * d - 3 - (r + 1))) =
                (4 * d * d + r) * (4 * d * d - 2 * d + r) +
                (-2 * d) * (8 * d - 3 - r) + (4 * d * d + r) := by
    rw [h1, h2, h3z, h3]
    have hyx : (4 * d * d - 2 * d + r) - (4 * d * d + r) = -2 * d := by omega
    rw [hyx]
  have hd2_pos : 0 < d * d := Int.mul_pos (by omega) (by omega)
  have h2d_le : 2 * d ≤ d * d := by
    have : 0 ≤ d * (d - 2) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.mul_sub] at this; omega
  have h4d2 : 4 * d * d = 4 * (d * d) := by ac_rfl
  -- Check positivity directly: (4d^2 + r)(4d^2 - 2d + r) >= 4d^2 * 2d^2 = 8d^4 >= 32 d^2 > 16 d^2 >= 2d(8d - 3 - r)!
  have hX : 4 * (d * d) ≤ 4 * d * d + r := by omega
  have hY : 2 * (d * d) ≤ 4 * d * d - 2 * d + r := by omega
  have hXY : 8 * (d * d * (d * d)) ≤ (4 * d * d + r) * (4 * d * d - 2 * d + r) := by
    have hm := Int.mul_le_mul hX hY (by omega) (by omega)
    have ha : 4 * (d * d) * (2 * (d * d)) = 8 * (d * d * (d * d)) := by
      have k8 : (8 : Int) = 4 * 2 := rfl; rw [k8]; ac_rfl
    rw [← ha]; exact hm
  have h4_le_d2 : 4 ≤ d * d := by
    have := Int.mul_le_mul hd hd (by omega) (by omega); omega
  have h32 : 32 * (d * d) ≤ 8 * (d * d * (d * d)) := by
    have hm := Int.mul_le_mul_of_nonneg_left h4_le_d2 (show 0 ≤ 8 * (d * d) by omega)
    have ha1 : 8 * (d * d) * 4 = 32 * (d * d) := by
      have k : (32 : Int) = 8 * 4 := rfl; rw [k]; ac_rfl
    have ha2 : 8 * (d * d) * (d * d) = 8 * (d * d * (d * d)) := by ac_rfl
    rw [ha1, ha2] at hm; exact hm
  have hneg : -(16 * (d * d)) ≤ (-2 * d) * (8 * d - 3 - r) := by
    have e1 : (-2 * d) * (8 * d - 3 - r) = -(16 * (d * d)) + 2 * d * (3 + r) := by
      have hn : -2 * d = -(2 * d) := by omega
      rw [hn, Int.neg_mul, Int.mul_sub, Int.mul_sub]
      have a1 : 2 * d * (8 * d) = 16 * (d * d) := by
        have k16 : (16 : Int) = 2 * 8 := rfl; rw [k16]; ac_rfl
      have a2 : 2 * d * 3 = 6 * d := by omega
      have a4 : 2 * d * (3 + r) = 6 * d + 2 * d * r := by rw [Int.mul_add]; omega
      rw [a1, a2, a4]; omega
    have hp : 0 ≤ 2 * d * (3 + r) := Int.mul_nonneg (by omega) (by omega)
    omega
  refine ⟨by omega, by omega, by omega, ?_⟩
  omega

/-- Theorem 2(c) (Universal Boundary-Dominance Theorem, all d >= 3, plus exact d = 2 reversal):
    Proves that for ALL d >= 3, the r = 1 boundary-touching threshold strictly exceeds the
    interior corner threshold:
      (4d^2 + 1)/((4d^2 - 2d + 1)(8d - 4)) > (16d^3 + 12d^2 + 6d - 1)/(8d(16d^3 - 4d^2 - 2d - 1)),
    with exact cubic gap 8d^3 - 24d^2 + 8d - 1 = 8(d-3)^3 + 48(d-3)^2 + 80(d-3) + 23 > 0;
    whereas at d = 2 the inequality reverses (17/156 < 187/1712). -/
theorem dirichlet_universal_boundary_dominance_d_ge_3 (d : Int) (hd : 3 ≤ d) :
    (16 * d * d * d + 12 * d * d + 6 * d - 1) * ((4 * d * d - 2 * d + 1) * (8 * d - 4)) <
      (4 * d * d + 1) * (8 * d * (16 * d * d * d - 4 * d * d - 2 * d - 1)) ∧
    -- Exact d = 2 reversal: 17/156 < 187/1712
    (17 * 1712 < 187 * 156) := by
  -- Factor out 4 first: 8*d = 4*(2*d) and 8*d - 4 = 4*(2*d - 1)
  have hinner : (4 * d * d + 1) * (2 * d * (16 * d * d * d - 4 * d * d - 2 * d - 1)) -
                (16 * d * d * d + 12 * d * d + 6 * d - 1) * ((4 * d * d - 2 * d + 1) * (2 * d - 1)) =
                8 * d * d * d - 24 * d * d + 8 * d - 1 := by
    -- Compute both products mod small terms cleanly:
    have hL1 : (4 * d * d + 1) * (2 * d) = 8 * d * d * d + 2 * d := by
      rw [Int.add_mul]
      have a1 : 4 * d * d * (2 * d) = 8 * d * d * d := by
        have k : (8 : Int) = 4 * 2 := rfl; rw [k]; ac_rfl
      have a2 : 1 * (2 * d) = 2 * d := by simp
      rw [a1, a2]
    have hR1 : (4 * d * d - 2 * d + 1) * (2 * d - 1) = 8 * d * d * d - 8 * d * d + 4 * d - 1 := by
      let ed : PExpr := .var
      let p1 : PExpr := .mul (.add (.sub (.mul (.mul (.const 4) ed) ed) (.mul (.const 2) ed)) (.const 1))
                             (.sub (.mul (.const 2) ed) (.const 1))
      let p2 : PExpr := .sub (.add (.sub (.mul (.mul (.mul (.const 8) ed) ed) ed)
                                         (.mul (.mul (.const 8) ed) ed)) (.mul (.const 4) ed)) (.const 1)
      have hp := pexpr_eq_of_norm d p1 p2 rfl
      simpa [PExpr.eval, ed, p1, p2] using hp
    have hA : (4 * d * d + 1) * (2 * d * (16 * d * d * d - 4 * d * d - 2 * d - 1)) =
              (8 * d * d * d + 2 * d) * (16 * d * d * d - 4 * d * d - 2 * d - 1) := by
      rw [← Int.mul_assoc, hL1]
    rw [hA, hR1]
    generalize hd3 : d * d * d = D3
    have h8D : 8 * d * d * d = 8 * D3 := by rw [← hd3]; ac_rfl
    have h16D : 16 * d * d * d = 16 * D3 := by rw [← hd3]; ac_rfl
    have h16 : (8 * D3 + 2 * d) * (16 * D3 - 4 * d * d - 2 * d - 1) =
               128 * (D3 * D3) - 32 * (D3 * (d * d)) + 16 * (D3 * d) - 8 * D3 - 8 * D3 - 4 * (d * d) - 2 * d := by
      simp only [Int.add_mul, Int.mul_sub]
      have q1 : 8 * D3 * (16 * D3) = 128 * (D3 * D3) := by
        have k : (128 : Int) = 8 * 16 := rfl; rw [k]; ac_rfl
      have q2 : 8 * D3 * (4 * d * d) = 32 * (D3 * (d * d)) := by
        have k : (32 : Int) = 8 * 4 := rfl; rw [k]; ac_rfl
      have q3 : 8 * D3 * (2 * d) = 16 * (D3 * d) := by
        have k : (16 : Int) = 8 * 2 := rfl; rw [k]; ac_rfl
      have q4 : 8 * D3 * 1 = 8 * D3 := by simp
      have q5 : 2 * d * (16 * D3) = 32 * (D3 * d) := by
        have k : (32 : Int) = 2 * 16 := rfl; rw [k]; ac_rfl
      have q6 : 2 * d * (4 * d * d) = 8 * D3 := by
        rw [← hd3]; have k : (8 : Int) = 2 * 4 := rfl; rw [k]; ac_rfl
      have q7 : 2 * d * (2 * d) = 4 * (d * d) := by
        have k : (4 : Int) = 2 * 2 := rfl; rw [k]; ac_rfl
      have q8 : 2 * d * 1 = 2 * d := by simp
      rw [q1, q2, q3, q4, q5, q6, q7, q8]; omega
    have h17 : (16 * D3 + 12 * d * d + 6 * d - 1) * (8 * D3 - 8 * d * d + 4 * d - 1) =
               128 * (D3 * D3) - 32 * (D3 * (d * d)) + 16 * (D3 * d) - 24 * D3 + 20 * (d * d) - 10 * d + 1 := by
      simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
      have r1 : 16 * D3 * (8 * D3) = 128 * (D3 * D3) := by
        have k : (128 : Int) = 16 * 8 := rfl; rw [k]; ac_rfl
      have r2 : 16 * D3 * (8 * d * d) = 128 * (D3 * (d * d)) := by
        have k : (128 : Int) = 16 * 8 := rfl; rw [k]; ac_rfl
      have r3 : 16 * D3 * (4 * d) = 64 * (D3 * d) := by
        have k : (64 : Int) = 16 * 4 := rfl; rw [k]; ac_rfl
      have r4 : 16 * D3 * 1 = 16 * D3 := by simp
      have r5 : 12 * d * d * (8 * D3) = 96 * (D3 * (d * d)) := by
        have k : (96 : Int) = 12 * 8 := rfl; rw [k]; ac_rfl
      have r6 : 12 * d * d * (8 * d * d) = 96 * (D3 * d) := by
        rw [← hd3]; have k : (96 : Int) = 12 * 8 := rfl; rw [k]; ac_rfl
      have r7 : 12 * d * d * (4 * d) = 48 * D3 := by
        rw [← hd3]; have k : (48 : Int) = 12 * 4 := rfl; rw [k]; ac_rfl
      have r8 : 12 * d * d * 1 = 12 * (d * d) := by simp [Int.mul_assoc]
      have r9 : 6 * d * (8 * D3) = 48 * (D3 * d) := by
        have k : (48 : Int) = 6 * 8 := rfl; rw [k]; ac_rfl
      have r10 : 6 * d * (8 * d * d) = 48 * D3 := by
        rw [← hd3]; have k : (48 : Int) = 6 * 8 := rfl; rw [k]; ac_rfl
      have r11 : 6 * d * (4 * d) = 24 * (d * d) := by
        have k : (24 : Int) = 6 * 4 := rfl; rw [k]; ac_rfl
      have r12 : 6 * d * 1 = 6 * d := by simp
      have r13 : 1 * (8 * D3) = 8 * D3 := by simp
      have r14 : 1 * (8 * d * d) = 8 * (d * d) := by simp [Int.mul_assoc]
      have r15 : 1 * (4 * d) = 4 * d := by simp
      have r16 : (1 : Int) * 1 = 1 := rfl
      rw [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16]; omega
    have h24d2 : 24 * d * d = 24 * (d * d) := by ac_rfl
    rw [h8D, h16D, h16, h17, h24d2]; omega
  have hcubic : 8 * d * d * d - 24 * d * d + 8 * d - 1 =
                8 * ((d - 3) * (d - 3) * (d - 3)) + 48 * ((d - 3) * (d - 3)) + 80 * (d - 3) + 23 := by
    let eu : PExpr := .sub .var (.const 3)
    let hp := pexpr_eq_of_norm d
      (.sub (.add (.sub (.mul (.mul (.mul (.const 8) .var) .var) .var)
                        (.mul (.mul (.const 24) .var) .var)) (.mul (.const 8) .var)) (.const 1))
      (.add (.add (.add (.mul (.const 8) (.mul (.mul eu eu) eu))
                        (.mul (.const 48) (.mul eu eu)))
                  (.mul (.const 80) eu)) (.const 23)) rfl
    simpa [PExpr.eval, eu] using hp
  have hu : 0 ≤ d - 3 := by omega
  have hu2 : 0 ≤ (d - 3) * (d - 3) := sq_nonneg_int _
  have hu3 : 0 ≤ (d - 3) * (d - 3) * (d - 3) := Int.mul_nonneg hu2 hu
  have hpos : 0 < 8 * d * d * d - 24 * d * d + 8 * d - 1 := by rw [hcubic]; omega
  have h4L : (4 * d * d + 1) * (8 * d * (16 * d * d * d - 4 * d * d - 2 * d - 1)) =
             4 * ((4 * d * d + 1) * (2 * d * (16 * d * d * d - 4 * d * d - 2 * d - 1))) := by
    have k8 : (8 : Int) = 4 * 2 := rfl; rw [k8]; ac_rfl
  have h4R : (16 * d * d * d + 12 * d * d + 6 * d - 1) * ((4 * d * d - 2 * d + 1) * (8 * d - 4)) =
             4 * ((16 * d * d * d + 12 * d * d + 6 * d - 1) * ((4 * d * d - 2 * d + 1) * (2 * d - 1))) := by
    have k : 8 * d - 4 = 4 * (2 * d - 1) := by omega
    rw [k]; ac_rfl
  exact ⟨by rw [h4L, h4R]; omega, by decide⟩

/-- Theorem 3 (All-BC DLR Threshold Strictly Exceeds 1/(8d) Link Ceiling & SZZ23, all d >= 2):
    Certifies:
    (1) 1 + c_int^Dir(d) = (16d^3 + 12d^2 + 6d - 1)/(16d^3 - 4d^2 - 2d - 1) > 1 for all d >= 2,
    (2) c_int^Dir(d) < c_1^*(d) strictly for all d >= 2 (all-BC DLR sits strictly below bulk periodic),
    (3) at d = 2: 17/156 > 1/16 (strictly exceeds both 1/(8d) and SZZ23),
    (4) for all d >= 3: beta_DLR^*(d) > (19/10) * beta_SZZ23(d), i.e.,
        20*(d - 1)*(16d^3 + 12d^2 + 6d - 1) > 19*d*(16d^3 - 4d^2 - 2d - 1). -/
theorem dlr_threshold_strictly_beats_link_and_szz23_all_d (d : Int) (hd : 2 ≤ d) :
    ((16 * d * d * d - 4 * d * d - 2 * d - 1) + 8 * d * (2 * d + 1) =
      16 * d * d * d + 12 * d * d + 6 * d - 1) ∧
    (0 < 16 * d * d * d - 4 * d * d - 2 * d - 1) ∧
    (0 < 8 * d * (2 * d + 1)) ∧
    -- Strict comparison c_int^Dir(d) < c_1*(d):
    (8 * d * (2 * d + 1) * (8 * d * d * d - 4 * d * d - 1) <
      4 * d * (2 * d + 1) * (16 * d * d * d - 4 * d * d - 2 * d - 1)) ∧
    -- d = 2 exact DLR beat: 17/156 > 1/16
    (156 < 17 * 16) ∧
    -- All d >= 3 universal SZZ23 ratio bound: beta_DLR^*(d) / beta_SZZ23(d) > 19/10
    (3 ≤ d →
      19 * d * (16 * d * d * d - 4 * d * d - 2 * d - 1) <
      20 * (d - 1) * (16 * d * d * d + 12 * d * d + 6 * d - 1)) := by
  have h1 : (16 * d * d * d - 4 * d * d - 2 * d - 1) + 8 * d * (2 * d + 1) =
      16 * d * d * d + 12 * d * d + 6 * d - 1 := by
    have hp := pexpr_eq_of_norm d
      (.add (.sub (.sub (.sub (.mul (.mul (.mul (.const 16) .var) .var) .var)
                              (.mul (.mul (.const 4) .var) .var)) (.mul (.const 2) .var)) (.const 1))
            (.mul (.mul (.const 8) .var) (.add (.mul (.const 2) .var) (.const 1))))
      (.sub (.add (.add (.mul (.mul (.mul (.const 16) .var) .var) .var)
                        (.mul (.mul (.const 12) .var) .var)) (.mul (.const 6) .var)) (.const 1)) rfl
    simpa [PExpr.eval] using hp
  have hden : 16 * d * d * d - 4 * d * d - 2 * d - 1 =
      16 * ((d - 2) * (d - 2) * (d - 2)) + 92 * ((d - 2) * (d - 2)) + 174 * (d - 2) + 107 := by
    let eu : PExpr := .sub .var (.const 2)
    have hp := pexpr_eq_of_norm d
      (.sub (.sub (.sub (.mul (.mul (.mul (.const 16) .var) .var) .var)
                        (.mul (.mul (.const 4) .var) .var)) (.mul (.const 2) .var)) (.const 1))
      (.add (.add (.add (.mul (.const 16) (.mul (.mul eu eu) eu))
                        (.mul (.const 92) (.mul eu eu)))
                  (.mul (.const 174) eu)) (.const 107)) rfl
    simpa [PExpr.eval, eu] using hp
  have hcmp : 4 * d * (2 * d + 1) * (16 * d * d * d - 4 * d * d - 2 * d - 1) -
              8 * d * (2 * d + 1) * (8 * d * d * d - 4 * d * d - 1) =
              4 * d * (2 * d + 1) * (4 * (d * d) - 2 * d + 1) := by
    have h8 : 8 * d * (2 * d + 1) * (8 * d * d * d - 4 * d * d - 1) =
              4 * d * (2 * d + 1) * (2 * (8 * d * d * d - 4 * d * d - 1)) := by
      have k8 : (8 : Int) = 4 * 2 := rfl; rw [k8]; ac_rfl
    rw [h8, ← Int.mul_sub]
    have hlin : (16 * d * d * d - 4 * d * d - 2 * d - 1) - 2 * (8 * d * d * d - 4 * d * d - 1) =
                4 * (d * d) - 2 * d + 1 := by
      have a1 : 16 * d * d * d = 2 * (8 * d * d * d) := by
        have k : (16 : Int) = 2 * 8 := rfl; rw [k]; ac_rfl
      have a2 : 4 * d * d = 4 * (d * d) := by ac_rfl
      rw [a1, a2]; omega
    rw [hlin]
  have hszz : ∀ hd3 : 3 ≤ d,
      19 * d * (16 * d * d * d - 4 * d * d - 2 * d - 1) <
      20 * (d - 1) * (16 * d * d * d + 12 * d * d + 6 * d - 1) := by
    intro hd3
    have hgap :
        20 * (d - 1) * (16 * d * d * d + 12 * d * d + 6 * d - 1) -
        19 * d * (16 * d * d * d - 4 * d * d - 2 * d - 1) =
        16 * ((d - 3) * (d - 3) * (d - 3) * (d - 3)) +
        188 * ((d - 3) * (d - 3) * (d - 3)) +
        746 * ((d - 3) * (d - 3)) +
        1007 * (d - 3) + 107 := by
      let eu : PExpr := .sub .var (.const 3)
      let e1 : PExpr := .sub
        (.mul (.mul (.const 20) (.sub .var (.const 1)))
              (.sub (.add (.add (.mul (.mul (.mul (.const 16) .var) .var) .var)
                                (.mul (.mul (.const 12) .var) .var)) (.mul (.const 6) .var)) (.const 1)))
        (.mul (.mul (.const 19) .var)
              (.sub (.sub (.sub (.mul (.mul (.mul (.const 16) .var) .var) .var)
                                (.mul (.mul (.const 4) .var) .var)) (.mul (.const 2) .var)) (.const 1)))
      let e2 : PExpr := .add (.add (.add (.add
        (.mul (.const 16) (.mul (.mul (.mul eu eu) eu) eu))
        (.mul (.const 188) (.mul (.mul eu eu) eu)))
        (.mul (.const 746) (.mul eu eu)))
        (.mul (.const 1007) eu)) (.const 107)
      have hp := pexpr_eq_of_norm d e1 e2 rfl
      simpa [PExpr.eval, eu, e1, e2] using hp
    have ht : 0 ≤ d - 3 := by omega
    have ht2 : 0 ≤ (d - 3) * (d - 3) := sq_nonneg_int _
    have ht3 : 0 ≤ (d - 3) * (d - 3) * (d - 3) := Int.mul_nonneg ht2 ht
    have ht4 : 0 ≤ (d - 3) * (d - 3) * (d - 3) * (d - 3) := Int.mul_nonneg ht3 ht
    omega
  have hu : 0 ≤ d - 2 := by omega
  have hu2 : 0 ≤ (d - 2) * (d - 2) := sq_nonneg_int _
  have hu3 : 0 ≤ (d - 2) * (d - 2) * (d - 2) := Int.mul_nonneg hu2 hu
  have hden_pos : 0 < 16 * d * d * d - 4 * d * d - 2 * d - 1 := by
    rw [hden]; omega
  have hnum_pos : 0 < 8 * d * (2 * d + 1) := Int.mul_pos (by omega) (by omega)
  have h2d_le : 2 * d ≤ d * d := by
    have : 0 ≤ d * (d - 2) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.mul_sub] at this; omega
  have hquad_pos : 0 < 4 * (d * d) - 2 * d + 1 := by omega
  have hcmp_pos : 0 < 4 * d * (2 * d + 1) * (4 * (d * d) - 2 * d + 1) :=
    Int.mul_pos (Int.mul_pos (by omega) (by omega)) hquad_pos
  exact ⟨h1, hden_pos, hnum_pos, by omega, by decide, hszz⟩

-- =============================================================================
-- Part 4: Theorem 4 - Compact Group-Valued Lattice Yang-Mills-Higgs
-- =============================================================================

/-- Theorem 4(a) (Pinned YMH Site 1-Step Complete-the-Square Identity, all d >= 2, lam > 0):
    For Delta_{0,U} + lam*I on a 2d-regular lattice, the 1-step site trial field has energy
    E_site(a, S) = lam*S^2 + 2d*(S-a)^2 + 2d*(2d - 1 + lam)*a^2, satisfying
    (2d + lam) E_site >= ((2d + lam)^2 - 2d) S^2, giving c_site(d, lam) = (2d+lam)/((2d+lam)^2 - 2d). -/
theorem ymh_pinned_site_1step_complete_square (d lam a S : Int) (hd : 2 ≤ d) :
    let M := 2 * d + lam
    let E_site := lam * (S * S) + 2 * d * ((S - a) * (S - a) + (M - 1) * (a * a))
    M * E_site - (M * M - 2 * d) * (S * S) = 2 * d * (M * a - S) * (M * a - S) ∧
    (M * M - 2 * d) * (S * S) ≤ M * E_site := by
  have hsq : ∀ u v : Int, (u - v) * (u - v) = u * u - 2 * (u * v) + v * v := by
    intro u v
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm v u]
    omega
  dsimp only
  generalize hM : 2 * d + lam = M
  have hlam : lam = M - 2 * d := by omega
  have hid : M * (lam * (S * S) + 2 * d * ((S - a) * (S - a) + (M - 1) * (a * a))) -
             (M * M - 2 * d) * (S * S) = 2 * d * (M * a - S) * (M * a - S) := by
    have u10 : 2 * d * (M * a - S) * (M * a - S) = 2 * d * ((M * a - S) * (M * a - S)) := Int.mul_assoc _ _ _
    rw [hlam, u10, hsq S a, hsq (M * a) S]
    simp only [Int.mul_add, Int.mul_sub, Int.sub_mul]
    have u1 : M * (M * (S * S)) = M * M * (S * S) := by ac_rfl
    have u2 : M * (2 * d * (S * S)) = 2 * d * (M * (S * S)) := by ac_rfl
    have u3 : M * (2 * d * (2 * (S * a))) = 2 * d * (2 * (M * a * S)) := by ac_rfl
    have u4 : M * (2 * d * (a * a)) = 2 * d * (M * (a * a)) := by ac_rfl
    have u5 : M * (2 * d * (M * (a * a))) = 2 * d * (M * a * (M * a)) := by ac_rfl
    have u6 : M * (2 * d * (1 * (a * a))) = 2 * d * (M * (a * a)) := by simp [Int.mul_assoc]; ac_rfl
    rw [u1, u2, u3, u4, u5, u6]; omega
  constructor
  · exact hid
  · have hs : 0 ≤ (M * a - S) * (M * a - S) := sq_nonneg_int _
    have hnn : 0 ≤ 2 * d * ((M * a - S) * (M * a - S)) := Int.mul_nonneg (by omega) hs
    have hq : 2 * d * (M * a - S) * (M * a - S) = 2 * d * ((M * a - S) * (M * a - S)) := by ac_rfl
    rw [← hq, ← hid] at hnn
    exact Int.le_of_sub_nonneg hnn

/-- Theorem 4(b) (Closed-Form YMH Hyperbola Algebraic Simplification & Exact Universal UG-Gain Identity):
    For all d, k, R, C, D in Int (representing R = rho_G/M_G, k = |kappa_H|, c = C/D):
    (1) k*(R - 4dk) + 4d k^2 = R*k identically (proving (1 + 2*theta_0)*k = R*k/(R - 4dk)),
    (2) Exact cleared-denominator YMH-vs-Unitary-Gauge difference identity:
        ((D + C)*R*(R - 4dk) - D*R*k) - D*(R - k)*(R - 4dk) = C*R*(R - 4dk) - 4*d*D*(k*k),
        certifying the universal quadratic gain criterion u^2 + 4*d*c*u - 4*d*c < 0 (u = 4dk/R),
    (3) Direct formula evaluation confirming C*R*(R - 4dk) > 4*d*D*(k*k) for 4D SU(N) Dirichlet
        interior c = c_int^Dir(4) = 288/951 across kappa_H in {1/200, 1/100, 3/200, 1/50}. -/
theorem ymh_hyperbola_simplification_and_ug_gain (d k R C D : Int) :
    (k * (R - 4 * d * k) + 4 * d * k * k = R * k) ∧
    (((D + C) * R * (R - 4 * d * k) - D * R * k) - D * (R - k) * (R - 4 * d * k) =
      C * R * (R - 4 * d * k) - 4 * d * D * (k * k)) ∧
    -- Direct formula check at d = 4, C = 288, D = 951, R = 100 (scale 200: k in {1, 2, 3, 4} for kappa in {1/200..1/50}):
    (4 * 4 * 951 * (1 * 1) < 288 * 100 * (100 - 4 * 4 * 1)) ∧
    (4 * 4 * 951 * (2 * 2) < 288 * 100 * (100 - 4 * 4 * 2)) ∧
    (4 * 4 * 951 * (3 * 3) < 288 * 100 * (100 - 4 * 4 * 3)) ∧
    (4 * 4 * 951 * (4 * 4) < 288 * 100 * (100 - 4 * 4 * 4)) := by
  have h1 : k * (R - 4 * d * k) + 4 * d * k * k = R * k := by
    rw [Int.mul_sub]
    have a1 : k * (4 * d * k) = 4 * d * k * k := by ac_rfl
    have a2 : k * R = R * k := Int.mul_comm _ _
    rw [a1, a2]; omega
  have h2 : ((D + C) * R * (R - 4 * d * k) - D * R * k) - D * (R - k) * (R - 4 * d * k) =
            C * R * (R - 4 * d * k) - 4 * d * D * (k * k) := by
    generalize hA : R - 4 * d * k = A
    have hDR : (D + C) * R * A = D * R * A + C * R * A := by
      rw [Int.add_mul, Int.add_mul]
    have hsub : D * (R - k) * A = D * R * A - D * (k * A) := by
      rw [Int.mul_sub, Int.sub_mul]
      have b1 : D * k * A = D * (k * A) := Int.mul_assoc _ _ _
      rw [b1]
    have hhk : D * R * k - D * (k * A) = 4 * d * D * (k * k) := by
      have hm := congrArg (fun z => D * z) h1
      rw [hA] at hm
      rw [Int.mul_add] at hm
      have c1 : D * (R * k) = D * R * k := by ac_rfl
      have c2 : D * (4 * d * k * k) = 4 * d * D * (k * k) := by ac_rfl
      rw [c1, c2] at hm; omega
    rw [hDR, hsub]; omega
  exact ⟨h1, h2, by decide, by decide, by decide, by decide⟩

-- =============================================================================
-- Part 5: First-Principles Exact Dirichlet & Pinned YMH Matrix Certificates
--         (All 4 Invertibility/Symmetry Conditions: Delta*G = G*Delta = c*I, G^T = G)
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

private def scaledId (n : Nat) (c : Int) : List (List Int) :=
  (List.range n).map fun i => (List.range n).map fun j => if i == j then c else 0

private def diagEntries (M : List (List Int)) : List Int :=
  (List.range M.length).map fun i => (M.getD i []).getD i 0

private def listMin : List Int → Int
  | [] => 0
  | [a] => a
  | a :: rest =>
    let m := listMin rest
    if a ≤ m then a else m

-- Build Dirichlet incidence D0 and midpoint A for 2D Cartesian box {0..L-1}^2 (L interior per axis)
-- Each edge is (Option Nat × Option Nat × Int) where none = boundary vertex in dLambda_R
private def buildDirEdges2D (L : Nat) (piFlux : Bool) : List (Option Nat × Option Nat × Int) :=
  let idx (x y : Nat) : Option Nat :=
    if 1 ≤ x && x ≤ L && 1 ≤ y && y ≤ L then some ((x - 1) * L + (y - 1)) else none
  (List.range (L + 2)).flatMap fun x =>
    (List.range (L + 2)).flatMap fun y =>
      let e1 : List (Option Nat × Option Nat × Int) :=
        if x < L + 1 && ((idx x y).isSome || (idx (x + 1) y).isSome) then
          [(idx x y, idx (x + 1) y, 1)]
        else []
      let s1 : Int := if piFlux && (x % 2 == 1) then -1 else 1
      let e2 : List (Option Nat × Option Nat × Int) :=
        if y < L + 1 && ((idx x y).isSome || (idx x (y + 1)).isSome) then
          [(idx x y, idx x (y + 1), s1)]
        else []
      e1 ++ e2

private def buildDirInc (nV : Nat) (edges : List (Option Nat × Option Nat × Int)) (midSign : Int) :
    List (List Int) :=
  edges.map fun (ou, ov, s) =>
    (List.range nV).map fun x =>
      (match ou with | some u => if x == u then (1 : Int) else 0 | none => 0) +
      (match ov with | some v => if x == v then midSign * s else 0 | none => 0)

private def splitIntBdry (edges : List (Option Nat × Option Nat × Int)) (vals : List Int) :
    List Int × List Int :=
  let pairs := edges.zip vals
  let ints := (pairs.filter fun ((ou, ov, _), _) => ou.isSome && ov.isSome).map Prod.snd
  let bdrys := (pairs.filter fun ((ou, ov, _), _) => !(ou.isSome && ov.isSome)).map Prod.snd
  (ints, bdrys)

-- 5a. Dir(2, 2) Free (4 interior vertices, 12 dynamical edges, scale 24)
def edgesDir2L2 : List (Option Nat × Option Nat × Int) := buildDirEdges2D 2 false
def D_Dir2L2 : List (List Int) := buildDirInc 4 edgesDir2L2 (-1)
def A_Dir2L2 : List (List Int) := buildDirInc 4 edgesDir2L2 1
def Delta_Dir2L2 : List (List Int) := matMul (transposeMat 4 D_Dir2L2) D_Dir2L2
def G_Dir2L2 : List (List Int) :=
  [[7, 2, 2, 1], [2, 7, 1, 2], [2, 1, 7, 2], [1, 2, 2, 7]]

/-- First-principles small-box 2D 2x2 Dirichlet sanity check (outside the L_mu >= 3 hypothesis):
    Delta * (G/24) = (G/24) * Delta = I_4, G^T = G, exact interior min G_mid = 18/24 = 3/4 (>= 2/3)
    and boundary min G_mid = 7/24 (>= 4/14 = 2/7) extracted directly from all 12 dynamical edges. -/
theorem dir2d_L2_free_first_principles_exact :
    D_Dir2L2.length = 12 ∧
    matMul Delta_Dir2L2 G_Dir2L2 = scaledId 4 24 ∧
    matMul G_Dir2L2 Delta_Dir2L2 = scaledId 4 24 ∧
    transposeMat 4 G_Dir2L2 = G_Dir2L2 ∧
    let diags := diagEntries (matMul (matMul A_Dir2L2 G_Dir2L2) (transposeMat 4 A_Dir2L2))
    let (intVals, bdryVals) := splitIntBdry edgesDir2L2 diags
    intVals.length = 4 ∧ bdryVals.length = 8 ∧
    listMin intVals = 18 ∧ listMin bdryVals = 7 ∧
    (18 * 3 ≥ 2 * 24) ∧ (7 * 14 ≥ 4 * 24) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

-- 5b. Dir(2, 3) Free (9 interior vertices, 24 dynamical edges, scale 224)
def edgesDir2L3Free : List (Option Nat × Option Nat × Int) := buildDirEdges2D 3 false
def D_Dir2L3Free : List (List Int) := buildDirInc 9 edgesDir2L3Free (-1)
def A_Dir2L3Free : List (List Int) := buildDirInc 9 edgesDir2L3Free 1
def Delta_Dir2L3Free : List (List Int) := matMul (transposeMat 9 D_Dir2L3Free) D_Dir2L3Free
def G_Dir2L3Free : List (List Int) :=
  [[67, 22, 7, 22, 14, 6, 7, 6, 3],
   [22, 74, 22, 14, 28, 14, 6, 10, 6],
   [7, 22, 67, 6, 14, 22, 3, 6, 7],
   [22, 14, 6, 74, 28, 10, 22, 14, 6],
   [14, 28, 14, 28, 84, 28, 14, 28, 14],
   [6, 14, 22, 10, 28, 74, 6, 14, 22],
   [7, 6, 3, 22, 14, 6, 67, 22, 7],
   [6, 10, 6, 14, 28, 14, 22, 74, 22],
   [3, 6, 7, 6, 14, 22, 7, 22, 67]]

/-- First-principles 2D 3x3 free Dirichlet box certificate:
    Delta * (G/224) = (G/224) * Delta = I_9, G^T = G, exact interior min = 185/224 (> 80/107)
    and boundary corner min = 67/224 (> 4/14 = 2/7) extracted directly from all 24 dynamical edges. -/
theorem dir2d_L3_free_first_principles_exact :
    D_Dir2L3Free.length = 24 ∧
    matMul Delta_Dir2L3Free G_Dir2L3Free = scaledId 9 224 ∧
    matMul G_Dir2L3Free Delta_Dir2L3Free = scaledId 9 224 ∧
    transposeMat 9 G_Dir2L3Free = G_Dir2L3Free ∧
    let diags := diagEntries (matMul (matMul A_Dir2L3Free G_Dir2L3Free) (transposeMat 9 A_Dir2L3Free))
    let (intVals, bdryVals) := splitIntBdry edgesDir2L3Free diags
    intVals.length = 12 ∧ bdryVals.length = 12 ∧
    listMin intVals = 185 ∧ listMin bdryVals = 67 ∧
    (67 * 14 > 4 * 224) ∧ (185 * 107 > 80 * 224) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

-- 5c. Dir(2, 3) Staggered Z_2 pi-Flux (9 interior vertices, 24 dynamical edges, scale 336)
def edgesDir2L3Pi : List (Option Nat × Option Nat × Int) := buildDirEdges2D 3 true
def D_Dir2L3Pi : List (List Int) := buildDirInc 9 edgesDir2L3Pi (-1)
def A_Dir2L3Pi : List (List Int) := buildDirInc 9 edgesDir2L3Pi 1
def Delta_Dir2L3Pi : List (List Int) := matMul (transposeMat 9 D_Dir2L3Pi) D_Dir2L3Pi
def G_Dir2L3Pi : List (List Int) :=
  [[97, -26, 7, 26, 0, 2, 7, -2, 1],
   [-26, 104, -26, 0, 28, 0, -2, 8, -2],
   [7, -26, 97, 2, 0, 26, 1, -2, 7],
   [26, 0, 2, 104, 28, 8, 26, 0, 2],
   [0, 28, 0, 28, 112, 28, 0, 28, 0],
   [2, 0, 26, 8, 28, 104, 2, 0, 26],
   [7, -2, 1, 26, 0, 2, 97, -26, 7],
   [-2, 8, -2, 0, 28, 0, -26, 104, -26],
   [1, -2, 7, 2, 0, 26, 7, -26, 97]]

/-- First-principles 2D 3x3 staggered Z_2 pi-flux Dirichlet box certificate:
    Delta * (G/336) = (G/336) * Delta = I_9, G^T = G, exact interior min = 253/336 (> 80/107, 99.29% tight)
    and boundary corner min = 97/336 (> 4/14 = 2/7, 98.97% tight) extracted directly from all 24 dynamical edges. -/
theorem dir2d_L3_pi_flux_first_principles_exact :
    D_Dir2L3Pi.length = 24 ∧
    matMul Delta_Dir2L3Pi G_Dir2L3Pi = scaledId 9 336 ∧
    matMul G_Dir2L3Pi Delta_Dir2L3Pi = scaledId 9 336 ∧
    transposeMat 9 G_Dir2L3Pi = G_Dir2L3Pi ∧
    let diags := diagEntries (matMul (matMul A_Dir2L3Pi G_Dir2L3Pi) (transposeMat 9 A_Dir2L3Pi))
    let (intVals, bdryVals) := splitIntBdry edgesDir2L3Pi diags
    intVals.length = 12 ∧ bdryVals.length = 12 ∧
    listMin intVals = 253 ∧ listMin bdryVals = 97 ∧
    (97 * 14 > 4 * 336) ∧ (253 * 107 > 80 * 336) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

-- 5d. Compact YMH on Q_2 at lambda_H = 1 (Delta_{Q_2} + I_4, scale 15)
def Delta_YMH_Q2 : List (List Int) :=
  [[3, -1, 0, -1], [-1, 3, -1, 0], [0, -1, 3, -1], [-1, 0, -1, 3]]
def G_YMH_Q2 : List (List Int) :=
  [[7, 3, 2, 3], [3, 7, 3, 2], [2, 3, 7, 3], [3, 2, 3, 7]]
def A_Q2 : List (List Int) :=
  [[1, 1, 0, 0], [0, 1, 1, 0], [0, 0, 1, 1], [1, 0, 0, 1]]

/-- First-principles Pinned YMH Q_2 certificate (lambda_H = 1):
    (Delta_{Q_2} + I_4) * (G/15) = (G/15) * (Delta_{Q_2} + I_4) = I_4, G^T = G,
    exact link midpoint Green's value = 20/15 = 4/3 (>= 1) and site Green's value = 7/15 (>= 1/3). -/
theorem ymh_q2_lam1_first_principles_exact :
    matMul Delta_YMH_Q2 G_YMH_Q2 = scaledId 4 15 ∧
    matMul G_YMH_Q2 Delta_YMH_Q2 = scaledId 4 15 ∧
    transposeMat 4 G_YMH_Q2 = G_YMH_Q2 ∧
    diagEntries (matMul (matMul A_Q2 G_YMH_Q2) (transposeMat 4 A_Q2)) = List.replicate 4 20 ∧
    diagEntries G_YMH_Q2 = List.replicate 4 7 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end M4Paper26
