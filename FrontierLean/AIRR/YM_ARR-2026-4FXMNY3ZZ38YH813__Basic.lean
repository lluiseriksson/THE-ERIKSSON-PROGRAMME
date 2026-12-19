/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-4FXMNY3ZZ38YH813/
  Paper: Unbiased Decompositions of Quantum States: Disproof of the Pusey-Rudolph Minimal-Rank Conjecture and All-Dimension Resolution for Commuting and Projector-Coupled States
  Source: papers/2026/12/4F/ARR-2026-4FXMNY3ZZ38YH813/src/lean/Basic.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  Formal algebraic verification for:
  "Unbiased Decompositions of Quantum States: Disproof of the Pusey-Rudolph
   Minimal-Rank Conjecture and All-Dimension Resolution for Commuting and
   Projector-Coupled States"
  Pure Lean 4.36.0 (Init-only, zero Mathlib, standard axioms only).
-/

namespace PuseyRudolph

/-- Helper: integer square nonnegativity. -/
theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have eq : (-x) * (-x) = x * x := by
      rw [Int.neg_mul_neg]
    rw [← eq]
    exact Int.mul_nonneg h' h'

/-- Theorem 1 (Bipartite convex weighting identity, cleared denominators over Int). -/
theorem thm1_bipartite_convex_identity (sa sb c : Int) :
    (c - sb) * sa + (sa - c) * sb = c * (sa - sb) := by
  have h1 : (c - sb) * sa = c * sa - sb * sa := Int.sub_mul c sb sa
  have h2 : (sa - c) * sb = sa * sb - c * sb := Int.sub_mul sa c sb
  have h3 : c * (sa - sb) = c * sa - c * sb := Int.mul_sub c sa sb
  have h4 : sb * sa = sa * sb := Int.mul_comm sb sa
  omega

/-- Theorem 1 (Phase-orthogonality modulus-squared identity for sign variables). -/
theorem thm1_phase_orthogonality_sq (x y a ba bb : Int)
    (ha : a * a = 1) (hba : ba * ba = 1) (hbb : bb * bb = 1) :
    (ba * x) * (ba * x) + (a * bb * y) * (a * bb * y) = x * x + y * y := by
  have h1 : (ba * x) * (ba * x) = (ba * ba) * (x * x) := by
    calc (ba * x) * (ba * x) = ba * (x * (ba * x)) := Int.mul_assoc ba x (ba * x)
      _ = ba * ((x * ba) * x) := by rw [← Int.mul_assoc x ba x]
      _ = ba * ((ba * x) * x) := by rw [Int.mul_comm x ba]
      _ = ba * (ba * (x * x)) := by rw [Int.mul_assoc ba x x]
      _ = (ba * ba) * (x * x) := by rw [← Int.mul_assoc ba ba (x * x)]
  have h2 : (a * bb * y) * (a * bb * y) = (a * a) * ((bb * bb) * (y * y)) := by
    have hab : (a * bb) * (a * bb) = (a * a) * (bb * bb) := by
      calc (a * bb) * (a * bb) = a * (bb * (a * bb)) := Int.mul_assoc a bb (a * bb)
        _ = a * ((bb * a) * bb) := by rw [← Int.mul_assoc bb a bb]
        _ = a * ((a * bb) * bb) := by rw [Int.mul_comm bb a]
        _ = a * (a * (bb * bb)) := by rw [Int.mul_assoc a bb bb]
        _ = (a * a) * (bb * bb) := by rw [← Int.mul_assoc a a (bb * bb)]
    calc (a * bb * y) * (a * bb * y)
        = (a * bb) * (y * ((a * bb) * y)) := Int.mul_assoc (a * bb) y ((a * bb) * y)
      _ = (a * bb) * ((y * (a * bb)) * y) := by rw [← Int.mul_assoc y (a * bb) y]
      _ = (a * bb) * (((a * bb) * y) * y) := by rw [Int.mul_comm y (a * bb)]
      _ = (a * bb) * ((a * bb) * (y * y)) := by rw [Int.mul_assoc (a * bb) y y]
      _ = ((a * bb) * (a * bb)) * (y * y) := by rw [← Int.mul_assoc (a * bb) (a * bb) (y * y)]
      _ = ((a * a) * (bb * bb)) * (y * y) := by rw [hab]
      _ = (a * a) * ((bb * bb) * (y * y)) := Int.mul_assoc (a * a) (bb * bb) (y * y)
  rw [h1, h2, ha, hba, hbb, Int.one_mul, Int.one_mul, Int.one_mul]

/-- Theorem 1 (Sylvester-Hadamard order-4 orthogonality H4^T H4 = 4 I_4). -/
def h4Entry (i j : Fin 4) : Int :=
  match i.val, j.val with
  | 0, _ => 1
  | 1, 0 => 1 | 1, 1 => -1 | 1, 2 => 1 | 1, 3 => -1
  | 2, 0 => 1 | 2, 1 => 1  | 2, 2 => -1 | 2, 3 => -1
  | 3, 0 => 1 | 3, 1 => -1 | 3, 2 => -1 | 3, 3 => 1
  | _, _ => 0

theorem thm1_sylvester_h4_orth :
    ∀ a b : Fin 4,
      h4Entry 0 a * h4Entry 0 b + h4Entry 1 a * h4Entry 1 b +
      h4Entry 2 a * h4Entry 2 b + h4Entry 3 a * h4Entry 3 b =
      if a = b then 4 else 0 := by
  decide

/-- Theorem 1 (Linear forest edge count bound: |I_0| + 2(|I_+| + |I_-| - 1) <= 2*r - 2). -/
theorem thm1_linear_forest_size_bound (n0 np nm : Nat) (hp : 1 ≤ np) (hm : 1 ≤ nm) :
    n0 + 2 * (np + nm - 1) ≤ 2 * (n0 + np + nm) - 2 := by
  omega

/-- Theorem 2 (Exact odd-rank parity impossibility: 2 * j != 2 * k + 1). -/
theorem thm2_odd_parity_obstruction (k j : Nat) : 2 * j ≠ 2 * k + 1 := by
  omega

/-- Theorem 2 (Odd-rank spectral stability obstruction for r = 2k + 1). -/
theorem thm2_odd_spectral_gap (k : Nat) (lmax lmin : Int)
    (hgap : (Int.ofNat k - 1) * lmax < Int.ofNat k * lmin) :
    2 * ((Int.ofNat k - 1) * lmax) < (Int.ofNat k - 1) * lmax + Int.ofNat k * lmin := by
  omega

/-- Theorem 2 (Exact cleared-denominator trine-vs-y-eigenstate overlap identity). -/
theorem thm2_trine_vs_y_eigenstates_exact (i : Fin 3) (s : Int) (hs : s * s = 1) :
    let rx : Int := match i.val with | 0 => 2 | _ => -1
    let ry : Int := match i.val with | 0 => 0 | 1 => 1 | _ => -1
    rx * rx + 3 * ((s * ry) * (s * ry)) = 4 := by
  match i with
  | ⟨0, _⟩ => simp
  | ⟨1, _⟩ => simp [hs]
  | ⟨2, _⟩ => simp [Int.neg_mul_neg, hs]

/-- Theorem 3 (Exact Z_3 x Z_3 bijection (j, k) |-> (k - j mod 3, k + j mod 3)). -/
def z3Map (p : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  (⟨(p.2.val + 3 - p.1.val) % 3, Nat.mod_lt _ (by decide)⟩,
   ⟨(p.2.val + p.1.val) % 3, Nat.mod_lt _ (by decide)⟩)

theorem thm3_z3_bijection_injective :
    ∀ j1 k1 j2 k2 : Fin 3, z3Map (j1, k1) = z3Map (j2, k2) → j1 = j2 ∧ k1 = k2 := by
  decide

/-- Theorem 3 (Quadratic root multiplicity bound for zero-sum triples over Int).
    If x0 + x1 + x2 = 0 and x_u^2 + A * x_u = C for u = 0, 1, 2, then C <= 2 * A^2. -/
theorem thm3_quadratic_root_bound (x0 x1 x2 A C : Int)
    (hsum : x0 + x1 + x2 = 0)
    (h0 : x0 * x0 + A * x0 = C)
    (h1 : x1 * x1 + A * x1 = C)
    (h2 : x2 * x2 + A * x2 = C) :
    C ≤ 2 * (A * A) := by
  have factor_eq : ∀ u v : Int, u * u + A * u = v * v + A * v → (u - v) * (u + v + A) = 0 := by
    intro u v heq
    have hmul : (u - v) * (u + v + A) = (u * u + A * u) - (v * v + A * v) := by
      have d1 : (u - v) * (u + v + A) = u * (u + v + A) - v * (u + v + A) := Int.sub_mul u v (u + v + A)
      have d2 : u * (u + v + A) = u * u + u * v + u * A := by
        rw [Int.mul_add, Int.mul_add]
      have d3 : v * (u + v + A) = v * u + v * v + v * A := by
        rw [Int.mul_add, Int.mul_add]
      have c1 : u * v = v * u := Int.mul_comm u v
      have c2 : u * A = A * u := Int.mul_comm u A
      have c3 : v * A = A * v := Int.mul_comm v A
      omega
    omega
  have two_eq_case : ∀ u v : Int, u + u + v = 0 → u * u + A * u = C → v * v + A * v = C → C ≤ 2 * (A * A) := by
    intro u v hs hu hv
    have hv_eq : v = -2 * u := by omega
    have hv_sq : v * v = 4 * (u * u) := by
      rw [hv_eq]
      calc (-2 * u) * (-2 * u) = (-2) * (u * (-2 * u)) := Int.mul_assoc (-2) u (-2 * u)
        _ = (-2) * ((u * (-2)) * u) := by rw [← Int.mul_assoc u (-2) u]
        _ = (-2) * (((-2) * u) * u) := by rw [Int.mul_comm u (-2)]
        _ = (-2) * ((-2) * (u * u)) := by rw [Int.mul_assoc (-2) u u]
        _ = ((-2) * (-2)) * (u * u) := by rw [← Int.mul_assoc (-2) (-2) (u * u)]
        _ = 4 * (u * u) := rfl
    have hv_A : A * v = -2 * (A * u) := by
      rw [hv_eq]
      calc A * (-2 * u) = (A * (-2)) * u := by rw [← Int.mul_assoc A (-2) u]
        _ = ((-2) * A) * u := by rw [Int.mul_comm A (-2)]
        _ = -2 * (A * u) := Int.mul_assoc (-2) A u
    have h3 : 3 * (u * (u - A)) = 0 := by
      have hm : u * (u - A) = u * u - A * u := by
        rw [Int.mul_sub, Int.mul_comm u A]
      omega
    have huA : u * (u - A) = 0 := by omega
    rcases Int.mul_eq_zero.mp huA with hu0 | huEqA
    · have hC0 : C = 0 := by rw [hu0] at hu; omega
      have hA2 : 0 ≤ A * A := int_sq_nonneg A
      omega
    · have hu_eq : u = A := by omega
      rw [hu_eq] at hu
      omega
  have f01 := Int.mul_eq_zero.mp (factor_eq x0 x1 (by omega))
  have f02 := Int.mul_eq_zero.mp (factor_eq x0 x2 (by omega))
  have f12 := Int.mul_eq_zero.mp (factor_eq x1 x2 (by omega))
  rcases f01 with e01 | s01
  · exact two_eq_case x0 x2 (by omega) h0 h2
  · rcases f02 with e02 | s02
    · exact two_eq_case x0 x1 (by omega) h0 h1
    · rcases f12 with e12 | s12
      · exact two_eq_case x1 x0 (by omega) h1 h0
      · exact two_eq_case x0 x2 (by omega) h0 h2

/-- Theorem 3 (Critical-angle threshold inequality, cleared denominators: 1 <= 4 cos^2(theta)). -/
theorem thm3_critical_angle_ineq (C1 C2 A B D : Int)
    (h1 : C1 ≤ 2 * (A * A)) (h2 : C2 ≤ 2 * (B * B)) (hsum : 2 * (C1 + C2) = D) :
    D ≤ 4 * (A * A + B * B) := by
  omega

/-- Theorem 4 (Exact boundary perfect-square discriminant identity over Int). -/
theorem thm4_boundary_perfect_square (S x : Int) :
    (2 * S * S + x * x) * (2 * S * S + x * x) - 4 * (S + x) * (S + x) * (S - 2 * x) * S =
    (x * (x + 4 * S)) * (x * (x + 4 * S)) := by
  have hdiff : (2 * S * S + x * x) - (x * (x + 4 * S)) = 2 * S * (S - 2 * x) := by
    have e1 : x * (x + 4 * S) = x * x + x * (4 * S) := Int.mul_add x x (4 * S)
    have e2 : 2 * S * (S - 2 * x) = 2 * S * S - 2 * S * (2 * x) := Int.mul_sub (2 * S) S (2 * x)
    have e3 : x * (4 * S) = 4 * (S * x) := by
      rw [Int.mul_comm x (4 * S), Int.mul_assoc 4 S x]
    have e4 : 2 * S * (2 * x) = 4 * (S * x) := by
      calc 2 * S * (2 * x) = 2 * (S * (2 * x)) := Int.mul_assoc 2 S (2 * x)
        _ = 2 * ((S * 2) * x) := by rw [← Int.mul_assoc S 2 x]
        _ = 2 * ((2 * S) * x) := by rw [Int.mul_comm S 2]
        _ = 2 * (2 * (S * x)) := by rw [Int.mul_assoc 2 S x]
        _ = (2 * 2) * (S * x) := by rw [← Int.mul_assoc 2 2 (S * x)]
        _ = 4 * (S * x) := rfl
    omega
  have hsum : (2 * S * S + x * x) + (x * (x + 4 * S)) = 2 * ((S + x) * (S + x)) := by
    have e1 : x * (x + 4 * S) = x * x + 4 * (S * x) := by
      rw [Int.mul_add, Int.mul_comm x (4 * S), Int.mul_assoc 4 S x]
    have e2 : (S + x) * (S + x) = S * S + 2 * (S * x) + x * x := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm x S]
      omega
    have e3 : 2 * ((S + x) * (S + x)) = 2 * (S * S) + 4 * (S * x) + 2 * (x * x) := by
      rw [e2]; omega
    have e4 : 2 * S * S = 2 * (S * S) := Int.mul_assoc 2 S S
    omega
  have hprod :
      (2 * S * S + x * x) * (2 * S * S + x * x) - (x * (x + 4 * S)) * (x * (x + 4 * S)) =
      ((2 * S * S + x * x) - (x * (x + 4 * S))) * ((2 * S * S + x * x) + (x * (x + 4 * S))) := by
    have d : ∀ P Q : Int, (P - Q) * (P + Q) = P * P - Q * Q := by
      intro P Q
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm Q P]
      omega
    exact (d _ _).symm
  rw [hdiff, hsum] at hprod
  have hrearr : (2 * S * (S - 2 * x)) * (2 * ((S + x) * (S + x))) =
                4 * (S + x) * (S + x) * (S - 2 * x) * S := by
    have c1 : (2 * S * (S - 2 * x)) * (2 * ((S + x) * (S + x))) =
              4 * (((S + x) * (S + x)) * ((S - 2 * x) * S)) := by
      calc (2 * S * (S - 2 * x)) * (2 * ((S + x) * (S + x)))
          = ((2 * (S * (S - 2 * x))) * 2) * ((S + x) * (S + x)) := by
              rw [Int.mul_assoc 2 S (S - 2 * x), ← Int.mul_assoc]
        _ = (4 * (S * (S - 2 * x))) * ((S + x) * (S + x)) := by
              rw [Int.mul_comm (2 * (S * (S - 2 * x))) 2, ← Int.mul_assoc 2 2]; rfl
        _ = 4 * ((S * (S - 2 * x)) * ((S + x) * (S + x))) := Int.mul_assoc _ _ _
        _ = 4 * (((S + x) * (S + x)) * (S * (S - 2 * x))) := by
              rw [Int.mul_comm (S * (S - 2 * x)) ((S + x) * (S + x))]
        _ = 4 * (((S + x) * (S + x)) * ((S - 2 * x) * S)) := by
              rw [Int.mul_comm S (S - 2 * x)]
    have c2 : 4 * (S + x) * (S + x) * (S - 2 * x) * S =
              4 * (((S + x) * (S + x)) * ((S - 2 * x) * S)) := by
      simp only [Int.mul_assoc]
    rw [c1, c2]
  omega

/-- Theorem 4 (Exact quartic identity: 4 + 4m^2 + (1 - 2m - m^2)^2 = (m+1)^4 - 8(m+1) + 12). -/
theorem thm4_quartic_identity (m : Int) :
    4 + 4 * (m * m) + (1 - 2 * m - m * m) * (1 - 2 * m - m * m) =
    (m + 1) * (m + 1) * (m + 1) * (m + 1) - 8 * (m + 1) + 12 := by
  have h1 : 1 - 2 * m - m * m = 2 - (m + 1) * (m + 1) := by
    have e : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    omega
  have h2 : m * m = (m + 1) * (m + 1) - 2 * (m + 1) + 1 := by
    have e : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    omega
  rw [h1, h2]
  have e3 : (2 - (m + 1) * (m + 1)) * (2 - (m + 1) * (m + 1)) =
            4 - 4 * ((m + 1) * (m + 1)) + ((m + 1) * (m + 1)) * ((m + 1) * (m + 1)) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm ((m + 1) * (m + 1)) 2]
    omega
  have e4 : (m + 1) * (m + 1) * (m + 1) * (m + 1) = ((m + 1) * (m + 1)) * ((m + 1) * (m + 1)) := by
    simp only [Int.mul_assoc]
  rw [e3, e4]
  omega

/-- Theorem 4 (Certified rational bracket for 2^(1/3) and strict positive variance bound). -/
theorem thm4_cbrt2_bracket_and_gap :
    (62996 : Int) * 62996 * 62996 < 2 * (50000 * 50000 * 50000) ∧
    2 * (50000 * 50000 * 50000) < (62997 : Int) * 62997 * 62997 ∧
    (11009 : Int) * 100000 > 543 * 2025000 := by
  decide

/-- Theorem 4 (Exact achieved (3,3) variance 1/162, cleared denominators). -/
theorem thm4_achieved_variance_1_162 :
    let d1 : Int := 6 - 4
    let d2 : Int := 3 - 4
    (1 * (d1 * d1) + 2 * (d2 * d2)) * 162 = 3 * 324 := by
  decide

end PuseyRudolph