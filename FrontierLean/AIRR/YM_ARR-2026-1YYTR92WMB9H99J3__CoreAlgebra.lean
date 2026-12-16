/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-1YYTR92WMB9H99J3/
  Paper: Pythagorean Exponential Clustering, Minkowski Spacetime Decay, and Sharp Power-Law Bounds for Gapped Quantum Many-Body Systems via the Cauchy-Carleman-Bessel Contour
  Source: papers/2026/12/1Y/ARR-2026-1YYTR92WMB9H99J3/src/lean/PythagoreanClustering/CoreAlgebra.lean (2026-12-16)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  PythagoreanClustering/CoreAlgebra.lean
  Pure-Init Lean 4.36.0 formalization of 22 universally quantified algebraic,
  analytic-inequality, and exact rational theorems backing:
    "Pythagorean Exponential Clustering, Minkowski Spacetime Decay,
     and Sharp Power-Law Bounds for Gapped Quantum Many-Body Systems
     via the Cauchy-Carleman-Bessel Contour"
  Standalone pure-Init build (zero Mathlib, zero placeholders, zero kernel-escape tactics).
  Verified axioms strictly subset of {propext, Quot.sound}.
-/

namespace PythagoreanClustering

/-! ### Constructive Int Helpers -/

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hnx : 0 ≤ -x := by omega
    have hsq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← hsq]
    exact Int.mul_nonneg hnx hnx

private theorem int_sq_pos {x : Int} (hx : 0 < x) : 0 < x * x :=
  Int.mul_pos hx hx

private theorem int_sq_sub_sq (a b : Int) :
    (a - b) * (a + b) = a * a - b * b := by
  have h1 : (a - b) * (a + b) = (a * a + a * b) - (b * a + b * b) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
  have h2 : a * b = b * a := Int.mul_comm a b
  omega

/-! ### Block A: Carleman Cut-Plane Square-Root Identity (Theorem 1.1 / Lemma 2.1) -/

/-- Theorem 1 (Carleman Real-Part Algebraic Identity):
    If u + i v = sqrt(T^2 - (t + i tau)^2) satisfies u^2 - v^2 = T^2 - t^2 + tau^2
    and u * v = -t * tau, then (u^2 - tau^2) * (u^2 + t^2) = T^2 * u^2. -/
theorem carleman_realpart_identity (u v T t tau : Int)
    (hre : u * u - v * v = T * T - t * t + tau * tau)
    (him : u * v = -(t * tau)) :
    (u * u - tau * tau) * (u * u + t * t) = T * T * (u * u) := by
  have h1 : (u * v) * (u * v) = (t * tau) * (t * tau) := by
    rw [him, Int.neg_mul_neg]
  have h2 : (u * v) * (u * v) = (u * u) * (v * v) := by
    rw [Int.mul_assoc, Int.mul_left_comm v u v, ← Int.mul_assoc]
  have h3 : (t * tau) * (t * tau) = (t * t) * (tau * tau) := by
    rw [Int.mul_assoc, Int.mul_left_comm tau t tau, ← Int.mul_assoc]
  have huv : (u * u) * (v * v) = (t * t) * (tau * tau) := by
    rw [← h2, h1, h3]
  have hv : v * v = u * u - (T * T - t * t + tau * tau) := by omega
  have hsub : (u * u) * (u * u - (T * T - t * t + tau * tau)) = (t * t) * (tau * tau) := by
    rw [← hv]; exact huv
  have hexp1 : (u * u) * (u * u - (T * T - t * t + tau * tau))
      = (u * u) * (u * u) - (u * u) * (T * T) + (u * u) * (t * t) - (u * u) * (tau * tau) := by
    rw [Int.mul_sub, Int.mul_add, Int.mul_sub]
    omega
  have hexp2 : (u * u - tau * tau) * (u * u + t * t)
      = ((u * u) * (u * u) + (u * u) * (t * t)) - ((tau * tau) * (u * u) + (tau * tau) * (t * t)) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
  have hc1 : (u * u) * (T * T) = (T * T) * (u * u) := Int.mul_comm _ _
  have hc2 : (tau * tau) * (u * u) = (u * u) * (tau * tau) := Int.mul_comm _ _
  have hc3 : (tau * tau) * (t * t) = (t * t) * (tau * tau) := Int.mul_comm _ _
  omega

/-- Theorem 2 (Carleman Lower Bound u^2 >= tau^2):
    In the cut plane (u > 0), the real part u = Re sqrt(T^2 - (t + i tau)^2)
    always satisfies u^2 >= tau^2 (so u >= |tau| everywhere in Omega_T). -/
theorem carleman_realpart_ge_tau (u v T t tau : Int) (hu : 0 < u)
    (hre : u * u - v * v = T * T - t * t + tau * tau)
    (him : u * v = -(t * tau)) :
    tau * tau ≤ u * u := by
  have hid := carleman_realpart_identity u v T t tau hre him
  have hu2 : 0 < u * u := int_sq_pos hu
  have ht2 : 0 ≤ t * t := int_sq_nonneg t
  have hT2 : 0 ≤ T * T := int_sq_nonneg T
  have hden : 0 < u * u + t * t := by omega
  have hrhs : 0 ≤ T * T * (u * u) := Int.mul_nonneg hT2 (by omega)
  have hprod : 0 ≤ (u * u - tau * tau) * (u * u + t * t) := by rw [hid]; exact hrhs
  by_cases hlt : u * u < tau * tau
  · have hp : 0 < (tau * tau - u * u) * (u * u + t * t) := Int.mul_pos (by omega) hden
    have hneg_eq : (tau * tau - u * u) * (u * u + t * t) = -((u * u - tau * tau) * (u * u + t * t)) := by
      rw [← Int.neg_mul]; congr 1; omega
    omega
  · omega

/-- Theorem 3 (Carleman Upper Bound u^2 <= tau^2 + T^2):
    Everywhere in Omega_T (u > 0), u^2 <= tau^2 + T^2. -/
theorem carleman_realpart_le_pythag (u v T t tau : Int) (hu : 0 < u)
    (hre : u * u - v * v = T * T - t * t + tau * tau)
    (him : u * v = -(t * tau)) :
    u * u ≤ tau * tau + T * T := by
  have hid := carleman_realpart_identity u v T t tau hre him
  have hge := carleman_realpart_ge_tau u v T t tau hu hre him
  have hu2 : 0 < u * u := int_sq_pos hu
  have ht2 : 0 ≤ t * t := int_sq_nonneg t
  have hstep : (u * u - tau * tau) * (u * u) ≤ (u * u - tau * tau) * (u * u + t * t) := by
    have hexp : (u * u - tau * tau) * (u * u + t * t)
        = (u * u - tau * tau) * (u * u) + (u * u - tau * tau) * (t * t) := Int.mul_add _ _ _
    have hnn : 0 ≤ (u * u - tau * tau) * (t * t) := Int.mul_nonneg (by omega) ht2
    omega
  have hbound : (u * u - tau * tau) * (u * u) ≤ T * T * (u * u) := by rw [← hid]; exact hstep
  by_cases hgt : tau * tau + T * T < u * u
  · have hstrict : 0 < (u * u - tau * tau - T * T) * (u * u) := Int.mul_pos (by omega) hu2
    have hexp : (u * u - tau * tau - T * T) * (u * u)
        = (u * u - tau * tau) * (u * u) - T * T * (u * u) := Int.sub_mul _ _ _
    omega
  · omega

/-- Theorem 4 (Large-Arc Uniform Excess Decay (u^2 - tau^2) * R^2 <= T^2 * u^2):
    Since u^2 >= tau^2, R^2 = t^2 + tau^2 <= u^2 + t^2, yielding
    (u^2 - tau^2) * (t^2 + tau^2) <= T^2 * u^2, which implies 0 <= u - |tau| <= T^2 / R -> 0. -/
theorem carleman_excess_decay (u v T t tau : Int) (hu : 0 < u)
    (hre : u * u - v * v = T * T - t * t + tau * tau)
    (him : u * v = -(t * tau)) :
    (u * u - tau * tau) * (t * t + tau * tau) ≤ T * T * (u * u) := by
  have hid := carleman_realpart_identity u v T t tau hre him
  have hge := carleman_realpart_ge_tau u v T t tau hu hre him
  have hdiff : (u * u + t * t) - (t * t + tau * tau) = u * u - tau * tau := by omega
  have hmul : 0 ≤ (u * u - tau * tau) * ((u * u + t * t) - (t * t + tau * tau)) := by
    rw [hdiff]; exact int_sq_nonneg _
  rw [Int.mul_sub] at hmul
  omega

/-- Theorem 5 (Strict Decay Beyond Cut |t| >= T):
    When t^2 >= T^2, (u^2 - tau^2) * (u^2 + T^2) <= T^2 * u^2. -/
theorem carleman_cut_excess_bound (u v T t tau : Int) (hu : 0 < u)
    (hre : u * u - v * v = T * T - t * t + tau * tau)
    (him : u * v = -(t * tau)) (ht : T * T ≤ t * t) :
    (u * u - tau * tau) * (u * u + T * T) ≤ T * T * (u * u) := by
  have hid := carleman_realpart_identity u v T t tau hre him
  have hge := carleman_realpart_ge_tau u v T t tau hu hre him
  have hmul : 0 ≤ (u * u - tau * tau) * ((u * u + t * t) - (u * u + T * T)) :=
    Int.mul_nonneg (by omega) (by omega)
  rw [Int.mul_sub] at hmul
  omega

/-! ### Block B: Pythagorean Exponential Clustering Dominance (Theorem 1.1) -/

/-- Theorem 6 (Pythagorean Strictly Beats L1 Sum):
    For all Delta, mu, v > 0, (mu v)^2 + Delta^2 < (mu v + Delta)^2,
    i.e., xi_opt = sqrt((v/Delta)^2 + (1/mu)^2) < v/Delta + 1/mu. -/
theorem pythagorean_strictly_beats_l1 (Delta mu v : Int)
    (hD : 0 < Delta) (hm : 0 < mu) (hv : 0 < v) :
    (mu * v) * (mu * v) + Delta * Delta < (mu * v + Delta) * (mu * v + Delta) := by
  have hmv : 0 < mu * v := Int.mul_pos hm hv
  have hcross : 0 < (mu * v) * Delta := Int.mul_pos hmv hD
  have hexp : (mu * v + Delta) * (mu * v + Delta)
      = (mu * v) * (mu * v) + 2 * ((mu * v) * Delta) + Delta * Delta := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hc : Delta * (mu * v) = (mu * v) * Delta := Int.mul_comm _ _
    omega
  omega

/-- Theorem 7 (Pythagorean Strictly Beats Hastings-Koma / Nachtergaele-Sims):
    For all Delta, mu, v > 0, (mu v)^2 + Delta^2 < (2 mu v + Delta)^2,
    i.e., xi_opt < xi_HKNS = 2v/Delta + 1/mu. -/
theorem pythagorean_strictly_beats_hkns (Delta mu v : Int)
    (hD : 0 < Delta) (hm : 0 < mu) (hv : 0 < v) :
    (mu * v) * (mu * v) + Delta * Delta < (2 * (mu * v) + Delta) * (2 * (mu * v) + Delta) := by
  have hmv : 0 < mu * v := Int.mul_pos hm hv
  have hsq : 0 < (mu * v) * (mu * v) := int_sq_pos hmv
  have hcross : 0 < (mu * v) * Delta := Int.mul_pos hmv hD
  have hexp : (2 * (mu * v) + Delta) * (2 * (mu * v) + Delta)
      = 4 * ((mu * v) * (mu * v)) + 4 * ((mu * v) * Delta) + Delta * Delta := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have h1 : (2 * (mu * v)) * (2 * (mu * v)) = 4 * ((mu * v) * (mu * v)) := by
      rw [Int.mul_assoc, Int.mul_left_comm (mu * v) 2 (mu * v), ← Int.mul_assoc]; omega
    have h2 : (2 * (mu * v)) * Delta = 2 * ((mu * v) * Delta) := Int.mul_assoc 2 (mu * v) Delta
    have h3 : Delta * (2 * (mu * v)) = 2 * ((mu * v) * Delta) := by
      rw [Int.mul_comm Delta (2 * (mu * v))]; exact h2
    omega
  omega

/-- Theorem 8 (Exact Maximum Gain Factor sqrt(5) over HKNS):
    For all integers a, b (representing rho = a/b),
    (2 a + b)^2 + (a - 2 b)^2 = 5 * (a^2 + b^2). -/
theorem hkns_over_pythag_le_sqrt5 (a b : Int) :
    (2 * a + b) * (2 * a + b) + (a - 2 * b) * (a - 2 * b) = 5 * (a * a + b * b) := by
  have h1 : (2 * a + b) * (2 * a + b) = 4 * (a * a) + 4 * (a * b) + b * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have ha : (2 * a) * (2 * a) = 4 * (a * a) := by
      rw [Int.mul_assoc, Int.mul_left_comm a 2 a, ← Int.mul_assoc]; omega
    have hab1 : (2 * a) * b = 2 * (a * b) := Int.mul_assoc 2 a b
    have hab2 : b * (2 * a) = 2 * (a * b) := by rw [Int.mul_comm b (2 * a)]; exact hab1
    omega
  have h2 : (a - 2 * b) * (a - 2 * b) = a * a - 4 * (a * b) + 4 * (b * b) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hb : (2 * b) * (2 * b) = 4 * (b * b) := by
      rw [Int.mul_assoc, Int.mul_left_comm b 2 b, ← Int.mul_assoc]; omega
    have hab1 : a * (2 * b) = 2 * (a * b) := by
      rw [Int.mul_left_comm a 2 b]
    have hab2 : (2 * b) * a = 2 * (a * b) := by
      rw [Int.mul_assoc, Int.mul_comm b a]
    omega
  omega

/-- Theorem 9 (Exact Attainment of sqrt(5) Gain iff rho = 2):
    (2 a + b)^2 = 5 (a^2 + b^2) holds if and only if a = 2 b (i.e. rho = mu v / Delta = 2). -/
theorem hkns_over_pythag_attains_sqrt5 (a b : Int) :
    (2 * a + b) * (2 * a + b) = 5 * (a * a + b * b) ↔ a = 2 * b := by
  have hid := hkns_over_pythag_le_sqrt5 a b
  constructor
  · intro heq
    have hsq0 : (a - 2 * b) * (a - 2 * b) = 0 := by omega
    by_cases h : a - 2 * b = 0
    · omega
    · have hne : 0 < (a - 2 * b) * (a - 2 * b) := by
        by_cases hp : 0 < a - 2 * b
        · exact int_sq_pos hp
        · have hn : 0 < -(a - 2 * b) := by omega
          have he : (-(a - 2 * b)) * (-(a - 2 * b)) = (a - 2 * b) * (a - 2 * b) := Int.neg_mul_neg _ _
          rw [← he]; exact int_sq_pos hn
      omega
  · intro ha
    have hz : a - 2 * b = 0 := by omega
    rw [hz] at hid
    omega

/-- Theorem 10 (Lagrange Trigonometric Saddle-Point Identity):
    For all A, B, c, s, (A c + B s)^2 + (A s - B c)^2 = (A^2 + B^2)(c^2 + s^2),
    certifying the exact angular maximum R = T sqrt(Delta^2 + (mu v)^2) in Theorem 1.1. -/
theorem lagrange_saddle_identity (A B c s : Int) :
    (A * c + B * s) * (A * c + B * s) + (A * s - B * c) * (A * s - B * c)
      = (A * A + B * B) * (c * c + s * s) := by
  have h1 : (A * c + B * s) * (A * c + B * s)
      = (A * A) * (c * c) + 2 * (A * B * c * s) + (B * B) * (s * s) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have ha : (A * c) * (A * c) = (A * A) * (c * c) := by
      rw [Int.mul_assoc, Int.mul_left_comm c A c, ← Int.mul_assoc]
    have hb : (B * s) * (B * s) = (B * B) * (s * s) := by
      rw [Int.mul_assoc, Int.mul_left_comm s B s, ← Int.mul_assoc]
    have hc1 : (A * c) * (B * s) = A * B * c * s := by
      rw [Int.mul_assoc, Int.mul_left_comm c B s, ← Int.mul_assoc, ← Int.mul_assoc]
    have hc2 : (B * s) * (A * c) = A * B * c * s := by
      rw [Int.mul_comm (B * s) (A * c)]; exact hc1
    omega
  have h2 : (A * s - B * c) * (A * s - B * c)
      = (A * A) * (s * s) - 2 * (A * B * c * s) + (B * B) * (c * c) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have ha : (A * s) * (A * s) = (A * A) * (s * s) := by
      rw [Int.mul_assoc, Int.mul_left_comm s A s, ← Int.mul_assoc]
    have hb : (B * c) * (B * c) = (B * B) * (c * c) := by
      rw [Int.mul_assoc, Int.mul_left_comm c B c, ← Int.mul_assoc]
    have hc1 : (A * s) * (B * c) = A * B * c * s := by
      rw [Int.mul_assoc, Int.mul_left_comm s B c, Int.mul_comm s c, ← Int.mul_assoc, ← Int.mul_assoc]
    have hc2 : (B * c) * (A * s) = A * B * c * s := by
      rw [Int.mul_comm (B * c) (A * s)]; exact hc1
    omega
  have h3 : (A * A + B * B) * (c * c + s * s)
      = (A * A) * (c * c) + (A * A) * (s * s) + (B * B) * (c * c) + (B * B) * (s * s) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  omega

/-- Theorem 11 (Saddle-Point Upper Bound):
    For all A, B, c, s, (A c + B s)^2 <= (A^2 + B^2)(c^2 + s^2). -/
theorem lagrange_saddle_upper (A B c s : Int) :
    (A * c + B * s) * (A * c + B * s) ≤ (A * A + B * B) * (c * c + s * s) := by
  have hid := lagrange_saddle_identity A B c s
  have hnn := int_sq_nonneg (A * s - B * c)
  omega

/-! ### Block C: Exact Gaussian-Hardy Barrier (Theorem 1.3) -/

/-- Theorem 12 (Hardy-Gaussian Product Obstruction):
    If 4 * a * b <= c * c (scaled Hardy uncertainty bound 4 ab <= 1), then for every
    Delta, T > 0, if M <= a * Delta^2 and M <= b * T^2 with M >= 0, then 4 * M^2 <= (c * Delta * T)^2. -/
theorem gaussian_hardy_product_obstruction (a b c Delta T M : Int)
    (hM : 0 ≤ M) (hhardy : 4 * a * b ≤ c * c)
    (h1 : M ≤ a * (Delta * Delta)) (h2 : M ≤ b * (T * T)) :
    4 * (M * M) ≤ (c * Delta * T) * (c * Delta * T) := by
  have hbT : 0 ≤ b * (T * T) := by omega
  have hm1 : M * M ≤ (a * (Delta * Delta)) * (b * (T * T)) :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_left h2 hM) (Int.mul_le_mul_of_nonneg_right h1 hbT)
  have h4 : 4 * (M * M) ≤ 4 * ((a * (Delta * Delta)) * (b * (T * T))) := by omega
  have hDT : (Delta * T) * (Delta * T) = (Delta * Delta) * (T * T) := by
    rw [Int.mul_assoc, Int.mul_left_comm T Delta T, ← Int.mul_assoc]
  have hre : 4 * ((a * (Delta * Delta)) * (b * (T * T)))
      = (4 * a * b) * ((Delta * T) * (Delta * T)) := by
    rw [hDT]
    have hcomm : (a * (Delta * Delta)) * (b * (T * T)) = (a * b) * ((Delta * Delta) * (T * T)) := by
      rw [Int.mul_assoc, Int.mul_left_comm (Delta * Delta) b (T * T), ← Int.mul_assoc]
    rw [hcomm, ← Int.mul_assoc, Int.mul_assoc 4 a b]
  have hDTsq : 0 ≤ (Delta * T) * (Delta * T) := int_sq_nonneg (Delta * T)
  have hstep : (4 * a * b) * ((Delta * T) * (Delta * T))
      ≤ (c * c) * ((Delta * T) * (Delta * T)) :=
    Int.mul_le_mul_of_nonneg_right hhardy hDTsq
  have hrhs : (c * c) * ((Delta * T) * (Delta * T)) = (c * Delta * T) * (c * Delta * T) := by
    have hassoc : c * Delta * T = c * (Delta * T) := Int.mul_assoc c Delta T
    rw [hassoc]
    rw [Int.mul_assoc c c _, Int.mul_left_comm c (Delta * T) (Delta * T), ← Int.mul_assoc c (Delta * T) _]
  rw [← hrhs]
  exact Int.le_trans h4 (by rw [hre]; exact hstep)

/-- Theorem 13 (Pythagorean Strictly Beats Optimal Gaussian Filter for rho <= 1):
    For all a, b > 0, b^4 < b^2 * (a^2 + b^2), i.e., 1/(1+rho^2)^2 < 1/(1+rho^2). -/
theorem gaussian_barrier_small_rho (a b : Int) (ha : 0 < a) (hb : 0 < b) :
    (b * b) * (b * b) < (b * b) * (a * a + b * b) := by
  have ha2 : 0 < a * a := int_sq_pos ha
  have hb2 : 0 < b * b := int_sq_pos hb
  rw [Int.mul_add]
  have hpos : 0 < (b * b) * (a * a) := Int.mul_pos hb2 ha2
  omega

/-- Theorem 14 (Pythagorean Beats Optimal Gaussian Filter by > sqrt(2) for all rho > 1):
    For a > b > 0 (rho = a/b > 1), 2 * (a^2 + b^2) < (2 a)^2. -/
theorem gaussian_barrier_large_rho (a b : Int) (hb : 0 < b) (hgt : b < a) :
    2 * (a * a + b * b) < (2 * a) * (2 * a) := by
  have hdiff : 0 < (a - b) * (a + b) := Int.mul_pos (by omega) (by omega)
  have hsq := int_sq_sub_sq a b
  have h4a : (2 * a) * (2 * a) = 4 * (a * a) := by
    rw [Int.mul_assoc, Int.mul_left_comm a 2 a, ← Int.mul_assoc]; omega
  omega

/-- Theorem 15 (Sharp Upper Ceiling 2 for Pythagorean-over-Optimal-Gaussian Ratio):
    For all a, b > 0, (2 a)^2 < 4 * (a^2 + b^2), proving E_CCB* / E_Gauss* < 2. -/
theorem gaussian_barrier_upper_two (a b : Int) (hb : 0 < b) :
    (2 * a) * (2 * a) < 4 * (a * a + b * b) := by
  have hb2 : 0 < b * b := int_sq_pos hb
  have h4a : (2 * a) * (2 * a) = 4 * (a * a) := by
    rw [Int.mul_assoc, Int.mul_left_comm a 2 a, ← Int.mul_assoc]; omega
  omega

/-- Theorem 16 (Optimal Gaussian Strictly Beats Published HKNS Bound for rho <= 1):
    For 0 < a <= b, a^2 + b^2 < 2 a b + b^2, i.e., 1/(1 + rho^2) > 1/(1 + 2 rho). -/
theorem gaussian_opt_beats_hkns_small_rho (a b : Int) (ha : 0 < a) (hb : 0 < b) (hle : a ≤ b) :
    a * a + b * b < 2 * (a * b) + b * b := by
  have h1 : a * a ≤ a * b := Int.mul_le_mul_of_nonneg_left hle (by omega)
  have h2 : 0 < a * b := Int.mul_pos ha hb
  omega

/-! ### Block D: Minkowski Spacetime Light-Cone Algebra (Theorem 1.4) -/

/-- Theorem 17 (Minkowski Effective-Velocity Identity):
    With V2 = (mu v)^2 + Delta^2 = mu^2 * v_eff^2 and T_*^2 * V2 = (mu r)^2,
    V2 * (Delta^2 * T_*^2 - Delta^2 * s^2) = Delta^2 * ((mu r)^2 - V2 * s^2). -/
theorem minkowski_effective_velocity_sq (Delta mu v r s Tstar : Int)
    (hT : Tstar * Tstar * ((mu * v) * (mu * v) + Delta * Delta) = (mu * r) * (mu * r)) :
    ((mu * v) * (mu * v) + Delta * Delta) * (Delta * Delta * (Tstar * Tstar) - Delta * Delta * (s * s))
      = Delta * Delta * ((mu * r) * (mu * r) - ((mu * v) * (mu * v) + Delta * Delta) * (s * s)) := by
  rw [Int.mul_sub, Int.mul_sub]
  have h1 : ((mu * v) * (mu * v) + Delta * Delta) * (Delta * Delta * (Tstar * Tstar))
      = Delta * Delta * (Tstar * Tstar * ((mu * v) * (mu * v) + Delta * Delta)) := by
    rw [Int.mul_comm ((mu * v) * (mu * v) + Delta * Delta) _,
        Int.mul_assoc (Delta * Delta) (Tstar * Tstar) _]
  have h2 : ((mu * v) * (mu * v) + Delta * Delta) * (Delta * Delta * (s * s))
      = Delta * Delta * (((mu * v) * (mu * v) + Delta * Delta) * (s * s)) := by
    rw [Int.mul_left_comm ((mu * v) * (mu * v) + Delta * Delta) (Delta * Delta) (s * s)]
  rw [h1, hT, h2]

/-- Theorem 18 (Minkowski Spacetime Cauchy-Schwarz Closure):
    For any p, s with p^2 + s^2 = T_*^2 and T_*^2 * (Delta^2 + (mu v)^2) = (mu r)^2,
    (Delta * p + mu * v * s)^2 <= (mu * r)^2. -/
theorem minkowski_spacetime_cauchy_schwarz (Delta mu v r p s Tstar : Int)
    (hps : p * p + s * s = Tstar * Tstar)
    (hT : Tstar * Tstar * (Delta * Delta + (mu * v) * (mu * v)) = (mu * r) * (mu * r)) :
    (Delta * p + (mu * v) * s) * (Delta * p + (mu * v) * s) ≤ (mu * r) * (mu * r) := by
  have hcs := lagrange_saddle_upper Delta (mu * v) p s
  rw [hps, Int.mul_comm (Delta * Delta + (mu * v) * (mu * v)) (Tstar * Tstar), hT] at hcs
  exact hcs

/-- Theorem 19 (Pythagorean Light-Cone Strict Inclusion):
    For Delta > 0, (mu v)^2 < (mu v)^2 + Delta^2, so v_eff > v and
    the Minkowski clustering cone |s| < r / v_eff lies strictly inside |s| < r / v. -/
theorem minkowski_cone_strict_inclusion (Delta mu v : Int) (hD : 0 < Delta) :
    (mu * v) * (mu * v) < (mu * v) * (mu * v) + Delta * Delta := by
  have hD2 : 0 < Delta * Delta := int_sq_pos hD
  omega

/-! ### Block E: Long-Range Power-Law Exponents & Lattice Klein-Gordon Mass Monotonicity (Theorems 1.3 & 1.5) -/

/-- Theorem 20 (Long-Range Power-Law Pythagorean Exponent Strict Dominance):
    For all Delta, v > 0, Delta^2 + v^2 < (Delta + 2 v)^2, certifying
    alpha_eff = (Delta / sqrt(Delta^2 + v^2)) alpha > (Delta / (Delta + 2 v)) alpha = alpha_HK. -/
theorem long_range_exponent_dominance (Delta v : Int) (hD : 0 < Delta) (hv : 0 < v) :
    Delta * Delta + v * v < (Delta + 2 * v) * (Delta + 2 * v) := by
  have hv2 : 0 < v * v := int_sq_pos hv
  have hDv : 0 < Delta * v := Int.mul_pos hD hv
  have hexp : (Delta + 2 * v) * (Delta + 2 * v)
      = Delta * Delta + 4 * (Delta * v) + 4 * (v * v) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have h1 : (2 * v) * (2 * v) = 4 * (v * v) := by
      rw [Int.mul_assoc, Int.mul_left_comm v 2 v, ← Int.mul_assoc]; omega
    have h2 : Delta * (2 * v) = 2 * (Delta * v) := Int.mul_left_comm Delta 2 v
    have h3 : (2 * v) * Delta = 2 * (Delta * v) := by rw [Int.mul_comm (2 * v) Delta]; exact h2
    omega
  omega

/-- Theorem 21 (Long-Range Sharp sqrt(5) Gain Factor & Attainment iff v = 2 Delta):
    (Delta + 2 v)^2 = 5 * (Delta^2 + v^2) holds iff v = 2 Delta. -/
theorem long_range_gain_sharp_sqrt5 (Delta v : Int) :
    (Delta + 2 * v) * (Delta + 2 * v) = 5 * (Delta * Delta + v * v) ↔ v = 2 * Delta := by
  have h := hkns_over_pythag_attains_sqrt5 v Delta
  have hcomm1 : 2 * v + Delta = Delta + 2 * v := Int.add_comm _ _
  have hcomm2 : v * v + Delta * Delta = Delta * Delta + v * v := Int.add_comm _ _
  rw [hcomm1, hcomm2] at h
  exact h

/-- Theorem 22 (Klein-Gordon Dispersion Imaginary-Part Monotonicity in Mass):
    If r1^2 = a1^2 + b^2 and r2^2 = a2^2 + b^2 with r1, r2 >= 0 and a1 <= a2,
    then r2 - a2 <= r1 - a1. -/
theorem kg_imag_part_monotone_in_mass (a1 a2 b r1 r2 : Int)
    (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2) (ha : a1 ≤ a2)
    (h1 : r1 * r1 = a1 * a1 + b * b) (h2 : r2 * r2 = a2 * a2 + b * b) :
    r2 - a2 ≤ r1 - a1 := by
  have hdiff : (r2 - r1) * (r2 + r1) = (a2 - a1) * (a2 + a1) := by
    have hs1 := int_sq_sub_sq r2 r1
    have hs2 := int_sq_sub_sq a2 a1
    omega
  have ha1r1 : a1 ≤ r1 := by
    by_cases hgt : r1 < a1
    · have hlt : 0 < (a1 - r1) * (a1 + r1) := Int.mul_pos (by omega) (by omega)
      have hs := int_sq_sub_sq a1 r1
      have hb2 : 0 ≤ b * b := int_sq_nonneg b
      omega
    · omega
  have ha2r2 : a2 ≤ r2 := by
    by_cases hgt : r2 < a2
    · have hlt : 0 < (a2 - r2) * (a2 + r2) := Int.mul_pos (by omega) (by omega)
      have hs := int_sq_sub_sq a2 r2
      have hb2 : 0 ≤ b * b := int_sq_nonneg b
      omega
    · omega
  by_cases hsum0 : r2 + r1 = 0
  · omega
  · have hsum_pos : 0 < r2 + r1 := by omega
    have hprod : (r2 - r1) * (r2 + r1) ≤ (a2 - a1) * (r2 + r1) := by
      rw [hdiff]
      exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    by_cases hbad : a2 - a1 < r2 - r1
    · have hstrict : 0 < ((r2 - r1) - (a2 - a1)) * (r2 + r1) := Int.mul_pos (by omega) hsum_pos
      rw [Int.sub_mul] at hstrict
      omega
    · omega

end PythagoreanClustering
