/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-2M58XAX6KK8H386Z/
  Paper: Improved Admissibility Thresholds and Strict Non-Abelian Cut-Locus Separation for Luscher's SU(N) and SU(N)/Z_N Principal-Bundle Reconstruction
  Source: papers/2026/12/2M/ARR-2026-2M58XAX6KK8H386Z/lean/LuscherFinsler/FinslerMinimax.lean (2026-12-16)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  Exact Homogenized Integer / Rational Finsler Minimax Bounds (Theorem 5.1 and Lemma 2.3 combinatorics):
  Universally quantified proofs over ALL rational (y_beta, y_gamma) in [0, 1]^2 for
  all four 4-cube face classes (M_eff = 5, 7, 8, 9), piecewise-linear bound attainment at (6/11, 1/2),
  universal P3 bound <= 3, midpoint integral quadratic identity, and combinatorial bit-prefix sum bound (sum_{k<mu} v_k <= d - 1).
  Rational minimax bounds extend to [0, 1]^2 subset R^2 by continuity and density of Q.
  Pure Init (0 Mathlib, 0 sorry, 0 Classical.choice, 0 native_decide).
-/

namespace LuscherFinsler

/-- Exact integer dual-minimax inequality, homogenized by denominator D > 0 for y = p / D in [0, 1]:
    2 * min(D*a4 + p*(a1+a3+b), D*a2 + (D-p)*(a1+a3+b)) <= D*(a1 + a2 + a3 + a4 + b). -/
theorem dual_minimax_universal (a1 a2 a3 a4 b D p : Int)
    (_hD : 0 < D) (_hp0 : 0 ≤ p) (_hpD : p ≤ D) :
    2 * min (D * a4 + p * (a1 + a3 + b)) (D * a2 + (D - p) * (a1 + a3 + b))
      ≤ D * (a1 + a2 + a3 + a4 + b) := by
  have hsum : (D * a4 + p * (a1 + a3 + b)) + (D * a2 + (D - p) * (a1 + a3 + b))
              = D * (a1 + a2 + a3 + a4 + b) := by
    have h1 : p * (a1 + a3 + b) + (D - p) * (a1 + a3 + b) = D * (a1 + a3 + b) := by
      rw [← Int.add_mul]
      have : p + (D - p) = D := by omega
      rw [this]
    have h2 : D * a4 + D * a2 + D * (a1 + a3 + b) = D * (a1 + a2 + a3 + a4 + b) := by
      rw [← Int.mul_add, ← Int.mul_add]
      congr 1
      omega
    omega
  omega

/-- Universal 3-cube Bianchi P3 bound over ALL rational y = p / D in [0, 1]:
    min(D + 4p, 5D - 4p) <= 3D. -/
theorem p3_universal_three_bound (D p : Int) (_hD : 0 < D) (_hp0 : 0 ≤ p) (_hpD : p ≤ D) :
    min (D + 4 * p) (5 * D - 4 * p) ≤ 3 * D := by
  omega

/-- Exact homogenized piecewise-linear dual-minimax for a face interpolator F(y = p/D): -/
def faceMinimax (l1 l2 l3 l4 D p : Int) : Int :=
  min (D * l4 + p * (l1 + l3 + 1)) (D * l2 + (D - p) * (l1 + l3 + 1))

/-- Exact homogenized piecewise-linear dual-minimax for l(y_beta = q/E, y_gamma = p/D): -/
def lMinimax (bf bk bg bh bp3 E q : Int) : Int :=
  min (E * bh + q * (bf + bg + bp3)) (E * bk + (E - q) * (bf + bg + bp3))

/-- Universal helper: 2 * lMinimax <= E * (bh + bk + bf + bg + bp3). -/
theorem lMinimax_le_half_sum (bf bk bg bh bp3 E q : Int) :
    2 * lMinimax bf bk bg bh bp3 E q ≤ E * (bh + bk + bf + bg + bp3) := by
  unfold lMinimax
  have h1 : q * (bf + bg + bp3) + (E - q) * (bf + bg + bp3) = E * (bf + bg + bp3) := by
    rw [← Int.add_mul]
    have : q + (E - q) = E := by omega
    rw [this]
  have h2 : E * bh + E * bk + E * (bf + bg + bp3) = E * (bh + bk + bf + bg + bp3) := by
    rw [← Int.mul_add, ← Int.mul_add]
    congr 1
    omega
  omega

/-- Theorem (Face Class mu=4 or m=n: M_eff <= 5 universally over ALL rational (y_beta, y_gamma) in [0,1]^2): -/
theorem face_mu4_all_y_le_5 (D p E q : Int) (_hD : 0 < D) (_hp0 : 0 ≤ p) (_hpD : p ≤ D)
    (hE : 0 < E) (_hq0 : 0 ≤ q) (_hqE : q ≤ E) :
    let bf := faceMinimax 0 0 1 0 D p
    let bg := faceMinimax 1 1 2 1 D p
    let bh := faceMinimax 0 0 1 0 D p
    let bk := faceMinimax 1 0 2 0 D p
    let bp3 := min (D + 4 * p) (5 * D - 4 * p)
    lMinimax bf bk bg bh bp3 E q ≤ 5 * (E * D) := by
  intro bf bg bh bk bp3
  have hsum : bh + bk + bf + bg + bp3 ≤ 10 * D := by
    simp only [bf, bg, bh, bk, bp3, faceMinimax]
    omega
  have hl := lMinimax_le_half_sum bf bk bg bh bp3 E q
  have hmul : E * (bh + bk + bf + bg + bp3) ≤ E * (10 * D) :=
    Int.mul_le_mul_of_nonneg_left hsum (by omega)
  have heq : E * (10 * D) = 2 * (5 * (E * D)) := by
    rw [← Int.mul_assoc, Int.mul_comm E 10, Int.mul_assoc]
    have : (10 : Int) * (E * D) = 2 * (5 * (E * D)) := by omega
    exact this
  omega

/-- Theorem (Face Class mu=3, m=n-3: M_eff <= 7 universally over ALL rational (y_beta, y_gamma) in [0,1]^2): -/
theorem face_mu3_all_y_le_7 (D p E q : Int) (_hD : 0 < D) (_hp0 : 0 ≤ p) (_hpD : p ≤ D)
    (hE : 0 < E) (_hq0 : 0 ≤ q) (_hqE : q ≤ E) :
    let bf := faceMinimax 1 0 2 0 D p
    let bg := faceMinimax 2 1 3 1 D p
    let bh := faceMinimax 1 0 2 0 D p
    let bk := faceMinimax 2 0 3 0 D p
    let bp3 := min (D + 4 * p) (5 * D - 4 * p)
    lMinimax bf bk bg bh bp3 E q ≤ 7 * (E * D) := by
  intro bf bg bh bk bp3
  have hsum : bh + bk + bf + bg + bp3 ≤ 14 * D := by
    simp only [bf, bg, bh, bk, bp3, faceMinimax]
    omega
  have hl := lMinimax_le_half_sum bf bk bg bh bp3 E q
  have hmul : E * (bh + bk + bf + bg + bp3) ≤ E * (14 * D) :=
    Int.mul_le_mul_of_nonneg_left hsum (by omega)
  have heq : E * (14 * D) = 2 * (7 * (E * D)) := by
    rw [← Int.mul_assoc, Int.mul_comm E 14, Int.mul_assoc]
    have : (14 : Int) * (E * D) = 2 * (7 * (E * D)) := by omega
    exact this
  omega

/-- Theorem (Face Class mu=2, m=n-2: M_eff <= 8 universally over ALL rational (y_beta, y_gamma) in [0,1]^2): -/
theorem face_mu2_all_y_le_8 (D p E q : Int) (_hD : 0 < D) (_hp0 : 0 ≤ p) (_hpD : p ≤ D)
    (hE : 0 < E) (_hq0 : 0 ≤ q) (_hqE : q ≤ E) :
    let bf := faceMinimax 1 1 2 1 D p
    let bg := faceMinimax 2 2 3 2 D p
    let bh := faceMinimax 1 0 2 0 D p
    let bk := faceMinimax 2 0 3 0 D p
    let bp3 := min (D + 4 * p) (5 * D - 4 * p)
    lMinimax bf bk bg bh bp3 E q ≤ 8 * (E * D) := by
  intro bf bg bh bk bp3
  have hsum : bh + bk + bf + bg + bp3 ≤ 16 * D := by
    simp only [bf, bg, bh, bk, bp3, faceMinimax]
    omega
  have hl := lMinimax_le_half_sum bf bk bg bh bp3 E q
  have hmul : E * (bh + bk + bf + bg + bp3) ≤ E * (16 * D) :=
    Int.mul_le_mul_of_nonneg_left hsum (by omega)
  have heq : E * (16 * D) = 2 * (8 * (E * D)) := by
    rw [← Int.mul_assoc, Int.mul_comm E 16, Int.mul_assoc]
    have : (16 : Int) * (E * D) = 2 * (8 * (E * D)) := by omega
    exact this
  omega

/-- Theorem (Global Worst-Case Face Class mu=1, m=n-1: M_eff <= 9 universally over ALL rational (y_beta, y_gamma) in [0,1]^2): -/
theorem face_mu1_all_y_le_9 (D p E q : Int) (_hD : 0 < D) (_hp0 : 0 ≤ p) (_hpD : p ≤ D)
    (hE : 0 < E) (_hq0 : 0 ≤ q) (_hqE : q ≤ E) :
    let bf := faceMinimax 1 1 2 1 D p
    let bg := faceMinimax 2 2 3 2 D p
    let bh := faceMinimax 1 1 2 1 D p
    let bk := faceMinimax 2 1 3 1 D p
    let bp3 := min (D + 4 * p) (5 * D - 4 * p)
    lMinimax bf bk bg bh bp3 E q ≤ 9 * (E * D) := by
  intro bf bg bh bk bp3
  have hsum : bh + bk + bf + bg + bp3 ≤ 18 * D := by
    simp only [bf, bg, bh, bk, bp3, faceMinimax]
    omega
  have hl := lMinimax_le_half_sum bf bk bg bh bp3 E q
  have hmul : E * (bh + bk + bf + bg + bp3) ≤ E * (18 * D) :=
    Int.mul_le_mul_of_nonneg_left hsum (by omega)
  have heq : E * (18 * D) = 2 * (9 * (E * D)) := by
    rw [← Int.mul_assoc, Int.mul_comm E 18, Int.mul_assoc]
    have : (18 : Int) * (E * D) = 2 * (9 * (E * D)) := by omega
    exact this
  omega

/-- Theorem (Exact Attainment of Piecewise-Linear Minimax Bound of M_eff = 9 at (y_beta, y_gamma) = (6/11, 1/2)): -/
theorem face_mu1_attains_9 :
    let D : Int := 2
    let p : Int := 1
    let E : Int := 11
    let q : Int := 6
    let bf := faceMinimax 1 1 2 1 D p
    let bg := faceMinimax 2 2 3 2 D p
    let bh := faceMinimax 1 1 2 1 D p
    let bk := faceMinimax 2 1 3 1 D p
    let bp3 := min (D + 4 * p) (5 * D - 4 * p)
    lMinimax bf bk bg bh bp3 E q = 9 * (E * D) := by
  decide

/-- Theorem (Midpoint-Velocity Integral Bound):
    For every rational y = p / D in [0, 1/2], 4 * (p * (D - p)) <= D^2 (i.e. I(y) <= 1/4). -/
theorem midpoint_integral_le_quarter (D p : Int) (_hD : 0 < D) (_hp0 : 0 ≤ p) (hp : 2 * p ≤ D) :
    4 * (p * (D - p)) ≤ D * D := by
  have hsq : 0 ≤ (D - 2 * p) * (D - 2 * p) := Int.mul_nonneg (by omega) (by omega)
  have h1 : (D - 2 * p) * (D - 2 * p) = D * D - D * (2 * p) - (2 * p) * D + (2 * p) * (2 * p) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have ha1 : D * (2 * p) = 2 * (p * D) := by
    rw [← Int.mul_assoc, Int.mul_comm D 2, Int.mul_assoc, Int.mul_comm D p]
  have ha2 : (2 * p) * D = 2 * (p * D) := by
    rw [Int.mul_assoc]
  have ha3 : (2 * p) * (2 * p) = 4 * (p * p) := by
    calc (2 * p) * (2 * p)
        = 2 * (p * (2 * p)) := Int.mul_assoc 2 p (2 * p)
    _   = 2 * ((2 * p) * p) := by rw [Int.mul_comm p (2 * p)]
    _   = 2 * (2 * (p * p)) := by rw [Int.mul_assoc 2 p p]
    _   = (2 * 2) * (p * p) := (Int.mul_assoc 2 2 (p * p)).symm
    _   = 4 * (p * p) := rfl
  have h2 : 4 * (p * (D - p)) = 4 * (p * D) - 4 * (p * p) := by
    rw [Int.mul_sub, Int.mul_sub]
  omega

/-- Exact d-dimensional hypercube axial-gauge plaquette word length of a bit-prefix list: -/
def bitPrefixSum : List Nat → Nat
  | [] => 0
  | b :: bs => b + bitPrefixSum bs

/-- Theorem (Universal Upper Bound on d-Cube Axial-Gauge Edge Word Length): -/
theorem axial_word_length_le (bs : List Nat) (hbin : ∀ b ∈ bs, b ≤ 1) :
    bitPrefixSum bs ≤ bs.length := by
  induction bs with
  | nil => simp [bitPrefixSum]
  | cons b bs ih =>
    simp only [bitPrefixSum, List.length_cons]
    have hb : b ≤ 1 := hbin b (List.Mem.head bs)
    have hbs : ∀ x ∈ bs, x ≤ 1 := fun x hx => hbin x (List.Mem.tail b hx)
    have hih := ih hbs
    omega

/-- Theorem (Exact Opposite-Corner Attainment of d - 1 Plaquettes in All Dimensions d >= 2): -/
theorem axial_word_length_opp_corner (k : Nat) :
    bitPrefixSum (List.replicate k 1) = k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, bitPrefixSum, ih]
    omega

end LuscherFinsler
