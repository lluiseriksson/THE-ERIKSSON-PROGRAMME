/-!
  M4Paper34.SpectralBarriers
  Pure-Init formalization of the algebraic cores of Theorems 3 and 4:
  - exact Bessel Riccati super-solution identity r_j' - f_j' < 0 for all j >= 1, b >= 0
  - exact small-beta initial slope comparison 1/(2j) < 1/(j - 1/2)
  - exact odd-number sum sum_{j=1}^k (2j - 1) = k^2
  - exact SU(2) heat-kernel Casimir lower bound 3j <= j(j+2) and majorant (j+1)^4 <= 16*6^(j-1)
  - exact SU(N) center-flux Taylor remainder inequality and trichotomy
  - exact U(1) / U(N) winding-1 barrier arithmetic checks
-/

namespace M4Paper34.SpectralBarriers

/-- Cleared-denominator Bessel Riccati super-solution numerator identity:
    with jm = 2j - 1 and d = 2b + jm = 2*(b + j - 1/2),
    d^2 - 2*jm*d - 4*b^2 - 2*jm = -(4*j^2 - 1). -/
theorem bessel_riccati_supersolution (j b : Int) :
    let jm := 2 * j - 1
    let d := 2 * b + jm
    d * d - 2 * jm * d - 4 * b * b - 2 * jm = -(4 * j * j - 1) := by
  intro jm d
  have h4 : (2 : Int) * 2 = 4 := by decide
  have hd : d * d = 4 * b * b + 4 * b * jm + jm * jm := by
    show (2 * b + jm) * (2 * b + jm) = 4 * b * b + 4 * b * jm + jm * jm
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have h1 : (2 * b) * (2 * b) = 4 * b * b := by
      rw [Int.mul_assoc 2 b (2 * b), ← Int.mul_assoc b 2 b, Int.mul_comm b 2,
          Int.mul_assoc 2 b b, ← Int.mul_assoc 2 2 (b * b), h4, ← Int.mul_assoc]
    have h2 : (2 * b) * jm + jm * (2 * b) = 4 * b * jm := by
      rw [Int.mul_comm jm (2 * b), ← Int.two_mul, ← Int.mul_assoc, ← Int.mul_assoc, h4]
    omega
  have h2jmd : 2 * jm * d = 4 * b * jm + 2 * jm * jm := by
    show 2 * jm * (2 * b + jm) = 4 * b * jm + 2 * jm * jm
    rw [Int.mul_add]
    have h1 : 2 * jm * (2 * b) = 4 * b * jm := by
      rw [Int.mul_comm (2 * jm) (2 * b), Int.mul_assoc 2 b (2 * jm),
          ← Int.mul_assoc b 2 jm, Int.mul_comm b 2, Int.mul_assoc 2 b jm,
          ← Int.mul_assoc 2 2 (b * jm), h4, ← Int.mul_assoc]
    omega
  have hjm : jm * jm + 2 * jm = 4 * j * j - 1 := by
    show (2 * j - 1) * (2 * j - 1) + 2 * (2 * j - 1) = 4 * j * j - 1
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h1 : (2 * j) * (2 * j) = 4 * j * j := by
      rw [Int.mul_assoc 2 j (2 * j), ← Int.mul_assoc j 2 j, Int.mul_comm j 2,
          Int.mul_assoc 2 j j, ← Int.mul_assoc 2 2 (j * j), h4, ← Int.mul_assoc]
    have h2 : 2 * (2 * j - 1) = 2 * j + 2 * j - 2 := by
      rw [Int.mul_sub, Int.two_mul, Int.mul_one]
    rw [h1, h2]
    omega
  rw [hd, h2jmd]
  have h2jm : 2 * jm * jm = jm * jm + jm * jm := by
    rw [Int.mul_assoc, Int.two_mul]
  have hred : 4 * b * b + 4 * b * jm + jm * jm - (4 * b * jm + 2 * jm * jm) - 4 * b * b - 2 * jm
      = -(jm * jm + 2 * jm) := by
    rw [h2jm]
    omega
  rw [hred, hjm]

/-- Strict negativity of the Riccati super-solution numerator for every integer j >= 1. -/
theorem bessel_riccati_strictly_neg (j : Nat) (hj : 1 ≤ j) : 0 < 4 * j * j - 1 := by
  have h1 : 1 ≤ j * j := Nat.mul_le_mul hj hj
  have h2 : 4 ≤ 4 * j * j := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 4 h1
  omega

/-- Initial slope comparison at b -> 0+: 1/(2j) < 1/(j - 1/2), i.e. 2j - 1 < 4j for all j >= 1. -/
theorem bessel_initial_slope (j : Nat) (hj : 1 ≤ j) : 2 * j - 1 < 4 * j := by omega

/-- Sum of the first k odd positive integers: 1 + 3 + ... + (2k - 1). -/
def sumOdd : Nat → Nat
  | 0 => 0
  | k + 1 => sumOdd k + (2 * k + 1)

/-- Exact identity sumOdd k = k^2 for all k : Nat. -/
theorem sumOdd_eq_sq : ∀ k : Nat, sumOdd k = k * k
  | 0 => rfl
  | k + 1 => by
    simp only [sumOdd]
    rw [sumOdd_eq_sq k, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega

/-- Denominator monotonicity for the Bessel product: for 1 <= j <= k, b + j <= b + k. -/
theorem bessel_denom_monotone (b j k : Nat) (hjk : j ≤ k) : b + j ≤ b + k :=
  Nat.add_le_add_left hjk b

/-- SU(2) heat-kernel Casimir linear lower bound: 3j <= j(j+2) for all j >= 1. -/
theorem su2_casimir_ge_3j (j : Nat) (hj : 1 ≤ j) : 3 * j ≤ j * (j + 2) := by
  have h : 3 ≤ j + 2 := by omega
  calc 3 * j = j * 3 := Nat.mul_comm 3 j
    _ ≤ j * (j + 2) := Nat.mul_le_mul_left j h

/-- Elementary cubic-plus-quartic step for (j+2)^4 <= 6 * (j+1)^4 whenever j >= 2. -/
theorem pow4_growth_le_6 (j : Nat) (hj : 2 ≤ j) :
    (j + 2) * (j + 2) * (j + 2) * (j + 2) ≤ 6 * ((j + 1) * (j + 1) * (j + 1) * (j + 1)) := by
  have hsq : (j + 2) * (j + 2) ≤ 2 * ((j + 1) * (j + 1)) := by
    have hL : (j + 2) * (j + 2) = j * j + 4 * j + 4 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have h2j : j * 2 + 2 * j = 4 * j := by
        rw [Nat.mul_comm j 2, ← Nat.two_mul, ← Nat.mul_assoc]
      omega
    have hR : 2 * ((j + 1) * (j + 1)) = j * j + j * j + 4 * j + 2 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_add]
      omega
    have hjj : 4 ≤ j * j := Nat.mul_le_mul hj hj
    omega
  have hmul : ((j + 2) * (j + 2)) * ((j + 2) * (j + 2)) ≤
      (2 * ((j + 1) * (j + 1))) * (2 * ((j + 1) * (j + 1))) := Nat.mul_le_mul hsq hsq
  have hL : (j + 2) * (j + 2) * (j + 2) * (j + 2) = ((j + 2) * (j + 2)) * ((j + 2) * (j + 2)) := by
    rw [Nat.mul_assoc ((j + 2) * (j + 2))]
  have hR : (2 * ((j + 1) * (j + 1))) * (2 * ((j + 1) * (j + 1))) =
      4 * ((j + 1) * (j + 1) * (j + 1) * (j + 1)) := by
    let u := (j + 1) * (j + 1)
    show (2 * u) * (2 * u) = 4 * ((j + 1) * (j + 1) * (j + 1) * (j + 1))
    have h1 : (2 * u) * (2 * u) = 4 * (u * u) := by
      rw [Nat.mul_assoc 2 u (2 * u), ← Nat.mul_assoc u 2 u, Nat.mul_comm u 2,
          Nat.mul_assoc 2 u u, ← Nat.mul_assoc 2 2 (u * u)]
    rw [h1]
    show 4 * (((j + 1) * (j + 1)) * ((j + 1) * (j + 1))) =
        4 * ((j + 1) * (j + 1) * (j + 1) * (j + 1))
    rw [Nat.mul_assoc ((j + 1) * (j + 1))]
  rw [hL]
  refine Nat.le_trans hmul ?_
  rw [hR]
  exact Nat.mul_le_mul_right _ (by decide : 4 ≤ 6)

/-- All-j majorant for SU(2) heat-kernel convergence: (j+1)^4 <= 16 * 6^(j-1) for all j >= 1. -/
theorem su2_majorant_all_j : ∀ j : Nat, 1 ≤ j →
    (j + 1) * (j + 1) * (j + 1) * (j + 1) ≤ 16 * (6 ^ (j - 1))
  | 0, h => by omega
  | 1, _ => by decide
  | 2, _ => by decide
  | n + 3, _ => by
    have ih := su2_majorant_all_j (n + 2) (by omega)
    have hstep := pow4_growth_le_6 (n + 2) (by omega)
    calc (n + 3 + 1) * (n + 3 + 1) * (n + 3 + 1) * (n + 3 + 1)
        = (n + 2 + 2) * (n + 2 + 2) * (n + 2 + 2) * (n + 2 + 2) := rfl
      _ ≤ 6 * ((n + 2 + 1) * (n + 2 + 1) * (n + 2 + 1) * (n + 2 + 1)) := hstep
      _ ≤ 6 * (16 * 6 ^ (n + 2 - 1)) := Nat.mul_le_mul_left 6 ih
      _ = 16 * 6 ^ (n + 3 - 1) := by
            have he : n + 3 - 1 = (n + 2 - 1) + 1 := by omega
            rw [he, Nat.pow_succ]
            rw [← Nat.mul_assoc 6 16, Nat.mul_comm 6 16, Nat.mul_assoc 16 6, Nat.mul_comm 6 _]

/-- U(1) Wilson majorant constant for s >= 1: 2 * 8 = 16 and 16 + 16 = 32. -/
theorem u1_wilson_majorant_consts : 2 * 8 = 16 ∧ 16 + 16 = 32 := by decide

/-- U(1) Wilson combined threshold constant: 32 * 576 = 18432. -/
theorem u1_wilson_threshold : 32 * 576 = 18432 := by decide

/-- U(1) HK combined threshold constant: 16 * 576 = 9216. -/
theorem u1_hk_threshold : 16 * 576 = 9216 := by decide

/-- SU(2) HK combined threshold constant: 48 * 1 * 4 * (3 + 3/2) = 864 and 32 * 864 = 27648. -/
theorem su2_hk_threshold : 48 * 4 * 9 / 2 = 864 ∧ 32 * 864 = 27648 := by decide

/-- Exact rational-scaled SU(N) center-flux Taylor remainder inequality (denominator 24*q^2):
    for any rational delta = d/q with d^2 <= 2*q^2 and d*s <= c*q (i.e. delta*s <= c),
    6*c*q^2 + c*d^2 + 4*d*s*q <= 12*c*q^2, equivalently c/2 - c*delta^2/24 - delta*s/6 >= c/4. -/
theorem sun_taylor_remainder_scaled (c s d q : Nat)
    (h1 : d * d ≤ 2 * (q * q)) (h2 : d * s ≤ c * q) :
    6 * (c * (q * q)) + c * (d * d) + 4 * ((d * s) * q) ≤ 12 * (c * (q * q)) := by
  have hc1 : c * (d * d) ≤ 2 * (c * (q * q)) := by
    calc c * (d * d) ≤ c * (2 * (q * q)) := Nat.mul_le_mul_left c h1
      _ = 2 * (c * (q * q)) := Nat.mul_left_comm c 2 (q * q)
  have hc2 : 4 * ((d * s) * q) ≤ 4 * (c * (q * q)) := by
    have hs : (d * s) * q ≤ (c * q) * q := Nat.mul_le_mul_right q h2
    rw [Nat.mul_assoc c q q] at hs
    exact Nat.mul_le_mul_left 4 hs
  omega

/-- All-L lower bound on M = L^2 - 1: for every L >= 4, M >= 15 (hence M >= 5 for Lemma 5.1). -/
theorem u1_M_ge_15_of_L_ge_4 (L : Nat) (hL : 4 ≤ L) : 15 ≤ L * L - 1 := by
  have h : 16 ≤ L * L := Nat.mul_le_mul hL hL
  omega

/-- Cleared-denominator AM-GM square bound: (X + 1)^2 <= 2*X^2 + 2 for all X : Nat. -/
theorem amgm_sqrt_ceil_sq (x : Nat) : (x + 1) * (x + 1) ≤ 2 * (x * x) + 2 := by
  have hL : (x + 1) * (x + 1) = x * x + 2 * x + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.two_mul]
    omega
  have hsq : (0 : Int) ≤ ((x : Int) - 1) * ((x : Int) - 1) := by
    cases Int.le_total 0 ((x : Int) - 1) with
    | inl hp => exact Int.mul_nonneg hp hp
    | inr hn =>
      have hneg : 0 ≤ -((x : Int) - 1) := Int.neg_nonneg_of_nonpos hn
      have hm := Int.mul_nonneg hneg hneg
      rw [Int.neg_mul_neg] at hm
      exact hm
  have h2x : 2 * x ≤ x * x + 1 := by
    have hI : (2 * (x : Int)) ≤ (x : Int) * (x : Int) + 1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at hsq
      omega
    exact_mod_cast hI
  omega

/-- SU(2) heat-kernel squared-dimension majorant: (j+1)^2 <= 4 * 3^(j-1) for all j >= 1. -/
theorem su2_dim_sq_majorant : ∀ j : Nat, 1 ≤ j → (j + 1) * (j + 1) ≤ 4 * (3 ^ (j - 1))
  | 0, h => by omega
  | 1, _ => by decide
  | 2, _ => by decide
  | n + 3, _ => by
    have ih := su2_dim_sq_majorant (n + 2) (by omega)
    have hstep : (n + 2 + 2) * (n + 2 + 2) ≤ 3 * ((n + 2 + 1) * (n + 2 + 1)) := by
      have hL : (n + 4) * (n + 4) = n * n + 8 * n + 16 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      have hR : 3 * ((n + 3) * (n + 3)) = 3 * (n * n) + 18 * n + 27 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      show (n + 4) * (n + 4) ≤ 3 * ((n + 3) * (n + 3))
      rw [hL, hR]
      omega
    calc (n + 3 + 1) * (n + 3 + 1)
        = (n + 2 + 2) * (n + 2 + 2) := rfl
      _ ≤ 3 * ((n + 2 + 1) * (n + 2 + 1)) := hstep
      _ ≤ 3 * (4 * 3 ^ (n + 2 - 1)) := Nat.mul_le_mul_left 3 ih
      _ = 4 * 3 ^ (n + 3 - 1) := by
            have he : n + 3 - 1 = (n + 2 - 1) + 1 := by omega
            rw [he, Nat.pow_succ, ← Nat.mul_assoc 3 4, Nat.mul_comm 3 4,
                Nat.mul_assoc 4 3, Nat.mul_comm 3 _]

end M4Paper34.SpectralBarriers
