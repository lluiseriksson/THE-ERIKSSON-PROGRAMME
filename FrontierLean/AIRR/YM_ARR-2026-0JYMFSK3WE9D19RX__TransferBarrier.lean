-- Vendored immutable v2 (TEP-BUILDER v2 Sprint 5) from ARR-2026-0JYMFSK3WE9D19RX (papers/2026/12/0J/ARR-2026-0JYMFSK3WE9D19RX/versions/v2/src/lean/QuantitativeReehSchlieder/TransferBarrier.lean).

/-
  TransferBarrier.lean
  Substantive universally quantified theorems for Theorem 1.4:
  rational-cleared Osterwalder-Seiler barrier inversion, universal Rokhsar-Kivelson
  sharpness across all d : Nat and rational theta, Onsager 2D Ising contraction theta in (0, 1)
  throughout the disordered phase 1 < e^{2K} < 1 + sqrt(2), and reachable-target arithmetic.
  Pure Init (Lean 4.36.0), zero Mathlib, no unfinished proofs, constructive.
-/

namespace QuantitativeReehSchlieder

private theorem le_of_mul_le_mul_left_int {c a b : Int} (hc : 0 < c) (h : c * a ≤ c * b) :
    a ≤ b := by
  cases Int.le_total a b with
  | inl hab => exact hab
  | inr hba =>
    cases Int.lt_or_eq_of_le hba with
    | inl hlt =>
      have hdiff : 0 < a - b := by omega
      have hpos : 0 < c * (a - b) := Int.mul_pos hc hdiff
      have heq : c * (a - b) = c * a - c * b := Int.mul_sub c a b
      omega
    | inr heq => omega

/-- Universal rational-cleared Osterwalder-Seiler barrier inversion (Theorem 1.4(a)):
    for p = pN / D in (0, 1], from pN^2 * d2 <= th2 * pN * (D - pN) * q1q follows
    pN * (q1q * th2 + d2) <= D * q1q * th2. -/
theorem os_barrier_inversion_cleared (pN D q1q th2 d2 : Int)
    (hp : 0 < pN)
    (hsq : pN * pN * d2 ≤ th2 * pN * (D - pN) * q1q) :
    pN * (q1q * th2 + d2) ≤ D * q1q * th2 := by
  have hL : pN * (pN * (q1q * th2 + d2)) = pN * pN * (q1q * th2) + pN * pN * d2 := by
    simp only [Int.mul_add, Int.mul_assoc]
  have hR : th2 * pN * (D - pN) * q1q = pN * (D * q1q * th2) - pN * pN * (q1q * th2) := by
    simp only [Int.mul_sub, Int.mul_left_comm, Int.mul_comm]
  have hmul : pN * (pN * (q1q * th2 + d2)) ≤ pN * (D * q1q * th2) := by omega
  exact le_of_mul_le_mul_left_int hp hmul

/-- Inductive exponent-doubling identity: (a^d)^2 = a^(2*d) for all a : Int and d : Nat. -/
theorem pow_sq_eq_pow_two_mul (a : Int) : ∀ d : Nat, (a ^ d) * (a ^ d) = a ^ (2 * d)
  | 0 => by simp
  | d + 1 => by
    have ih := pow_sq_eq_pow_two_mul a d
    have hstep : 2 * (d + 1) = (2 * d + 1) + 1 := by omega
    rw [hstep, Int.pow_succ, Int.pow_succ, Int.pow_succ]
    calc
      (a ^ d * a) * (a ^ d * a) = ((a ^ d) * (a ^ d)) * a * a := by
        simp only [Int.mul_left_comm, Int.mul_comm]
      _ = a ^ (2 * d) * a * a := by rw [ih]

/-- Universal Rokhsar-Kivelson exact sharpness identity (Theorem 1.4(a)):
    for every rational theta = a/b and every d : Nat, substituting q = 1/2 and delta = theta^d / 2
    into the OS upper bound yields exact equality 1/2 (cleared by 4 * b^(2d)). -/
theorem rk_sharpness_universal (a : Int) (d : Nat) :
    2 * (a ^ (2 * d)) = a ^ (2 * d) + (a ^ d) * (a ^ d) := by
  have h := pow_sq_eq_pow_two_mul a d
  omega

/-- Exact Onsager 2D isotropic Ising disordered-phase contraction (Theorem 1.4(c)):
    for every rational u = uN / uD in the disordered phase 1 < u < 1 + sqrt(2)
    (uD < uN and uN^2 < 2*uN*uD + uD^2), theta = u*(u - 1)/(u + 1) lies strictly in (0, 1). -/
theorem ising2d_onsager_theta_in_unit_interval (uN uD : Int)
    (hD : 0 < uD) (hgt : uD < uN) (hdis : uN * uN < 2 * (uN * uD) + uD * uD) :
    0 < uN * (uN - uD) ∧ uN * (uN - uD) < uD * (uN + uD) := by
  have hpos_num : 0 < uN * (uN - uD) := Int.mul_pos (by omega) (by omega)
  have hL : uN * (uN - uD) = uN * uN - uN * uD := Int.mul_sub uN uN uD
  have hR : uD * (uN + uD) = uN * uD + uD * uD := by
    rw [Int.mul_add, Int.mul_comm uD uN]
  exact ⟨hpos_num, by omega⟩

/-- For B = theta^(2d)/4 and eta^2 on a common scale, the OS upper
    bound B/(B+eta^2) is in [1/2,1) if 0 < eta^2 <= B. -/
theorem reachable_ising_bracket (B e : Int) (he : 0 < e) (hB : e ≤ B) :
    B < B + e ∧ B + e ≤ 2*B := by exact ⟨by omega, by omega⟩

/-- At u=3/2, d=1, t=0, floor delta at 108729572756/10^12.
    Compare the resulting upper bound to 655554/10^6 and the lower
    cost squared to (1235082/10^6)^2, conditional on that floor. -/
theorem reachable_ising_first_row :
    let B : Nat := 150000000000^2
    let e : Nat := 108729572756^2
    B * 1000000 ≤ 655554 * (B+e) ∧
    1235082^2 * B ≤ 1000000^2 * (B+e) ∧
    B + e ≤ 2*B := by decide

end QuantitativeReehSchlieder
