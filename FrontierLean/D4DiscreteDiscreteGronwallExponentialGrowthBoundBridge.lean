/-
  D4DiscreteDiscreteGronwallExponentialGrowthBoundBridge.lean
  Constructive Flagship Bridge #288 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact Discrete Grönwall Lemma & Inductive Balaban RG Small-Field Invariance Trap:
  - Homogeneous Grönwall: x(n+1) <= C * x(n) (C >= 0) ==> x(n) <= C^n * x(0) ∀ n : Nat!
  - Affine Grönwall: x(n+1) <= r * x(n) + B (r >= 1) ==> (r - 1) x(n) + B <= r^n ((r - 1) x(0) + B)!
  - Inductive Balaban RG Contractive Trap: if D * x(n+1) <= r * x(n) + B with 0 <= r < D
    and initial small-field bound (D - r) * x(0) <= B, then (D - r) * x(n) <= B FOR ALL SCALES n : Nat!
-/

namespace D4DiscreteDiscreteGronwallExponentialGrowthBoundBridge

def ipow (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => x * ipow x n

/-- Theorem 1: Exact Homogeneous Discrete Grönwall Lemma:
    if C >= 0 and x(k + 1) <= C * x(k) for all k, then x(n) <= C^n * x(0) for ALL n : Nat! -/
theorem discrete_gronwall_homogeneous (C : Int) (hC : 0 ≤ C) (x : Nat → Int)
    (hstep : ∀ k, x (k + 1) ≤ C * x k) (n : Nat) :
    x n ≤ ipow C n * x 0 := by
  induction n with
  | zero => simp only [ipow, Int.one_mul]; omega
  | succ k ih =>
    have hs := hstep k
    have hm : C * x k ≤ C * (ipow C k * x 0) := by
      have hd : 0 ≤ C * (ipow C k * x 0 - x k) := Int.mul_nonneg hC (by omega)
      rw [Int.mul_sub] at hd; omega
    simp only [ipow, Int.mul_assoc]
    omega

/-- Theorem 2: Exact Affine Discrete Grönwall Lemma:
    if r >= 1 and x(k + 1) <= r * x(k) + B for all k, then
      (r - 1) * x(n) + B <= r^n * ((r - 1) * x(0) + B) for ALL n : Nat! -/
theorem discrete_gronwall_affine (r B : Int) (hr : 1 ≤ r) (x : Nat → Int)
    (hstep : ∀ k, x (k + 1) ≤ r * x k + B) (n : Nat) :
    (r - 1) * x n + B ≤ ipow r n * ((r - 1) * x 0 + B) := by
  induction n with
  | zero => simp only [ipow, Int.one_mul]; omega
  | succ k ih =>
    have hs := hstep k
    have h1 : (r - 1) * x (k + 1) + B ≤ r * ((r - 1) * x k + B) := by
      have hd : 0 ≤ (r - 1) * (r * x k + B - x (k + 1)) := Int.mul_nonneg (by omega) (by omega)
      simp only [Int.mul_sub, Int.mul_add] at hd
      rw [Int.mul_left_comm (r - 1) r (x k)] at hd
      simp only [Int.mul_add, Int.sub_mul, Int.one_mul] at hd ⊢
      omega
    have h2 : r * ((r - 1) * x k + B) ≤ r * (ipow r k * ((r - 1) * x 0 + B)) := by
      have hd : 0 ≤ r * (ipow r k * ((r - 1) * x 0 + B) - ((r - 1) * x k + B)) :=
        Int.mul_nonneg (by omega) (by omega)
      rw [Int.mul_sub] at hd; omega
    simp only [ipow, Int.mul_assoc]
    omega

/-- Theorem 3: Exact Inductive Balaban Multi-Scale RG Contractive Trap:
    if D > r >= 0, D * x(k + 1) <= r * x(k) + B for ALL k, and (D - r) * x(0) <= B,
    then (D - r) * x(n) <= B holds uniformly at EVERY RG scale n : Nat! -/
theorem balaban_rg_contractive_invariance_trap (D r B : Int)
    (hr : 0 ≤ r) (hDr : r < D) (x : Nat → Int)
    (hstep : ∀ k, D * x (k + 1) ≤ r * x k + B)
    (hinit : (D - r) * x 0 ≤ B) (n : Nat) :
    (D - r) * x n ≤ B := by
  induction n with
  | zero => exact hinit
  | succ k ih =>
    have hs := hstep k
    -- Multiply hs by (D - r) > 0: D * ((D - r) * x(k+1)) <= r * ((D - r) * x(k)) + (D - r) * B <= r * B + (D - r) * B = D * B!
    have h1 : (D - r) * (D * x (k + 1)) ≤ (D - r) * (r * x k + B) := by
      have hd : 0 ≤ (D - r) * (r * x k + B - D * x (k + 1)) := Int.mul_nonneg (by omega) (by omega)
      rw [Int.mul_sub] at hd; omega
    have h2 : r * ((D - r) * x k) ≤ r * B := by
      have hd : 0 ≤ r * (B - (D - r) * x k) := Int.mul_nonneg hr (by omega)
      rw [Int.mul_sub] at hd; omega
    have hcomm1 : (D - r) * (D * x (k + 1)) = D * ((D - r) * x (k + 1)) :=
      Int.mul_left_comm (D - r) D (x (k + 1))
    have hcomm2 : (D - r) * (r * x k + B) = r * ((D - r) * x k) + (D - r) * B := by
      rw [Int.mul_add, Int.mul_left_comm (D - r) r (x k)]
    have hDB : r * B + (D - r) * B = D * B := by
      rw [Int.sub_mul]; omega
    rw [hcomm1, hcomm2] at h1
    have hle : D * ((D - r) * x (k + 1)) ≤ D * B := by omega
    if hbad : B < (D - r) * x (k + 1) then
      have hpos : 0 < D * ((D - r) * x (k + 1) - B) := Int.mul_pos (by omega) (by omega)
      rw [Int.mul_sub] at hpos; omega
    else
      omega

end D4DiscreteDiscreteGronwallExponentialGrowthBoundBridge
