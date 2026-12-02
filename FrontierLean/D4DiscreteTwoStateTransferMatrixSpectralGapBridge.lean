/-
  D4DiscreteTwoStateTransferMatrixSpectralGapBridge.lean
  Constructive Flagship Bridge #236 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 2x2 positive symmetric transfer matrix T = [[a, b], [b, a]] (a > b > 0):
  - Exact Perron-Frobenius ground eigenpair: T (1, 1) = (a + b) (1, 1),
  - Exact first-excited eigenpair: T (1, -1) = (a - b) (1, -1),
  - Exact n-step transfer-matrix diagonalization T^n (1, ±1) = (a ± b)^n (1, ±1) for ALL n : Nat,
  - Exact strict exponential spectral-gap dominance (a - b)^n < (a + b)^n for ALL n >= 1!
-/

namespace D4DiscreteTwoStateTransferMatrixSpectralGapBridge

def ipow (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => x * ipow x n

structure Vec2 where
  x : Int
  y : Int
  deriving DecidableEq

def applyT (a b : Int) (v : Vec2) : Vec2 :=
  ⟨a * v.x + b * v.y, b * v.x + a * v.y⟩

def iterT (a b : Int) : Nat → Vec2 → Vec2
  | 0, v => v
  | n + 1, v => applyT a b (iterT a b n v)

/-- Theorem 1: Exact Perron-Frobenius ground state and first-excited eigenpairs of T = [[a, b], [b, a]]. -/
theorem pf_two_state_eigenpairs (a b : Int) :
    (applyT a b ⟨1, 1⟩ = ⟨a + b, a + b⟩) ∧
    (applyT a b ⟨1, -1⟩ = ⟨a - b, -(a - b)⟩) := by
  simp only [applyT, Int.mul_one, Int.mul_neg]
  exact ⟨by rw [Int.add_comm b a], by have h1 : a + -b = a - b := by omega
                                      have h2 : b + -a = -(a - b) := by omega
                                      rw [h1, h2]⟩

/-- Theorem 2: Exact n-step Perron-Frobenius ground-mode scaling T^n (1, 1) = ((a+b)^n, (a+b)^n)! -/
theorem pf_ground_mode_power (a b : Int) (n : Nat) :
    iterT a b n ⟨1, 1⟩ = ⟨ipow (a + b) n, ipow (a + b) n⟩ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [iterT, ih, applyT, ipow]
    have h1 : a * ipow (a + b) k + b * ipow (a + b) k = (a + b) * ipow (a + b) k :=
      (Int.add_mul a b _).symm
    have h2 : b * ipow (a + b) k + a * ipow (a + b) k = (a + b) * ipow (a + b) k := by
      rw [Int.add_comm, h1]
    rw [h1, h2]

/-- Theorem 3: Exact n-step excited-mode scaling T^n (1, -1) = ((a-b)^n, -(a-b)^n)! -/
theorem pf_excited_mode_power (a b : Int) (n : Nat) :
    iterT a b n ⟨1, -1⟩ = ⟨ipow (a - b) n, -ipow (a - b) n⟩ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [iterT, ih, applyT, ipow]
    have h1 : a * ipow (a - b) k + b * -ipow (a - b) k = (a - b) * ipow (a - b) k := by
      rw [Int.mul_neg, Int.sub_mul]; omega
    have h2 : b * ipow (a - b) k + a * -ipow (a - b) k = -((a - b) * ipow (a - b) k) := by
      rw [Int.mul_neg, Int.sub_mul]; omega
    rw [h1, h2]

/-- Theorem 4: Exact strict exponential Perron-Frobenius spectral gap:
    for ALL a > b > 0 and ALL n >= 1, 0 < (a - b)^n < (a + b)^n! -/
theorem pf_strict_exponential_gap (a b : Int) (hb : 0 < b) (hab : b < a) (n : Nat) :
    0 < ipow (a - b) (n + 1) ∧ ipow (a - b) (n + 1) < ipow (a + b) (n + 1) := by
  induction n with
  | zero =>
    simp only [ipow, Int.mul_one]
    exact ⟨by omega, by omega⟩
  | succ k ih =>
    rcases ih with ⟨hpos, hlt⟩
    simp only [ipow] at hpos hlt ⊢
    have hp1 : 0 < (a - b) * ((a - b) * ipow (a - b) k) := Int.mul_pos (by omega) hpos
    have hstep1 : (a - b) * ((a - b) * ipow (a - b) k) < (a - b) * ((a + b) * ipow (a + b) k) := by
      have hd : 0 < (a - b) * ((a + b) * ipow (a + b) k - (a - b) * ipow (a - b) k) :=
        Int.mul_pos (by omega) (by omega)
      rw [Int.mul_sub] at hd; omega
    have hstep2 : (a - b) * ((a + b) * ipow (a + b) k) < (a + b) * ((a + b) * ipow (a + b) k) := by
      have hd : 0 < ((a + b) - (a - b)) * ((a + b) * ipow (a + b) k) :=
        Int.mul_pos (by omega) (by omega)
      rw [Int.sub_mul] at hd; omega
    exact ⟨hp1, by omega⟩

end D4DiscreteTwoStateTransferMatrixSpectralGapBridge
