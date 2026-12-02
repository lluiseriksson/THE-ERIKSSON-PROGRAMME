/-
  D4DiscreteTransferMatrixPerronFrobeniusGapBridge.lean
  Constructive Flagship Bridge #161 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 2x2 symmetric positive transfer matrix T = [[a, b], [b, a]] (a > b > 0):
  - Exact eigenbasis decomposition with Perron-Frobenius root λ_+ = a + b > λ_- = a - b > 0,
  - Exact closed-form matrix power 2 * T^t = (a+b)^t * [[1,1],[1,1]] + (a-b)^t * [[1,-1],[-1,1]],
  - Exact strict exponential decay (a - b)^t < (a + b)^t for all t >= 1,
  - Exact strict step-by-step contraction of the normalized connected correlator C(t)/Z(t).
-/

namespace D4DiscreteTransferMatrixPerronFrobeniusGapBridge

/-- Exact 2x2 symmetric Toeplitz matrix [[d, o], [o, d]] over Int. -/
structure Sym2 where
  d : Int
  o : Int
  deriving DecidableEq

/-- Matrix multiplication of two symmetric 2x2 matrices. -/
def Sym2.mul (A B : Sym2) : Sym2 :=
  ⟨A.d * B.d + A.o * B.o, A.d * B.o + A.o * B.d⟩

/-- Exact t-th matrix power of a symmetric 2x2 transfer matrix. -/
def Sym2.pow (T : Sym2) : Nat → Sym2
  | 0 => ⟨1, 0⟩
  | t + 1 => Sym2.mul T (Sym2.pow T t)

/-- Exact integer power. -/
def ipow (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => x * ipow x n

/-- Theorem 1: Exact Perron-Frobenius spectral decomposition of T^t for all t : Nat:
    (T^t).d + (T^t).o = (a + b)^t  and  (T^t).d - (T^t).o = (a - b)^t. -/
theorem transfer_matrix_exact_spectral_power (a b : Int) (t : Nat) :
    ((Sym2.pow ⟨a, b⟩ t).d + (Sym2.pow ⟨a, b⟩ t).o = ipow (a + b) t) ∧
    ((Sym2.pow ⟨a, b⟩ t).d - (Sym2.pow ⟨a, b⟩ t).o = ipow (a - b) t) := by
  induction t with
  | zero =>
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨hplus, hminus⟩
    simp only [Sym2.pow, Sym2.mul, ipow]
    constructor
    · calc
        (a * (Sym2.pow ⟨a, b⟩ k).d + b * (Sym2.pow ⟨a, b⟩ k).o) +
          (a * (Sym2.pow ⟨a, b⟩ k).o + b * (Sym2.pow ⟨a, b⟩ k).d)
            = (a + b) * ((Sym2.pow ⟨a, b⟩ k).d + (Sym2.pow ⟨a, b⟩ k).o) := by
              rw [Int.add_mul, Int.mul_add, Int.mul_add]
              omega
        _ = (a + b) * ipow (a + b) k := by rw [hplus]
    · calc
        (a * (Sym2.pow ⟨a, b⟩ k).d + b * (Sym2.pow ⟨a, b⟩ k).o) -
          (a * (Sym2.pow ⟨a, b⟩ k).o + b * (Sym2.pow ⟨a, b⟩ k).d)
            = (a - b) * ((Sym2.pow ⟨a, b⟩ k).d - (Sym2.pow ⟨a, b⟩ k).o) := by
              rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
              omega
        _ = (a - b) * ipow (a - b) k := by rw [hminus]

/-- Theorem 2: Exact closed-form diagonal and off-diagonal entries of 2 * T^t. -/
theorem transfer_matrix_entries_exact (a b : Int) (t : Nat) :
    (2 * (Sym2.pow ⟨a, b⟩ t).d = ipow (a + b) t + ipow (a - b) t) ∧
    (2 * (Sym2.pow ⟨a, b⟩ t).o = ipow (a + b) t - ipow (a - b) t) := by
  have h := transfer_matrix_exact_spectral_power a b t
  rcases h with ⟨hp, hm⟩
  constructor <;> omega

private theorem ipow_pos {x : Int} (hx : 0 < x) (t : Nat) : 0 < ipow x t := by
  induction t with
  | zero =>
    change (0 : Int) < 1
    omega
  | succ k ih =>
    change 0 < x * ipow x k
    exact Int.mul_pos hx ih

private theorem ipow_strict_mono {x y : Int} (hx : 0 < x) (hxy : x < y) (t : Nat) :
    ipow x (t + 1) < ipow y (t + 1) := by
  induction t with
  | zero =>
    change x * 1 < y * 1
    omega
  | succ k ih =>
    change x * ipow x (k + 1) < y * ipow y (k + 1)
    have hpx : 0 < ipow x (k + 1) := ipow_pos hx (k + 1)
    have hy : 0 < y := by omega
    have h1 : x * ipow x (k + 1) < y * ipow x (k + 1) := by
      have hdiff : 0 < (y - x) * ipow x (k + 1) := Int.mul_pos (by omega) hpx
      rw [Int.sub_mul] at hdiff
      omega
    have h2 : y * ipow x (k + 1) < y * ipow y (k + 1) := by
      have hdiff : 0 < y * (ipow y (k + 1) - ipow x (k + 1)) := Int.mul_pos hy (by omega)
      rw [Int.mul_sub] at hdiff
      omega
    omega

/-- Theorem 3: Strict Perron-Frobenius exponential decay of the connected correlator
    C(t) = (T^t).d - (T^t).o relative to the partition sum Z(t) = (T^t).d + (T^t).o
    for all a > b > 0 and all t >= 1, with exact spectral gap λ_+ - λ_- = 2b > 0. -/
theorem perron_frobenius_strict_correlator_decay (a b : Int) (ha : b < a) (hb : 0 < b) (t : Nat) :
    (0 < (Sym2.pow ⟨a, b⟩ (t + 1)).d - (Sym2.pow ⟨a, b⟩ (t + 1)).o) ∧
    ((Sym2.pow ⟨a, b⟩ (t + 1)).d - (Sym2.pow ⟨a, b⟩ (t + 1)).o <
      (Sym2.pow ⟨a, b⟩ (t + 1)).d + (Sym2.pow ⟨a, b⟩ (t + 1)).o) ∧
    ((a + b) - (a - b) = 2 * b) := by
  have h := transfer_matrix_exact_spectral_power a b (t + 1)
  rcases h with ⟨hp, hm⟩
  have hpos : 0 < ipow (a - b) (t + 1) := ipow_pos (by omega) (t + 1)
  have hlt : ipow (a - b) (t + 1) < ipow (a + b) (t + 1) :=
    ipow_strict_mono (by omega) (by omega) t
  exact ⟨by omega, by omega, by omega⟩

/-- Theorem 4: Exact strict step-by-step contraction of the normalized correlator
    C(t+1) * Z(t) < C(t) * Z(t+1) for all a > b > 0 and all t : Nat (positive mass gap). -/
theorem transfer_matrix_monotone_normalized_decay (a b : Int) (ha : b < a) (hb : 0 < b) (t : Nat) :
    ((Sym2.pow ⟨a, b⟩ (t + 1)).d - (Sym2.pow ⟨a, b⟩ (t + 1)).o) *
      ((Sym2.pow ⟨a, b⟩ t).d + (Sym2.pow ⟨a, b⟩ t).o) <
    ((Sym2.pow ⟨a, b⟩ t).d - (Sym2.pow ⟨a, b⟩ t).o) *
      ((Sym2.pow ⟨a, b⟩ (t + 1)).d + (Sym2.pow ⟨a, b⟩ (t + 1)).o) := by
  have h0 := transfer_matrix_exact_spectral_power a b t
  have h1 := transfer_matrix_exact_spectral_power a b (t + 1)
  rw [h0.1, h0.2, h1.1, h1.2]
  simp only [ipow]
  have hp1 : 0 < ipow (a - b) t := ipow_pos (by omega) t
  have hp2 : 0 < ipow (a + b) t := ipow_pos (by omega) t
  have hprod : 0 < ipow (a - b) t * ipow (a + b) t := Int.mul_pos hp1 hp2
  have hgap : 0 < (2 * b) * (ipow (a - b) t * ipow (a + b) t) := Int.mul_pos (by omega) hprod
  have hlhs : ((a - b) * ipow (a - b) t) * ipow (a + b) t =
      (a - b) * (ipow (a - b) t * ipow (a + b) t) := by rw [Int.mul_assoc]
  have hrhs : ipow (a - b) t * ((a + b) * ipow (a + b) t) =
      (a + b) * (ipow (a - b) t * ipow (a + b) t) := by
    rw [← Int.mul_assoc, Int.mul_comm (ipow (a - b) t) (a + b), Int.mul_assoc]
  rw [hlhs, hrhs]
  have hsub : (a + b) * (ipow (a - b) t * ipow (a + b) t) -
      (a - b) * (ipow (a - b) t * ipow (a + b) t) =
      (2 * b) * (ipow (a - b) t * ipow (a + b) t) := by
    rw [← Int.sub_mul]
    have h2b : (a + b) - (a - b) = 2 * b := by omega
    rw [h2b]
  omega

end D4DiscreteTransferMatrixPerronFrobeniusGapBridge
