/-
  D4DiscreteIsingTransferMatrixTracePartitionBridge.lean
  Constructive Flagship Bridge #258 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 1D Periodic Ising Transfer-Matrix Diagonalization & Partition Function Z_N = Tr(T^N):
  - Transfer matrix T = [[a, b], [b, a]],
  - Exact closed-form n-th power T^n (cleared factor 2):
      2 * (T^n)_{00} = (a + b)^n + (a - b)^n   AND   2 * (T^n)_{01} = (a + b)^n - (a - b)^n!
  - Exact periodic 1D Ising partition function Tr(T^n) = (a + b)^n + (a - b)^n for ALL n : Nat!
  - Exact spin-spin correlation numerator (T^n)_{00} - (T^n)_{01} = (a - b)^n for ALL n : Nat!
  - Exact strict thermodynamic dominance (a + b)^n < Tr(T^n) < 2 * (a + b)^n for a > b > 0, n >= 1!
-/

namespace D4DiscreteIsingTransferMatrixTracePartitionBridge

def ipow (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => x * ipow x n

/-- Symmetric 2x2 transfer matrix [[d, o], [o, d]]. -/
structure Sym2 where
  d : Int
  o : Int
  deriving DecidableEq

def Sym2.mul (x y : Sym2) : Sym2 :=
  ⟨x.d * y.d + x.o * y.o, x.d * y.o + x.o * y.d⟩

def Sym2.pow (T : Sym2) : Nat → Sym2
  | 0 => ⟨1, 0⟩
  | n + 1 => Sym2.mul T (Sym2.pow T n)

def Sym2.tr (x : Sym2) : Int := x.d + x.d

/-- Theorem 1: Exact closed-form n-th power of T = [[a, b], [b, a]] for ALL n : Nat:
    2 * (T^n).d = (a + b)^n + (a - b)^n   AND   2 * (T^n).o = (a + b)^n - (a - b)^n! -/
theorem ising_transfer_matrix_power_closed_form (a b : Int) (n : Nat) :
    (2 * (Sym2.pow ⟨a, b⟩ n).d = ipow (a + b) n + ipow (a - b) n) ∧
    (2 * (Sym2.pow ⟨a, b⟩ n).o = ipow (a + b) n - ipow (a - b) n) := by
  induction n with
  | zero =>
    simp only [Sym2.pow, ipow]
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨hd, ho⟩
    simp only [Sym2.pow, Sym2.mul, ipow]
    have hda : 2 * (a * (Sym2.pow ⟨a, b⟩ k).d) = a * (2 * (Sym2.pow ⟨a, b⟩ k).d) :=
      Int.mul_left_comm 2 a _
    have hdb : 2 * (b * (Sym2.pow ⟨a, b⟩ k).d) = b * (2 * (Sym2.pow ⟨a, b⟩ k).d) :=
      Int.mul_left_comm 2 b _
    have hoa : 2 * (a * (Sym2.pow ⟨a, b⟩ k).o) = a * (2 * (Sym2.pow ⟨a, b⟩ k).o) :=
      Int.mul_left_comm 2 a _
    have hob : 2 * (b * (Sym2.pow ⟨a, b⟩ k).o) = b * (2 * (Sym2.pow ⟨a, b⟩ k).o) :=
      Int.mul_left_comm 2 b _
    constructor
    · rw [Int.mul_add, hda, hob, hd, ho]
      simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
      omega
    · rw [Int.mul_add, hoa, hdb, hd, ho]
      simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
      omega

/-- Theorem 2: Exact 1D Periodic Ising Partition Function Z_n = Tr(T^n) = (a + b)^n + (a - b)^n
    for ALL a, b ∈ Z and ALL ring sizes n : Nat! -/
theorem ising_1d_partition_function_exact (a b : Int) (n : Nat) :
    Sym2.tr (Sym2.pow ⟨a, b⟩ n) = ipow (a + b) n + ipow (a - b) n := by
  have h := (ising_transfer_matrix_power_closed_form a b n).1
  simp only [Sym2.tr]
  omega

/-- Theorem 3: Exact 1D Ising connected spin-spin numerator (T^n)_{00} - (T^n)_{01} = (a - b)^n
    for ALL n : Nat! -/
theorem ising_1d_correlation_numerator_exact (a b : Int) (n : Nat) :
    (Sym2.pow ⟨a, b⟩ n).d - (Sym2.pow ⟨a, b⟩ n).o = ipow (a - b) n := by
  have ⟨hd, ho⟩ := ising_transfer_matrix_power_closed_form a b n
  omega

/-- Theorem 4: Exact thermodynamic partition-function two-sided bracket:
    for ALL a > b > 0 and ALL n >= 1, (a + b)^n < Z_n < 2 * (a + b)^n! -/
theorem ising_1d_partition_thermodynamic_bracket (a b : Int) (hb : 0 < b) (hab : b < a) (n : Nat) :
    ipow (a + b) (n + 1) < Sym2.tr (Sym2.pow ⟨a, b⟩ (n + 1)) ∧
    Sym2.tr (Sym2.pow ⟨a, b⟩ (n + 1)) < 2 * ipow (a + b) (n + 1) := by
  rw [ising_1d_partition_function_exact]
  have hgap : 0 < ipow (a - b) (n + 1) ∧ ipow (a - b) (n + 1) < ipow (a + b) (n + 1) := by
    induction n with
    | zero => simp only [ipow, Int.mul_one]; exact ⟨by omega, by omega⟩
    | succ k ih =>
      rcases ih with ⟨hp, hlt⟩
      simp only [ipow] at hp hlt ⊢
      have hp1 : 0 < (a - b) * ((a - b) * ipow (a - b) k) := Int.mul_pos (by omega) hp
      have hs1 : 0 < (a - b) * ((a + b) * ipow (a + b) k - (a - b) * ipow (a - b) k) :=
        Int.mul_pos (by omega) (by omega)
      have hs2 : 0 < ((a + b) - (a - b)) * ((a + b) * ipow (a + b) k) :=
        Int.mul_pos (by omega) (by omega)
      rw [Int.mul_sub] at hs1
      rw [Int.sub_mul] at hs2
      exact ⟨hp1, by omega⟩
  exact ⟨by omega, by omega⟩

end D4DiscreteIsingTransferMatrixTracePartitionBridge
