/-
  D4DiscreteChebyshevSecondKindSU2CharactersBridge.lean
  Constructive Flagship Bridge #262 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact SU(2) Irrep Character Polynomials U_n(x) (Chebyshev Polynomials of the Second Kind):
  - Recurrence: U_0(x) = 1, U_1(x) = 2*x, U_{n+2}(x) = 2*x*U_{n+1}(x) - U_n(x),
  - Exact identity dimension U_n(1) = n + 1 = dim(V_n) for ALL n : Nat,
  - Exact Z_2 center sign U_n(-1) = (-1)^n * (n + 1) for ALL n : Nat (integer vs half-integer spins!),
  - Exact Cassini-Turán identity U_{n+1}(x)^2 - U_n(x)*U_{n+2}(x) = 1 for ALL n : Nat, x : Int!
-/

namespace D4DiscreteChebyshevSecondKindSU2CharactersBridge

def chebU : Nat → Int → Int
  | 0, _ => 1
  | 1, x => 2 * x
  | n + 2, x => 2 * x * chebU (n + 1) x - chebU n x

def altSign : Nat → Int
  | 0 => 1
  | n + 1 => -altSign n

/-- Theorem 1: Exact SU(2) character dimension at identity U_n(1) = n + 1 for ALL n : Nat! -/
theorem chebU_at_one_dim (n : Nat) :
    chebU n 1 = (n : Int) + 1 ∧ chebU (n + 1) 1 = (n : Int) + 2 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨h0, h1⟩
    constructor
    · have hc : ((k + 1 : Nat) : Int) + 1 = (k : Int) + 2 := by omega
      rw [hc]; exact h1
    · change 2 * 1 * chebU (k + 1) 1 - chebU k 1 = ((k + 1 : Nat) : Int) + 2
      rw [h1, h0]
      omega

/-- Theorem 2: Exact SU(2) Z_2 center transformation U_n(-1) = (-1)^n * (n + 1) for ALL n : Nat! -/
theorem chebU_at_neg_one_z2_center (n : Nat) :
    chebU n (-1) = altSign n * ((n : Int) + 1) ∧
    chebU (n + 1) (-1) = altSign (n + 1) * ((n : Int) + 2) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨h0, h1⟩
    constructor
    · have hc : ((k + 1 : Nat) : Int) + 1 = (k : Int) + 2 := by omega
      rw [hc]; exact h1
    · change 2 * (-1) * chebU (k + 1) (-1) - chebU k (-1) = altSign (k + 2) * (((k + 1 : Nat) : Int) + 2)
      rw [h1, h0]
      have hs1 : altSign (k + 1) = -altSign k := rfl
      have hs2 : altSign (k + 2) = altSign k := by change -(-altSign k) = altSign k; omega
      have hc : ((k + 1 : Nat) : Int) + 2 = (k : Int) + 3 := by omega
      rw [hs1, hs2, hc]
      simp only [Int.neg_mul, Int.mul_add, Int.mul_neg, Int.neg_neg, Int.mul_one]
      have e1 : 2 * (altSign k * (k : Int)) = altSign k * (2 * (k : Int)) := Int.mul_left_comm 2 _ _
      have e2 : 2 * (altSign k * 2) = altSign k * 4 := by
        rw [Int.mul_left_comm 2 (altSign k) 2]; rfl
      have e3 : altSign k * 3 = 3 * altSign k := Int.mul_comm _ _
      have e5 : altSign k * 4 = 4 * altSign k := Int.mul_comm _ _
      have e6 : altSign k * (2 * (k : Int)) = 2 * (altSign k * (k : Int)) := (Int.mul_left_comm 2 _ _).symm
      rw [e1, e2, e3, e5, e6]
      omega

/-- Theorem 3: Exact Cassini-Turán Wronskian Identity for ALL n : Nat, x : Int:
    U_{n+1}(x)^2 - U_n(x) * U_{n+2}(x) = 1! -/
theorem chebU_cassini_turan_wronskian (n : Nat) (x : Int) :
    chebU (n + 1) x * chebU (n + 1) x - chebU n x * chebU (n + 2) x = 1 := by
  induction n with
  | zero =>
    change (2 * x) * (2 * x) - 1 * (2 * x * (2 * x) - 1) = 1
    rw [Int.one_mul]
    omega
  | succ k ih =>
    change chebU (k + 2) x * chebU (k + 2) x - chebU (k + 1) x * chebU (k + 3) x = 1
    have hnext : chebU (k + 3) x = 2 * x * chebU (k + 2) x - chebU (k + 1) x := rfl
    have hprev : chebU (k + 2) x = 2 * x * chebU (k + 1) x - chebU k x := rfl
    rw [hnext, Int.mul_sub]
    have hstep : chebU (k + 2) x * chebU (k + 2) x - chebU (k + 1) x * (2 * x * chebU (k + 2) x) =
                 -(chebU k x * chebU (k + 2) x) := by
      have hfac : chebU (k + 2) x * chebU (k + 2) x - chebU (k + 1) x * (2 * x * chebU (k + 2) x) =
                  (chebU (k + 2) x - 2 * x * chebU (k + 1) x) * chebU (k + 2) x := by
        rw [Int.sub_mul]
        have hc : chebU (k + 1) x * (2 * x * chebU (k + 2) x) = 2 * x * chebU (k + 1) x * chebU (k + 2) x := by
          rw [Int.mul_left_comm (chebU (k + 1) x) (2 * x), ← Int.mul_assoc (2 * x)]
        rw [hc]
      rw [hfac, hprev]
      have hsub : 2 * x * chebU (k + 1) x - chebU k x - 2 * x * chebU (k + 1) x = -chebU k x := by omega
      rw [hsub, Int.neg_mul]
    omega

/-- Theorem 4: Exact low-spin SU(2) character table U_0..U_3:
    U_0(x) = 1, U_1(x) = 2x, U_2(x) = 4x^2 - 1, U_3(x) = 8x^3 - 4x! -/
theorem chebU_low_spin_table (x : Int) :
    (chebU 0 x = 1) ∧
    (chebU 1 x = 2 * x) ∧
    (chebU 2 x = 4 * (x * x) - 1) ∧
    (chebU 3 x = 8 * (x * (x * x)) - 4 * x) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · change 2 * x * (2 * x) - 1 = 4 * (x * x) - 1
    have h2 : 2 * x * (2 * x) = 4 * (x * x) := by
      rw [Int.mul_assoc 2 x (2 * x), Int.mul_left_comm x 2 x, ← Int.mul_assoc 2 2]; rfl
    rw [h2]
  · change 2 * x * (2 * x * (2 * x) - 1) - 2 * x = 8 * (x * (x * x)) - 4 * x
    have h2 : 2 * x * (2 * x) = 4 * (x * x) := by
      rw [Int.mul_assoc 2 x (2 * x), Int.mul_left_comm x 2 x, ← Int.mul_assoc 2 2]; rfl
    rw [h2, Int.mul_sub, Int.mul_one]
    have h3 : 2 * x * (4 * (x * x)) = 8 * (x * (x * x)) := by
      rw [Int.mul_assoc 2 x (4 * (x * x)), Int.mul_left_comm x 4 (x * x), ← Int.mul_assoc 2 4]; rfl
    rw [h3]
    omega

end D4DiscreteChebyshevSecondKindSU2CharactersBridge
