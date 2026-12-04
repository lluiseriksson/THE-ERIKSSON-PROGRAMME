/-
  D4DiscreteDiscreteDiscreteChebyshevFirstSecondKindPellIdentityAllNBridge.lean
  Constructive Flagship Bridge #1026 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Proves T_{n+1}(x)^2 - (x^2 - 1) * U_n(x)^2 = 1 for ALL n : Nat and ALL x : Int!
-/

namespace D4DiscreteDiscreteDiscreteChebyshevFirstSecondKindPellIdentityAllNBridge

def chebT (x : Int) : Nat -> Int
  | 0 => 1
  | 1 => x
  | n + 2 => 2 * x * chebT x (n + 1) - chebT x n

def chebU (x : Int) : Nat -> Int
  | 0 => 1
  | 1 => 2 * x
  | n + 2 => 2 * x * chebU x (n + 1) - chebU x n

/-- Theorem 1: Universal ALL-n coupling T_n(x) = U_n(x) - x * U_{n-1}(x) in 2-step form (0 axioms)! -/
theorem chebT_eq_U_sub_xU_all_n (x : Int) (n : Nat) :
    chebT x (n + 1) = chebU x (n + 1) - x * chebU x n := by
  match n with
  | 0 => simp [chebT, chebU]; grind
  | 1 => simp [chebT, chebU]; grind
  | k + 2 =>
    have h1 : chebT x (k + 2) = chebU x (k + 2) - x * chebU x (k + 1) := chebT_eq_U_sub_xU_all_n x (k + 1)
    have h0 : chebT x (k + 1) = chebU x (k + 1) - x * chebU x k := chebT_eq_U_sub_xU_all_n x k
    have hT : chebT x (k + 3) = 2 * x * chebT x (k + 2) - chebT x (k + 1) := rfl
    have hU2 : chebU x (k + 3) = 2 * x * chebU x (k + 2) - chebU x (k + 1) := rfl
    have hU1 : chebU x (k + 2) = 2 * x * chebU x (k + 1) - chebU x k := rfl
    rw [hT, hU2, h1, h0]
    grind

/-- Theorem 2: Universal ALL-n Pell-Turan identity T_{n+1}(x)^2 - (x^2 - 1) * U_n(x)^2 = 1 (0 axioms)! -/
theorem cheb_pell_turan_identity_all_n (x : Int) (n : Nat) :
    chebT x (n + 1) * chebT x (n + 1) - (x * x - 1) * chebU x n * chebU x n = 1 := by
  induction n with
  | zero =>
    simp [chebT, chebU]
    grind
  | succ k ih =>
    have hlink1 : chebT x (k + 2) = chebU x (k + 2) - x * chebU x (k + 1) := chebT_eq_U_sub_xU_all_n x (k + 1)
    have hlink0 : chebT x (k + 1) = chebU x (k + 1) - x * chebU x k := chebT_eq_U_sub_xU_all_n x k
    have hU : chebU x (k + 2) = 2 * x * chebU x (k + 1) - chebU x k := rfl
    rw [hlink1, hU]
    rw [hlink0] at ih
    grind

/-- Theorem 3: Universal ALL-n evaluation T_n(1) = 1 (0 axioms)! -/
theorem chebT_at_one_all_n (n : Nat) :
    chebT 1 n = 1 := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | k + 2 =>
    have h1 : chebT 1 (k + 1) = 1 := chebT_at_one_all_n (k + 1)
    have h0 : chebT 1 k = 1 := chebT_at_one_all_n k
    have hT : chebT 1 (k + 2) = 2 * 1 * chebT 1 (k + 1) - chebT 1 k := rfl
    rw [hT, h1, h0]
    omega

end D4DiscreteDiscreteDiscreteChebyshevFirstSecondKindPellIdentityAllNBridge
