/-
  D4DiscreteDiscreteDiscreteChebyshevSecondKindUIdentitiesAllNBridge.lean
  Constructive Flagship Bridge #526 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n SU(2) Irreducible Character Polynomials U_n(x) (Chebyshev of the Second Kind):
  In SU(2) lattice gauge theory, the spin-j character χ_j(θ) = sin((2j+1)θ)/sin(θ) IS U_{2j}(cos θ):
  - U_0(x) = 1,  U_1(x) = 2 x,  U_{n+2}(x) = 2 x U_{n+1}(x) - U_n(x)!
  - Exact identity-element dimension law: U_n(1) = n + 1 = dim(V_{n/2}) ∀ n ∈ N!
  - Exact center-element (-I_2) sign law: U_n(-1) = (-1)^n * (n + 1) ∀ n ∈ N (spinor parity)!
  - Exact universal Pell-Casimir quadratic invariant:
      U_{n+1}(x)^2 - 2 x U_{n+1}(x) U_n(x) + U_n(x)^2 = 1   ∀ n ∈ N, ∀ x ∈ Z!
-/

namespace D4DiscreteDiscreteDiscreteChebyshevSecondKindUIdentitiesAllNBridge

def chebU : Nat → Int → Int
  | 0, _ => 1
  | 1, x => 2 * x
  | n + 2, x => 2 * x * chebU (n + 1) x - chebU n x

def altSign : Nat → Int
  | 0 => 1
  | n + 1 => -altSign n

/-- Theorem 1: Universal SU(2) character dimension at identity U_n(1) = n + 1 ∀ n ∈ N! -/
theorem su2_chebyshev_U_at_one_all_n (n : Nat) :
    chebU n 1 = (n : Int) + 1 ∧ chebU (n + 1) 1 = (n : Int) + 2 := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hrec : chebU (m + 2) 1 = 2 * 1 * chebU (m + 1) 1 - chebU m 1 := rfl
    have hc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    refine ⟨by omega, ?_⟩
    have h2 : m + 1 + 1 = m + 2 := by omega
    rw [h2, hrec]; omega

/-- Theorem 2: Universal SU(2) center-element parity U_n(-1) = (-1)^n * (n + 1) ∀ n ∈ N! -/
theorem su2_chebyshev_U_at_neg_one_all_n (n : Nat) :
    chebU n (-1) = altSign n * ((n : Int) + 1) ∧
    chebU (n + 1) (-1) = altSign (n + 1) * ((n : Int) + 2) := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hrec : chebU (m + 2) (-1) = 2 * (-1) * chebU (m + 1) (-1) - chebU m (-1) := rfl
    have ha1 : altSign (m + 1) = -altSign m := rfl
    have ha2 : altSign (m + 2) = -altSign (m + 1) := rfl
    have hc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    refine ⟨by rw [hc]; exact ih.2, ?_⟩
    have h2 : m + 1 + 1 = m + 2 := by omega
    rw [h2, hrec, ih.1, ih.2, ha2, ha1, hc]
    grind

/-- Theorem 3: Universal SU(2) character Pell-Casimir invariant U_{n+1}(x)^2 - 2x U_{n+1}(x) U_n(x) + U_n(x)^2 = 1! -/
theorem su2_chebyshev_U_pell_invariant_all_n (n : Nat) (x : Int) :
    chebU (n + 1) x * chebU (n + 1) x - 2 * x * chebU (n + 1) x * chebU n x +
    chebU n x * chebU n x = 1 := by
  induction n with
  | zero =>
    simp only [chebU]; grind
  | succ m ih =>
    have hrec : chebU (m + 2) x = 2 * x * chebU (m + 1) x - chebU m x := rfl
    have h2 : m + 1 + 1 = m + 2 := by omega
    rw [h2, hrec]
    grind

end D4DiscreteDiscreteDiscreteChebyshevSecondKindUIdentitiesAllNBridge
