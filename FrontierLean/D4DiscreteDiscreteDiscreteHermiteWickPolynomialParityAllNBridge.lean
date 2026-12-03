/-
  D4DiscreteDiscreteDiscreteHermiteWickPolynomialParityAllNBridge.lean
  Constructive Flagship Bridge #544 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Probabilists' Hermite Polynomials He_n(x) (Exact Free-Field Gaussian Wick Chaos):
  He_0(x) = 1, He_1(x) = x, He_{n+2}(x) = x * He_{n+1}(x) - (n + 1) * He_n(x):
  - Universal parity law: He_n(-x) = (-1)^n * He_n(x) ∀ n ∈ N, ∀ x ∈ Z!
  - Universal odd-order vanishing at zero: He_{2k + 1}(0) = 0 ∀ k ∈ N (odd Gaussian moments vanish)!
  - Universal even-order Wick double-factorial law: He_{2k}(0) = (-1)^k * (2k - 1)!! ∀ k ∈ N!
-/

namespace D4DiscreteDiscreteDiscreteHermiteWickPolynomialParityAllNBridge

def hePoly : Nat → Int → Int
  | 0, _ => 1
  | 1, x => x
  | n + 2, x => x * hePoly (n + 1) x - ((n + 1 : Nat) : Int) * hePoly n x

def altSign : Nat → Int
  | 0 => 1
  | n + 1 => -altSign n

def oddDoubleFact : Nat → Int
  | 0 => 1
  | k + 1 => ((2 * k + 1 : Nat) : Int) * oddDoubleFact k

/-- Theorem 1: Universal Hermite parity law He_n(-x) = (-1)^n * He_n(x) ∀ n ∈ N, ∀ x ∈ Z! -/
theorem hermite_parity_law_all_n (n : Nat) (x : Int) :
    hePoly n (-x) = altSign n * hePoly n x ∧
    hePoly (n + 1) (-x) = altSign (n + 1) * hePoly (n + 1) x := by
  induction n with
  | zero =>
    simp only [hePoly, altSign]; refine ⟨by decide, by grind⟩
  | succ m ih =>
    have h2 : m + 1 + 1 = m + 2 := by omega
    have hrec1 : hePoly (m + 2) (-x) = (-x) * hePoly (m + 1) (-x) - ((m + 1 : Nat) : Int) * hePoly m (-x) := rfl
    have hrec2 : hePoly (m + 2) x = x * hePoly (m + 1) x - ((m + 1 : Nat) : Int) * hePoly m x := rfl
    have ha1 : altSign (m + 1) = -altSign m := rfl
    have ha2 : altSign (m + 2) = -altSign (m + 1) := rfl
    refine ⟨ih.2, ?_⟩
    rw [h2, hrec1, hrec2, ih.1, ih.2, ha2, ha1]
    grind

/-- Theorem 2: Universal odd-order Wick vanishing He_{2k+1}(0) = 0 ∀ k ∈ N! -/
theorem hermite_odd_zero_vanishing_all_k (k : Nat) :
    hePoly (2 * k + 1) 0 = 0 := by
  induction k with
  | zero => decide
  | succ m ih =>
    have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [h1]
    have hrec : hePoly ((2 * m + 1) + 2) 0 =
        0 * hePoly ((2 * m + 1) + 1) 0 - (((2 * m + 1) + 1 : Nat) : Int) * hePoly (2 * m + 1) 0 := rfl
    rw [hrec, ih]; grind

/-- Theorem 3: Universal even-order Wick double-factorial law He_{2k}(0) = (-1)^k * (2k - 1)!! ∀ k ∈ N! -/
theorem hermite_even_zero_wick_double_factorial_all_k (k : Nat) :
    hePoly (2 * k) 0 = altSign k * oddDoubleFact k := by
  induction k with
  | zero => decide
  | succ m ih =>
    have h1 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h1]
    have hrec : hePoly (2 * m + 2) 0 =
        0 * hePoly (2 * m + 1) 0 - ((2 * m + 1 : Nat) : Int) * hePoly (2 * m) 0 := rfl
    have ha : altSign (m + 1) = -altSign m := rfl
    have hd : oddDoubleFact (m + 1) = ((2 * m + 1 : Nat) : Int) * oddDoubleFact m := rfl
    rw [hrec, ih, ha, hd]; grind

end D4DiscreteDiscreteDiscreteHermiteWickPolynomialParityAllNBridge
