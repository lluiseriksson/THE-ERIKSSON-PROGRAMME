/-
  D4DiscreteDiscrete4DSU2PeterWeylU2PowerExpansionIdentitiesBridge.lean
  Constructive Flagship Bridge #672 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal Symbolic Polynomial Proof of YM-182's Peter-Weyl S^3 = SU(2) Character Power Identities:
  With adjoint SU(2) spin-1 character U_2(x) = 4 x^2 - 1 (and U_0=1, U_4=16x^4-12x^2+1, ...):
  - Exact L^2 identity (spin 1 ⊗ 1 = 0 ⊕ 1 ⊕ 2):
      U_2(x)^2 = U_0(x) + U_2(x) + U_4(x)   ∀ x ∈ Z!
  - Exact L^3 identity (spin 1^{⊗3} = 0 ⊕ 3·1 ⊕ 2·2 ⊕ 3):
      U_2(x)^3 = U_0(x) + 3 U_2(x) + 2 U_4(x) + U_6(x)   ∀ x ∈ Z!
  - Exact L^4 identity (YM-182 core fourth-moment identity on S^3!):
      U_2(x)^4 = 3 U_0(x) + 6 U_2(x) + 6 U_4(x) + 3 U_6(x) + U_8(x)   ∀ x ∈ Z!
-/

namespace D4DiscreteDiscrete4DSU2PeterWeylU2PowerExpansionIdentitiesBridge

def chebU : Nat → Int → Int
  | 0, _ => 1
  | 1, x => 2 * x
  | n + 2, x => 2 * x * chebU (n + 1) x - chebU n x

/-- Theorem 1: Universal Peter-Weyl L^2 adjoint square U_2(x)^2 = U_0(x) + U_2(x) + U_4(x) ∀ x ∈ Z! -/
theorem su2_peter_weyl_u2_squared_all_x (x : Int) :
    chebU 2 x * chebU 2 x = chebU 0 x + chebU 2 x + chebU 4 x := by
  simp only [chebU]; grind

/-- Theorem 2: Universal Peter-Weyl L^3 adjoint cube U_2(x)^3 = U_0 + 3 U_2 + 2 U_4 + U_6 ∀ x ∈ Z! -/
theorem su2_peter_weyl_u2_cubed_all_x (x : Int) :
    chebU 2 x * chebU 2 x * chebU 2 x =
    chebU 0 x + 3 * chebU 2 x + 2 * chebU 4 x + chebU 6 x := by
  simp only [chebU]; grind

/-- Theorem 3: Universal YM-182 Peter-Weyl L^4 identity U_2(x)^4 = 3 U_0 + 6 U_2 + 6 U_4 + 3 U_6 + U_8 ∀ x ∈ Z! -/
theorem su2_peter_weyl_u2_fourth_power_all_x (x : Int) :
    chebU 2 x * chebU 2 x * chebU 2 x * chebU 2 x =
    3 * chebU 0 x + 6 * chebU 2 x + 6 * chebU 4 x + 3 * chebU 6 x + chebU 8 x := by
  simp only [chebU]; grind

end D4DiscreteDiscrete4DSU2PeterWeylU2PowerExpansionIdentitiesBridge
