/-
  D4DiscreteDiscreteDiscreteAdjugate2x2CramerRuleBridge.lean
  Constructive Flagship Bridge #488 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal 2x2 Adjugate & Cramer's Rule Theorem over Z (Exact Integer-Cleared Linear Solvers):
  For EVERY A = [[a, b], [c, d]] ∈ M_2(Z) and right-hand side (u, v) ∈ Z^2:
  - Exact two-sided adjugate law: A * adj(A) = adj(A) * A = det(A) * I_2,
  - Exact Cramer solution: setting x = d*u - b*v, y = -c*u + a*v satisfies
      a*x + b*y = det(A)*u  and  c*x + d*y = det(A)*v  identically,
  - Exact adjugate-product anti-homomorphism: adj(A B) = adj(B) * adj(A)!
-/

namespace D4DiscreteDiscreteDiscreteAdjugate2x2CramerRuleBridge

structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int

def mm (X Y : M2) : M2 :=
  ⟨ X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
    X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d ⟩
def adj (X : M2) : M2 := ⟨X.d, -X.b, -X.c, X.a⟩
def det (X : M2) : Int := X.a * X.d - X.b * X.c
def scId (k : Int) : M2 := ⟨k, 0, 0, k⟩

/-- Theorem 1: Universal two-sided adjugate identity A * adj(A) = adj(A) * A = det(A) I_2 ∀ A ∈ M_2(Z)! -/
theorem adjugate_2x2_two_sided_identity (A : M2) :
    mm A (adj A) = scId (det A) ∧ mm (adj A) A = scId (det A) := by
  cases A; simp only [mm, adj, det, scId]
  refine ⟨by congr 1 <;> grind, by congr 1 <;> grind⟩

/-- Theorem 2: Universal 2x2 Cramer's Rule for EVERY A ∈ M_2(Z) and EVERY (u, v) ∈ Z^2! -/
theorem cramer_rule_2x2_universal (a b c d u v : Int) :
    let D := a * d - b * c
    let x := d * u - b * v
    let y := a * v - c * u
    a * x + b * y = D * u ∧ c * x + d * y = D * v := by
  grind

/-- Theorem 3: Universal adjugate anti-homomorphism adj(A B) = adj(B) * adj(A) ∀ A, B ∈ M_2(Z)! -/
theorem adjugate_2x2_anti_homomorphism (A B : M2) :
    adj (mm A B) = mm (adj B) (adj A) := by
  cases A; cases B; simp only [adj, mm]; congr 1 <;> grind

end D4DiscreteDiscreteDiscreteAdjugate2x2CramerRuleBridge
