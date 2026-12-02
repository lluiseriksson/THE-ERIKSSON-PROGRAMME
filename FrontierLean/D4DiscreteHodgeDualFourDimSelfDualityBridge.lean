/-
  D4DiscreteHodgeDualFourDimSelfDualityBridge.lean
  Constructive Flagship Bridge #233 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 4D Euclidean Hodge Star ★ : Λ^2(Z^4) → Λ^2(Z^4) and Self-Dual / Anti-Self-Dual Splitting:
  - 2-form field strength F = (E1, E2, E3, B1, B2, B3), Hodge dual ★F = (B1, B2, B3, E1, E2, E3),
  - Exact 4D Euclidean involution ★(★F) = F (unique to d = 4 Euclidean signature!),
  - Exact orthogonal decomposition 2 F = F_+ + F_- with ★F_+ = +F_+ and ★F_- = -F_-,
  - Exact Yang-Mills action & Pontryagin topological charge orthogonal identity:
      ‖F_+‖^2 + ‖F_-‖^2 = 4 ‖F‖^2   AND   ‖F_+‖^2 - ‖F_-‖^2 = 8 (E · B)
    implying the exact Bogomol'nyi bound ‖F‖^2 >= 2 |E · B|!
-/

namespace D4DiscreteHodgeDualFourDimSelfDualityBridge

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hn : 0 ≤ -x := by omega
    have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul_neg] using h2

/-- 4D Euclidean 2-form F = (E1, E2, E3, B1, B2, B3). -/
structure Form2 where
  e1 : Int
  e2 : Int
  e3 : Int
  b1 : Int
  b2 : Int
  b3 : Int
  deriving DecidableEq

private theorem Form2.ext {x y : Form2}
    (he1 : x.e1 = y.e1) (he2 : x.e2 = y.e2) (he3 : x.e3 = y.e3)
    (hb1 : x.b1 = y.b1) (hb2 : x.b2 = y.b2) (hb3 : x.b3 = y.b3) : x = y := by
  cases x; cases y; simp only at he1 he2 he3 hb1 hb2 hb3; rw [he1, he2, he3, hb1, hb2, hb3]

/-- 4D Euclidean Hodge star ★(E, B) = (B, E). -/
def hodgeStar (F : Form2) : Form2 :=
  ⟨F.b1, F.b2, F.b3, F.e1, F.e2, F.e3⟩

/-- Doubled self-dual projection F_+ = F + ★F = (E + B, E + B). -/
def sdPart (F : Form2) : Form2 :=
  ⟨F.e1 + F.b1, F.e2 + F.b2, F.e3 + F.b3, F.e1 + F.b1, F.e2 + F.b2, F.e3 + F.b3⟩

/-- Doubled anti-self-dual projection F_- = F - ★F = (E - B, -(E - B)). -/
def asdPart (F : Form2) : Form2 :=
  ⟨F.e1 - F.b1, F.e2 - F.b2, F.e3 - F.b3, F.b1 - F.e1, F.b2 - F.e2, F.b3 - F.e3⟩

def Form2.neg (F : Form2) : Form2 :=
  ⟨-F.e1, -F.e2, -F.e3, -F.b1, -F.b2, -F.b3⟩

def Form2.normSq (F : Form2) : Int :=
  F.e1 * F.e1 + F.e2 * F.e2 + F.e3 * F.e3 +
  F.b1 * F.b1 + F.b2 * F.b2 + F.b3 * F.b3

def pontryaginDot (F : Form2) : Int :=
  F.e1 * F.b1 + F.e2 * F.b2 + F.e3 * F.b3

/-- Theorem 1: Exact 4D Euclidean Hodge star involution ★(★F) = F for ALL F ∈ Λ^2(Z^4)! -/
theorem hodge_star_involution_4d (F : Form2) :
    hodgeStar (hodgeStar F) = F := by
  cases F; rfl

/-- Theorem 2: Exact self-duality ★(F_+) = +F_+ and anti-self-duality ★(F_-) = -F_-! -/
theorem hodge_sd_asd_eigenforms (F : Form2) :
    (hodgeStar (sdPart F) = sdPart F) ∧
    (hodgeStar (asdPart F) = Form2.neg (asdPart F)) := by
  cases F with
  | mk e1 e2 e3 b1 b2 b3 =>
    constructor
    · rfl
    · apply Form2.ext <;> simp only [hodgeStar, asdPart, Form2.neg] <;> omega

/-- Theorem 3: Exact orthogonal decomposition of Yang-Mills action & Pontryagin charge:
    ‖F_+‖^2 + ‖F_-‖^2 = 4 ‖F‖^2   AND   ‖F_+‖^2 - ‖F_-‖^2 = 8 (E · B)! -/
theorem ym_action_and_pontryagin_hodge_splitting (F : Form2) :
    (Form2.normSq (sdPart F) + Form2.normSq (asdPart F) = 4 * Form2.normSq F) ∧
    (Form2.normSq (sdPart F) - Form2.normSq (asdPart F) = 8 * pontryaginDot F) := by
  cases F with
  | mk e1 e2 e3 b1 b2 b3 =>
    simp only [Form2.normSq, sdPart, asdPart, pontryaginDot,
               Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
    rw [Int.mul_comm b1 e1, Int.mul_comm b2 e2, Int.mul_comm b3 e3]
    exact ⟨by omega, by omega⟩

/-- Theorem 4: Exact 4D Bogomol'nyi topological lower bound ‖F‖^2 >= 2 (E · B) and
    ‖F‖^2 >= -2 (E · B) directly from Hodge orthogonality! -/
theorem hodge_bogomolnyi_lower_bound (F : Form2) :
    2 * pontryaginDot F ≤ Form2.normSq F ∧ -(2 * pontryaginDot F) ≤ Form2.normSq F := by
  have ⟨hsum, hdiff⟩ := ym_action_and_pontryagin_hodge_splitting F
  have hsd : 0 ≤ Form2.normSq (sdPart F) := by
    simp only [Form2.normSq]
    have s1 := sq_nonneg (sdPart F).e1; have s2 := sq_nonneg (sdPart F).e2
    have s3 := sq_nonneg (sdPart F).e3; have s4 := sq_nonneg (sdPart F).b1
    have s5 := sq_nonneg (sdPart F).b2; have s6 := sq_nonneg (sdPart F).b3
    omega
  have hasd : 0 ≤ Form2.normSq (asdPart F) := by
    simp only [Form2.normSq]
    have s1 := sq_nonneg (asdPart F).e1; have s2 := sq_nonneg (asdPart F).e2
    have s3 := sq_nonneg (asdPart F).e3; have s4 := sq_nonneg (asdPart F).b1
    have s5 := sq_nonneg (asdPart F).b2; have s6 := sq_nonneg (asdPart F).b3
    omega
  exact ⟨by omega, by omega⟩

end D4DiscreteHodgeDualFourDimSelfDualityBridge
