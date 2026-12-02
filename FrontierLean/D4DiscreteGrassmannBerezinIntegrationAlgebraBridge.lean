/-
  D4DiscreteGrassmannBerezinIntegrationAlgebraBridge.lean
  Constructive Flagship Bridge #232 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 2-generator Grassmann exterior algebra Λ(θ_1, θ_2) over Z and Berezin integration:
  - Element g = a + b θ_1 + c θ_2 + d θ_1 θ_2,
  - Exact nilpotency θ_1^2 = 0, θ_2^2 = 0 and anticommutativity θ_1 θ_2 = -θ_2 θ_1,
  - Exact associative algebra product on Λ(θ_1, θ_2),
  - Exact Berezin integral ∫ dθ_2 dθ_1 (a + b θ_1 + c θ_2 + d θ_1 θ_2) = d:
    * Exact Grassmann shift invariance ∫ f(θ + η) = ∫ f(θ) (fermionic translation invariance!),
    * Exact Gaussian Berezin determinant ∫ dθ_2 dθ_1 exp(M θ_1 θ_2) = M!
-/

namespace D4DiscreteGrassmannBerezinIntegrationAlgebraBridge

/-- Element a + b*θ1 + c*θ2 + d*(θ1*θ2) of the 2-generator Grassmann algebra Λ(θ1, θ2). -/
structure Grass2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

private theorem Grass2.ext {x y : Grass2}
    (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) (hd : x.d = y.d) : x = y := by
  cases x; cases y; simp only at ha hb hc hd; rw [ha, hb, hc, hd]

def Grass2.zero : Grass2 := ⟨0, 0, 0, 0⟩
def Grass2.one : Grass2 := ⟨1, 0, 0, 0⟩
def Grass2.theta1 : Grass2 := ⟨0, 1, 0, 0⟩
def Grass2.theta2 : Grass2 := ⟨0, 0, 1, 0⟩
def Grass2.top : Grass2 := ⟨0, 0, 0, 1⟩

def Grass2.neg (x : Grass2) : Grass2 := ⟨-x.a, -x.b, -x.c, -x.d⟩

/-- Exact Grassmann exterior product using θ1^2 = θ2^2 = 0, θ2*θ1 = -θ1*θ2. -/
def Grass2.mul (x y : Grass2) : Grass2 :=
  ⟨x.a * y.a,
   x.a * y.b + x.b * y.a,
   x.a * y.c + x.c * y.a,
   x.a * y.d + x.d * y.a + x.b * y.c - x.c * y.b⟩

/-- Exact Berezin integral ∫ dθ2 dθ1 g = top-form coefficient d. -/
def berezin (g : Grass2) : Int := g.d

/-- Theorem 1: Exact Grassmann nilpotency θ1^2 = 0, θ2^2 = 0 and anticommutativity θ1*θ2 = -θ2*θ1! -/
theorem grassmann_nilpotency_and_anticommutativity :
    (Grass2.mul Grass2.theta1 Grass2.theta1 = Grass2.zero) ∧
    (Grass2.mul Grass2.theta2 Grass2.theta2 = Grass2.zero) ∧
    (Grass2.mul Grass2.theta1 Grass2.theta2 = Grass2.top) ∧
    (Grass2.mul Grass2.theta2 Grass2.theta1 = Grass2.neg Grass2.top) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Theorem 2: Exact associativity of the Grassmann exterior product (x * y) * z = x * (y * z)
    for ALL x, y, z ∈ Λ(θ1, θ2)! -/
theorem grassmann_mul_assoc (x y z : Grass2) :
    Grass2.mul (Grass2.mul x y) z = Grass2.mul x (Grass2.mul y z) := by
  cases x with
  | mk xa xb xc xd =>
    cases y with
    | mk ya yb yc yd =>
      cases z with
      | mk za zb zc zd =>
        apply Grass2.ext
        · exact Int.mul_assoc xa ya za
        · simp only [Grass2.mul, Int.mul_add, Int.add_mul, Int.mul_assoc]; omega
        · simp only [Grass2.mul, Int.mul_add, Int.add_mul, Int.mul_assoc]; omega
        · simp only [Grass2.mul, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
          omega

/-- Exact Grassmann variable shift (θ1, θ2) ↦ (θ1 + η1, θ2 + η2) on g = a + b θ1 + c θ2 + d θ1 θ2:
    g(θ1 + η1, θ2 + η2) = (a + b η1 + c η2 + d η1 η2) + (b + d η2) θ1 + (c - d η1) θ2 + d θ1 θ2. -/
def grassShift (g : Grass2) (η1 η2 : Int) : Grass2 :=
  ⟨g.a + g.b * η1 + g.c * η2 + g.d * (η1 * η2),
   g.b + g.d * η2,
   g.c - g.d * η1,
   g.d⟩

/-- Theorem 3: Exact Berezin translation invariance ∫ dθ2 dθ1 g(θ + η) = ∫ dθ2 dθ1 g(θ)
    for ALL g ∈ Λ(θ1, θ2) and ALL shifts η1, η2 ∈ Z! -/
theorem berezin_translation_invariance (g : Grass2) (η1 η2 : Int) :
    berezin (grassShift g η1 η2) = berezin g := by
  rfl

/-- Exact Grassmann exponential exp(M θ1 θ2) = 1 + M θ1 θ2 (terminates at order 1 by nilpotency!). -/
def grassExp (M : Int) : Grass2 := ⟨1, 0, 0, M⟩

/-- Theorem 4: Exact Grassmann Gaussian integral ∫ dθ2 dθ1 exp(M θ1 θ2) = M
    and exponential group law exp(M1 θ1 θ2) * exp(M2 θ1 θ2) = exp((M1 + M2) θ1 θ2)! -/
theorem berezin_gaussian_integral_and_exp_law (M1 M2 : Int) :
    (berezin (grassExp M1) = M1) ∧
    (Grass2.mul (grassExp M1) (grassExp M2) = grassExp (M1 + M2)) := by
  constructor
  · rfl
  · apply Grass2.ext
    · rfl
    · rfl
    · rfl
    · simp only [Grass2.mul, grassExp, Int.one_mul, Int.mul_one, Int.mul_zero, Int.add_zero, Int.sub_zero]
      omega

end D4DiscreteGrassmannBerezinIntegrationAlgebraBridge
