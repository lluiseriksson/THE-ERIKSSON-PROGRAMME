/-
  D4DiscreteWilsonDiracGinspargWilsonAlgebraBridge.lean
  Constructive Flagship Bridge #234 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 2x2 γ5-Hermitian Lattice Dirac Operator & Ginsparg-Wilson Chiral Circle Equation:
  - D(m, k) = [[m, -k], [k, m]], γ5 = [[1, 0], [0, -1]],
  - Exact γ5-Hermiticity: γ5 D γ5 = D^T (guarantees det D = m^2 + k^2 >= 0, zero sign problem!),
  - Exact Ginsparg-Wilson relation:
      γ5 D + D γ5 = a D γ5 D   <==>   2 m = a (m^2 + k^2)
    (exact Ginsparg-Wilson spectral circle of radius 1/a centered at (1/a, 0)!),
  - Exact continuum chiral symmetry limit a = 0: γ5 D + D γ5 = 0 <==> m = 0!
-/

namespace D4DiscreteWilsonDiracGinspargWilsonAlgebraBridge

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hn : 0 ≤ -x := by omega
    have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul_neg] using h2

structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

private theorem M2.ext {x y : M2}
    (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) (hd : x.d = y.d) : x = y := by
  cases x; cases y; simp only at ha hb hc hd; rw [ha, hb, hc, hd]

def M2.add (x y : M2) : M2 := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def M2.smul (s : Int) (x : M2) : M2 := ⟨s * x.a, s * x.b, s * x.c, s * x.d⟩
def M2.mul (x y : M2) : M2 :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
   x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩
def M2.transp (x : M2) : M2 := ⟨x.a, x.c, x.b, x.d⟩
def M2.det (x : M2) : Int := x.a * x.d - x.b * x.c

def gamma5 : M2 := ⟨1, 0, 0, -1⟩
def dirac2 (m k : Int) : M2 := ⟨m, -k, k, m⟩

/-- Theorem 1: Exact γ5-Hermiticity γ5 * D(m, k) * γ5 = D(m, k)^T for ALL m, k ∈ Z! -/
theorem dirac_gamma5_hermiticity (m k : Int) :
    M2.mul (M2.mul gamma5 (dirac2 m k)) gamma5 = M2.transp (dirac2 m k) := by
  apply M2.ext
  · simp only [M2.mul, gamma5, dirac2, M2.transp]; omega
  · simp only [M2.mul, gamma5, dirac2, M2.transp]; omega
  · simp only [M2.mul, gamma5, dirac2, M2.transp]; omega
  · simp only [M2.mul, gamma5, dirac2, M2.transp]; omega

/-- Theorem 2: Exact fermion determinant positivity det(D(m, k)) = m^2 + k^2 >= 0
    (no fermion sign problem in vector-like lattice gauge theory!). -/
theorem dirac_determinant_nonneg (m k : Int) :
    (M2.det (dirac2 m k) = m * m + k * k) ∧ (0 ≤ M2.det (dirac2 m k)) := by
  have hd : M2.det (dirac2 m k) = m * m + k * k := by
    simp only [M2.det, dirac2, Int.neg_mul]; omega
  have s1 := sq_nonneg m
  have s2 := sq_nonneg k
  exact ⟨hd, by omega⟩

/-- Theorem 3: Exact Ginsparg-Wilson relation γ5 D + D γ5 = a (D γ5 D)
    holds IF AND ONLY IF 2 m = a (m^2 + k^2) (exact GW chiral circle equation)! -/
theorem ginsparg_wilson_circle_iff (a m k : Int) :
    M2.add (M2.mul gamma5 (dirac2 m k)) (M2.mul (dirac2 m k) gamma5) =
    M2.smul a (M2.mul (dirac2 m k) (M2.mul gamma5 (dirac2 m k))) ↔
    2 * m = a * (m * m + k * k) := by
  constructor
  · intro h
    have ha := congrArg M2.a h
    simp only [M2.add, M2.mul, M2.smul, gamma5, dirac2,
               Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
               Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.add_zero, Int.zero_add] at ha
    omega
  · intro h
    apply M2.ext
    · simp only [M2.add, M2.mul, M2.smul, gamma5, dirac2,
                 Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
                 Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.add_zero, Int.zero_add]
      omega
    · simp only [M2.add, M2.mul, M2.smul, gamma5, dirac2,
                 Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
                 Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.add_zero, Int.zero_add]
      rw [Int.mul_comm k m]
      have hz : -(m * k) + m * k = 0 := by omega
      rw [hz, Int.mul_zero]; omega
    · simp only [M2.add, M2.mul, M2.smul, gamma5, dirac2,
                 Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
                 Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.add_zero, Int.zero_add]
      rw [Int.mul_comm k m]
      have hz : m * k + -(m * k) = 0 := by omega
      rw [hz, Int.mul_zero]; omega
    · simp only [M2.add, M2.mul, M2.smul, gamma5, dirac2,
                 Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
                 Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.add_zero, Int.zero_add]
      have hneg : -(k * k) + -(m * m) = -(m * m + k * k) := by omega
      rw [hneg, Int.mul_neg]; omega

/-- Theorem 4: Exact continuum chiral anticommutation limit (a = 0):
    {γ5, D(m, k)} = 0  <==>  m = 0! -/
theorem continuum_chiral_anticommutation_iff (m k : Int) :
    M2.add (M2.mul gamma5 (dirac2 m k)) (M2.mul (dirac2 m k) gamma5) = ⟨0, 0, 0, 0⟩ ↔ m = 0 := by
  have hgw := ginsparg_wilson_circle_iff 0 m k
  have hzero : M2.smul 0 (M2.mul (dirac2 m k) (M2.mul gamma5 (dirac2 m k))) = ⟨0, 0, 0, 0⟩ := by
    apply M2.ext <;> simp only [M2.smul, Int.zero_mul]
  rw [hzero, Int.zero_mul] at hgw
  constructor
  · intro h; have h2 := hgw.mp h; omega
  · intro hm; exact hgw.mpr (by omega)

end D4DiscreteWilsonDiracGinspargWilsonAlgebraBridge
