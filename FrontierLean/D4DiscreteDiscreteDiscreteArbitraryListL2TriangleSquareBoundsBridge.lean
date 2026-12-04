/-
  D4DiscreteDiscreteDiscreteArbitraryListL2TriangleSquareBoundsBridge.lean
  Constructive Flagship Bridge #729 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal Arbitrary-Length L^2 Triangle-Square / Young-Quadratic Bounds on Lists:
  - 2-term universal bound: ‖u + v‖^2 ≤ 2 ‖u‖^2 + 2 ‖v‖^2  ∀ ps : List (Int × Int)!
  - 3-term universal bound: ‖u + v + w‖^2 ≤ 3 (‖u‖^2 + ‖v‖^2 + ‖w‖^2)  ∀ ts : List (Int × Int × Int)!
  - Exact 3-term quadratic defect: 3(u^2+v^2+w^2) - (u+v+w)^2 = (u-v)^2 + (v-w)^2 + (w-u)^2 ≥ 0!
-/

namespace D4DiscreteDiscreteDiscreteArbitraryListL2TriangleSquareBoundsBridge

def normL2 : List (Int × Int) → Int
  | [] => 0
  | (u, _) :: rest => u * u + normL2 rest

def normR2 : List (Int × Int) → Int
  | [] => 0
  | (_, v) :: rest => v * v + normR2 rest

def normAdd2 : List (Int × Int) → Int
  | [] => 0
  | (u, v) :: rest => (u + v) * (u + v) + normAdd2 rest

def norm3SumSq : List (Int × Int × Int) → Int
  | [] => 0
  | (u, v, w) :: rest => (u + v + w) * (u + v + w) + norm3SumSq rest

def norm3EachSq : List (Int × Int × Int) → Int
  | [] => 0
  | (u, v, w) :: rest => u * u + v * v + w * w + norm3EachSq rest

private theorem sq_nonneg (t : Int) : 0 ≤ t * t := by
  by_cases h : 0 ≤ t
  · exact Int.mul_nonneg h h
  · have hn := Int.mul_nonneg (by omega : 0 ≤ -t) (by omega : 0 ≤ -t); grind

/-- Theorem 1: Universal arbitrary-dimension 2-term L^2 triangle-square ‖u+v‖^2 ≤ 2(‖u‖^2 + ‖v‖^2)! -/
theorem arbitrary_list_l2_two_term_triangle_square (ps : List (Int × Int)) :
    normAdd2 ps ≤ 2 * (normL2 ps + normR2 ps) := by
  induction ps with
  | nil => decide
  | cons p rest ih =>
    cases p with | mk u v =>
      simp only [normAdd2, normL2, normR2]
      have h := sq_nonneg (u - v)
      grind

/-- Theorem 2: Universal 3-term scalar defect 3(u^2+v^2+w^2) - (u+v+w)^2 = (u-v)^2+(v-w)^2+(w-u)^2 ≥ 0! -/
theorem scalar_three_term_defect_nonneg (u v w : Int) :
    3 * (u * u + v * v + w * w) - (u + v + w) * (u + v + w) =
      (u - v) * (u - v) + (v - w) * (v - w) + (w - u) * (w - u) ∧
    (u + v + w) * (u + v + w) ≤ 3 * (u * u + v * v + w * w) := by
  have h1 := sq_nonneg (u - v); have h2 := sq_nonneg (v - w); have h3 := sq_nonneg (w - u)
  constructor <;> grind

/-- Theorem 3: Universal arbitrary-dimension 3-term L^2 bound ‖u+v+w‖^2 ≤ 3(‖u‖^2 + ‖v‖^2 + ‖w‖^2)! -/
theorem arbitrary_list_l2_three_term_triangle_square (ts : List (Int × Int × Int)) :
    norm3SumSq ts ≤ 3 * norm3EachSq ts := by
  induction ts with
  | nil => decide
  | cons t rest ih =>
    cases t with | mk u vw => cases vw with | mk v w =>
      simp only [norm3SumSq, norm3EachSq]
      have h := (scalar_three_term_defect_nonneg u v w).2
      omega

end D4DiscreteDiscreteDiscreteArbitraryListL2TriangleSquareBoundsBridge
