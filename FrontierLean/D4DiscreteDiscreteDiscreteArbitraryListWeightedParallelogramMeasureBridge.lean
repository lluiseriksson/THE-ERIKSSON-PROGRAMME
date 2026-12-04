/-
  D4DiscreteDiscreteDiscreteArbitraryListWeightedParallelogramMeasureBridge.lean
  Constructive Flagship Bridge #819 (Zero Classical.choice, Zero sorry, Zero warnings).

  UNIVERSAL ARBITRARY-LENGTH WEIGHTED L^2(μ) HILBERT PARALLELOGRAM & POLARIZATION LAWS:
  For ANY discrete weighted inner-product space ts : List (Int × Int × Int) of (w_i, u_i, v_i):
  - Weighted Parallelogram Law:  ‖u + v‖_μ^2 + ‖u - v‖_μ^2 = 2 * (‖u‖_μ^2 + ‖v‖_μ^2)!
  - Weighted Polarization Law:   ‖u + v‖_μ^2 - ‖u - v‖_μ^2 = 4 * ⟨u, v⟩_μ!
  - Weighted Pythagoras Theorem: ⟨u, v⟩_μ = 0 → ‖u + v‖_μ^2 = ‖u‖_μ^2 + ‖v‖_μ^2!
-/

namespace D4DiscreteDiscreteDiscreteArbitraryListWeightedParallelogramMeasureBridge

def normWU2 : List (Int × Int × Int) → Int
  | [] => 0
  | (w, u, _) :: rest => w * u * u + normWU2 rest

def normWV2 : List (Int × Int × Int) → Int
  | [] => 0
  | (w, _, v) :: rest => w * v * v + normWV2 rest

def normWAdd2 : List (Int × Int × Int) → Int
  | [] => 0
  | (w, u, v) :: rest => w * (u + v) * (u + v) + normWAdd2 rest

def normWSub2 : List (Int × Int × Int) → Int
  | [] => 0
  | (w, u, v) :: rest => w * (u - v) * (u - v) + normWSub2 rest

def dotWUV : List (Int × Int × Int) → Int
  | [] => 0
  | (w, u, v) :: rest => w * u * v + dotWUV rest

/-- Theorem 1: Universal weighted L^2(μ) parallelogram law ‖u+v‖_μ^2 + ‖u-v‖_μ^2 = 2(‖u‖_μ^2 + ‖v‖_μ^2)! -/
theorem arbitrary_list_weighted_parallelogram_law (ts : List (Int × Int × Int)) :
    normWAdd2 ts + normWSub2 ts = 2 * (normWU2 ts + normWV2 ts) := by
  induction ts with
  | nil => decide
  | cons t rest ih =>
    cases t with | mk w uv => cases uv with | mk u v =>
      simp only [normWAdd2, normWSub2, normWU2, normWV2]; grind

/-- Theorem 2: Universal weighted L^2(μ) polarization identity ‖u+v‖_μ^2 - ‖u-v‖_μ^2 = 4 ⟨u, v⟩_μ! -/
theorem arbitrary_list_weighted_polarization_identity (ts : List (Int × Int × Int)) :
    normWAdd2 ts - normWSub2 ts = 4 * dotWUV ts := by
  induction ts with
  | nil => decide
  | cons t rest ih =>
    cases t with | mk w uv => cases uv with | mk u v =>
      simp only [normWAdd2, normWSub2, dotWUV]; grind

/-- Theorem 3: Universal weighted L^2(μ) Pythagoras theorem ⟨u, v⟩_μ = 0 → ‖u+v‖_μ^2 = ‖u‖_μ^2 + ‖v‖_μ^2! -/
theorem arbitrary_list_weighted_pythagoras_orthogonal (ts : List (Int × Int × Int)) (h : dotWUV ts = 0) :
    normWAdd2 ts = normWU2 ts + normWV2 ts := by
  have hp := arbitrary_list_weighted_parallelogram_law ts
  have hpol := arbitrary_list_weighted_polarization_identity ts
  omega

end D4DiscreteDiscreteDiscreteArbitraryListWeightedParallelogramMeasureBridge
