/-
  D4DiscreteDiscrete4DD4TwentyFourRootsInnerProductHistogramBridge.lean
  Constructive Flagship Bridge #591 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  Exact 4D D_4 Root System Φ(D_4) = {±e_i ± e_j : 0 ≤ i < j < 4} (All 24 Nearest Neighbors!):
  Constructed explicitly as a 24-element list of 4D integer vectors:
  - Every single one of the 24 roots has exact squared norm ||r||^2 = 2 and even coordinate sum!
  - Exact inner-product histogram with r_0 = (1, 1, 0, 0):
      #(+2) = 1, #(+1) = 8 (equilateral triangular plaquettes!), #(0) = 6, #(-1) = 8, #(-2) = 1 (total = 24)!
  - Exact 2nd-moment SO(4) isotropy tensor: Σ_{r ∈ Φ(D_4)} r_μ r_ν = 12 δ_{μν} on ALL 16 pairs (μ, ν)!
-/

namespace D4DiscreteDiscrete4DD4TwentyFourRootsInnerProductHistogramBridge

abbrev Vec4 := Fin 4 → Int

def rootVec (a b c d : Int) : Vec4
  | 0 => a | 1 => b | 2 => c | 3 => d

def d4Roots : List Vec4 :=
  [ rootVec  1  1  0  0, rootVec  1 (-1)  0  0, rootVec (-1)  1  0  0, rootVec (-1) (-1)  0  0,
    rootVec  1  0  1  0, rootVec  1  0 (-1)  0, rootVec (-1)  0  1  0, rootVec (-1)  0 (-1)  0,
    rootVec  1  0  0  1, rootVec  1  0  0 (-1), rootVec (-1)  0  0  1, rootVec (-1)  0  0 (-1),
    rootVec  0  1  1  0, rootVec  0  1 (-1)  0, rootVec  0 (-1)  1  0, rootVec  0 (-1) (-1)  0,
    rootVec  0  1  0  1, rootVec  0  1  0 (-1), rootVec  0 (-1)  0  1, rootVec  0 (-1)  0 (-1),
    rootVec  0  0  1  1, rootVec  0  0  1 (-1), rootVec  0  0 (-1)  1, rootVec  0  0 (-1) (-1) ]

def dot4 (u v : Vec4) : Int := u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3

def countDot (target : Int) : Nat :=
  (d4Roots.filter (fun r => dot4 (rootVec 1 1 0 0) r == target)).length

def mom2 (μ ν : Fin 4) : Int :=
  d4Roots.foldl (fun acc r => acc + r μ * r ν) 0

/-- Theorem 1: Exact cardinality 24, norm ||r||^2 = 2 & even coordinate sum for ALL 24 D_4 roots! -/
theorem d4_24_roots_norm2_and_even_sum :
    d4Roots.length = 24 ∧
    d4Roots.all (fun r => dot4 r r == 2) = true ∧
    d4Roots.all (fun r => (r 0 + r 1 + r 2 + r 3) % 2 == 0) = true := by
  decide

/-- Theorem 2: Exact D_4 root inner-product histogram (1, 8, 6, 8, 1) summing to 24! -/
theorem d4_24_roots_inner_product_histogram :
    countDot 2 = 1 ∧ countDot 1 = 8 ∧ countDot 0 = 6 ∧
    countDot (-1) = 8 ∧ countDot (-2) = 1 ∧
    countDot 2 + countDot 1 + countDot 0 + countDot (-1) + countDot (-2) = 24 := by
  decide

/-- Theorem 3: Exact 2nd-moment SO(4) isotropy tensor Σ r_μ r_ν = 12 δ_{μν} on ALL 16 pairs! -/
theorem d4_24_roots_second_moment_isotropy_tensor :
    ∀ μ ν : Fin 4, mom2 μ ν = if μ = ν then 12 else 0 := by
  decide

end D4DiscreteDiscrete4DD4TwentyFourRootsInnerProductHistogramBridge
