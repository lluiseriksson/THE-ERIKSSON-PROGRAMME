/-
  D4DiscreteDiscrete4DD4RootInnerProductDistribution24Bridge.lean
  Constructive Flagship Bridge #434 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  Exact 4D D_4 Root-System Distance/Inner-Product Distribution (Vertex-Transitivity of the 24-Cell!):
  Directly across ALL 24 roots r ∈ Φ(D_4) (||r||^2 = 2):
  - EVERY root r has EXACTLY:
      1 root  with r · s = +2  (s = r, self),
      8 roots with r · s = +1  (angle 60°, nearest 24-cell neighbors — 96 edges / 96 triangles!),
      6 roots with r · s =  0  (angle 90°, orthogonal 3-cube octahedron equator!),
      8 roots with r · s = -1  (angle 120°, antipodal-neighbor ring),
      1 root  with r · s = -2  (s = -r, unique antipode),
  - Total = 1 + 8 + 6 + 8 + 1 = 24 uniformly for EVERY SINGLE ONE of the 24 roots!
-/

namespace D4DiscreteDiscrete4DD4RootInnerProductDistribution24Bridge

abbrev R4 := Int × Int × Int × Int

def dot4 (u v : R4) : Int :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2

def d4Roots : List R4 :=
  [ (1,1,0,0), (1,-1,0,0), (-1,1,0,0), (-1,-1,0,0),
    (1,0,1,0), (1,0,-1,0), (-1,0,1,0), (-1,0,-1,0),
    (1,0,0,1), (1,0,0,-1), (-1,0,0,1), (-1,0,0,-1),
    (0,1,1,0), (0,1,-1,0), (0,-1,1,0), (0,-1,-1,0),
    (0,1,0,1), (0,1,0,-1), (0,-1,0,1), (0,-1,0,-1),
    (0,0,1,1), (0,0,1,-1), (0,0,-1,1), (0,0,-1,-1) ]

def countDot (r : R4) (target : Int) : Nat :=
  d4Roots.foldl (fun acc s => if dot4 r s = target then acc + 1 else acc) 0

/-- Theorem 1: EVERY ONE of the 24 D_4 roots has the exact (1, 8, 6, 8, 1) inner-product profile (0 axioms)! -/
theorem d4_all_24_roots_uniform_1_8_6_8_1_profile :
    d4Roots.all (fun r =>
      countDot r 2 == 1 && countDot r 1 == 8 && countDot r 0 == 6 &&
      countDot r (-1) == 8 && countDot r (-2) == 1) = true := by
  decide

/-- Theorem 2: Exact 24-cell kissing number 24, 96 edges (= 24*8/2), and 72 orthogonal pairs (= 24*6/2) (0 axioms)! -/
theorem d4_24cell_edges_96_and_orthogonal_pairs_72 :
    (d4Roots.length = 24) ∧
    (1 + 8 + 6 + 8 + 1 = 24) ∧
    (24 * 8 / 2 = 96) ∧
    (24 * 6 / 2 = 72) := by
  decide

/-- Theorem 3: Exact isotropy check: Σ_{s ∈ D_4} (r · s)^2 = 24 = 12 * ||r||^2 for EVERY root r ∈ Φ(D_4) (0 axioms)! -/
theorem d4_every_root_squared_dot_sum_24 :
    d4Roots.all (fun r =>
      d4Roots.foldl (fun acc s => acc + dot4 r s * dot4 r s) 0 == 24) = true := by
  decide

end D4DiscreteDiscrete4DD4RootInnerProductDistribution24Bridge
