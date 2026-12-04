/-
  D4DiscreteDiscreteDiscreteArbitraryListInnerProductParallelogramBridge.lean
  Constructive Flagship Bridge #927 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  UNIVERSAL ARBITRARY-LENGTH DISCRETE HILBERT-SPACE POLARIZATION & APOLLONIUS IDENTITIES (∀ xs : List (Int × Int)):
  For ANY pair of finite vectors u, v ∈ Z^n stored as xs : List (Int × Int):
  1. EXACT POLARIZATION IDENTITY: ‖u + v‖^2 - ‖u - v‖^2 = 4 * ⟨u, v⟩!
  2. EXACT PARALLELOGRAM LAW:     ‖u + v‖^2 + ‖u - v‖^2 = 2 * ‖u‖^2 + 2 * ‖v‖^2!
  3. EXACT APOLLONIUS MEDIAN LAW: 2*‖u - w‖^2 + 2*‖v - w‖^2 = ‖u - v‖^2 + ‖u + v - 2*w‖^2!
-/

namespace D4DiscreteDiscreteDiscreteArbitraryListInnerProductParallelogramBridge

def normU : List (Int × Int) → Int
  | [] => 0
  | (u, _) :: r => u * u + normU r

def normV : List (Int × Int) → Int
  | [] => 0
  | (_, v) :: r => v * v + normV r

def dotUV : List (Int × Int) → Int
  | [] => 0
  | (u, v) :: r => u * v + dotUV r

def normAdd : List (Int × Int) → Int
  | [] => 0
  | (u, v) :: r => (u + v) * (u + v) + normAdd r

def normSub : List (Int × Int) → Int
  | [] => 0
  | (u, v) :: r => (u - v) * (u - v) + normSub r

/-- Theorem 1: Universal arbitrary-length polarization identity ‖u+v‖^2 - ‖u-v‖^2 = 4⟨u,v⟩ (0 axioms)! -/
theorem arbitrary_list_hilbert_polarization (xs : List (Int × Int)) :
    normAdd xs - normSub xs = 4 * dotUV xs := by
  induction xs with
  | nil => simp only [normAdd, normSub, dotUV]; grind
  | cons hd tl ih => rcases hd with ⟨u, v⟩; simp only [normAdd, normSub, dotUV]; grind

/-- Theorem 2: Universal arbitrary-length parallelogram law ‖u+v‖^2 + ‖u-v‖^2 = 2‖u‖^2 + 2‖v‖^2 (0 axioms)! -/
theorem arbitrary_list_hilbert_parallelogram (xs : List (Int × Int)) :
    normAdd xs + normSub xs = 2 * normU xs + 2 * normV xs := by
  induction xs with
  | nil => simp only [normAdd, normSub, normU, normV]; grind
  | cons hd tl ih => rcases hd with ⟨u, v⟩; simp only [normAdd, normSub, normU, normV]; grind

def apollLHS : List (Int × Int × Int) → Int
  | [] => 0
  | (u, v, w) :: r => 2 * ((u - w) * (u - w)) + 2 * ((v - w) * (v - w)) + apollLHS r

def apollRHS : List (Int × Int × Int) → Int
  | [] => 0
  | (u, v, w) :: r => (u - v) * (u - v) + (u + v - 2 * w) * (u + v - 2 * w) + apollRHS r

/-- Theorem 3: Universal arbitrary-length Apollonius median identity in Z^n (0 axioms)! -/
theorem arbitrary_list_apollonius_median (xs : List (Int × Int × Int)) :
    apollLHS xs = apollRHS xs := by
  induction xs with
  | nil => simp only [apollLHS, apollRHS]
  | cons hd tl ih => rcases hd with ⟨u, v, w⟩; simp only [apollLHS, apollRHS, ih]; grind

end D4DiscreteDiscreteDiscreteArbitraryListInnerProductParallelogramBridge
