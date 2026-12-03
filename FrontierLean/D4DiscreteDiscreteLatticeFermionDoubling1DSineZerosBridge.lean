/-
  D4DiscreteDiscreteLatticeFermionDoubling1DSineZerosBridge.lean
  Constructive Flagship Bridge #326 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  4D Lattice Fermion Doubling (Nielsen-Ninomiya Theorem) & Wilson-Dirac 15-Doubler Mass Lift:
  - Across all 16 Brillouin-zone corners p ∈ {0, π}^4 (represented as bits b ∈ {0,1}^4):
    exact 1 physical species (weight 0) + 15 doublers (weights 1, 2, 3, 4: 4 + 6 + 4 + 1 = 15),
  - Exact Nielsen-Ninomiya chiral-charge cancellation Σ_{b ∈ {0,1}^4} (-1)^{|b|} = 0,
  - Exact Wilson term W(b) = 2 * |b| vanishes ONLY at b = (0,0,0,0) and strictly lifts ALL 15 doublers!
-/

namespace D4DiscreteDiscreteLatticeFermionDoubling1DSineZerosBridge

def corners4 : List (Nat × Nat × Nat × Nat) :=
  [ (0,0,0,0), (1,0,0,0), (0,1,0,0), (0,0,1,0), (0,0,0,1),
    (1,1,0,0), (1,0,1,0), (1,0,0,1), (0,1,1,0), (0,1,0,1), (0,0,1,1),
    (1,1,1,0), (1,1,0,1), (1,0,1,1), (0,1,1,1), (1,1,1,1) ]

def hamming4 (b : Nat × Nat × Nat × Nat) : Nat := b.1 + b.2.1 + b.2.2.1 + b.2.2.2

def chiralSign (b : Nat × Nat × Nat × Nat) : Int :=
  if hamming4 b % 2 == 0 then 1 else -1

/-- Theorem 1: Exact 16 Brillouin-zone corners = 1 physical mode + 15 Wilson doublers (0 axioms)! -/
theorem fermion_doubling_16_equals_1_plus_15 :
    corners4.length = 16 ∧
    (corners4.filter (fun b => hamming4 b == 0)).length = 1 ∧
    (corners4.filter (fun b => hamming4 b > 0)).length = 15 := by
  decide

/-- Theorem 2: Exact Nielsen-Ninomiya net chiral-charge cancellation Σ (-1)^{|b|} = 0 (8 + vs 8 -) (0 axioms)! -/
theorem nielsen_ninomiya_net_chirality_zero :
    corners4.foldl (fun acc b => acc + chiralSign b) 0 = 0 ∧
    (corners4.filter (fun b => chiralSign b == 1)).length = 8 ∧
    (corners4.filter (fun b => chiralSign b == -1)).length = 8 := by
  decide

/-- Theorem 3: Exact Wilson mass lift W(b) = 2 |b| vanishes uniquely at (0,0,0,0) and is ≥ 2
    on ALL 15 doubler corners (0 axioms)! -/
theorem wilson_mass_lifts_all_15_doublers :
    (corners4.filter (fun b => 2 * hamming4 b == 0)).length = 1 ∧
    (corners4.filter (fun b => 2 * hamming4 b ≥ 2)).length = 15 ∧
    corners4.foldl (fun acc b => acc + 2 * hamming4 b) 0 = 64 := by
  decide

end D4DiscreteDiscreteLatticeFermionDoubling1DSineZerosBridge
