/-
  D4DiscreteDiscreteDirichlet4SiteChainGreensTentKernelBridge.lean
  Constructive Flagship Bridge #362 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  Exact 4-Site 1D Dirichlet Lattice Green's Function (M-Matrix Inverse Positivity):
    L_4 = tridiag(-1, 2, -1),   5 * G_4 = [[4, 3, 2, 1], [3, 6, 4, 2], [2, 4, 6, 3], [1, 2, 3, 4]]
  - Exact inverse L_4 * (5 G_4) = 5 I_4 across ALL 16 matrix entries,
  - Exact strict entrywise positivity G_4(i, j) > 0 ∀ i, j (discrete maximum principle / M-matrix!),
  - Exact symmetry G(i, j) = G(j, i) & interior peak G(1,1) = G(2,2) = 6/5 > G(0,0) = G(3,3) = 4/5!
-/

namespace D4DiscreteDiscreteDirichlet4SiteChainGreensTentKernelBridge

def L4 (i j : Fin 4) : Int :=
  if i = j then 2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0

def G4 (i j : Fin 4) : Int :=
  let a := min (i.val + 1) (j.val + 1)
  let b := max (i.val + 1) (j.val + 1)
  (a * (5 - b) : Int)

/-- Theorem 1: Exact Dirichlet 4-site inverse L_4 * (5 G_4) = 5 I_4 across all 16 entries (0 axioms)! -/
theorem dirichlet4_greens_exact_inverse :
    ∀ i j : Fin 4,
      L4 i 0 * G4 0 j + L4 i 1 * G4 1 j + L4 i 2 * G4 2 j + L4 i 3 * G4 3 j =
      (if i = j then 5 else 0) := by
  decide

/-- Theorem 2: Exact M-matrix strict entrywise positivity & symmetry G_4(i,j) = G_4(j,i) > 0 (0 axioms)! -/
theorem dirichlet4_greens_strictly_positive_and_symmetric :
    ∀ i j : Fin 4, 0 < G4 i j ∧ G4 i j = G4 j i := by
  decide

/-- Theorem 3: Exact Green's trace Tr(5 G_4) = 4 + 6 + 6 + 4 = 20 (so Tr(G_4) = 4) & interior peak (0 axioms)! -/
theorem dirichlet4_greens_trace_and_peak :
    G4 0 0 + G4 1 1 + G4 2 2 + G4 3 3 = 20 ∧
    G4 1 1 = 6 ∧ G4 2 2 = 6 ∧ G4 0 0 = 4 ∧ G4 3 3 = 4 := by
  decide

end D4DiscreteDiscreteDirichlet4SiteChainGreensTentKernelBridge
