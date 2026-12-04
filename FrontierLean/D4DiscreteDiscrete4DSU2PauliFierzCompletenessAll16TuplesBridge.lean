/-
  D4DiscreteDiscrete4DSU2PauliFierzCompletenessAll16TuplesBridge.lean
  Constructive Flagship Bridge #748 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  Exact SU(2) Pauli Matrix Fierz Completeness Identity Across ALL 16 Index Tuples (i, j, k, l) ∈ Fin 2^4:
  With complex Gaussian entries (re, im) for σ_1 = [[0,1],[1,0]], σ_2 = [[0,-i],[i,0]], σ_3 = [[1,0],[0,-1]]:
  - EXACT FIERZ COMPLETENESS (ALL 16 tuples):
      Σ_{a=1}^3 (σ_a)_{ij} (σ_a)_{kl} = (2 δ_{il} δ_{jk} - δ_{ij} δ_{kl}, 0)!
  - Exact Casimir contraction (k = j): Σ_{a=1}^3 (σ_a^2)_{il} = 3 δ_{il} (C_2(fund SU(2)) = 3/4)!
  - Exact trace orthogonality: tr(σ_a σ_b) = 2 δ_{ab} across all 9 pairs!
-/

namespace D4DiscreteDiscrete4DSU2PauliFierzCompletenessAll16TuplesBridge

abbrev CInt := Int × Int

def cadd (z w : CInt) : CInt := (z.1 + w.1, z.2 + w.2)
def cmul (z w : CInt) : CInt := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

def sigma (a : Fin 3) (i j : Fin 2) : CInt :=
  match a.val, i.val, j.val with
  | 0, 0, 1 => (1, 0)  | 0, 1, 0 => (1, 0)
  | 1, 0, 1 => (0, -1) | 1, 1, 0 => (0, 1)
  | 2, 0, 0 => (1, 0)  | 2, 1, 1 => (-1, 0)
  | _, _, _ => (0, 0)

def kron (a b : Fin 2) : Int := if a == b then 1 else 0

def fierzLHS (i j k l : Fin 2) : CInt :=
  cadd (cadd (cmul (sigma 0 i j) (sigma 0 k l)) (cmul (sigma 1 i j) (sigma 1 k l)))
       (cmul (sigma 2 i j) (sigma 2 k l))

/-- Theorem 1: EXACT SU(2) PAULI FIERZ COMPLETENESS across ALL 16 index tuples (i, j, k, l) ∈ Fin 2^4! -/
theorem su2_pauli_fierz_completeness_all_16 :
    ∀ i j k l : Fin 2,
      fierzLHS i j k l = (2 * kron i l * kron j k - kron i j * kron k l, 0) := by
  decide

/-- Theorem 2: Exact fundamental Casimir contraction Σ_a (σ_a^2)_{il} = 3 δ_{il} (4*C_2 = 3)! -/
theorem su2_pauli_casimir_contraction_3 :
    ∀ i l : Fin 2,
      cadd (fierzLHS i 0 0 l) (fierzLHS i 1 1 l) = (3 * kron i l, 0) := by
  decide

/-- Theorem 3: Exact Pauli trace orthogonality tr(σ_a σ_b) = 2 δ_{ab} across all 9 pairs! -/
theorem su2_pauli_trace_orthogonality_all_9 :
    ∀ a b : Fin 3,
      let tr := cadd (cadd (cmul (sigma a 0 0) (sigma b 0 0)) (cmul (sigma a 0 1) (sigma b 1 0)))
                     (cadd (cmul (sigma a 1 0) (sigma b 0 1)) (cmul (sigma a 1 1) (sigma b 1 1)))
      tr = (if a == b then 2 else 0, 0) := by
  decide

end D4DiscreteDiscrete4DSU2PauliFierzCompletenessAll16TuplesBridge
