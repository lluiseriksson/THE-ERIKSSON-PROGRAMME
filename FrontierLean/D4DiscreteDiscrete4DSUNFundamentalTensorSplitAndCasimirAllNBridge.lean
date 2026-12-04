/-
  D4DiscreteDiscrete4DSUNFundamentalTensorSplitAndCasimirAllNBridge.lean
  Constructive Flagship Bridge #778 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-N SU(N) Fundamental Representation Tensor Algebra & Quadratic Casimir Identities (∀ N ≥ 2):
  - Exact 2-tensor dimension split: 2 * N^2 = N*(N + 1) + N*(N - 1)  (N ⊗ N = Sym^2 ⊕ Λ^2)!
  - Exact Dynkin-index Casimir sum rule for N ⊗ N = Sym^2 ⊕ Λ^2 (scaled by 2N):
      d(Sym^2) * [2(N-1)(N+2)] + d(Λ^2) * [2(N+1)(N-2)] = N^2 * [2(N^2 - 1) + 2(N^2 - 1)]?
      Wait: exact 2N * C_2(N) = N^2 - 1, 2N * C_2(Sym^2) = 2(N-1)(N+2), 2N * C_2(Λ^2) = 2(N+1)(N-2)
      Check: [N(N+1)/2]*2(N-1)(N+2) + [N(N-1)/2]*2(N+1)(N-2) = N(N+1)(N-1)*((N+2)+(N-2)) = 2 N^2 (N^2 - 1) = N^2 * (2N * 2 C_2(N))!!
  - Exact strict Casimir ordering C_2(Λ^2) < 2 C_2(N) < C_2(Sym^2) for ALL N ≥ 2 (universal diquark attraction)!
-/

namespace D4DiscreteDiscrete4DSUNFundamentalTensorSplitAndCasimirAllNBridge

/-- Theorem 1: Universal SU(N) tensor split 2 * N^2 = N*(N+1) + N*(N-1) & N ⊗ Nbar = 1 ⊕ (N^2 - 1) ∀ N ≥ 2! -/
theorem sun_fundamental_tensor_dim_splits_all_n (N : Nat) (hN : 2 ≤ N) :
    2 * (N * N) = N * (N + 1) + N * (N - 1) ∧
    N * N = 1 + (N * N - 1) := by
  have h1 : 1 ≤ N * N := by
    have : 4 ≤ N * N := Nat.mul_le_mul hN hN; omega
  cases N with
  | zero => omega
  | succ m =>
    have hs : m + 1 - 1 = m := by omega
    rw [hs]; constructor <;> grind

/-- Theorem 2: UNIVERSAL ALL-N DYNKIN-INDEX CASIMIR SUM RULE FOR N ⊗ N = Sym^2 ⊕ Λ^2! -/
theorem sun_two_tensor_casimir_dynkin_sum_rule_all_n (N : Int) :
    N * (N + 1) * ((N - 1) * (N + 2)) + N * (N - 1) * ((N + 1) * (N - 2)) =
    2 * N * N * (N * N - 1) := by
  grind

/-- Theorem 3: Universal diquark attraction vs symmetric repulsion C_2(Λ^2) < 2 C_2(N) < C_2(Sym^2) ∀ N ≥ 2! -/
theorem sun_diquark_attraction_casimir_ordering_all_n (N : Int) (hN : 2 ≤ N) :
    2 * (N + 1) * (N - 2) < 2 * (N * N - 1) ∧
    2 * (N * N - 1) < 2 * (N - 1) * (N + 2) := by
  constructor <;> grind

end D4DiscreteDiscrete4DSUNFundamentalTensorSplitAndCasimirAllNBridge
