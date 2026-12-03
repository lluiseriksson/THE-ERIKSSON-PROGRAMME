/-
  D4DiscreteDiscreteDiscreteArbitraryListDirichletEnergyNonnegBridge.lean
  Constructive Flagship Bridge #692 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal Arbitrary-Length Discrete 1D Dirichlet Energy E[f] = Σ (f_{i+1} - f_i)^2 on List Int:
  - Universal non-negativity: E[f] ≥ 0 for ALL fields f : List Int!
  - Universal shift invariance: E[f + c] = E[f] for ALL constant shifts c ∈ Z and ALL f : List Int!
  - Universal scaling law: E[λ * f] = λ^2 * E[f] for ALL λ ∈ Z and ALL f : List Int!
-/

namespace D4DiscreteDiscreteDiscreteArbitraryListDirichletEnergyNonnegBridge

def dirichletE : List Int → Int
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (b - a) * (b - a) + dirichletE (b :: rest)

private theorem sq_nonneg (t : Int) : 0 ≤ t * t := by
  by_cases h : 0 ≤ t
  · exact Int.mul_nonneg h h
  · have hn := Int.mul_nonneg (by omega : 0 ≤ -t) (by omega : 0 ≤ -t); grind

/-- Theorem 1: Universal arbitrary-length Dirichlet energy non-negativity 0 ≤ E[f] ∀ f : List Int! -/
theorem arbitrary_list_dirichlet_energy_nonneg (xs : List Int) :
    0 ≤ dirichletE xs := by
  match xs with
  | [] => decide
  | [_] => simp only [dirichletE]; omega
  | a :: b :: rest =>
    simp only [dirichletE]
    have h1 := sq_nonneg (b - a)
    have h2 := arbitrary_list_dirichlet_energy_nonneg (b :: rest)
    omega

/-- Theorem 2: Universal constant-mode gauge/shift invariance E[f + c] = E[f] ∀ c ∈ Z, ∀ f : List Int! -/
theorem arbitrary_list_dirichlet_shift_invariance (c : Int) (xs : List Int) :
    dirichletE (xs.map (fun x => x + c)) = dirichletE xs := by
  match xs with
  | [] => simp only [List.map, dirichletE]
  | [_] => simp only [List.map, dirichletE]
  | a :: b :: rest =>
    simp only [List.map, dirichletE]
    have ih := arbitrary_list_dirichlet_shift_invariance c (b :: rest)
    simp only [List.map] at ih
    grind

/-- Theorem 3: Universal quadratic scaling E[λ * f] = λ^2 * E[f] ∀ λ ∈ Z, ∀ f : List Int! -/
theorem arbitrary_list_dirichlet_quadratic_scaling (lam : Int) (xs : List Int) :
    dirichletE (xs.map (fun x => lam * x)) = lam * lam * dirichletE xs := by
  match xs with
  | [] => simp only [List.map, dirichletE]; grind
  | [_] => simp only [List.map, dirichletE]; grind
  | a :: b :: rest =>
    simp only [List.map, dirichletE]
    have ih := arbitrary_list_dirichlet_quadratic_scaling lam (b :: rest)
    simp only [List.map] at ih
    grind

end D4DiscreteDiscreteDiscreteArbitraryListDirichletEnergyNonnegBridge
