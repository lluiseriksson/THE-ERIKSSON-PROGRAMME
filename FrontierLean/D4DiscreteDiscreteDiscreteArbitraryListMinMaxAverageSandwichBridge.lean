/-
  D4DiscreteDiscreteDiscreteArbitraryListMinMaxAverageSandwichBridge.lean
  Constructive Flagship Bridge #739 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal Arbitrary-Length List Average Sandwich & Uniform Bounding Theorem (Constructive Induction):
  - Lower bound: (∀ x ∈ xs, m ≤ x) → xs.length * m ≤ sumL xs  ∀ xs : List Int!
  - Upper bound: (∀ x ∈ xs, x ≤ M) → sumL xs ≤ xs.length * M  ∀ xs : List Int!
  - Exact constant-list evaluation: (∀ x ∈ xs, x = c) → sumL xs = xs.length * c!
-/

namespace D4DiscreteDiscreteDiscreteArbitraryListMinMaxAverageSandwichBridge

def sumL : List Int → Int
  | [] => 0
  | x :: rest => x + sumL rest

/-- Theorem 1: Universal arbitrary-length lower average bound (∀ x ∈ xs, m ≤ x) → N * m ≤ Σ xs! -/
theorem arbitrary_list_lower_average_bound (m : Int) (xs : List Int)
    (hlo : ∀ x, x ∈ xs → m ≤ x) :
    (xs.length : Int) * m ≤ sumL xs := by
  induction xs with
  | nil => simp only [List.length_nil, sumL]; omega
  | cons x rest ih =>
    simp only [List.length_cons, sumL]
    have hx : m ≤ x := hlo x (List.Mem.head rest)
    have ht : (rest.length : Int) * m ≤ sumL rest := ih (fun y hy => hlo y (List.Mem.tail x hy))
    have hc : ((rest.length + 1 : Nat) : Int) = (rest.length : Int) + 1 := by omega
    rw [hc]; grind

/-- Theorem 2: Universal arbitrary-length upper average bound (∀ x ∈ xs, x ≤ M) → Σ xs ≤ N * M! -/
theorem arbitrary_list_upper_average_bound (M : Int) (xs : List Int)
    (hhi : ∀ x, x ∈ xs → x ≤ M) :
    sumL xs ≤ (xs.length : Int) * M := by
  induction xs with
  | nil => simp only [List.length_nil, sumL]; omega
  | cons x rest ih =>
    simp only [List.length_cons, sumL]
    have hx : x ≤ M := hhi x (List.Mem.head rest)
    have ht : sumL rest ≤ (rest.length : Int) * M := ih (fun y hy => hhi y (List.Mem.tail x hy))
    have hc : ((rest.length + 1 : Nat) : Int) = (rest.length : Int) + 1 := by omega
    rw [hc]; grind

/-- Theorem 3: Universal constant-list exact sum (∀ x ∈ xs, x = c) → Σ xs = N * c! -/
theorem arbitrary_list_constant_sum_exact (c : Int) (xs : List Int)
    (hc : ∀ x, x ∈ xs → x = c) :
    sumL xs = (xs.length : Int) * c := by
  have h1 := arbitrary_list_lower_average_bound c xs (fun x hx => by rw [hc x hx]; omega)
  have h2 := arbitrary_list_upper_average_bound c xs (fun x hx => by rw [hc x hx]; omega)
  omega

end D4DiscreteDiscreteDiscreteArbitraryListMinMaxAverageSandwichBridge
