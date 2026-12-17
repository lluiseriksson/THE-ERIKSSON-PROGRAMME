/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-1BE1YEH6BD84FS4Q/
  Paper: Complete Monotonicity Phase Diagram of Renyi Multi-Entropy: Arbitrary-Party Renyi-2 Positivity, Universal Single-Party Saturation, and Antisymmetric Non-Positivity
  Source: papers/2026/12/1B/ARR-2026-1BE1YEH6BD84FS4Q/src/lean/MultiEntropy/Basic.lean (2026-12-17)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-!
# Basic Spectral & Algebraic Primitives (Pure `Init`, Lean 4.36.0)

Universal finite-sum inequalities underlying the Renyi-2 replica-boundary
deficit (Theorem 1) and the single-party contraction bound (Theorem 2).
Zero external dependencies; strictly constructive (`propext`, `Quot.sound` only).
-/

namespace MultiEntropy

def sumList : List Int → Int
  | [] => 0
  | x :: xs => x + sumList xs

def sumSqList : List Int → Int
  | [] => 0
  | x :: xs => x * x + sumSqList xs

def offDiagSum : List Int → Int
  | [] => 0
  | x :: xs => x * sumList xs + offDiagSum xs

def AllNonneg : List Int → Prop
  | [] => True
  | x :: xs => 0 ≤ x ∧ AllNonneg xs

def AllZero : List Int → Prop
  | [] => True
  | x :: xs => x = 0 ∧ AllZero xs

def ExistsPos : List Int → Prop
  | [] => False
  | x :: xs => 0 < x ∨ ExistsPos xs

def AtMostOnePos : List Int → Prop
  | [] => True
  | x :: xs => (x = 0 ∧ AtMostOnePos xs) ∨ (0 < x ∧ AllZero xs)

/-- Sum of an all-zero list vanishes. -/
theorem sumList_eq_zero_of_allZero : ∀ {xs : List Int}, AllZero xs → sumList xs = 0
  | [], _ => rfl
  | x :: xs, ⟨hx, hxs⟩ => by
    simp only [sumList, hx, sumList_eq_zero_of_allZero hxs]
    decide

/-- Non-negative lists have non-negative sums. -/
theorem sumList_nonneg : ∀ {xs : List Int}, AllNonneg xs → 0 ≤ sumList xs
  | [], _ => Int.le_refl 0
  | x :: xs, ⟨hx, hxs⟩ => by
    have hrest := sumList_nonneg hxs
    simp only [sumList]
    omega

/-- Non-negative lists with vanishing sum are all-zero. -/
theorem allZero_of_sumList_eq_zero : ∀ {xs : List Int}, AllNonneg xs → sumList xs = 0 → AllZero xs
  | [], _, _ => trivial
  | x :: xs, ⟨hx, hxs⟩, hsum => by
    have hrest := sumList_nonneg hxs
    simp only [sumList] at hsum
    have hx0 : x = 0 := by omega
    have hrest0 : sumList xs = 0 := by omega
    exact ⟨hx0, allZero_of_sumList_eq_zero hxs hrest0⟩

/-- Off-diagonal cross-sum is non-negative for non-negative spectra. -/
theorem offDiagSum_nonneg : ∀ {xs : List Int}, AllNonneg xs → 0 ≤ offDiagSum xs
  | [], _ => Int.le_refl 0
  | x :: xs, ⟨hx, hxs⟩ => by
    have h1 : 0 ≤ x * sumList xs := Int.mul_nonneg hx (sumList_nonneg hxs)
    have h2 : 0 ≤ offDiagSum xs := offDiagSum_nonneg hxs
    simp only [offDiagSum]
    omega

/-- Exact identity `(sum xs)^2 = sum(x^2) + 2 * sum_{i<j} x_i x_j`. -/
theorem sq_sum_eq_sumSq_add_two_offDiag :
    ∀ xs : List Int, sumList xs * sumList xs = sumSqList xs + 2 * offDiagSum xs
  | [] => rfl
  | x :: xs => by
    have ih := sq_sum_eq_sumSq_add_two_offDiag xs
    simp only [sumList, sumSqList, offDiagSum]
    have h1 : (x + sumList xs) * (x + sumList xs) =
        x * x + 2 * (x * sumList xs) + sumList xs * sumList xs := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (sumList xs) x]
      omega
    rw [h1, ih]
    omega

/-- Universal PSD trace-squared monotonicity: `Tr(M^2) ≤ (Tr M)^2`. -/
theorem sumSq_le_sq_sum {xs : List Int} (h : AllNonneg xs) :
    sumSqList xs ≤ sumList xs * sumList xs := by
  rw [sq_sum_eq_sumSq_add_two_offDiag xs]
  have hoff := offDiagSum_nonneg h
  omega

/-- Strict positivity: any non-negative spectrum with a positive entry satisfies `Tr(M^2) > 0`. -/
theorem sumSq_pos_of_existsPos :
    ∀ {xs : List Int}, AllNonneg xs → ExistsPos xs → 0 < sumSqList xs
  | [], _, h => False.elim h
  | x :: xs, ⟨_, hxs⟩, Or.inl hpos => by
    have hsq : 0 < x * x := Int.mul_pos hpos hpos
    have hrest : 0 ≤ sumSqList xs := by
      clear hpos hsq
      induction xs with
      | nil => exact Int.le_refl 0
      | cons y ys ih =>
        simp only [sumSqList]
        have hy := Int.mul_nonneg hxs.1 hxs.1
        have hys := ih hxs.2
        omega
    simp only [sumSqList]
    omega
  | x :: xs, ⟨hx, hxs⟩, Or.inr hex => by
    have hsq : 0 ≤ x * x := Int.mul_nonneg hx hx
    have hrest : 0 < sumSqList xs := sumSq_pos_of_existsPos hxs hex
    simp only [sumSqList]
    omega

/-- Any all-zero list has at most one positive entry. -/
theorem atMostOnePos_of_allZero : ∀ {xs : List Int}, AllZero xs → AtMostOnePos xs
  | [], _ => trivial
  | _ :: _, ⟨hx, hxs⟩ => Or.inl ⟨hx, atMostOnePos_of_allZero hxs⟩

/-- Vanishing of the off-diagonal sum iff at most one eigenvalue is positive (rank ≤ 1). -/
theorem offDiagSum_eq_zero_iff_atMostOnePos :
    ∀ {xs : List Int}, AllNonneg xs → (offDiagSum xs = 0 ↔ AtMostOnePos xs)
  | [], _ => ⟨fun _ => trivial, fun _ => rfl⟩
  | x :: xs, ⟨hx, hxs⟩ => by
    constructor
    · intro hoff
      simp only [offDiagSum] at hoff
      have h1 : 0 ≤ x * sumList xs := Int.mul_nonneg hx (sumList_nonneg hxs)
      have h2 : 0 ≤ offDiagSum xs := offDiagSum_nonneg hxs
      have hprod : x * sumList xs = 0 := by omega
      have htail : offDiagSum xs = 0 := by omega
      cases Int.mul_eq_zero.mp hprod with
      | inl hx0 =>
        exact Or.inl ⟨hx0, (offDiagSum_eq_zero_iff_atMostOnePos hxs).mp htail⟩
      | inr hsum0 =>
        by_cases hx0 : x = 0
        · exact Or.inl ⟨hx0, (offDiagSum_eq_zero_iff_atMostOnePos hxs).mp htail⟩
        · have hxpos : 0 < x := by omega
          exact Or.inr ⟨hxpos, allZero_of_sumList_eq_zero hxs hsum0⟩
    · intro hrank
      simp only [offDiagSum]
      cases hrank with
      | inl h0 =>
        rw [h0.1, Int.zero_mul, Int.zero_add]
        exact (offDiagSum_eq_zero_iff_atMostOnePos hxs).mpr h0.2
      | inr h1 =>
        have hsum0 := sumList_eq_zero_of_allZero h1.2
        rw [hsum0, Int.mul_zero, Int.zero_add]
        exact (offDiagSum_eq_zero_iff_atMostOnePos hxs).mpr (atMostOnePos_of_allZero h1.2)

/-- Exact equality characterization: `Tr(M^2) = (Tr M)^2 ↔ rank(M) ≤ 1`. -/
theorem sumSq_eq_sq_sum_iff_atMostOnePos {xs : List Int} (h : AllNonneg xs) :
    sumSqList xs = sumList xs * sumList xs ↔ AtMostOnePos xs := by
  rw [sq_sum_eq_sumSq_add_two_offDiag xs]
  constructor
  · intro heq
    have hoff : offDiagSum xs = 0 := by omega
    exact (offDiagSum_eq_zero_iff_atMostOnePos h).mp hoff
  · intro hrank
    have hoff : offDiagSum xs = 0 := (offDiagSum_eq_zero_iff_atMostOnePos h).mpr hrank
    omega

private def pairDiffSq (a : Int) : List Int → Int
  | [] => 0
  | y :: ys => (a - y) * (a - y) + pairDiffSq a ys

private theorem pairDiffSq_nonneg (a : Int) : ∀ ys : List Int, 0 ≤ pairDiffSq a ys
  | [] => Int.le_refl 0
  | y :: ys => by
    simp only [pairDiffSq]
    have h1 : 0 ≤ (a - y) * (a - y) := by
      if hp : 0 ≤ a - y then
        exact Int.mul_nonneg hp hp
      else
        have hneg : 0 ≤ -(a - y) := by omega
        have hmul := Int.mul_nonneg hneg hneg
        rw [Int.neg_mul_neg] at hmul
        exact hmul
    have h2 := pairDiffSq_nonneg a ys
    omega

private theorem pairDiffSq_expand (a : Int) :
    ∀ ys : List Int,
      pairDiffSq a ys = (ys.length : Int) * (a * a) - 2 * (a * sumList ys) + sumSqList ys
  | [] => by simp [pairDiffSq, sumList, sumSqList]
  | y :: ys => by
    have ih := pairDiffSq_expand a ys
    simp only [pairDiffSq, List.length_cons, sumList, sumSqList]
    have hsq : (a - y) * (a - y) = a * a - 2 * (a * y) + y * y := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y a]
      omega
    have hlen : ((ys.length + 1 : Nat) : Int) = (ys.length : Int) + 1 := by omega
    rw [hsq, ih, hlen, Int.add_mul, Int.one_mul, Int.mul_add]
    omega

/-- Exact Lagrange identity `len * sum(x^2) - (sum x)^2 ≥ 0`, yielding the sharp
Cauchy-Schwarz rank bound `(Tr M)^2 ≤ rank(M) * Tr(M^2)`. -/
theorem sq_sum_le_len_mul_sumSq :
    ∀ xs : List Int, sumList xs * sumList xs ≤ (xs.length : Int) * sumSqList xs
  | [] => Int.le_refl 0
  | x :: xs => by
    have ih := sq_sum_le_len_mul_sumSq xs
    have hpair := pairDiffSq_nonneg x xs
    have hexp := pairDiffSq_expand x xs
    simp only [List.length_cons, sumList, sumSqList]
    have hlen : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := Int.natCast_succ xs.length
    rw [hlen]
    have h1 : (x + sumList xs) * (x + sumList xs) =
        x * x + 2 * (x * sumList xs) + sumList xs * sumList xs := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (sumList xs) x]
      omega
    have h2 : ((xs.length : Int) + 1) * (x * x + sumSqList xs) =
        x * x + (xs.length : Int) * (x * x) + sumSqList xs + (xs.length : Int) * sumSqList xs := by
      rw [Int.add_mul, Int.one_mul, Int.mul_add]
      omega
    rw [h1, h2]
    have hstep1 : 2 * (x * sumList xs) ≤ (xs.length : Int) * (x * x) + sumSqList xs := by
      have hsub : 0 ≤ (xs.length : Int) * (x * x) - 2 * (x * sumList xs) + sumSqList xs := by
        rw [← hexp]; exact hpair
      exact Int.le_of_sub_nonneg (by
        have hrew : (xs.length : Int) * (x * x) + sumSqList xs - 2 * (x * sumList xs) =
            (xs.length : Int) * (x * x) - 2 * (x * sumList xs) + sumSqList xs := by omega
        rw [hrew]; exact hsub)
    have hstep2 : x * x + 2 * (x * sumList xs) ≤
        x * x + ((xs.length : Int) * (x * x) + sumSqList xs) :=
      Int.add_le_add_left hstep1 (x * x)
    have hstep3 : x * x + 2 * (x * sumList xs) + sumList xs * sumList xs ≤
        x * x + ((xs.length : Int) * (x * x) + sumSqList xs) + (xs.length : Int) * sumSqList xs :=
      Int.add_le_add hstep2 ih
    rw [← Int.add_assoc (x * x)] at hstep3
    exact hstep3

end MultiEntropy
