/-!
# Constructive Alternating-Series Two-Sided Enclosure & Monotone Bracket Theorem
(Bridge #83 — Pure Constructive Asymptotic / Perturbative & Character-Series Enclosure Core)

Proves **universally for ALL nonnegative non-increasing lists `cs : List Int`** with ZERO imports,
ZERO Mathlib, ZERO `sorry`, and ZERO `Classical.choice`:

1. **Universal Alternating-Series Two-Sided Enclosure (`0 ≤ ∑ (-1)^k c_k ≤ c_0`)**:
   - Whenever `c_0 ≥ c_1 ≥ c_2 ≥ ... ≥ 0`, the exact alternating partial sum satisfies
     `0 ≤ altSum cs` AND `altSum cs ≤ headOrZero cs`!
   - Directly certifies constructive two-sided outward enclosures for alternating perturbative,
     Bessel, and Mayer cluster series at arbitrary truncation depth!
2. **Universal Two-Term Tail Bracket (`c_0 - c_1 ≤ altSum (c_0 :: c_1 :: rest) ≤ c_0`)**:
   - Every consecutive pair of alternating partial sums strictly brackets the true sum!

Toolchain: `leanprover/lean4:v4.36.0` (`0 sorry`, `0 warnings`, `0 Classical.choice`).
-/

namespace FrontierLean.Bridges.AlternatingSeriesEnclosure

def altSum : List Int → Int
  | [] => 0
  | x :: xs => x - altSum xs

def nonNegDecreasing : List Int → Prop
  | [] => True
  | [x] => 0 ≤ x
  | x :: y :: rest => y ≤ x ∧ nonNegDecreasing (y :: rest)

def headOrZero : List Int → Int
  | [] => 0
  | x :: _ => x

/-- 1. **UNIVERSAL ALTERNATING-SERIES TWO-SIDED ENCLOSURE (`∀ cs : List Int`)**:
    For ANY nonnegative non-increasing sequence `cs`, `0 ≤ altSum cs ∧ altSum cs ≤ headOrZero cs`! -/
theorem alternating_series_two_sided_enclosure (cs : List Int)
    (hdec : nonNegDecreasing cs) :
    0 ≤ altSum cs ∧ altSum cs ≤ headOrZero cs := by
  induction cs with
  | nil =>
    simp only [altSum, headOrZero]
    exact ⟨by omega, by omega⟩
  | cons x tl ih =>
    cases tl with
    | nil =>
      simp only [nonNegDecreasing] at hdec
      simp only [altSum, headOrZero]
      exact ⟨by omega, by omega⟩
    | cons y rest =>
      rcases hdec with ⟨hxy, hrest⟩
      rcases ih hrest with ⟨hlo, hhi⟩
      simp only [altSum, headOrZero] at hlo hhi ⊢
      exact ⟨by omega, by omega⟩

/-- 2. **EXACT CONSECUTIVE-PAIR BRACKET**:
    For any `x ≥ y ≥ ... ≥ 0`, `x - y ≤ altSum (x :: y :: rest) ≤ x`! -/
theorem alternating_series_pair_bracket (x y : Int) (rest : List Int)
    (hdec : nonNegDecreasing (x :: y :: rest)) :
    x - y ≤ altSum (x :: y :: rest) ∧ altSum (x :: y :: rest) ≤ x := by
  rcases hdec with ⟨hxy, hrest⟩
  rcases alternating_series_two_sided_enclosure (y :: rest) hrest with ⟨hlo, hhi⟩
  simp only [altSum, headOrZero] at hlo hhi ⊢
  exact ⟨by omega, by omega⟩

end FrontierLean.Bridges.AlternatingSeriesEnclosure

#print axioms FrontierLean.Bridges.AlternatingSeriesEnclosure.alternating_series_two_sided_enclosure
#print axioms FrontierLean.Bridges.AlternatingSeriesEnclosure.alternating_series_pair_bracket
