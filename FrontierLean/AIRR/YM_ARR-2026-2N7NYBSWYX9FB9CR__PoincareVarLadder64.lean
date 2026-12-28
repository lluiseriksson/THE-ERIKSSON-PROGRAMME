-- Constructive Lean 4.36.0 port (TEP-BUILDER v2) of ARR-2026-2N7NYBSWYX9FB9CR (src/lean/Basic.lean).
-- Tactic-only changes replace Classical.choice-emitting tactics (grind/omega-on-iff/simp)
-- with constructive Int/Nat steps; all theorem statements and types are preserved verbatim.

/-!
Finite and elementary facts used by paper/main.tex.  Pure Lean core, no Mathlib.

Not formalised: the word identity, the matrix lemma, every analytic estimate, the moment iteration that
produces the coefficients in `Data.lean`, and the passage from the star criterion to the mass gap.
-/

namespace M4P64

/-! ### Star criterion (Theorem 2.1), with `c = p / q` -/

/-- `lambda(c) < 1` with positive denominator is `10 c + 12 c^2 < 1`. -/
private theorem star_sum_eq (p q : Nat) :
    6 * (p * q) + 6 * (p * p) + (4 * (p * q) + 6 * (p * p)) = 10 * (p * q) + 12 * (p * p) := by
  calc 6 * (p * q) + 6 * (p * p) + (4 * (p * q) + 6 * (p * p))
      = (6 * (p * q) + 4 * (p * q)) + (6 * (p * p) + 6 * (p * p)) := by
        rw [Nat.add_assoc, Nat.add_left_comm (6 * (p * p)), ← Nat.add_assoc]
    _ = (6 + 4) * (p * q) + (6 + 6) * (p * p) := by rw [Nat.add_mul, Nat.add_mul]
    _ = 10 * (p * q) + 12 * (p * p) := rfl

theorem star_iff (p q : Nat) :
    (4 * (p * q) + 6 * (p * p) < q * q ∧
      6 * (p * q) + 6 * (p * p) < q * q - (4 * (p * q) + 6 * (p * p))) ↔
    10 * (p * q) + 12 * (p * p) < q * q := by
  constructor
  · rintro ⟨_, h2⟩
    have h3 : 6 * (p * q) + 6 * (p * p) + (4 * (p * q) + 6 * (p * p)) < q * q := Nat.lt_sub_iff_add_lt.mp h2
    rwa [star_sum_eq] at h3
  · intro h
    have h3 : 6 * (p * q) + 6 * (p * p) + (4 * (p * q) + 6 * (p * p)) < q * q := by rwa [star_sum_eq]
    exact ⟨Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h3, Nat.lt_sub_iff_add_lt.mpr h3⟩

/-! ### Monotone iteration (Theorem 5.5) -/

def iter {α : Type} (f : α → α) (x : α) : Nat → α
  | 0 => x
  | n + 1 => f (iter f x n)

/-- If `s ≤ x`, `s ≤ f s` and `f` is monotone, then every iterate of `f` from `x` bounds `s`. -/
theorem iter_bound {α : Type} (le : α → α → Prop) (trans : ∀ a b c, le a b → le b c → le a c)
    (f : α → α) (mono : ∀ a b, le a b → le (f a) (f b)) (s x : α) (h0 : le s x) (h1 : le s (f s)) :
    ∀ n, le s (iter f x n)
  | 0 => h0
  | n + 1 => trans _ _ _ h1 (mono _ _ (iter_bound le trans f mono s x h0 h1 n))

/-! ### Linear certificates (Lemma 6.3) -/

/-- One row: diagonal `D`, sparse off-diagonal entries `O`, constant `B`, all scaled by `10^10`. -/
structure Row where
  D : Nat
  O : List (Nat × Nat)
  B : Nat

/-- Rows together with a witness `X`, scaled by `10^8`. -/
structure LinSys where
  rows : List Row
  X : List Nat

def dot (X : List Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (j, v) :: t => v * X.getD j 0 + dot X t

/-- `D x_i > (O X)_i + B`, and every column index is in range. -/
def Row.ok (X : List Nat) (r : Row) (x : Nat) : Bool :=
  Nat.blt (dot X r.O + r.B * 10 ^ 8) (r.D * x) && r.O.all (fun e => Nat.blt e.1 X.length)

def okAll (X : List Nat) : List Row → List Nat → Bool
  | [], [] => true
  | r :: rs, x :: xs => r.ok X x && okAll X rs xs
  | _, _ => false

def LinSys.ok (s : LinSys) : Bool := okAll s.X s.rows s.X

/-! ### Ratios to the reference thresholds (Tables 1 and 2)

The reference values are `u_star = (11 - √37) K_0 / 84`, `u_SZZ = K_0 / 24` and `u_CNS = K_0 / 12`.
All scales are written out: `u_0 = u / 10^5`, `K_0 = a / b`, and a printed ratio is `r / 10^3`. -/

/-- `10^15 √37`, rounded down. -/
def s37 : Nat := 6082762530298219

/-- A row of the ratio columns. -/
structure RatioRow where
  u : Nat
  a : Nat
  b : Nat
  star : Nat
  szz : Option Nat
  cns : Option Nat

/-- `r / 10^3 ≤ (u / 10^5) m b / a < (r + 1) / 10^3`, multiplied by `10^5 a`. -/
def tight (u a b m r : Nat) : Bool :=
  Nat.ble (r * 10 ^ 2 * a) (u * m * b) && Nat.blt (u * m * b) ((r + 1) * 10 ^ 2 * a)

/-- The same for `u_star`, with `√37` replaced by its rational lower bound `s37 / 10^15` on the left and by
the upper bound `(s37 + 1) / 10^15` on the right. -/
def tightStar (u a b r : Nat) : Bool :=
  Nat.ble (r * 10 ^ 2 * a * (11 * 10 ^ 15 - s37)) (u * 84 * b * 10 ^ 15) &&
  Nat.blt (u * 84 * b * 10 ^ 15) ((r + 1) * 10 ^ 2 * a * (11 * 10 ^ 15 - (s37 + 1)))

def optTight (u a b m : Nat) : Option Nat → Bool
  | none => true
  | some r => tight u a b m r

def RatioRow.ok (x : RatioRow) : Bool :=
  tightStar x.u x.a x.b x.star && optTight x.u x.a x.b 24 x.szz && optTight x.u x.a x.b 12 x.cns

/-! ### Multiplicities of the splitting pairs -/

/-- Number of pairs `i < j < k` whose arc through position `0` has length `a`. -/
def arcs (k a : Nat) : Nat :=
  ((List.range k).map fun i => ((List.range k).filter fun j =>
    Nat.blt i j && ((if i = 0 then j else k - (j - i)) == a)).length).foldl (· + ·) 0

end M4P64
