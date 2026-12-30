/-
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE:
  https://airr.science/papers/ARR-2026-6EBT5PYQFM9G5B78/
  Paper: Coupled Covariance Ladders and Explicit Mass-Gap Thresholds for 4D Lattice Yang-Mills Theory
  Source: papers/2026/12/6E/ARR-2026-6EBT5PYQFM9G5B78/src/lean/MassGapLadder61.lean (2026-12-26)
  Constructive pure-Init Lean 4.36.0 port (TEP-BUILDER v2 Sprint 12): replaces Lean.Grind
  with an explicit constructive linearly ordered commutative ring class (0 sorry, 0 warnings,
  0 Classical.choice, full generality over Z, Q, R, ...).
-/
import Init

namespace MassGap61

/-- Constructive linearly ordered commutative ring (satisfied by Z, Q, R without `Classical.choice`). -/
class COrdRing (R : Type u) extends Add R, Mul R, OfNat R 0, LE R, LT R where
  add_comm : ∀ a b : R, a + b = b + a
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  add_zero : ∀ a : R, a + 0 = a
  mul_comm : ∀ a b : R, a * b = b * a
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  mul_add : ∀ a b c : R, a * (b + c) = a * b + a * c
  mul_zero : ∀ a : R, a * 0 = 0
  le_refl : ∀ a : R, a ≤ a
  le_trans : ∀ {a b c : R}, a ≤ b → b ≤ c → a ≤ c
  le_of_lt : ∀ {a b : R}, a < b → a ≤ b
  lt_of_le_of_lt : ∀ {a b c : R}, a ≤ b → b < c → a < c
  lt_of_lt_of_le : ∀ {a b c : R}, a < b → b ≤ c → a < c
  lt_irrefl : ∀ a : R, ¬ (a < a)
  le_or_lt : ∀ a b : R, a ≤ b ∨ b < a
  add_le_add : ∀ {a b c d : R}, a ≤ b → c ≤ d → a + c ≤ b + d
  mul_le_mul_left : ∀ {a b c : R}, 0 ≤ c → a ≤ b → c * a ≤ c * b
  mul_lt_mul_left : ∀ {a b c : R}, 0 < c → a < b → c * a < c * b
  lt_of_mul_lt_mul_left : ∀ {a b c : R}, 0 < c → c * a < c * b → a < b
  le_of_mul_le_mul_left : ∀ {a b c : R}, 0 < c → c * a ≤ c * b → a ≤ b

instance : COrdRing Int where
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  add_zero := Int.add_zero
  mul_comm := Int.mul_comm
  mul_assoc := Int.mul_assoc
  mul_add := Int.mul_add
  mul_zero := Int.mul_zero
  le_refl := Int.le_refl
  le_trans := Int.le_trans
  le_of_lt := Int.le_of_lt
  lt_of_le_of_lt := Int.lt_of_le_of_lt
  lt_of_lt_of_le := Int.lt_of_lt_of_le
  lt_irrefl := Int.lt_irrefl
  le_or_lt a b := if h : a ≤ b then Or.inl h else Or.inr (Int.lt_of_not_ge h)
  add_le_add h1 h2 := Int.add_le_add h1 h2
  mul_le_mul_left hc h := Int.mul_le_mul_of_nonneg_left h hc
  mul_lt_mul_left hc h := Int.mul_lt_mul_of_pos_left h hc
  lt_of_mul_lt_mul_left hc h := Int.lt_of_mul_lt_mul_left h (Int.le_of_lt hc)
  le_of_mul_le_mul_left hc h := Int.le_of_mul_le_mul_left h hc

section Comparison
variable {R : Type} [COrdRing R]

def rowSum (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => rowSum f n + f n

private theorem rowSum_scaled (n : Nat) (A L X : Nat → R) (Lm Xm : R)
    (hA : ∀ j, j < n → 0 ≤ A j)
    (hmax : ∀ j, j < n → L j * Xm ≤ Lm * X j) :
    Xm * rowSum (fun j => A j * L j) n ≤ Lm * rowSum (fun j => A j * X j) n := by
  induction n with
  | zero =>
    simp only [rowSum, COrdRing.mul_zero]
    exact COrdRing.le_refl 0
  | succ k ih =>
    have h1 := ih (fun j hj => hA j (Nat.lt_succ_of_lt hj)) (fun j hj => hmax j (Nat.lt_succ_of_lt hj))
    have h2 : A k * (L k * Xm) ≤ A k * (Lm * X k) :=
      COrdRing.mul_le_mul_left (hA k (Nat.lt_succ_self k)) (hmax k (Nat.lt_succ_self k))
    have hl : Xm * (A k * L k) = A k * (L k * Xm) := by
      rw [← COrdRing.mul_assoc, COrdRing.mul_comm Xm (A k), COrdRing.mul_assoc, COrdRing.mul_comm Xm (L k)]
    have hr : Lm * (A k * X k) = A k * (Lm * X k) := by
      rw [← COrdRing.mul_assoc, COrdRing.mul_comm Lm (A k), COrdRing.mul_assoc]
    simp only [rowSum, COrdRing.mul_add]
    rw [hl, hr]
    exact COrdRing.add_le_add h1 h2

private theorem rowSum_mono (n : Nat) (B f g : Nat → R)
    (hB : ∀ j, j < n → 0 ≤ B j)
    (h : ∀ j, j < n → f j ≤ g j) :
    rowSum (fun j => B j * f j) n ≤ rowSum (fun j => B j * g j) n := by
  induction n with
  | zero =>
    simp only [rowSum]
    exact COrdRing.le_refl 0
  | succ k ih =>
    have h1 := ih (fun j hj => hB j (Nat.lt_succ_of_lt hj)) (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have h2 := COrdRing.mul_le_mul_left (hB k (Nat.lt_succ_self k)) (h k (Nat.lt_succ_self k))
    simp only [rowSum]
    exact COrdRing.add_le_add h1 h2

private theorem argmax (n : Nat) (L X : Nat → R) (hn : 0 < n) (hX : ∀ j, j < n → 0 < X j) :
    ∃ m, m < n ∧ ∀ j, j < n → L j * X m ≤ L m * X j := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero 0 hn)
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨0, Nat.zero_lt_one, fun j hj => ?_⟩
      have : j = 0 := Nat.lt_one_iff.mp hj
      subst this
      exact COrdRing.le_refl _
    | succ k1 =>
      obtain ⟨m, hm, hmax⟩ := ih (Nat.zero_lt_succ k1) (fun j hj => hX j (Nat.lt_succ_of_lt hj))
      cases COrdRing.le_or_lt (L (k1 + 1) * X m) (L m * X (k1 + 1)) with
      | inl hc =>
        refine ⟨m, Nat.lt_succ_of_lt hm, fun j hj => ?_⟩
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
        | inl hj2 => exact hmax j hj2
        | inr hje => subst hje; exact hc
      | inr hlt =>
        refine ⟨k1 + 1, Nat.lt_succ_self (k1 + 1), fun j hj => ?_⟩
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
        | inl hj2 =>
          have hXk := hX (k1 + 1) (Nat.lt_succ_self (k1 + 1))
          have hXm := hX m (Nat.lt_succ_of_lt hm)
          have hXj := hX j hj
          have a1 : X (k1 + 1) * (L j * X m) ≤ X (k1 + 1) * (L m * X j) :=
            COrdRing.mul_le_mul_left (COrdRing.le_of_lt hXk) (hmax j hj2)
          have a2 : X j * (L m * X (k1 + 1)) ≤ X j * (L (k1 + 1) * X m) :=
            COrdRing.mul_le_mul_left (COrdRing.le_of_lt hXj) (COrdRing.le_of_lt hlt)
          have eq_mid : X (k1 + 1) * (L m * X j) = X j * (L m * X (k1 + 1)) := by
            rw [← COrdRing.mul_assoc, COrdRing.mul_comm (X (k1 + 1)) (L m), COrdRing.mul_assoc,
                COrdRing.mul_comm (X (k1 + 1)) (X j), ← COrdRing.mul_assoc,
                COrdRing.mul_comm (L m) (X j), COrdRing.mul_assoc]
          rw [eq_mid] at a1
          have a3 := COrdRing.le_trans a1 a2
          have eL : X (k1 + 1) * (L j * X m) = X m * (L j * X (k1 + 1)) := by
            rw [← COrdRing.mul_assoc, COrdRing.mul_comm (X (k1 + 1)) (L j), COrdRing.mul_assoc,
                COrdRing.mul_comm (X (k1 + 1)) (X m), ← COrdRing.mul_assoc,
                COrdRing.mul_comm (L j) (X m), COrdRing.mul_assoc]
          have eR : X j * (L (k1 + 1) * X m) = X m * (L (k1 + 1) * X j) := by
            rw [← COrdRing.mul_assoc, COrdRing.mul_comm (X j) (L (k1 + 1)), COrdRing.mul_assoc,
                COrdRing.mul_comm (X j) (X m), ← COrdRing.mul_assoc,
                COrdRing.mul_comm (L (k1 + 1)) (X m), COrdRing.mul_assoc]
          rw [eL, eR] at a3
          exact COrdRing.le_of_mul_le_mul_left hXm a3
        | inr hje =>
          subst hje
          exact COrdRing.le_refl _

/-- Comparison lemma: a strict supersolution of a system with nonnegative couplings lies above every
subsolution. -/
theorem comparison (n : Nat) (D b L X : Nat → R) (A : Nat → Nat → R)
    (hX : ∀ i, i < n → 0 < X i) (hb : ∀ i, i < n → 0 ≤ b i)
    (hA : ∀ i j, i < n → j < n → 0 ≤ A i j)
    (hsub : ∀ i, i < n → D i * L i ≤ rowSum (fun j => A i j * L j) n + b i)
    (hsup : ∀ i, i < n → rowSum (fun j => A i j * X j) n + b i < D i * X i) :
    ∀ i, i < n → L i < X i := by
  intro i hi
  obtain ⟨m, hm, hmax⟩ := argmax n L X (Nat.zero_lt_of_lt hi) hX
  have hXm := hX m hm
  have key : L m < X m := by
    cases COrdRing.le_or_lt (X m) (L m) with
    | inr hlt => exact hlt
    | inl hge =>
      exfalso
      have hs := rowSum_scaled n (A m) L X (L m) (X m)
        (fun j hj => hA m j hm hj) hmax
      have h1 : X m * (D m * L m) ≤ X m * (rowSum (fun j => A m j * L j) n + b m) :=
        COrdRing.mul_le_mul_left (COrdRing.le_of_lt hXm) (hsub m hm)
      have hLm : 0 < L m := COrdRing.lt_of_lt_of_le hXm hge
      have h2 : L m * (rowSum (fun j => A m j * X j) n + b m) < L m * (D m * X m) :=
        COrdRing.mul_lt_mul_left hLm (hsup m hm)
      have h3 : b m * X m ≤ b m * L m := COrdRing.mul_le_mul_left (hb m hm) hge
      rw [COrdRing.mul_comm (b m) (X m), COrdRing.mul_comm (b m) (L m)] at h3
      have hmid : X m * (rowSum (fun j => A m j * L j) n + b m) ≤
                  L m * (rowSum (fun j => A m j * X j) n + b m) := by
        rw [COrdRing.mul_add, COrdRing.mul_add]
        exact COrdRing.add_le_add hs h3
      have hsame : L m * (D m * X m) = X m * (D m * L m) := by
        rw [← COrdRing.mul_assoc, COrdRing.mul_comm (L m) (D m), COrdRing.mul_assoc,
            COrdRing.mul_comm (L m) (X m), ← COrdRing.mul_assoc,
            COrdRing.mul_comm (D m) (X m), COrdRing.mul_assoc]
      rw [hsame] at h2
      exact COrdRing.lt_irrefl _ (COrdRing.lt_of_le_of_lt (COrdRing.le_trans h1 hmid) h2)
  have h4 := hmax i hi
  have h5 : X i * L m < X i * X m := COrdRing.mul_lt_mul_left (hX i hi) key
  rw [COrdRing.mul_comm (X i) (L m), COrdRing.mul_comm (X i) (X m)] at h5
  have h6 : L i * X m < X m * X i := COrdRing.lt_of_le_of_lt h4 h5
  rw [COrdRing.mul_comm (L i) (X m)] at h6
  exact COrdRing.lt_of_mul_lt_mul_left hXm h6

end Comparison

section Certificate

/-- Diagonal, times 10^6, rounded down. -/
def D (i : Nat) : Int := ([979591, 951699, 979591, 951699, 940002] : List Int).getD i 0
/-- Couplings, times 10^6, rounded up. -/
def A (i j : Nat) : Int := (([[0, 126000, 0, 0, 39741],
   [283100, 0, 32647, 0, 42488],
   [0, 0, 0, 126000, 39590],
   [126000, 0, 64126, 0, 41354],
   [0, 0, 7485, 126000, 0]] : List (List Int)).getD i []).getD j 0
/-- Right-hand side for general test functions, times 10^10. -/
def b (i : Nat) : Int := ([1120536, 5297868, 1101729, 5297868, 1101729] : List Int).getD i 0 * 10000
/-- Right-hand side for linear test functions, times 10^10. -/
def bLin (i : Nat) : Int := ([808002, 3088592, 793300, 2946482, 793300] : List Int).getD i 0 * 10000
/-- Printed vector X, times 10^4. -/
def X (i : Nat) : Int := ([20398, 63320, 19851, 60586, 20002] : List Int).getD i 0
/-- Printed vector X-bar, times 10^4. -/
def XBar (i : Nat) : Int := ([13612, 37543, 13032, 34217, 13132] : List Int).getD i 0

theorem coupling_nonneg : ∀ i, i < 5 → ∀ j, j < 5 → 0 ≤ A i j := by decide

theorem rows_X : ∀ i, i < 5 → rowSum (fun j => A i j * X j) 5 + b i < D i * X i := by decide

theorem rows_XBar :
    ∀ i, i < 5 → rowSum (fun j => A i j * XBar j) 5 + bLin i < D i * XBar i := by decide

/-- Every integer subsolution of the printed system is below X. -/
theorem below_X (L : Nat → Int)
    (h : ∀ i, i < 5 → D i * L i ≤ rowSum (fun j => A i j * L j) 5 + b i) :
    ∀ i, i < 5 → L i < X i :=
  comparison 5 D b L X A (by decide) (by decide)
    (fun i j hi hj => coupling_nonneg i hi j hj) h rows_X

/-- Every integer subsolution of the printed system for linear test functions is below X-bar. -/
theorem below_XBar (L : Nat → Int)
    (h : ∀ i, i < 5 → D i * L i ≤ rowSum (fun j => A i j * L j) 5 + bLin i) :
    ∀ i, i < 5 → L i < XBar i :=
  comparison 5 D bLin L XBar A (by decide) (by decide)
    (fun i j hi hj => coupling_nonneg i hi j hj) h rows_XBar

/-- y^2 > first entry of X-bar, with y = 1.1670: 11670^2 > 13612 * 10^4. -/
theorem y_closes : XBar 0 * 10000 < 11670 * 11670 := by decide

/-- Star condition 12 c^2 + 10 c < 1 for c = 0.042 * 2.0398 = 856716 / 10^7. -/
theorem star_condition :
    42 * X 0 = 856716 ∧ 12 * (856716 : Int) ^ 2 + 10 * 856716 * 10 ^ 7 < 10 ^ 14 := by decide

end Certificate
end MassGap61
