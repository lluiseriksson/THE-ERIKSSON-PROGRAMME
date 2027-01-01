/-
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE:
  https://airr.science/papers/ARR-2026-7NQWT29VHP9Q4APX/
  Paper: Products of Wilson coefficients are log-supermodular
  Source: papers/2026/12/7N/ARR-2026-7NQWT29VHP9Q4APX/src/lean/{Cone,Walks,Branching}.lean (2026-12-31)
  Constructive pure-Init Lean 4.36.0 port (TEP-BUILDER v2 Sprint 18): replaces Mathlib Finset/
  PowerSeries, omega, and Classical.choice-dependent helpers with explicit constructive finite
  sums/products over Fin N and (Fin N -> Bool) + pure Nat/Int arithmetic proofs (0 sorry,
  0 warnings, 0 Classical.choice, 0 Lean.ofReduceBool).
  Proves for ALL N and ALL degrees n that products of one-plaquette Wilson character coefficients
  for SU(N), U(N), and Sp(2N) satisfy the log-supermodularity inequality
  prodCoeff G n x y <= prodCoeff G n (x sup y) (x inf y), together with SU(N) fundamental exchange,
  SU(3) mixed/horizontal/skew inequalities, and exact all-(p,q) SU(3) branching multiplicities.
-/
import Init

namespace WilsonCone

private theorem if_p {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  cases ‹Decidable c› with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

private theorem if_n {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  cases ‹Decidable c› with
  | isTrue ht => exact absurd ht h
  | isFalse _ => rfl

private theorem int_le_of_not_lt {a b : Int} (h : ¬ a < b) : b ≤ a := Int.not_lt.mp h

private theorem int_lt_of_le_of_ne {a b : Int} (h : a ≤ b) (hne : a ≠ b) : a < b :=
  if hlt : a < b then hlt else absurd (Int.le_antisymm h (int_le_of_not_lt hlt)) hne

private theorem int_zero_le_one : (0 : Int) ≤ 1 := Int.le_of_lt Int.zero_lt_one
private theorem int_zero_lt_two : (0 : Int) < 2 := Int.add_pos Int.zero_lt_one Int.zero_lt_one
private theorem int_neg_one_le_zero : (-1 : Int) ≤ 0 := by decide
private theorem int_add_right_neg' (x : Int) : x + -x = 0 := by
  rw [Int.add_comm]; exact Int.add_left_neg x

private theorem int_not_two_le_one : ¬ ((2 : Int) ≤ 1) := by decide

/-- Constructive `DecidableEq` for `Fin N → Bool` (0 `Classical.choice`). -/
private def boolFunEqAux : (N : Nat) → (σ τ : Fin N → Bool) → Decidable (σ = τ)
  | 0, _, _ => isTrue (funext fun i => i.elim0)
  | n + 1, σ, τ =>
    match inferInstanceAs (Decidable (σ 0 = τ 0)),
          boolFunEqAux n (fun i => σ i.succ) (fun i => τ i.succ) with
    | isTrue h0, isTrue ht => isTrue <| funext fun k => by
      cases k using Fin.cases with
      | zero => exact h0
      | succ j => exact congrFun ht j
    | isFalse h0, _ => isFalse fun he => h0 (congrFun he 0)
    | _, isFalse ht => isFalse fun he => ht (funext fun j => congrFun he j.succ)

instance instDecEqBoolFun {N : Nat} : DecidableEq (Fin N → Bool) := boolFunEqAux N

/-- Constructive factorial and binomial coefficients (pure `Init`). -/
def natFac : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFac n

def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

theorem natChoose_zero_right (n : Nat) : natChoose n 0 = 1 := by cases n <;> rfl

theorem natChoose_succ_succ (n k : Nat) :
    natChoose (n + 1) (k + 1) = natChoose n k + natChoose n (k + 1) := rfl

theorem natChoose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → natChoose n k = 0
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    have h1 : n < k := Nat.lt_of_succ_lt_succ h
    have h2 : n < k + 1 := Nat.lt_trans h1 (Nat.lt_succ_self k)
    simp only [natChoose, natChoose_eq_zero_of_lt h1, natChoose_eq_zero_of_lt h2]

theorem natChoose_mul_fac_eq : ∀ (n k : Nat), k ≤ n →
    natChoose n k * natFac k * natFac (n - k) = natFac n
  | n, 0, _ => by
    simp only [natChoose_zero_right, Nat.sub_zero, natFac, Nat.one_mul]
  | 0, k + 1, h => absurd h (Nat.not_succ_le_zero k)
  | n + 1, k + 1, h => by
    have hk : k ≤ n := Nat.le_of_succ_le_succ h
    by_cases hkn : k = n
    · subst hkn
      have hself : ∀ m, natChoose m m = 1 := by
        intro m; induction m with
        | zero => rfl
        | succ j ih => simp only [natChoose, ih, natChoose_eq_zero_of_lt (Nat.lt_succ_self j), Nat.add_zero]
      rw [hself (k + 1), Nat.sub_self]
      change 1 * natFac (k + 1) * 1 = natFac (k + 1)
      rw [Nat.one_mul, Nat.mul_one]
    · have hlt : k < n := Nat.lt_of_le_of_ne hk hkn
      have hkp1 : k + 1 ≤ n := hlt
      have ih1 := natChoose_mul_fac_eq n k hk
      have ih2 := natChoose_mul_fac_eq n (k + 1) hkp1
      have hsub1 : n + 1 - (k + 1) = n - k := Nat.succ_sub_succ n k
      have hsub2 : n - k = (n - (k + 1)) + 1 := by
        rw [Nat.sub_succ]
        exact (Nat.sub_add_cancel (Nat.sub_pos_of_lt hlt)).symm
      rw [natChoose_succ_succ, hsub1]
      have hfac1 : natFac (k + 1) = (k + 1) * natFac k := rfl
      have hfac2 : natFac (n - k) = (n - k) * natFac (n - (k + 1)) := by
        rw [hsub2]; rfl
      have t1 : natChoose n k * natFac (k + 1) * natFac (n - k) = (k + 1) * natFac n := by
        rw [hfac1, ← ih1]; ac_rfl
      have t2 : natChoose n (k + 1) * natFac (k + 1) * natFac (n - k) = (n - k) * natFac n := by
        rw [hfac2, ← ih2]; ac_rfl
      rw [Nat.add_mul, Nat.add_mul, t1, t2, ← Nat.add_mul]
      have hsum : (k + 1) + (n - k) = n + 1 := by
        rw [Nat.add_right_comm k 1 (n - k), Nat.add_sub_of_le hk]
      rw [hsum]; rfl

/-! ## Constructive finite sums, products, and boolean-cube sums (0 Mathlib, 0 Classical.choice) -/

def finSum : (N : Nat) → (Fin N → Int) → Int
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + finSum n (fun i => f i.succ)

def finProd : (N : Nat) → (Fin N → Int) → Int
  | 0, _ => 1
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ * finProd n (fun i => f i.succ)

def boolSum : (N : Nat) → ((Fin N → Bool) → Int) → Int
  | 0, f => f (fun i => i.elim0)
  | n + 1, f =>
    boolSum n (fun σ => f (Fin.cases false σ)) +
    boolSum n (fun σ => f (Fin.cases true σ))

def finRangeSum (m : Nat) (f : Nat → Int) : Int :=
  match m with
  | 0 => 0
  | k + 1 => finRangeSum k f + f k

private theorem finSum_congr {N : Nat} {f g : Fin N → Int} (h : ∀ i, f i = g i) :
    finSum N f = finSum N g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [h ⟨0, Nat.zero_lt_succ n⟩, ih (fun i => h i.succ)]

private theorem finProd_congr {N : Nat} {f g : Fin N → Int} (h : ∀ i, f i = g i) :
    finProd N f = finProd N g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [finProd]
    rw [h ⟨0, Nat.zero_lt_succ n⟩, ih (fun i => h i.succ)]

private theorem finSum_add {N : Nat} (f g : Fin N → Int) :
    finSum N (fun i => f i + g i) = finSum N f + finSum N g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, ih]
    ac_rfl

private theorem finSum_zero {N : Nat} : finSum N (fun _ => (0 : Int)) = 0 := by
  induction N with
  | zero => rfl
  | succ n ih => simp only [finSum, ih, Int.add_zero]

private theorem finSum_eq_zero {N : Nat} {f : Fin N → Int} (h : ∀ i, f i = 0) :
    finSum N f = 0 := by
  rw [finSum_congr h, finSum_zero]

private theorem finSum_mul_left {N : Nat} (c : Int) (f : Fin N → Int) :
    c * finSum N f = finSum N (fun i => c * f i) := by
  induction N with
  | zero => simp only [finSum, Int.mul_zero]
  | succ n ih => simp only [finSum, Int.mul_add, ih]

private theorem finSum_mul_right {N : Nat} (f : Fin N → Int) (c : Int) :
    finSum N f * c = finSum N (fun i => f i * c) := by
  induction N with
  | zero => simp only [finSum, Int.zero_mul]
  | succ n ih => simp only [finSum, Int.add_mul, ih]

private theorem finSum_nonneg {N : Nat} {f : Fin N → Int} (h : ∀ i, 0 ≤ f i) :
    0 ≤ finSum N f := by
  induction N with
  | zero => exact Int.le_refl 0
  | succ n ih => exact Int.add_nonneg (h _) (ih (fun i => h i.succ))

private theorem finProd_mul {N : Nat} (f g : Fin N → Int) :
    finProd N f * finProd N g = finProd N (fun i => f i * g i) := by
  induction N with
  | zero => exact Int.mul_one 1
  | succ n ih =>
    simp only [finProd, ← ih]
    ac_rfl

private theorem finProd_nonneg {N : Nat} {f : Fin N → Int} (h : ∀ i, 0 ≤ f i) :
    0 ≤ finProd N f := by
  induction N with
  | zero => exact int_zero_le_one
  | succ n ih => exact Int.mul_nonneg (h _) (ih (fun i => h i.succ))

private theorem finProd_eq_zero {N : Nat} {f : Fin N → Int} (i : Fin N) (hi : f i = 0) :
    finProd N f = 0 := by
  induction N with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      change f 0 * finProd n (fun j => f j.succ) = 0
      rw [hi, Int.zero_mul]
    | succ j =>
      change f 0 * finProd n (fun k => f k.succ) = 0
      rw [ih j hi, Int.mul_zero]

private theorem finProd_single {N : Nat} (k : Fin N) (v : Int) :
    finProd N (fun i => if i = k then v else 1) = v := by
  induction N with
  | zero => exact k.elim0
  | succ n ih =>
    cases k using Fin.cases with
    | zero =>
      change (if (0 : Fin (n + 1)) = 0 then v else 1) *
        finProd n (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then v else 1) = v
      rw [if_p rfl]
      have htail : finProd n (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then v else 1) = 1 := by
        rw [finProd_congr (g := fun _ => (1 : Int))]
        · have h1 : ∀ m, finProd m (fun _ => (1 : Int)) = 1 := by
            intro m; induction m with
            | zero => rfl
            | succ j ihj => simp only [finProd, ihj, Int.one_mul]
          exact h1 n
        · intro i; exact if_n (Fin.succ_ne_zero i)
      rw [htail, Int.mul_one]
    | succ j =>
      change (if (0 : Fin (n + 1)) = j.succ then v else 1) *
        finProd n (fun i : Fin n => if i.succ = j.succ then v else 1) = v
      rw [if_n (Fin.succ_ne_zero j).symm, Int.one_mul]
      have htail : finProd n (fun i : Fin n => if i.succ = j.succ then v else 1) =
          finProd n (fun i : Fin n => if i = j then v else 1) :=
        finProd_congr fun i => by
          by_cases h : i = j
          · subst h; rw [if_p rfl, if_p rfl]
          · have : i.succ ≠ j.succ := fun e => h (Fin.succ_inj.mp e)
            rw [if_n this, if_n h]
      rw [htail, ih j]

private theorem boolSum_congr {N : Nat} {f g : (Fin N → Bool) → Int}
    (h : ∀ σ, f σ = g σ) : boolSum N f = boolSum N g := by
  induction N with
  | zero => exact h _
  | succ n ih =>
    simp only [boolSum]
    rw [ih (fun σ => h (Fin.cases false σ)), ih (fun σ => h (Fin.cases true σ))]

private theorem boolSum_zero {N : Nat} : boolSum N (fun _ => (0 : Int)) = 0 := by
  induction N with
  | zero => rfl
  | succ n ih => simp only [boolSum, ih, Int.add_zero]

instance (priority := high) decForallTop {α : Type} (l : List α) (P : α → Prop) [∀ a, Decidable (P a)] :
    Decidable (∀ a, a ∈ l → P a) :=
  match l with
  | [] => isTrue (fun _ h => nomatch h)
  | x :: xs =>
    match inferInstanceAs (Decidable (P x)), decForallTop xs P with
    | isTrue hx, isTrue hxs => isTrue fun a ha => by
      cases ha with | head => exact hx | tail _ h => exact hxs a h
    | isFalse hx, _ => isFalse fun hall => hx (hall x (List.Mem.head xs))
    | _, isFalse hxs => isFalse fun hall => hxs (fun a h => hall a (List.Mem.tail x h))

private theorem boolSum_add {N : Nat} (f g : (Fin N → Bool) → Int) :
    boolSum N (fun σ => f σ + g σ) = boolSum N f + boolSum N g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [boolSum, ih]
    ac_rfl

private theorem boolSum_mul_left {N : Nat} (c : Int) (f : (Fin N → Bool) → Int) :
    c * boolSum N f = boolSum N (fun σ => c * f σ) := by
  induction N with
  | zero => rfl
  | succ n ih => simp only [boolSum, Int.mul_add, ih]

private theorem boolSum_mul_right {N : Nat} (f : (Fin N → Bool) → Int) (c : Int) :
    boolSum N f * c = boolSum N (fun σ => f σ * c) := by
  induction N with
  | zero => rfl
  | succ n ih => simp only [boolSum, Int.add_mul, ih]

private theorem boolSum_nonneg {N : Nat} {f : (Fin N → Bool) → Int}
    (h : ∀ σ, 0 ≤ f σ) : 0 ≤ boolSum N f := by
  induction N with
  | zero => exact h _
  | succ n ih =>
    exact Int.add_nonneg (ih (fun σ => h (Fin.cases false σ)))
      (ih (fun σ => h (Fin.cases true σ)))

private theorem boolSum_le {N : Nat} {f g : (Fin N → Bool) → Int}
    (h : ∀ σ, f σ ≤ g σ) : boolSum N f ≤ boolSum N g := by
  induction N with
  | zero => exact h _
  | succ n ih =>
    exact Int.add_le_add (ih (fun σ => h (Fin.cases false σ)))
      (ih (fun σ => h (Fin.cases true σ)))

private theorem boolSum_finSum_comm {N M : Nat} (f : Fin M → (Fin N → Bool) → Int) :
    finSum M (fun i => boolSum N (f i)) = boolSum N (fun σ => finSum M (fun i => f i σ)) := by
  induction M with
  | zero => simp only [finSum, boolSum_zero]
  | succ m ih => simp only [finSum, ih, boolSum_add]

private theorem boolSum_boolSum_comm {N : Nat} (f : (Fin N → Bool) → (Fin N → Bool) → Int) :
    boolSum N (fun τ => boolSum N (fun σ => f τ σ)) =
    boolSum N (fun σ => boolSum N (fun τ => f τ σ)) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [boolSum]
    rw [boolSum_add, boolSum_add, boolSum_add, boolSum_add]
    have hff : boolSum n (fun τ => boolSum n (fun σ => f (Fin.cases false τ) (Fin.cases false σ))) =
        boolSum n (fun σ => boolSum n (fun τ => f (Fin.cases false τ) (Fin.cases false σ))) :=
      ih (fun τ σ => f (Fin.cases false τ) (Fin.cases false σ))
    have hft : boolSum n (fun τ => boolSum n (fun σ => f (Fin.cases false τ) (Fin.cases true σ))) =
        boolSum n (fun σ => boolSum n (fun τ => f (Fin.cases false τ) (Fin.cases true σ))) :=
      ih (fun τ σ => f (Fin.cases false τ) (Fin.cases true σ))
    have htf : boolSum n (fun τ => boolSum n (fun σ => f (Fin.cases true τ) (Fin.cases false σ))) =
        boolSum n (fun σ => boolSum n (fun τ => f (Fin.cases true τ) (Fin.cases false σ))) :=
      ih (fun τ σ => f (Fin.cases true τ) (Fin.cases false σ))
    have htt : boolSum n (fun τ => boolSum n (fun σ => f (Fin.cases true τ) (Fin.cases true σ))) =
        boolSum n (fun σ => boolSum n (fun τ => f (Fin.cases true τ) (Fin.cases true σ))) :=
      ih (fun τ σ => f (Fin.cases true τ) (Fin.cases true σ))
    rw [hff, hft, htf, htt]
    ac_rfl

private theorem boolSum_prod {N : Nat} (g : Fin N → Bool → Int) :
    boolSum N (fun σ => finProd N (fun i => g i (σ i))) =
    finProd N (fun i => g i false + g i true) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [boolSum, finProd]
    change boolSum n (fun σ => g ⟨0, Nat.zero_lt_succ n⟩ false * finProd n (fun i => g i.succ (σ i))) +
      boolSum n (fun σ => g ⟨0, Nat.zero_lt_succ n⟩ true * finProd n (fun i => g i.succ (σ i))) = _
    rw [← boolSum_mul_left, ← boolSum_mul_left, ih (fun i => g i.succ), ← Int.add_mul]

private theorem boolSum_eq_single {N : Nat} (τ : Fin N → Bool) (f : (Fin N → Bool) → Int)
    (h : ∀ σ, σ ≠ τ → f σ = 0) : boolSum N f = f τ := by
  induction N with
  | zero =>
    have he : (fun i : Fin 0 => i.elim0) = τ := funext fun i => i.elim0
    change f (fun i => i.elim0) = f τ
    rw [he]
  | succ n ih =>
    simp only [boolSum]
    have hτ : Fin.cases (τ ⟨0, Nat.zero_lt_succ n⟩) (fun i => τ i.succ) = τ := by
      funext i; cases i using Fin.cases with | zero => rfl | succ j => rfl
    cases hb : τ ⟨0, Nat.zero_lt_succ n⟩ with
    | false =>
      have ht : boolSum n (fun σ => f (Fin.cases true σ)) = 0 := by
        rw [boolSum_congr (g := fun _ => (0 : Int)), boolSum_zero]
        intro σ
        refine h _ fun he => ?_
        have h0 := congrFun he ⟨0, Nat.zero_lt_succ n⟩
        have h0' : true = τ ⟨0, Nat.zero_lt_succ n⟩ := h0
        rw [hb] at h0'; contradiction
      rw [ht, Int.add_zero]
      rw [ih (fun i => τ i.succ) (fun σ => f (Fin.cases false σ))]
      · rw [← hb, hτ]
      · intro σ hσ
        refine h _ fun he => hσ (funext fun i => ?_)
        have hi := congrFun he i.succ
        exact hi
    | true =>
      have hf : boolSum n (fun σ => f (Fin.cases false σ)) = 0 := by
        rw [boolSum_congr (g := fun _ => (0 : Int)), boolSum_zero]
        intro σ
        refine h _ fun he => ?_
        have h0 := congrFun he ⟨0, Nat.zero_lt_succ n⟩
        have h0' : false = τ ⟨0, Nat.zero_lt_succ n⟩ := h0
        rw [hb] at h0'; contradiction
      rw [hf, Int.zero_add]
      rw [ih (fun i => τ i.succ) (fun σ => f (Fin.cases true σ))]
      · rw [← hb, hτ]
      · intro σ hσ
        refine h _ fun he => hσ (funext fun i => ?_)
        have hi := congrFun he i.succ
        exact hi

def flipAt {N : Nat} (i : Fin N) (σ : Fin N → Bool) : Fin N → Bool :=
  fun k => if k = i then !(σ k) else σ k

private theorem boolSum_flip {N : Nat} (i : Fin N) (f : (Fin N → Bool) → Int) :
    boolSum N (fun σ => f (flipAt i σ)) = boolSum N f := by
  induction N with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [boolSum]
      have e1 : ∀ σ : Fin n → Bool, flipAt (0 : Fin (n + 1)) (Fin.cases false σ) = Fin.cases true σ := by
        intro σ; funext k; cases k using Fin.cases with | zero => rfl | succ j => simp [flipAt, Fin.succ_ne_zero]
      have e2 : ∀ σ : Fin n → Bool, flipAt (0 : Fin (n + 1)) (Fin.cases true σ) = Fin.cases false σ := by
        intro σ; funext k; cases k using Fin.cases with | zero => rfl | succ j => simp [flipAt, Fin.succ_ne_zero]
      rw [boolSum_congr (fun σ => congrArg f (e1 σ)),
          boolSum_congr (fun σ => congrArg f (e2 σ)), Int.add_comm]
    | succ j =>
      simp only [boolSum]
      have e1 : ∀ b (σ : Fin n → Bool),
          flipAt j.succ (Fin.cases b σ) = Fin.cases b (flipAt j σ) := by
        intro b σ; funext k
        cases k using Fin.cases with
        | zero => simp [flipAt, (Fin.succ_ne_zero j).symm]
        | succ m =>
          by_cases h : m = j
          · subst h; simp [flipAt]
          · have hm : m.succ ≠ j.succ := fun e => h (Fin.succ_inj.mp e)
            simp [flipAt, h, hm]
      rw [boolSum_congr (fun σ => congrArg f (e1 false σ)),
          boolSum_congr (fun σ => congrArg f (e1 true σ)),
          ih j (fun σ => f (Fin.cases false σ)),
          ih j (fun σ => f (Fin.cases true σ))]

/-! ## Helper vector operations on `Fin N → Int` and `Fin N → Nat` -/

def vAdd {N : Nat} (x y : Fin N → Int) : Fin N → Int := fun i => x i + y i
def vSingle {N : Nat} (i : Fin N) (d : Int) : Fin N → Int := fun k => if k = i then d else 0
def vSup {N : Nat} (x y : Fin N → Int) : Fin N → Int := fun i => if x i ≤ y i then y i else x i
def vInf {N : Nat} (x y : Fin N → Int) : Fin N → Int := fun i => if x i ≤ y i then x i else y i
def nAddSingle {N : Nat} (a : Fin N → Nat) (i : Fin N) : Fin N → Nat :=
  fun k => if k = i then a k + 1 else a k

private theorem int_pow_add (x : Int) (m n : Nat) : x ^ (m + n) = x ^ m * x ^ n :=
  Int.pow_add x m n

private theorem int_pow_neg_one_even_or_odd (k : Nat) : (-1 : Int) ^ k = 1 ∨ (-1 : Int) ^ k = -1 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ m ih =>
    rcases ih with h | h
    · exact Or.inr (by rw [Int.pow_succ, h]; decide)
    · exact Or.inl (by rw [Int.pow_succ, h]; decide)

private theorem int_pow_neg_one_sq (k : Nat) : (-1 : Int) ^ k * (-1 : Int) ^ k = 1 := by
  rcases int_pow_neg_one_even_or_odd k with h | h <;> rw [h] <;> decide

private theorem int_sq_nonneg' (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n => exact Int.mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg n)
  | negSucc n => exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg (Int.negSucc_lt_zero n) (Int.negSucc_lt_zero n))

private theorem int_mul_pow (a b : Int) (k : Nat) : (a * b) ^ k = a ^ k * b ^ k := by
  induction k with
  | zero => rw [Int.pow_zero, Int.pow_zero, Int.pow_zero, Int.mul_one]
  | succ m ih =>
    rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, ih]
    ac_rfl

private theorem int_two_pow_pos (N : Nat) : (0 : Int) < (2 : Int) ^ N := by
  induction N with
  | zero => exact Int.zero_lt_one
  | succ n ih => rw [Int.pow_succ]; exact Int.mul_pos ih int_zero_lt_two

private theorem int_le_antisymm_lt {a b : Int} (h : a ≤ b) (hne : b ≠ a) : a < b :=
  int_lt_of_le_of_ne h (fun e => hne e.symm)

/-! ## 1. The coordinate-swap Walsh cone (`Cone.lean`) -/

/-- `sgn true = -1`, `sgn false = 1`. -/
def sgn (b : Bool) : Int := if b then -1 else 1

/-- Walsh character with exponent vector `a`. -/
def chi {N : Nat} (a : Fin N → Nat) (σ : Fin N → Bool) : Int :=
  finProd N (fun i => sgn (σ i) ^ a i)

/-- Swap the coordinates selected by `σ`. -/
def sw {N : Nat} (σ : Fin N → Bool) (x y : Fin N → Int) : Fin N → Int :=
  fun i => if σ i then y i else x i

/-- Walsh coefficient of `F` at the pair `(x, y)`. -/
def walsh {N : Nat} (F : (Fin N → Int) → (Fin N → Int) → Int)
    (x y : Fin N → Int) (a : Fin N → Nat) : Int :=
  boolSum N (fun σ => chi a σ * F (sw σ x y) (sw σ y x))

/-- The coordinate-swap cone. -/
def Cone {N : Nat} (F : (Fin N → Int) → (Fin N → Int) → Int) : Prop :=
  ∀ x y : Fin N → Int, (∀ i, y i ≤ x i) → ∀ a : Fin N → Nat, 0 ≤ walsh F x y a

theorem sum_chi {N : Nat} (a : Fin N → Nat) :
    boolSum N (fun σ => chi a σ) = finProd N (fun i => 1 + (-1 : Int) ^ a i) := by
  have h := boolSum_prod (fun i b => sgn b ^ a i)
  unfold chi
  rw [h]
  refine finProd_congr fun i => ?_
  simp only [sgn, Bool.false_eq_true, ↓reduceIte, Int.one_pow]

theorem one_add_neg_one_pow_nonneg (k : Nat) : (0 : Int) ≤ 1 + (-1) ^ k := by
  rcases int_pow_neg_one_even_or_odd k with h | h <;> rw [h] <;> decide

/-- The constant one belongs to the cone. -/
theorem cone_one {N : Nat} : Cone (N := N) (fun _ _ => 1) := by
  intro x y _ a
  unfold walsh
  rw [boolSum_congr (fun σ => Int.mul_one (chi a σ)), sum_chi]
  exact finProd_nonneg fun i => one_add_neg_one_pow_nonneg (a i)

theorem cone_add {N : Nat} {F G : (Fin N → Int) → (Fin N → Int) → Int}
    (hF : Cone F) (hG : Cone G) : Cone (fun x y => F x y + G x y) := by
  intro x y h a
  unfold walsh
  rw [boolSum_congr (fun σ => Int.mul_add (chi a σ) (F (sw σ x y) (sw σ y x)) (G (sw σ x y) (sw σ y x))),
      boolSum_add]
  exact Int.add_nonneg (hF x y h a) (hG x y h a)

theorem cone_sum {N M : Nat} {F : Fin M → (Fin N → Int) → (Fin N → Int) → Int}
    (hF : ∀ i, Cone (F i)) : Cone (fun x y => finSum M (fun i => F i x y)) := by
  intro x y h a
  unfold walsh
  rw [boolSum_congr (fun σ => finSum_mul_left (chi a σ) (fun i => F i (sw σ x y) (sw σ y x))),
      ← boolSum_finSum_comm]
  exact finSum_nonneg fun i => hF i x y h a

private theorem chi_add_single {N : Nat} (a : Fin N → Nat) (σ : Fin N → Bool) (i : Fin N) :
    chi (nAddSingle a i) σ = chi a σ * sgn (σ i) := by
  unfold chi nAddSingle
  have h1 : finProd N (fun k => sgn (σ k) ^ (if k = i then a k + 1 else a k)) =
      finProd N (fun k => sgn (σ k) ^ a k * (if k = i then sgn (σ k) else 1)) :=
    finProd_congr fun k => by
      by_cases hk : k = i
      · subst hk; simp only [↓reduceIte, Int.pow_succ]
      · simp only [hk, ↓reduceIte, Int.mul_one]
  rw [h1, ← finProd_mul]
  congr 1
  have h2 : finProd N (fun k => if k = i then sgn (σ k) else 1) =
      finProd N (fun k => if k = i then sgn (σ i) else 1) :=
    finProd_congr fun k => by
      by_cases hk : k = i
      · subst hk; rfl
      · rw [if_n hk, if_n hk]
  rw [h2, finProd_single]

theorem chi_add_pair {N : Nat} (a : Fin N → Nat) (σ : Fin N → Bool) (i j : Fin N) :
    chi (nAddSingle (nAddSingle a i) j) σ = chi a σ * (sgn (σ i) * sgn (σ j)) := by
  rw [chi_add_single, chi_add_single, Int.mul_assoc]

/-- Conditioning on a two-coordinate relation keeps the cone, provided the
crossed relations imply the aligned ones. -/
theorem cone_pair {N : Nat} {F : (Fin N → Int) → (Fin N → Int) → Int} (hF : Cone F)
    (P : Int → Int → Prop) [∀ s t, Decidable (P s t)]
    (hP : ∀ s s' t t', s' ≤ s → t' ≤ t → P s t' → P s' t → P s t ∧ P s' t')
    (i j : Fin N) :
    Cone (fun x y => if P (x i) (x j) ∧ P (y i) (y j) then F x y else 0) := by
  intro x y h a
  have h0 := hF x y h a
  have h1 := hF x y h (nAddSingle (nAddSingle a i) j)
  unfold walsh at h0 h1 ⊢
  by_cases hm : P (x i) (y j) ∧ P (y i) (x j)
  · have hal := hP _ _ _ _ (h i) (h j) hm.1 hm.2
    rw [boolSum_congr (g := fun σ => chi a σ * F (sw σ x y) (sw σ y x))]
    · exact h0
    · intro σ
      have hcond : P (sw σ x y i) (sw σ x y j) ∧ P (sw σ y x i) (sw σ y x j) := by
        unfold sw
        cases σ i <;> cases σ j <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact hal
        · exact hm
        · exact ⟨hm.2, hm.1⟩
        · exact ⟨hal.2, hal.1⟩
      dsimp only
      rw [if_p hcond]
  · by_cases hal : P (x i) (x j) ∧ P (y i) (y j)
    · have h2 : 0 ≤ boolSum N (fun σ => chi a σ * F (sw σ x y) (sw σ y x) +
          chi (nAddSingle (nAddSingle a i) j) σ * F (sw σ x y) (sw σ y x)) := by
        rw [boolSum_add]; exact Int.add_nonneg h0 h1
      have heq : boolSum N (fun σ => chi a σ * F (sw σ x y) (sw σ y x) +
            chi (nAddSingle (nAddSingle a i) j) σ * F (sw σ x y) (sw σ y x)) =
          2 * boolSum N (fun σ => chi a σ *
            (if P (sw σ x y i) (sw σ x y j) ∧ P (sw σ y x i) (sw σ y x j)
              then F (sw σ x y) (sw σ y x) else 0)) := by
        rw [boolSum_mul_left]
        refine boolSum_congr fun σ => ?_
        rw [chi_add_pair]
        cases hsi : σ i <;> cases hsj : σ j
        · have hc : P (sw σ x y i) (sw σ x y j) ∧ P (sw σ y x i) (sw σ y x j) := by
            simp only [sw, hsi, hsj, Bool.false_eq_true, ↓reduceIte]; exact hal
          rw [if_p hc]; simp only [sgn, Bool.false_eq_true, ↓reduceIte, Int.mul_one]
          exact (Int.two_mul _).symm
        · have hc : ¬ (P (sw σ x y i) (sw σ x y j) ∧ P (sw σ y x i) (sw σ y x j)) := by
            simp only [sw, hsi, hsj, Bool.false_eq_true, ↓reduceIte]; exact hm
          rw [if_n hc, Int.mul_zero, Int.mul_zero]
          change chi a σ * F (sw σ x y) (sw σ y x) + chi a σ * (1 * -1) * F (sw σ x y) (sw σ y x) = 0
          rw [Int.one_mul, Int.mul_neg, Int.mul_one, Int.neg_mul, int_add_right_neg']
        · have hc : ¬ (P (sw σ x y i) (sw σ x y j) ∧ P (sw σ y x i) (sw σ y x j)) := by
            simp only [sw, hsi, hsj, Bool.false_eq_true, ↓reduceIte]
            intro q; exact hm ⟨q.2, q.1⟩
          rw [if_n hc, Int.mul_zero, Int.mul_zero]
          change chi a σ * F (sw σ x y) (sw σ y x) + chi a σ * (-1 * 1) * F (sw σ x y) (sw σ y x) = 0
          rw [Int.mul_one, Int.mul_neg, Int.mul_one, Int.neg_mul, int_add_right_neg']
        · have hc : P (sw σ x y i) (sw σ x y j) ∧ P (sw σ y x i) (sw σ y x j) := by
            simp only [sw, hsi, hsj, ↓reduceIte]; exact ⟨hal.2, hal.1⟩
          rw [if_p hc]
          change chi a σ * F (sw σ x y) (sw σ y x) + chi a σ * (-1 * -1) * F (sw σ x y) (sw σ y x) =
            2 * (chi a σ * F (sw σ x y) (sw σ y x))
          have hnn1 : (-1 : Int) * -1 = 1 := by decide
          rw [hnn1, Int.mul_one]
          exact (Int.two_mul _).symm
      rw [heq] at h2
      have hpos : (0 : Int) < 2 := int_zero_lt_two
      exact Int.le_of_mul_le_mul_left (by rwa [Int.mul_zero]) hpos
    · rw [boolSum_congr (g := fun _ => (0 : Int)), boolSum_zero]
      · exact Int.le_refl 0
      · intro σ
        have hnc : ¬ (P (sw σ x y i) (sw σ x y j) ∧ P (sw σ y x i) (sw σ y x j)) := by
          unfold sw
          cases σ i <;> cases σ j <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · exact hal
          · exact hm
          · intro q; exact hm ⟨q.2, q.1⟩
          · intro q; exact hal ⟨q.2, q.1⟩
        dsimp only
        rw [if_n hnc, Int.mul_zero]

/-- Conditioning on a one-coordinate relation keeps the cone. -/
theorem cone_single {N : Nat} {F : (Fin N → Int) → (Fin N → Int) → Int} (hF : Cone F)
    (P : Int → Prop) [∀ s, Decidable (P s)] (i : Fin N) :
    Cone (fun x y => if P (x i) ∧ P (y i) then F x y else 0) := by
  intro x y h a
  by_cases hp : P (x i) ∧ P (y i)
  · unfold walsh
    rw [boolSum_congr (g := fun σ => chi a σ * F (sw σ x y) (sw σ y x))]
    · exact hF x y h a
    · intro σ
      have hc : P (sw σ x y i) ∧ P (sw σ y x i) := by
        unfold sw; cases σ i <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact hp
        · exact ⟨hp.2, hp.1⟩
      dsimp only
      rw [if_p hc]
  · unfold walsh
    rw [boolSum_congr (g := fun _ => (0 : Int)), boolSum_zero]
    · exact Int.le_refl 0
    · intro σ
      have hnc : ¬ (P (sw σ x y i) ∧ P (sw σ y x i)) := by
        unfold sw; cases σ i <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact hp
        · intro q; exact hp ⟨q.2, q.1⟩
      dsimp only
      rw [if_n hnc, Int.mul_zero]

/-- Conditioning on a conjunction of two-coordinate relations keeps the cone. -/
theorem cone_pairs {N : Nat} {F : (Fin N → Int) → (Fin N → Int) → Int} (hF : Cone F)
    (P : Fin N → Fin N → Int → Int → Prop) [∀ i j s t, Decidable (P i j s t)]
    (hP : ∀ i j s s' t t', s' ≤ s → t' ≤ t → P i j s t' → P i j s' t → P i j s t ∧ P i j s' t')
    (ps : List (Fin N × Fin N)) :
    Cone (fun x y => if (∀ p, p ∈ ps → P p.1 p.2 (x p.1) (x p.2) ∧ P p.1 p.2 (y p.1) (y p.2))
      then F x y else 0) := by
  induction ps with
  | nil =>
    intro x y h a
    unfold walsh
    rw [boolSum_congr (g := fun σ => chi a σ * F (sw σ x y) (sw σ y x))]
    · exact hF x y h a
    · intro σ; dsimp only; rw [if_p (fun _ hm => nomatch hm)]
  | cons p rest ih =>
    have h1 := cone_pair ih (P p.1 p.2) (hP p.1 p.2) p.1 p.2
    intro x y h a
    unfold walsh
    rw [boolSum_congr (g := fun σ => chi a σ *
      (if P p.1 p.2 (sw σ x y p.1) (sw σ x y p.2) ∧ P p.1 p.2 (sw σ y x p.1) (sw σ y x p.2) then
        (if ∀ q, q ∈ rest → P q.1 q.2 (sw σ x y q.1) (sw σ x y q.2) ∧ P q.1 q.2 (sw σ y x q.1) (sw σ y x q.2)
          then F (sw σ x y) (sw σ y x) else 0) else 0))]
    · exact h1 x y h a
    · intro σ
      dsimp only
      congr 1
      by_cases hhead : P p.1 p.2 (sw σ x y p.1) (sw σ x y p.2) ∧ P p.1 p.2 (sw σ y x p.1) (sw σ y x p.2)
      · rw [if_p hhead]
        by_cases htail : ∀ q, q ∈ rest → P q.1 q.2 (sw σ x y q.1) (sw σ x y q.2) ∧ P q.1 q.2 (sw σ y x q.1) (sw σ y x q.2)
        · rw [if_p htail, if_p]
          intro q hq; cases hq with | head => exact hhead | tail _ hr => exact htail q hr
        · rw [if_n htail, if_n]
          intro hall; exact htail (fun q hq => hall q (List.Mem.tail p hq))
      · rw [if_n hhead, if_n]
        intro hall; exact hhead (hall p (List.Mem.head rest))

/-- Conditioning on a conjunction of one-coordinate relations keeps the cone. -/
theorem cone_singles {N : Nat} {F : (Fin N → Int) → (Fin N → Int) → Int} (hF : Cone F)
    (P : Fin N → Int → Prop) [∀ i s, Decidable (P i s)] (is : List (Fin N)) :
    Cone (fun x y => if (∀ i, i ∈ is → P i (x i) ∧ P i (y i)) then F x y else 0) := by
  induction is with
  | nil =>
    intro x y h a
    unfold walsh
    rw [boolSum_congr (g := fun σ => chi a σ * F (sw σ x y) (sw σ y x))]
    · exact hF x y h a
    · intro σ; dsimp only; rw [if_p (fun _ hm => nomatch hm)]
  | cons i rest ih =>
    have h1 := cone_single ih (P i) i
    intro x y h a
    unfold walsh
    rw [boolSum_congr (g := fun σ => chi a σ *
      (if P i (sw σ x y i) ∧ P i (sw σ y x i) then
        (if ∀ j, j ∈ rest → P j (sw σ x y j) ∧ P j (sw σ y x j)
          then F (sw σ x y) (sw σ y x) else 0) else 0))]
    · exact h1 x y h a
    · intro σ
      dsimp only
      congr 1
      by_cases hhead : P i (sw σ x y i) ∧ P i (sw σ y x i)
      · rw [if_p hhead]
        by_cases htail : ∀ j, j ∈ rest → P j (sw σ x y j) ∧ P j (sw σ y x j)
        · rw [if_p htail, if_p]
          intro j hj; cases hj with | head => exact hhead | tail _ hr => exact htail j hr
        · rw [if_n htail, if_n]
          intro hall; exact htail (fun j hj => hall j (List.Mem.tail i hj))
      · rw [if_n hhead, if_n]
        intro hall; exact hhead (hall i (List.Mem.head rest))

theorem flip_flip {N : Nat} (i : Fin N) (σ : Fin N → Bool) :
    flipAt i (flipAt i σ) = σ := by
  funext k
  unfold flipAt
  by_cases h : k = i
  · subst h; simp only [↓reduceIte, Bool.not_not]
  · simp only [h, ↓reduceIte]

theorem chi_flip {N : Nat} (a : Fin N → Nat) (i : Fin N) (σ : Fin N → Bool) :
    chi a (flipAt i σ) = (-1 : Int) ^ a i * chi a σ := by
  unfold chi
  have h1 : finProd N (fun k => sgn (flipAt i σ k) ^ a k) =
      finProd N (fun k => (if k = i then (-1 : Int) ^ a k else 1) * sgn (σ k) ^ a k) :=
    finProd_congr fun k => by
      unfold flipAt
      by_cases hk : k = i
      · subst hk; simp only [↓reduceIte]
        rw [← int_mul_pow]
        congr 1
        cases σ k <;> rfl
      · simp only [hk, ↓reduceIte, Int.one_mul]
  rw [h1, ← finProd_mul]
  congr 1
  have h2 : finProd N (fun k => if k = i then (-1 : Int) ^ a k else 1) =
      finProd N (fun k => if k = i then (-1 : Int) ^ a i else 1) :=
    finProd_congr fun k => by
      by_cases hk : k = i
      · subst hk; rfl
      · rw [if_n hk, if_n hk]
  rw [h2, finProd_single]

theorem walsh_reflect {N : Nat} (F : (Fin N → Int) → (Fin N → Int) → Int)
    (x y : Fin N → Int) (a : Fin N → Nat) (i : Fin N) (d : Int) (hxy : x i = y i) :
    walsh F x (vAdd y (vSingle i d)) a =
      (-1 : Int) ^ a i * walsh F (vAdd x (vSingle i d)) y a := by
  unfold walsh
  rw [boolSum_mul_left, ← boolSum_flip i]
  refine boolSum_congr fun σ => ?_
  have e1 : sw (flipAt i σ) x (vAdd y (vSingle i d)) = sw σ (vAdd x (vSingle i d)) y := by
    funext k; unfold sw flipAt vAdd vSingle
    by_cases hk : k = i
    · subst hk; cases σ k <;> simp [hxy]
    · simp [hk]
  have e2 : sw (flipAt i σ) (vAdd y (vSingle i d)) x = sw σ y (vAdd x (vSingle i d)) := by
    funext k; unfold sw flipAt vAdd vSingle
    by_cases hk : k = i
    · subst hk; cases σ k <;> simp [hxy]
    · simp [hk]
  rw [e1, e2, chi_flip, Int.mul_assoc]

theorem walsh_move {N : Nat} (F : (Fin N → Int) → (Fin N → Int) → Int)
    (x y : Fin N → Int) (a : Fin N → Nat) (i : Fin N) (d : Int) :
    walsh (fun u v => F (vAdd u (vSingle i d)) v + F u (vAdd v (vSingle i d))) x y a =
      walsh F (vAdd x (vSingle i d)) y a + walsh F x (vAdd y (vSingle i d)) a := by
  unfold walsh
  rw [boolSum_congr (fun σ => Int.mul_add (chi a σ) _ _), boolSum_add]
  have e1 : ∀ σ : Fin N → Bool,
      F (vAdd (sw σ x y) (vSingle i d)) (sw σ y x) +
        F (sw σ x y) (vAdd (sw σ y x) (vSingle i d)) =
      F (sw σ (vAdd x (vSingle i d)) y) (sw σ y (vAdd x (vSingle i d))) +
        F (sw σ x (vAdd y (vSingle i d))) (sw σ (vAdd y (vSingle i d)) x) := by
    intro σ
    cases hsi : σ i with
    | false =>
      have s1 : vAdd (sw σ x y) (vSingle i d) = sw σ (vAdd x (vSingle i d)) y := by
        funext k; unfold sw vAdd vSingle; by_cases hk : k = i
        · subst hk; simp only [hsi, Bool.false_eq_true, ↓reduceIte]
        · simp only [hk, ↓reduceIte, Int.add_zero]
      have s2 : sw σ y x = sw σ y (vAdd x (vSingle i d)) := by
        funext k; unfold sw vAdd vSingle; by_cases hk : k = i
        · subst hk; simp only [hsi, Bool.false_eq_true, ↓reduceIte]
        · simp only [hk, ↓reduceIte, Int.add_zero]
      have s3 : sw σ x y = sw σ x (vAdd y (vSingle i d)) := by
        funext k; unfold sw vAdd vSingle; by_cases hk : k = i
        · subst hk; simp only [hsi, Bool.false_eq_true, ↓reduceIte]
        · simp only [hk, ↓reduceIte, Int.add_zero]
      have s4 : vAdd (sw σ y x) (vSingle i d) = sw σ (vAdd y (vSingle i d)) x := by
        funext k; unfold sw vAdd vSingle; by_cases hk : k = i
        · subst hk; simp only [hsi, Bool.false_eq_true, ↓reduceIte]
        · simp only [hk, ↓reduceIte, Int.add_zero]
      rw [s1, s4, s2, s3]
    | true =>
      have s1 : vAdd (sw σ x y) (vSingle i d) = sw σ x (vAdd y (vSingle i d)) := by
        funext k; unfold sw vAdd vSingle; by_cases hk : k = i
        · subst hk; simp only [hsi, ↓reduceIte]
        · simp only [hk, ↓reduceIte, Int.add_zero]
      have s2 : sw σ y x = sw σ (vAdd y (vSingle i d)) x := by
        funext k; unfold sw vAdd vSingle; by_cases hk : k = i
        · subst hk; simp only [hsi, ↓reduceIte]
        · simp only [hk, ↓reduceIte, Int.add_zero]
      have s3 : sw σ x y = sw σ (vAdd x (vSingle i d)) y := by
        funext k; unfold sw vAdd vSingle; by_cases hk : k = i
        · subst hk; simp only [hsi, ↓reduceIte]
        · simp only [hk, ↓reduceIte, Int.add_zero]
      have s4 : vAdd (sw σ y x) (vSingle i d) = sw σ y (vAdd x (vSingle i d)) := by
        funext k; unfold sw vAdd vSingle; by_cases hk : k = i
        · subst hk; simp only [hsi, ↓reduceIte]
        · simp only [hk, ↓reduceIte, Int.add_zero]
      rw [s1, s4, s2, s3, Int.add_comm]
  have hsum : boolSum N (fun σ => chi a σ * F (vAdd (sw σ x y) (vSingle i d)) (sw σ y x) +
        chi a σ * F (sw σ x y) (vAdd (sw σ y x) (vSingle i d))) =
      boolSum N (fun σ => chi a σ * F (sw σ (vAdd x (vSingle i d)) y) (sw σ y (vAdd x (vSingle i d))) +
        chi a σ * F (sw σ x (vAdd y (vSingle i d))) (sw σ (vAdd y (vSingle i d)) x)) :=
    boolSum_congr fun σ => by rw [← Int.mul_add, e1 σ, Int.mul_add]
  rw [← boolSum_add, hsum, boolSum_add]

/-- Moving either walker by one unit in either direction keeps the cone. -/
theorem cone_move {N : Nat} {F : (Fin N → Int) → (Fin N → Int) → Int} (hF : Cone F)
    (i : Fin N) (d : Int) (hd : d = 1 ∨ d = -1) :
    Cone (fun x y => F (vAdd x (vSingle i d)) y + F x (vAdd y (vSingle i d))) := by
  intro x y h a
  rw [walsh_move]
  have up : ∀ k, d = 1 → y k ≤ vAdd x (vSingle i d) k := by
    intro k hk; subst hk; unfold vAdd vSingle
    by_cases e : k = i
    · subst e; simp only [↓reduceIte]; exact Int.le_trans (h k) (Int.le_add_of_nonneg_right int_zero_le_one)
    · simp only [e, ↓reduceIte, Int.add_zero]; exact h k
  have down : ∀ k, d = -1 → vAdd y (vSingle i d) k ≤ x k := by
    intro k hk; subst hk; unfold vAdd vSingle
    by_cases e : k = i
    · subst e; simp only [↓reduceIte]; exact Int.le_trans (Int.add_le_add_left (int_neg_one_le_zero) (y k)) (by rw [Int.add_zero]; exact h k)
    · simp only [e, ↓reduceIte, Int.add_zero]; exact h k
  by_cases e : x i = y i
  · have r := walsh_reflect F x y a i d e
    rcases hd with hd | hd
    · have p := hF _ _ (fun k => up k hd) a
      rw [r]
      have hmul : 0 ≤ (1 + (-1 : Int) ^ a i) * walsh F (vAdd x (vSingle i d)) y a :=
        Int.mul_nonneg (one_add_neg_one_pow_nonneg (a i)) p
      rwa [Int.add_mul, Int.one_mul] at hmul
    · have p := hF _ _ (fun k => down k hd) a
      have r' : walsh F (vAdd x (vSingle i d)) y a =
          (-1 : Int) ^ a i * walsh F x (vAdd y (vSingle i d)) a := by
        rw [r, ← Int.mul_assoc, int_pow_neg_one_sq, Int.one_mul]
      rw [r']
      have hmul : 0 ≤ (1 + (-1 : Int) ^ a i) * walsh F x (vAdd y (vSingle i d)) a :=
        Int.mul_nonneg (one_add_neg_one_pow_nonneg (a i)) p
      rw [Int.add_mul, Int.one_mul, Int.add_comm] at hmul
      exact hmul
  · have hlt : y i < x i := int_le_antisymm_lt (h i) e
    have hstep1 : ∀ k, y k ≤ vAdd x (vSingle i d) k := fun k => by
      unfold vAdd vSingle
      by_cases q : k = i
      · subst q; simp only [↓reduceIte]
        rcases hd with hd | hd
        · rw [hd]; exact Int.le_trans (h k) (Int.le_add_of_nonneg_right int_zero_le_one)
        · rw [hd]; exact Int.le_of_lt_add_one (by
            have : x k + (-1) + 1 = x k := by rw [Int.add_assoc, Int.add_left_neg, Int.add_zero]
            rw [this]; exact hlt)
      · simp only [q, ↓reduceIte, Int.add_zero]; exact h k
    have hstep2 : ∀ k, vAdd y (vSingle i d) k ≤ x k := fun k => by
      unfold vAdd vSingle
      by_cases q : k = i
      · subst q; simp only [↓reduceIte]
        rcases hd with hd | hd
        · rw [hd]; exact Int.add_one_le_of_lt hlt
        · rw [hd]; exact Int.le_trans (Int.add_le_add_left (int_neg_one_le_zero) (y k))
            (by rw [Int.add_zero]; exact h k)
      · simp only [q, ↓reduceIte, Int.add_zero]; exact h k
    exact Int.add_nonneg (hF _ _ hstep1 a) (hF _ _ hstep2 a)

def boolToNat (b : Bool) : Nat := if b then 1 else 0

private theorem int_pow_two_succ (n : Nat) : (2 : Int) ^ (n + 1) = 2 * (2 : Int) ^ n := by
  rw [Int.pow_succ, Int.mul_comm]

theorem sum_chi_dual {N : Nat} (σ : Fin N → Bool) :
    boolSum N (fun a => chi (fun i => boolToNat (a i)) σ) =
      if σ = fun _ => false then (2 : Int) ^ N else 0 := by
  have h := boolSum_prod (fun i b => sgn (σ i) ^ boolToNat b)
  unfold chi
  rw [h]
  by_cases e : σ = fun _ => false
  · subst e; rw [if_p rfl]
    have h2 : ∀ m, finProd m (fun _ => (1 : Int) + 1) = (2 : Int) ^ m := by
      intro m; induction m with
      | zero => rfl
      | succ n ih =>
        simp only [finProd, ih, int_pow_two_succ]
        rfl
    have heq : finProd N (fun i => sgn ((fun _ : Fin N => false) i) ^ boolToNat false +
          sgn ((fun _ : Fin N => false) i) ^ boolToNat true) =
        finProd N (fun _ => (1 : Int) + 1) :=
      finProd_congr fun _ => by simp only [sgn, boolToNat, Bool.false_eq_true, ↓reduceIte, Int.pow_zero, Int.pow_one]
    rw [heq, h2 N]
  · rw [if_n e]
    have hex : ∀ (M : Nat) (τ : Fin M → Bool), τ ≠ (fun _ => false) →
        finProd M (fun i => sgn (τ i) ^ boolToNat false + sgn (τ i) ^ boolToNat true) = 0 := by
      intro M
      induction M with
      | zero =>
        intro τ hτ; exact absurd (funext fun i => i.elim0) hτ
      | succ m ih =>
        intro τ hτ
        simp only [finProd]
        cases h0 : τ ⟨0, Nat.zero_lt_succ m⟩ with
        | true =>
          simp only [sgn, boolToNat, Bool.false_eq_true, ↓reduceIte, Int.pow_zero, Int.pow_one,
            int_add_right_neg', Int.zero_mul]
        | false =>
          have htail : (fun i : Fin m => τ i.succ) ≠ (fun _ => false) := by
            intro ht; apply hτ; funext k
            cases k using Fin.cases with
            | zero => exact h0
            | succ j => exact congrFun ht j
          rw [ih (fun i => τ i.succ) htail, Int.mul_zero]
    exact hex N σ e

theorem chi_mul {N : Nat} (a : Fin N → Nat) (σ τ : Fin N → Bool) :
    chi a σ * chi a τ = chi a (fun i => xor (σ i) (τ i)) := by
  unfold chi
  rw [finProd_mul]
  refine finProd_congr fun i => ?_
  rw [← int_mul_pow]
  congr 1
  cases h1 : σ i <;> cases h2 : τ i <;> simp only [h1, h2, sgn, xor] <;> decide

theorem chi_le_one {N : Nat} (a : Fin N → Nat) (σ : Fin N → Bool) : chi a σ ≤ 1 := by
  have hsq : chi a σ * chi a σ = 1 := by
    rw [chi_mul]; unfold chi
    have : ∀ (M : Nat) (g : Fin M → Int), (∀ i, g i = 1) → finProd M g = 1 := by
      intro M; induction M with
      | zero => intro _ _; rfl
      | succ m ih =>
        intro g hg
        simp only [finProd, hg ⟨0, Nat.zero_lt_succ m⟩, Int.one_mul]
        exact ih (fun i => g i.succ) (fun i => hg i.succ)
    exact this N _ fun i => by cases σ i <;> simp only [sgn, Bool.xor_self, Bool.false_eq_true, ↓reduceIte, Int.one_pow]
  have hnn : 0 ≤ (chi a σ - 1) * (chi a σ - 1) := int_sq_nonneg' _
  have h2 : 2 * chi a σ ≤ 2 := by
    have : (chi a σ - 1) * (chi a σ - 1) = 2 - 2 * chi a σ := by
      have expand : (chi a σ - 1) * (chi a σ - 1) = chi a σ * chi a σ - 2 * chi a σ + 1 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one, Int.two_mul]
        simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]; ac_rfl
      rw [expand, hsq]
      simp only [Int.sub_eq_add_neg]; ac_rfl
    rw [this] at hnn
    exact Int.le_of_sub_nonneg hnn
  exact Int.le_of_mul_le_mul_left (by rwa [Int.mul_one]) (int_zero_lt_two)

/-- Inversion: the value at a swap vector is recovered from the Walsh coefficients. -/
theorem walsh_inversion {N : Nat} (F : (Fin N → Int) → (Fin N → Int) → Int)
    (x y : Fin N → Int) (τ : Fin N → Bool) :
    boolSum N (fun a => chi (fun i => boolToNat (a i)) τ * walsh F x y (fun i => boolToNat (a i))) =
      (2 : Int) ^ N * F (sw τ x y) (sw τ y x) := by
  unfold walsh
  rw [boolSum_congr (fun a => boolSum_mul_left (chi (fun i => boolToNat (a i)) τ) _),
      boolSum_boolSum_comm,
      boolSum_eq_single τ]
  · rw [boolSum_congr (fun a => by rw [← Int.mul_assoc, chi_mul]),
        ← boolSum_mul_right, sum_chi_dual]
    have hx : (fun i : Fin N => xor (τ i) (τ i)) = fun _ => false := by
      funext i; cases τ i <;> rfl
    rw [hx, if_p rfl]
  · intro σ hσ
    rw [boolSum_congr (fun a => by rw [← Int.mul_assoc, chi_mul]),
        ← boolSum_mul_right, sum_chi_dual]
    have hne : (fun i : Fin N => xor (τ i) (σ i)) ≠ fun _ => false := by
      intro q; apply hσ; funext i
      have := congrFun q i
      cases h1 : τ i <;> cases h2 : σ i <;> simp [h1, h2] at this ⊢
    rw [if_n hne, Int.zero_mul]

/-- **Cone members are maximal at the join and meet.** -/
theorem cone_le {N : Nat} {F : (Fin N → Int) → (Fin N → Int) → Int} (hF : Cone F)
    (x y : Fin N → Int) : F x y ≤ F (vSup x y) (vInf x y) := by
  have hle : ∀ i, vInf x y i ≤ vSup x y i := fun i => by
    unfold vInf vSup
    by_cases h : x i ≤ y i
    · rw [if_p h, if_p h]; exact h
    · rw [if_n h, if_n h]; exact Int.le_of_lt (Int.lt_of_not_ge h)
  have h0 := walsh_inversion F (vSup x y) (vInf x y) (fun _ => false)
  have h1 := walsh_inversion F (vSup x y) (vInf x y) (fun i => decide (x i < y i))
  have e0 : ∀ u v : Fin N → Int, sw (fun _ => false) u v = u := by
    intro u v; funext i; rfl
  have e1 : sw (fun i => decide (x i < y i)) (vSup x y) (vInf x y) = x := by
    funext i; unfold sw vSup vInf
    by_cases h : x i < y i
    · simp only [h, decide_true, ↓reduceIte, Int.le_of_lt h]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : x i ≤ y i
      · rw [if_p h2]; exact Int.le_antisymm (Int.not_lt.mp h) h2
      · rw [if_n h2]
  have e2 : sw (fun i => decide (x i < y i)) (vInf x y) (vSup x y) = y := by
    funext i; unfold sw vSup vInf
    by_cases h : x i < y i
    · simp only [h, decide_true, ↓reduceIte, Int.le_of_lt h]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : x i ≤ y i
      · rw [if_p h2]; exact (Int.le_antisymm (Int.not_lt.mp h) h2).symm
      · rw [if_n h2]
  rw [e0, e0] at h0
  rw [e1, e2] at h1
  have hs : (2 : Int) ^ N * F x y ≤ (2 : Int) ^ N * F (vSup x y) (vInf x y) := by
    rw [← h0, ← h1]
    refine boolSum_le fun a => ?_
    have hchi_false : chi (fun i => boolToNat (a i)) (fun _ : Fin N => false) = 1 := by
      unfold chi
      have : ∀ (M : Nat) (g : Fin M → Int), (∀ i, g i = 1) → finProd M g = 1 := by
        intro M; induction M with
        | zero => intro _ _; rfl
        | succ m ih =>
          intro g hg
          simp only [finProd, hg ⟨0, Nat.zero_lt_succ m⟩, Int.one_mul]
          exact ih (fun i => g i.succ) (fun i => hg i.succ)
      exact this N _ fun i => by simp only [sgn, Bool.false_eq_true, ↓reduceIte, Int.one_pow]
    rw [hchi_false]
    exact Int.mul_le_mul_of_nonneg_right (chi_le_one _ _) (hF _ _ hle _)
  exact Int.le_of_mul_le_mul_left hs (int_two_pow_pos N)

/-! ## 2. Walks in a Weyl chamber and products of Wilson coefficients (`Walks.lean`) -/

/-- The three families covered by the argument. -/
inductive Family
  | SU
  | U
  | Sp
  deriving DecidableEq

private def allFins : (N : Nat) → List (Fin N)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (allFins n).map Fin.succ

private theorem mem_allFins {N : Nat} (i : Fin N) : i ∈ allFins N := by
  induction N with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact List.Mem.head _
    | succ j => exact List.Mem.tail _ (List.mem_map_of_mem (ih j))

private def allPairs (N : Nat) : List (Fin N × Fin N) :=
  (allFins N).flatMap fun i => (allFins N).map fun j => (i, j)

private theorem mem_allPairs {N : Nat} (p : Fin N × Fin N) : p ∈ allPairs N := by
  unfold allPairs
  exact List.mem_flatMap.mpr ⟨p.1, mem_allFins p.1, List.mem_map_of_mem (mem_allFins p.2)⟩

/-- Open chamber: strictly decreasing, and positive for `Sp`. -/
def Chamber {N : Nat} (G : Family) (x : Fin N → Int) : Prop :=
  (∀ p, p ∈ allPairs N → p.1 < p.2 → x p.2 < x p.1) ∧
    (∀ i, i ∈ allFins N → G = Family.Sp → 0 < x i)

private def decForall {α : Type} (l : List α) (P : α → Prop) [∀ a, Decidable (P a)] :
    Decidable (∀ a, a ∈ l → P a) :=
  match l with
  | [] => isTrue (fun _ h => nomatch h)
  | x :: xs =>
    match inferInstanceAs (Decidable (P x)), decForall xs P with
    | isTrue hx, isTrue hxs => isTrue fun a ha => by
      cases ha with | head => exact hx | tail _ h => exact hxs a h
    | isFalse hx, _ => isFalse fun hall => hx (hall x (List.Mem.head xs))
    | _, isFalse hxs => isFalse fun hall => hxs (fun a h => hall a (List.Mem.tail x h))

instance instDecChamber {N : Nat} (G : Family) (x : Fin N → Int) : Decidable (Chamber G x) :=
  let d1 : Decidable (∀ p, p ∈ allPairs N → p.1 < p.2 → x p.2 < x p.1) := decForall (allPairs N) _
  let d2 : Decidable (∀ i, i ∈ allFins N → G = Family.Sp → 0 < x i) := decForall (allFins N) _
  @instDecidableAnd _ _ d1 d2

/-- Shifted trivial weight. For `SU` it is taken modulo the all-ones vector. -/
def Start {N : Nat} (G : Family) (x : Fin N → Int) : Prop :=
  match G with
  | Family.SU => ∀ p, p ∈ allPairs N → x p.1 - x p.2 = (p.2 : Int) - (p.1 : Int)
  | Family.U => ∀ i, i ∈ allFins N → x i = (N : Int) - 1 - (i : Int)
  | Family.Sp => ∀ i, i ∈ allFins N → x i = (N : Int) - (i : Int)

instance instDecStart {N : Nat} (G : Family) (x : Fin N → Int) : Decidable (Start G x) :=
  match G with
  | Family.SU => decForall (allPairs N) _
  | Family.U => decForall (allFins N) _
  | Family.Sp => decForall (allFins N) _

/-- Number of `n`-step confined walks from the start to `x`. -/
def walk {N : Nat} (G : Family) : Nat → (Fin N → Int) → Int
  | 0, x => if Chamber G x ∧ Start G x then 1 else 0
  | n + 1, x =>
    if Chamber G x then
      finSum N (fun i =>
        walk G n (vAdd x (vSingle i 1)) + walk G n (vAdd x (vSingle i (-1))))
    else 0

/-- `n!` times the degree-`n` coefficient of the product at `x` and `y`. -/
def prodCoeff {N : Nat} (G : Family) (n : Nat) (x y : Fin N → Int) : Int :=
  finRangeSum (n + 1) (fun k =>
    (natChoose n k : Int) * (walk G k x * walk G (n - k) y))

theorem walk_eq_zero {N : Nat} (G : Family) (n : Nat) (x : Fin N → Int) (h : ¬ Chamber G x) :
    walk G n x = 0 := by
  cases n with
  | zero => exact if_n (fun q => h q.1)
  | succ _ => exact if_n h

theorem prodCoeff_eq_zero {N : Nat} (G : Family) (n : Nat) (x y : Fin N → Int)
    (h : ¬ (Chamber G x ∧ Chamber G y)) : prodCoeff G n x y = 0 := by
  unfold prodCoeff
  have : ∀ m, (∀ k, k < m → (natChoose n k : Int) * (walk G k x * walk G (n - k) y) = 0) →
      finRangeSum m (fun k => (natChoose n k : Int) * (walk G k x * walk G (n - k) y)) = 0 := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj; simp only [finRangeSum, ih (fun k hk => hj k (Nat.lt_succ_of_lt hk)),
        hj j (Nat.lt_succ_self j), Int.add_zero]
  apply this (n + 1)
  intro k _
  by_cases hx : Chamber G x
  · have hy : ¬ Chamber G y := fun hy => h ⟨hx, hy⟩
    rw [walk_eq_zero G (n - k) y hy, Int.mul_zero, Int.mul_zero]
  · rw [walk_eq_zero G k x hx, Int.zero_mul, Int.mul_zero]

private theorem finRangeSum_add (m : Nat) (f g : Nat → Int) :
    finRangeSum m (fun k => f k + g k) = finRangeSum m f + finRangeSum m g := by
  induction m with
  | zero => rfl
  | succ k ih => simp only [finRangeSum, ih]; ac_rfl

private theorem finRangeSum_mul_left (m : Nat) (c : Int) (f : Nat → Int) :
    c * finRangeSum m f = finRangeSum m (fun k => c * f k) := by
  induction m with
  | zero => exact Int.mul_zero c
  | succ k ih => simp only [finRangeSum, Int.mul_add, ih]

private theorem finRangeSum_finSum_comm {N : Nat} (m : Nat) (f : Nat → Fin N → Int) :
    finRangeSum m (fun k => finSum N (fun i => f k i)) =
    finSum N (fun i => finRangeSum m (fun k => f k i)) := by
  induction m with
  | zero => simp only [finRangeSum, finSum_zero]
  | succ k ih => simp only [finRangeSum, ih, finSum_add]

/-- Pascal's identity for convolution sums:
`∑_{k=0}^{n+1} C(n+1, k) f(k, n+1-k) = ∑_{k=0}^n C(n, k) (f(k+1, n-k) + f(k, n-k+1))`. -/
private theorem pascal_conv (n : Nat) (f : Nat → Nat → Int) :
    finRangeSum (n + 2) (fun k => (natChoose (n + 1) k : Int) * f k (n + 1 - k)) =
    finRangeSum (n + 1) (fun k => (natChoose n k : Int) * (f (k + 1) (n - k) + f k (n - k + 1))) := by
  have hshift : finRangeSum (n + 2) (fun k => (natChoose (n + 1) k : Int) * f k (n + 1 - k)) =
      f 0 (n + 1) +
        (finRangeSum (n + 1) (fun k => (natChoose n k : Int) * f (k + 1) (n - k)) +
         finRangeSum n (fun k => (natChoose n (k + 1) : Int) * f (k + 1) (n - k))) := by
    have hrec : ∀ m, m ≤ n + 1 →
        finRangeSum (m + 1) (fun k => (natChoose (n + 1) k : Int) * f k (n + 1 - k)) =
        f 0 (n + 1) +
          (finRangeSum m (fun k => (natChoose n k : Int) * f (k + 1) (n - k)) +
           finRangeSum m (fun k => (natChoose n (k + 1) : Int) * f (k + 1) (n - k))) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp only [finRangeSum, natChoose_zero_right, Nat.sub_zero, Int.natCast_one,
          Int.one_mul, Int.zero_add, Int.add_zero]
      | succ j ih =>
        intro hjm
        have hprev := ih (Nat.le_of_lt hjm)
        change finRangeSum (j + 1) (fun k => (natChoose (n + 1) k : Int) * f k (n + 1 - k)) +
            (natChoose (n + 1) (j + 1) : Int) * f (j + 1) (n + 1 - (j + 1)) = _
        rw [hprev, natChoose_succ_succ, show n + 1 - (j + 1) = n - j from Nat.succ_sub_succ n j]
        push_cast
        rw [Int.add_mul]
        change f 0 (n + 1) + (finRangeSum j _ + finRangeSum j _) +
            ((natChoose n j : Int) * f (j + 1) (n - j) + (natChoose n (j + 1) : Int) * f (j + 1) (n - j)) =
          f 0 (n + 1) + ((finRangeSum j _ + (natChoose n j : Int) * f (j + 1) (n - j)) +
            (finRangeSum j _ + (natChoose n (j + 1) : Int) * f (j + 1) (n - j)))
        ac_rfl
    have htop := hrec (n + 1) (Nat.le_refl _)
    simp only [finRangeSum, natChoose_eq_zero_of_lt (Nat.lt_succ_self n), Int.natCast_zero,
      Int.zero_mul, Int.add_zero] at htop
    exact htop
  have hright : finRangeSum (n + 1) (fun k => (natChoose n k : Int) * f k (n - k + 1)) =
      f 0 (n + 1) + finRangeSum n (fun k => (natChoose n (k + 1) : Int) * f (k + 1) (n - k)) := by
    have hrec : ∀ m, m ≤ n →
        finRangeSum (m + 1) (fun k => (natChoose n k : Int) * f k (n - k + 1)) =
        f 0 (n + 1) + finRangeSum m (fun k => (natChoose n (k + 1) : Int) * f (k + 1) (n - k)) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp only [finRangeSum, natChoose_zero_right, Nat.sub_zero, Int.natCast_one,
          Int.one_mul, Int.zero_add, Int.add_zero]
      | succ j ih =>
        intro hjm
        have hprev := ih (Nat.le_of_lt hjm)
        change finRangeSum (j + 1) (fun k => (natChoose n k : Int) * f k (n - k + 1)) +
            (natChoose n (j + 1) : Int) * f (j + 1) (n - (j + 1) + 1) = _
        rw [hprev, show n - (j + 1) + 1 = n - j from by
          have : n - (j + 1) = n - j - 1 := Nat.sub_succ n j
          rw [this, Nat.sub_add_cancel (Nat.sub_pos_of_lt hjm)]]
        change f 0 (n + 1) + finRangeSum j _ + _ = f 0 (n + 1) + (finRangeSum j _ + _)
        ac_rfl
    exact hrec n (Nat.le_refl n)
  rw [hshift,
      show f 0 (n + 1) + (finRangeSum (n + 1) (fun k => (natChoose n k : Int) * f (k + 1) (n - k)) +
        finRangeSum n (fun k => (natChoose n (k + 1) : Int) * f (k + 1) (n - k))) =
        finRangeSum (n + 1) (fun k => (natChoose n k : Int) * f (k + 1) (n - k)) +
        (f 0 (n + 1) + finRangeSum n (fun k => (natChoose n (k + 1) : Int) * f (k + 1) (n - k))) by ac_rfl,
      ← hright]
  have : finRangeSum (n + 1) (fun k => (natChoose n k : Int) * (f (k + 1) (n - k) + f k (n - k + 1))) =
      finRangeSum (n + 1) (fun k => (natChoose n k : Int) * f (k + 1) (n - k)) +
      finRangeSum (n + 1) (fun k => (natChoose n k : Int) * f k (n - k + 1)) := by
    rw [← finRangeSum_add]
    congr 1; funext k; exact Int.mul_add _ _ _
  exact this.symm

theorem prodCoeff_succ {N : Nat} (G : Family) (n : Nat) (x y : Fin N → Int)
    (hx : Chamber G x) (hy : Chamber G y) :
    prodCoeff G (n + 1) x y =
      finSum N (fun i =>
        (prodCoeff G n (vAdd x (vSingle i 1)) y + prodCoeff G n x (vAdd y (vSingle i 1))) +
        (prodCoeff G n (vAdd x (vSingle i (-1))) y + prodCoeff G n x (vAdd y (vSingle i (-1))))) := by
  unfold prodCoeff
  rw [pascal_conv n (fun a b => walk G a x * walk G b y)]
  have hstep : finRangeSum (n + 1) (fun k => (natChoose n k : Int) *
        (walk G (k + 1) x * walk G (n - k) y + walk G k x * walk G (n - k + 1) y)) =
      finRangeSum (n + 1) (fun k => finSum N (fun i =>
        (natChoose n k : Int) *
          ((walk G k (vAdd x (vSingle i 1)) * walk G (n - k) y +
            walk G k x * walk G (n - k) (vAdd y (vSingle i 1))) +
           (walk G k (vAdd x (vSingle i (-1))) * walk G (n - k) y +
            walk G k x * walk G (n - k) (vAdd y (vSingle i (-1))))))) := by
    congr 1; funext k
    simp only [walk, if_p hx, if_p hy]
    rw [finSum_mul_right, finSum_mul_left, ← finSum_add, finSum_mul_left]
    refine finSum_congr fun i => ?_
    congr 1
    rw [Int.add_mul, Int.mul_add]
    ac_rfl
  rw [hstep, finRangeSum_finSum_comm]
  refine finSum_congr fun i => ?_
  rw [← finRangeSum_add, ← finRangeSum_add, ← finRangeSum_add]
  congr 1; funext k
  simp only [Int.mul_add]

theorem cone_start {N : Nat} (G : Family) :
    Cone (N := N) (fun x y => if Start G x ∧ Start G y then 1 else 0) := by
  cases G with
  | SU =>
    have h := cone_pairs (N := N) cone_one (fun i j s t => s - t = (j : Int) - (i : Int))
      (fun i j s s' t t' h1 h2 h3 h4 => by
        -- s' <= s, t' <= t, s - t' = c, s' - t = c => s = s', t = t'
        have hdiff : (s - s') + (t - t') = 0 := by
          have : (s - t') - (s' - t) = (s - s') + (t - t') := by
            simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]; ac_rfl
          rw [← this, h3, h4, Int.sub_self]
        have hs0 : 0 ≤ s - s' := Int.sub_nonneg_of_le h1
        have ht0 : 0 ≤ t - t' := Int.sub_nonneg_of_le h2
        have hse : s = s' := Int.le_antisymm (Int.le_of_sub_nonpos (by
          have : s - s' ≤ (s - s') + (t - t') := Int.le_add_of_nonneg_right ht0
          rwa [hdiff] at this)) h1
        have hte : t = t' := Int.le_antisymm (Int.le_of_sub_nonpos (by
          have : t - t' ≤ (s - s') + (t - t') := Int.le_add_of_nonneg_left hs0
          rwa [hdiff] at this)) h2
        exact ⟨by rw [hte]; exact h3, by rw [← hse]; exact h3⟩) (allPairs N)
    intro x y hle a
    unfold walsh
    rw [boolSum_congr (g := fun σ => chi a σ *
      (if ∀ p, p ∈ allPairs N → (sw σ x y p.1 - sw σ x y p.2 = (p.2 : Int) - (p.1 : Int)) ∧
        (sw σ y x p.1 - sw σ y x p.2 = (p.2 : Int) - (p.1 : Int)) then 1 else 0))]
    · exact h x y hle a
    · intro σ; dsimp only; congr 1; congr 1
      apply propext
      exact ⟨fun ⟨h1, h2⟩ p hp => ⟨h1 p hp, h2 p hp⟩,
             fun hall => ⟨fun p hp => (hall p hp).1, fun p hp => (hall p hp).2⟩⟩
  | U =>
    have h := cone_singles (N := N) cone_one (fun i s => s = (N : Int) - 1 - (i : Int)) (allFins N)
    intro x y hle a
    unfold walsh
    rw [boolSum_congr (g := fun σ => chi a σ *
      (if ∀ i, i ∈ allFins N → (sw σ x y i = (N : Int) - 1 - (i : Int)) ∧
        (sw σ y x i = (N : Int) - 1 - (i : Int)) then 1 else 0))]
    · exact h x y hle a
    · intro σ; dsimp only; congr 1; congr 1
      apply propext
      exact ⟨fun ⟨h1, h2⟩ i hi => ⟨h1 i hi, h2 i hi⟩,
             fun hall => ⟨fun i hi => (hall i hi).1, fun i hi => (hall i hi).2⟩⟩
  | Sp =>
    have h := cone_singles (N := N) cone_one (fun i s => s = (N : Int) - (i : Int)) (allFins N)
    intro x y hle a
    unfold walsh
    rw [boolSum_congr (g := fun σ => chi a σ *
      (if ∀ i, i ∈ allFins N → (sw σ x y i = (N : Int) - (i : Int)) ∧
        (sw σ y x i = (N : Int) - (i : Int)) then 1 else 0))]
    · exact h x y hle a
    · intro σ; dsimp only; congr 1; congr 1
      apply propext
      exact ⟨fun ⟨h1, h2⟩ i hi => ⟨h1 i hi, h2 i hi⟩,
             fun hall => ⟨fun i hi => (hall i hi).1, fun i hi => (hall i hi).2⟩⟩

/-- Killing at the chamber walls keeps the cone. -/
theorem cone_chamber {N : Nat} (G : Family) {F : (Fin N → Int) → (Fin N → Int) → Int}
    (hF : Cone F) : Cone (fun x y => if Chamber G x ∧ Chamber G y then F x y else 0) := by
  have h1 := cone_singles (N := N) hF (fun _ s => G = Family.Sp → 0 < s) (allFins N)
  have h2 := cone_pairs (N := N) h1 (fun i j s t => i < j → t < s)
    (fun i j s s' t t' a b _ d =>
      ⟨fun hij => Int.lt_of_lt_of_le (d hij) a,
       fun hij => Int.lt_of_le_of_lt b (d hij)⟩) (allPairs N)
  intro x y hle a
  unfold walsh
  rw [boolSum_congr (g := fun σ => chi a σ *
    (if ∀ p, p ∈ allPairs N → (p.1 < p.2 → sw σ x y p.2 < sw σ x y p.1) ∧
        (p.1 < p.2 → sw σ y x p.2 < sw σ y x p.1) then
      (if ∀ i, i ∈ allFins N → (G = Family.Sp → 0 < sw σ x y i) ∧ (G = Family.Sp → 0 < sw σ y x i)
        then F (sw σ x y) (sw σ y x) else 0) else 0))]
  · exact h2 x y hle a
  · intro σ; dsimp only; congr 1
    by_cases hA : ∀ p, p ∈ allPairs N → (p.1 < p.2 → sw σ x y p.2 < sw σ x y p.1) ∧
        (p.1 < p.2 → sw σ y x p.2 < sw σ y x p.1)
    · rw [if_p hA]
      by_cases hB : ∀ i, i ∈ allFins N → (G = Family.Sp → 0 < sw σ x y i) ∧ (G = Family.Sp → 0 < sw σ y x i)
      · rw [if_p hB, if_p]
        exact ⟨⟨fun p hp => (hA p hp).1, fun i hi => (hB i hi).1⟩,
               ⟨fun p hp => (hA p hp).2, fun i hi => (hB i hi).2⟩⟩
      · rw [if_n hB, if_n]
        intro ⟨⟨_, b1⟩, ⟨_, b2⟩⟩; exact hB (fun i hi => ⟨b1 i hi, b2 i hi⟩)
    · rw [if_n hA, if_n]
      intro ⟨⟨a1, _⟩, ⟨a2, _⟩⟩; exact hA (fun p hp => ⟨a1 p hp, a2 p hp⟩)

/-- The product coefficient belongs to the cone at every degree. -/
theorem cone_prodCoeff {N : Nat} (G : Family) : ∀ n : Nat, Cone (N := N) (prodCoeff G n)
  | 0 => by
    have hc := cone_chamber G (cone_start (N := N) G)
    intro x y hle a
    unfold walsh
    rw [boolSum_congr (g := fun σ => chi a σ *
      (if Chamber G (sw σ x y) ∧ Chamber G (sw σ y x) then
        (if Start G (sw σ x y) ∧ Start G (sw σ y x) then 1 else 0) else 0))]
    · exact hc x y hle a
    · intro σ
      change chi a σ * prodCoeff G 0 (sw σ x y) (sw σ y x) =
        chi a σ * (if Chamber G (sw σ x y) ∧ Chamber G (sw σ y x) then
          (if Start G (sw σ x y) ∧ Start G (sw σ y x) then 1 else 0) else 0)
      congr 1
      change 0 + (natChoose 0 0 : Int) * (walk G 0 (sw σ x y) * walk G 0 (sw σ y x)) =
        (if Chamber G (sw σ x y) ∧ Chamber G (sw σ y x) then
          (if Start G (sw σ x y) ∧ Start G (sw σ y x) then 1 else 0) else 0)
      simp only [natChoose_zero_right, Int.natCast_one, Int.one_mul, Int.zero_add, walk]
      by_cases hx : Chamber G (sw σ x y) <;> by_cases hy : Chamber G (sw σ y x) <;>
        by_cases sx : Start G (sw σ x y) <;> by_cases sy : Start G (sw σ y x) <;>
        simp only [hx, hy, sx, sy, and_self, and_false, false_and, ↓reduceIte, Int.mul_one, Int.mul_zero]
  | n + 1 => by
    have ih := cone_prodCoeff (N := N) G n
    have hstep : Cone (N := N) (fun x y => finSum N (fun i =>
      (prodCoeff G n (vAdd x (vSingle i 1)) y + prodCoeff G n x (vAdd y (vSingle i 1))) +
      (prodCoeff G n (vAdd x (vSingle i (-1))) y + prodCoeff G n x (vAdd y (vSingle i (-1)))))) :=
      cone_sum fun i => cone_add (cone_move ih i 1 (Or.inl rfl)) (cone_move ih i (-1) (Or.inr rfl))
    have hc := cone_chamber G hstep
    intro x y hle a
    unfold walsh
    rw [boolSum_congr (g := fun σ => chi a σ *
      (if Chamber G (sw σ x y) ∧ Chamber G (sw σ y x) then
        finSum N (fun i =>
          (prodCoeff G n (vAdd (sw σ x y) (vSingle i 1)) (sw σ y x) +
           prodCoeff G n (sw σ x y) (vAdd (sw σ y x) (vSingle i 1))) +
          (prodCoeff G n (vAdd (sw σ x y) (vSingle i (-1))) (sw σ y x) +
           prodCoeff G n (sw σ x y) (vAdd (sw σ y x) (vSingle i (-1)))))
      else 0))]
    · exact hc x y hle a
    · intro σ
      change chi a σ * prodCoeff G (n + 1) (sw σ x y) (sw σ y x) =
        chi a σ *
          (if Chamber G (sw σ x y) ∧ Chamber G (sw σ y x) then
            finSum N (fun i =>
              (prodCoeff G n (vAdd (sw σ x y) (vSingle i 1)) (sw σ y x) +
               prodCoeff G n (sw σ x y) (vAdd (sw σ y x) (vSingle i 1))) +
              (prodCoeff G n (vAdd (sw σ x y) (vSingle i (-1))) (sw σ y x) +
               prodCoeff G n (sw σ x y) (vAdd (sw σ y x) (vSingle i (-1)))))
          else 0)
      congr 1
      by_cases hch : Chamber G (sw σ x y) ∧ Chamber G (sw σ y x)
      · rw [if_p hch]; exact prodCoeff_succ G n _ _ hch.1 hch.2
      · rw [if_n hch]; exact prodCoeff_eq_zero G (n + 1) _ _ hch

/-- **Main theorem.** For `SU(N)`, `U(N)` and `Sp(2N)`, in every degree and for all
integer vectors, the product at `x, y` is at most the product at join and meet. -/
theorem prodCoeff_le_sup_inf {N : Nat} (G : Family) (n : Nat) (x y : Fin N → Int) :
    prodCoeff G n x y ≤ prodCoeff G n (vSup x y) (vInf x y) :=
  cone_le (cone_prodCoeff G n) x y

/-- Exact cleared-denominator identity linking `prodCoeff` to the exponential generating series:
`n! * [t^n](W_x(t) W_y(t)) = prodCoeff G n x y`. -/
theorem choose_mul_fac_eq (n k : Nat) (hk : k ≤ n) :
    natChoose n k * natFac k * natFac (n - k) = natFac n :=
  natChoose_mul_fac_eq n k hk

/-! ### Consequences for `SU(N)` -/

theorem walk_shift {N : Nat} (k : Int) : ∀ (n : Nat) (x : Fin N → Int),
    walk Family.SU n (vAdd x (fun _ => k)) = walk Family.SU n x := by
  have hc : ∀ x : Fin N → Int, Chamber Family.SU (vAdd x (fun _ => k)) ↔ Chamber Family.SU x := by
    intro x; unfold Chamber vAdd
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨fun p hp hlt => by
        have := h1 p hp hlt
        exact Int.lt_of_add_lt_add_right this, fun _ _ he => nomatch he⟩
    · intro ⟨h1, _⟩
      exact ⟨fun p hp hlt => Int.add_lt_add_right (h1 p hp hlt) k, fun _ _ he => nomatch he⟩
  have hs : ∀ x : Fin N → Int, Start Family.SU (vAdd x (fun _ => k)) ↔ Start Family.SU x := by
    intro x; unfold Start vAdd
    have hsub : ∀ a b : Int, (a + k) - (b + k) = a - b := fun a b => by
      simp only [Int.sub_eq_add_neg, Int.neg_add]
      calc (a + k) + (-b + -k) = (a + -b) + (k + -k) := by ac_rfl
        _ = a + -b := by rw [int_add_right_neg', Int.add_zero]
    exact ⟨fun h p hp => by rw [← hsub (x p.1) (x p.2)]; exact h p hp,
           fun h p hp => by rw [hsub]; exact h p hp⟩
  intro n
  induction n with
  | zero =>
    intro x; simp only [walk, hc, hs]
  | succ n ih =>
    intro x
    simp only [walk, hc]
    by_cases hch : Chamber Family.SU x
    · rw [if_p hch, if_p hch]
      refine finSum_congr fun i => ?_
      have e : ∀ v : Fin N → Int, vAdd (vAdd x (fun _ => k)) v = vAdd (vAdd x v) (fun _ => k) := by
        intro v; funext j; unfold vAdd; ac_rfl
      rw [e, e, ih, ih]
    · rw [if_n hch, if_n hch]

theorem prodCoeff_shift {N : Nat} (k l : Int) (n : Nat) (x y : Fin N → Int) :
    prodCoeff Family.SU n (vAdd x (fun _ => k)) (vAdd y (fun _ => l)) = prodCoeff Family.SU n x y := by
  unfold prodCoeff
  congr 1; funext j
  rw [walk_shift, walk_shift]

/-- The fundamental weight `(1^i, 0^(N-i))`. -/
def om {N : Nat} (i : Nat) : Fin N → Int := fun k => if (k : Nat) < i then 1 else 0

/-- Adding two fundamental weights to the same vector never beats
adding one to each copy. -/
theorem fundamental_exchange {N : Nat} (n : Nat) (x : Fin N → Int) (i j : Nat) (hij : i ≤ j) :
    prodCoeff Family.SU n (vAdd (vAdd x (om i)) (om j)) x ≤
      prodCoeff Family.SU n (vAdd x (om i)) (vAdd x (om j)) := by
  have h := prodCoeff_le_sup_inf Family.SU n (vAdd (vAdd x (om i)) (om j)) (vAdd x (fun _ => 1))
  have e1 : vSup (vAdd (vAdd x (om i)) (om j)) (vAdd x (fun _ => 1)) = vAdd (vAdd x (om i)) (fun _ => 1) := by
    funext k; unfold vSup vAdd om
    by_cases hi : (k : Nat) < i
    · have hj : (k : Nat) < j := Nat.lt_of_lt_of_le hi hij
      simp only [hi, hj, ↓reduceIte]
      exact if_n (Int.not_le.mpr (Int.lt_add_of_pos_right _ Int.zero_lt_one))
    · by_cases hj : (k : Nat) < j
      · simp only [hi, hj, ↓reduceIte, Int.add_zero]
        exact if_p (Int.le_refl _)
      · simp only [hi, hj, ↓reduceIte, Int.add_zero]
        exact if_p (Int.le_add_of_nonneg_right int_zero_le_one)
  have e2 : vInf (vAdd (vAdd x (om i)) (om j)) (vAdd x (fun _ => 1)) = vAdd x (om j) := by
    funext k; unfold vInf vAdd om
    by_cases hi : (k : Nat) < i
    · have hj : (k : Nat) < j := Nat.lt_of_lt_of_le hi hij
      simp only [hi, hj, ↓reduceIte]
      exact if_n (Int.not_le.mpr (Int.lt_add_of_pos_right _ Int.zero_lt_one))
    · by_cases hj : (k : Nat) < j
      · simp only [hi, hj, ↓reduceIte, Int.add_zero]
        exact if_p (Int.le_refl _)
      · simp only [hi, hj, ↓reduceIte, Int.add_zero]
        exact if_p (Int.le_add_of_nonneg_right int_zero_le_one)
  have z : ∀ v : Fin N → Int, vAdd v (fun _ => (0 : Int)) = v := by
    intro v; funext k; exact Int.add_zero (v k)
  rw [e1, e2] at h
  have s1 := prodCoeff_shift 0 1 n (vAdd (vAdd x (om i)) (om j)) x
  have s2 := prodCoeff_shift 1 0 n (vAdd x (om i)) (vAdd x (om j))
  rw [z] at s1 s2
  rwa [s1, s2] at h

/-- Shifted `SU(3)` weight with Dynkin labels `p, q`. -/
def su3 (p q : Int) : Fin 3 → Int :=
  fun k => match k.val with | 0 => p + q + 2 | 1 => q + 1 | _ => 0

theorem om_one : (om 1 : Fin 3 → Int) = fun k => match k.val with | 0 => 1 | _ => 0 := by
  funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl

theorem om_two : (om 2 : Fin 3 → Int) = fun k => match k.val with | 0 => 1 | 1 => 1 | _ => 0 := by
  funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl

/-- The mixed difference has nonnegative coefficients in every degree. -/
theorem su3_mixed (n : Nat) (p q : Int) :
    prodCoeff Family.SU n (su3 (p + 1) (q + 1)) (su3 p q) ≤
      prodCoeff Family.SU n (su3 (p + 1) q) (su3 p (q + 1)) := by
  have h := fundamental_exchange n (su3 p q) 1 2 (by decide)
  have e1 : vAdd (vAdd (su3 p q) (om 1)) (om 2) = su3 (p + 1) (q + 1) := by
    funext k; unfold vAdd su3 om
    match k with
    | ⟨0, _⟩ => simp only [show 0 < 1 by decide, show 0 < 2 by decide, ↓reduceIte]; ac_rfl
    | ⟨1, _⟩ => simp only [show ¬(1 < 1) by decide, show 1 < 2 by decide, ↓reduceIte, Int.add_zero]
    | ⟨2, _⟩ => rfl
  have e2 : vAdd (su3 p q) (om 1) = su3 (p + 1) q := by
    funext k; unfold vAdd su3 om
    match k with
    | ⟨0, _⟩ => simp only [show 0 < 1 by decide, ↓reduceIte]; ac_rfl
    | ⟨1, _⟩ => simp only [show ¬(1 < 1) by decide, ↓reduceIte, Int.add_zero]
    | ⟨2, _⟩ => rfl
  have e3 : vAdd (su3 p q) (om 2) = su3 p (q + 1) := by
    funext k; unfold vAdd su3 om
    match k with
    | ⟨0, _⟩ => simp only [show 0 < 2 by decide, ↓reduceIte]; ac_rfl
    | ⟨1, _⟩ => simp only [show 1 < 2 by decide, ↓reduceIte]
    | ⟨2, _⟩ => rfl
  rwa [e1, e2, e3] at h

/-- Log-concavity in the first label, coefficient by coefficient. -/
theorem su3_horizontal (n : Nat) (p q : Int) :
    prodCoeff Family.SU n (su3 (p + 2) q) (su3 p q) ≤
      prodCoeff Family.SU n (su3 (p + 1) q) (su3 (p + 1) q) := by
  have h := fundamental_exchange n (su3 p q) 1 1 (Nat.le_refl 1)
  have e1 : vAdd (vAdd (su3 p q) (om 1)) (om 1) = su3 (p + 2) q := by
    funext k; unfold vAdd su3 om
    match k with
    | ⟨0, _⟩ => simp only [show 0 < 1 by decide, ↓reduceIte]; ac_rfl
    | ⟨1, _⟩ => simp only [show ¬(1 < 1) by decide, ↓reduceIte, Int.add_zero]
    | ⟨2, _⟩ => rfl
  have e2 : vAdd (su3 p q) (om 1) = su3 (p + 1) q := by
    funext k; unfold vAdd su3 om
    match k with
    | ⟨0, _⟩ => simp only [show 0 < 1 by decide, ↓reduceIte]; ac_rfl
    | ⟨1, _⟩ => simp only [show ¬(1 < 1) by decide, ↓reduceIte, Int.add_zero]
    | ⟨2, _⟩ => rfl
  rwa [e1, e2] at h

/-- The skew inequality. -/
theorem su3_skew (n : Nat) (p q : Int) :
    prodCoeff Family.SU n (su3 (p + 2) q) (su3 p (q + 1)) ≤
      prodCoeff Family.SU n (su3 (p + 1) (q + 1)) (su3 (p + 1) q) := by
  have h := prodCoeff_le_sup_inf Family.SU n (su3 (p + 2) q) (su3 p (q + 1))
  have e1 : vSup (su3 (p + 2) q) (su3 p (q + 1)) = su3 (p + 1) (q + 1) := by
    funext k; unfold vSup su3
    match k with
    | ⟨0, _⟩ =>
      change (if p + 2 + q + 2 ≤ p + (q + 1) + 2 then p + (q + 1) + 2 else p + 2 + q + 2) =
        p + 1 + (q + 1) + 2
      have hle : ¬ (p + 2 + q + 2 ≤ p + (q + 1) + 2) := by
        intro hc
        have : (2 : Int) ≤ 1 := Int.le_of_add_le_add_left (by
          have : p + q + 2 + 2 ≤ p + q + 2 + 1 := by
            have l : p + 2 + q + 2 = p + q + 2 + 2 := by ac_rfl
            have r : p + (q + 1) + 2 = p + q + 2 + 1 := by ac_rfl
            rwa [← l, ← r]
          exact this)
        exact absurd this int_not_two_le_one
      rw [if_n hle]; ac_rfl
    | ⟨1, _⟩ =>
      change (if q + 1 ≤ q + 1 + 1 then q + 1 + 1 else q + 1) = q + 1 + 1
      have hle : q + 1 ≤ q + 1 + 1 := Int.le_add_of_nonneg_right int_zero_le_one
      rw [if_p hle]
    | ⟨2, _⟩ => rfl
  have e2 : vInf (su3 (p + 2) q) (su3 p (q + 1)) = su3 (p + 1) q := by
    funext k; unfold vInf su3
    match k with
    | ⟨0, _⟩ =>
      change (if p + 2 + q + 2 ≤ p + (q + 1) + 2 then p + 2 + q + 2 else p + (q + 1) + 2) =
        p + 1 + q + 2
      have hle : ¬ (p + 2 + q + 2 ≤ p + (q + 1) + 2) := by
        intro hc
        have : (2 : Int) ≤ 1 := Int.le_of_add_le_add_left (by
          have : p + q + 2 + 2 ≤ p + q + 2 + 1 := by
            have l : p + 2 + q + 2 = p + q + 2 + 2 := by ac_rfl
            have r : p + (q + 1) + 2 = p + q + 2 + 1 := by ac_rfl
            rwa [← l, ← r]
          exact this)
        exact absurd this int_not_two_le_one
      rw [if_n hle]; ac_rfl
    | ⟨1, _⟩ =>
      change (if q + 1 ≤ q + 1 + 1 then q + 1 else q + 1 + 1) = q + 1
      have hle : q + 1 ≤ q + 1 + 1 := Int.le_add_of_nonneg_right int_zero_le_one
      rw [if_p hle]
    | ⟨2, _⟩ => rfl
  rwa [e1, e2] at h

/-! ## 3. Exact all-`(p,q)` leading and next-to-leading `SU(3)` branching multiplicities (`Branching.lean`) -/

def multBar : Nat → Nat → Nat → Nat
  | 0, p, q => if p = 0 ∧ q = 0 then 1 else 0
  | b + 1, p, q =>
    (if 1 ≤ q then multBar b p (q - 1) else 0) +
    (if 1 ≤ p then multBar b (p - 1) (q + 1) else 0) +
    multBar b (p + 1) q

def su3Mult : Nat → Nat → Nat → Nat → Nat
  | 0, b, p, q => multBar b p q
  | a + 1, b, p, q =>
    (if 1 ≤ p then su3Mult a b (p - 1) q else 0) +
    (if 1 ≤ q then su3Mult a b (p + 1) (q - 1) else 0) +
    su3Mult a b p (q + 1)

theorem multBar_support : ∀ (b p q : Nat), b < p + q → multBar b p q = 0
  | 0, p, q, h => by
    simp only [multBar]
    rw [if_n]
    intro ⟨hp, hq⟩; subst hp hq; exact absurd h (Nat.lt_irrefl 0)
  | b + 1, p, q, h => by
    simp only [multBar]
    have h1 : (if 1 ≤ q then multBar b p (q - 1) else 0) = 0 := by
      split
      · rename_i hq
        exact multBar_support b p (q - 1) (Nat.lt_of_succ_lt_succ (by
          have : (p + (q - 1)).succ = p + q := by
            change p + (q - 1) + 1 = p + q; rw [Nat.add_assoc, Nat.sub_add_cancel hq]
          rw [this]; exact h))
      · rfl
    have h2 : (if 1 ≤ p then multBar b (p - 1) (q + 1) else 0) = 0 := by
      split
      · rename_i hp
        exact multBar_support b (p - 1) (q + 1) (Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt h) (by
          have : p - 1 + (q + 1) = p + q := by
            rw [Nat.add_comm q 1, ← Nat.add_assoc, Nat.sub_add_cancel hp]
          rw [this]; exact Nat.le_refl _))
      · rfl
    have h3 : multBar b (p + 1) q = 0 :=
      multBar_support b (p + 1) q (Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt h) (by
        have : p + 1 + q = p + q + 1 := Nat.add_right_comm p 1 q
        rw [this]; exact Nat.le_succ (p + q)))
    rw [h1, h2, h3]

theorem su3Mult_support : ∀ (a b p q : Nat), a + b < p + q → su3Mult a b p q = 0
  | 0, b, p, q, h => multBar_support b p q (by rwa [Nat.zero_add] at h)
  | a + 1, b, p, q, h => by
    simp only [su3Mult]
    have hs : a + b + 1 < p + q := by rwa [Nat.add_right_comm a 1 b] at h
    have h1 : (if 1 ≤ p then su3Mult a b (p - 1) q else 0) = 0 := by
      split
      · rename_i hp
        exact su3Mult_support a b (p - 1) q (Nat.lt_of_succ_lt_succ (by
          have : (p - 1 + q).succ = p + q := by
            change p - 1 + q + 1 = p + q; rw [Nat.add_right_comm, Nat.sub_add_cancel hp]
          rw [this]; exact hs))
      · rfl
    have h2 : (if 1 ≤ q then su3Mult a b (p + 1) (q - 1) else 0) = 0 := by
      split
      · rename_i hq
        exact su3Mult_support a b (p + 1) (q - 1) (Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hs) (by
          have : p + 1 + (q - 1) = p + q := by
            rw [Nat.add_assoc, Nat.add_comm 1, Nat.sub_add_cancel hq]
          rw [this]; exact Nat.le_refl _))
      · rfl
    have h3 : su3Mult a b p (q + 1) = 0 :=
      su3Mult_support a b p (q + 1) (Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hs) (by
        have : p + (q + 1) = p + q + 1 := (Nat.add_assoc p q 1).symm
        rw [this]; exact Nat.le_succ (p + q)))
    rw [h1, h2, h3]

theorem multBar_triality : ∀ (b p q : Nat),
    multBar b p q ≠ 0 → (p + 2 * q) % 3 = (2 * b) % 3
  | 0, p, q, h => by
    simp only [multBar] at h
    split at h
    · rename_i hpq; rw [hpq.1, hpq.2]
    · exact absurd rfl h
  | b + 1, p, q, h => by
    simp only [multBar] at h
    by_cases h1 : (if 1 ≤ q then multBar b p (q - 1) else 0) ≠ 0
    · by_cases hq : 1 ≤ q
      · rw [if_p hq] at h1
        have ih := multBar_triality b p (q - 1) h1
        have eq1 : p + 2 * q = (p + 2 * (q - 1)) + 2 := by
          have : 2 * q = 2 * (q - 1) + 2 := by rw [← Nat.mul_add_one, Nat.sub_add_cancel hq]
          rw [this, Nat.add_assoc]
        have eq2 : 2 * (b + 1) = 2 * b + 2 := Nat.mul_succ 2 b
        rw [eq1, eq2, Nat.add_mod, ih, ← Nat.add_mod]
      · rw [if_n hq] at h1; exact absurd rfl h1
    · have h1z : (if 1 ≤ q then multBar b p (q - 1) else 0) = 0 :=
        if hz : (if 1 ≤ q then multBar b p (q - 1) else 0) = 0 then hz else absurd hz h1
      by_cases h2 : (if 1 ≤ p then multBar b (p - 1) (q + 1) else 0) ≠ 0
      · by_cases hp : 1 ≤ p
        · rw [if_p hp] at h2
          have ih := multBar_triality b (p - 1) (q + 1) h2
          have eq1 : p + 2 * q + 1 = (p - 1) + 2 * (q + 1) := by
            rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_right_comm p (2 * q) 1,
                show p + 1 = p - 1 + 2 from by
                  have := Nat.sub_add_cancel hp
                  calc p + 1 = (p - 1 + 1) + 1 := by rw [this]
                    _ = p - 1 + 2 := Nat.add_assoc _ _ _]
            exact Nat.add_right_comm (p - 1) 2 (2 * q)
          have eq2 : (p + 2 * q + 3) % 3 = (p + 2 * q) % 3 := Nat.add_mod_right _ 3
          rw [← eq2, show p + 2 * q + 3 = ((p + 2 * q + 1) + 2) from Nat.add_assoc _ 1 2,
              eq1, Nat.add_mod, ih, ← Nat.add_mod]
          rfl
        · rw [if_n hp] at h2; exact absurd rfl h2
      · have h2z : (if 1 ≤ p then multBar b (p - 1) (q + 1) else 0) = 0 :=
          if hz : (if 1 ≤ p then multBar b (p - 1) (q + 1) else 0) = 0 then hz else absurd hz h2
        rw [h1z, h2z, Nat.zero_add] at h
        have ih := multBar_triality b (p + 1) q h
        have eq1 : (p + 1) + 2 * q = (p + 2 * q) + 1 := Nat.add_right_comm p 1 (2 * q)
        have eq2 : (p + 2 * q + 3) % 3 = (p + 2 * q) % 3 := Nat.add_mod_right _ 3
        rw [← eq2, show p + 2 * q + 3 = ((p + 2 * q + 1) + 2) from Nat.add_assoc _ 1 2,
            ← eq1, Nat.add_mod, ih, ← Nat.add_mod]
        rfl

theorem su3Mult_triality : ∀ (a b p q : Nat),
    su3Mult a b p q ≠ 0 → (p + 2 * q) % 3 = (a + 2 * b) % 3
  | 0, b, p, q, h => by
    rw [Nat.zero_add]; exact multBar_triality b p q h
  | a + 1, b, p, q, h => by
    simp only [su3Mult] at h
    by_cases h1 : (if 1 ≤ p then su3Mult a b (p - 1) q else 0) ≠ 0
    · by_cases hp : 1 ≤ p
      · rw [if_p hp] at h1
        have ih := su3Mult_triality a b (p - 1) q h1
        have eq1 : p + 2 * q = ((p - 1) + 2 * q) + 1 := by
          rw [Nat.add_right_comm (p - 1) (2 * q) 1, Nat.sub_add_cancel hp]
        have eq2 : (a + 1) + 2 * b = (a + 2 * b) + 1 := Nat.add_right_comm a 1 (2 * b)
        rw [eq1, eq2, Nat.add_mod, ih, ← Nat.add_mod]
      · rw [if_n hp] at h1; exact absurd rfl h1
    · have h1z : (if 1 ≤ p then su3Mult a b (p - 1) q else 0) = 0 :=
        if hz : (if 1 ≤ p then su3Mult a b (p - 1) q else 0) = 0 then hz else absurd hz h1
      by_cases h2 : (if 1 ≤ q then su3Mult a b (p + 1) (q - 1) else 0) ≠ 0
      · by_cases hq : 1 ≤ q
        · rw [if_p hq] at h2
          have ih := su3Mult_triality a b (p + 1) (q - 1) h2
          have eq1 : p + 2 * q = ((p + 1) + 2 * (q - 1)) + 1 := by
            have : 2 * q = 2 * (q - 1) + 2 := by rw [← Nat.mul_add_one, Nat.sub_add_cancel hq]
            rw [this, Nat.add_assoc p 1 (2 * (q - 1)), Nat.add_assoc p (1 + 2 * (q - 1)) 1,
                Nat.add_comm 1 (2 * (q - 1)), Nat.add_assoc (2 * (q - 1)) 1 1]
          have eq2 : (a + 1) + 2 * b = (a + 2 * b) + 1 := Nat.add_right_comm a 1 (2 * b)
          rw [eq1, eq2, Nat.add_mod, ih, ← Nat.add_mod]
        · rw [if_n hq] at h2; exact absurd rfl h2
      · have h2z : (if 1 ≤ q then su3Mult a b (p + 1) (q - 1) else 0) = 0 :=
          if hz : (if 1 ≤ q then su3Mult a b (p + 1) (q - 1) else 0) = 0 then hz else absurd hz h2
        rw [h1z, h2z, Nat.zero_add] at h
        have ih := su3Mult_triality a b p (q + 1) h
        have eq1 : p + 2 * (q + 1) = (p + 2 * q) + 2 := by rw [Nat.mul_succ, Nat.add_assoc]
        have eq2 : (p + 2 * q + 3) % 3 = (p + 2 * q) % 3 := Nat.add_mod_right _ 3
        have eq3 : (a + 1) + 2 * b = (a + 2 * b) + 1 := Nat.add_right_comm a 1 (2 * b)
        rw [← eq2, show p + 2 * q + 3 = (p + 2 * q + 2) + 1 from rfl,
            ← eq1, Nat.add_mod, ih, ← Nat.add_mod, eq3]

theorem multBar_leading : ∀ (b p q : Nat), p + q = b →
    multBar b p q = if p = 0 then 1 else 0
  | 0, p, q, h => by
    have hp : p = 0 := Nat.eq_zero_of_le_zero (by rw [← h]; exact Nat.le_add_right p q)
    have hq : q = 0 := Nat.eq_zero_of_le_zero (by rw [← h]; exact Nat.le_add_left q p)
    subst hp hq; rfl
  | b + 1, p, q, h => by
    simp only [multBar]
    have h2 : (if 1 ≤ p then multBar b (p - 1) (q + 1) else 0) = 0 := by
      split
      · rename_i hp
        have heq : p - 1 + (q + 1) = b + 1 := by
          rw [Nat.add_comm q 1, ← Nat.add_assoc, Nat.sub_add_cancel hp, h]
        exact multBar_support b (p - 1) (q + 1) (by rw [heq]; exact Nat.lt_succ_self b)
      · rfl
    have h3 : multBar b (p + 1) q = 0 :=
      multBar_support b (p + 1) q (by
        rw [Nat.add_right_comm p 1 q, h]
        exact Nat.lt_trans (Nat.lt_succ_self b) (Nat.lt_succ_self (b + 1)))
    rw [h2, h3, Nat.add_zero]
    by_cases hq : 1 ≤ q
    · rw [if_p hq]
      exact multBar_leading b p (q - 1) (Nat.succ.inj (by
        change p + (q - 1) + 1 = b + 1
        rw [Nat.add_assoc, Nat.sub_add_cancel hq, h]))
    · have hq0 : q = 0 := Nat.eq_zero_of_not_pos (fun hpos => hq hpos)
      subst hq0
      have hp : p ≠ 0 := by intro hp0; subst hp0; exact Nat.succ_ne_zero b h.symm
      rw [if_n hq, if_n hp]

theorem su3Mult_leading : ∀ (a b p q : Nat), a + b = p + q →
    su3Mult a b p q = if a = p ∧ b = q then 1 else 0
  | 0, b, p, q, h => by
    rw [Nat.zero_add] at h
    rw [su3Mult, multBar_leading b p q h.symm]
    by_cases hp : p = 0
    · subst hp; rw [Nat.zero_add] at h; subst h; simp
    · rw [if_n hp, if_n]
      intro ⟨h1, _⟩; exact hp h1.symm
  | a + 1, b, p, q, h => by
    simp only [su3Mult]
    have h2 : (if 1 ≤ q then su3Mult a b (p + 1) (q - 1) else 0) = 0 := by
      split
      · rename_i hq
        have heq : p + 1 + (q - 1) = a + b + 1 := by
          rw [Nat.add_assoc, Nat.add_comm 1, Nat.sub_add_cancel hq, ← h, Nat.add_right_comm]
        exact su3Mult_support a b (p + 1) (q - 1) (by rw [heq]; exact Nat.lt_succ_self _)
      · rfl
    have h3 : su3Mult a b p (q + 1) = 0 :=
      su3Mult_support a b p (q + 1) (by
        have heq : p + (q + 1) = a + b + 2 := by
          rw [← Nat.add_assoc, ← h, Nat.add_right_comm a 1 b]
        rw [heq]
        exact Nat.lt_trans (Nat.lt_succ_self (a + b)) (Nat.lt_succ_self (a + b + 1)))
    rw [h2, h3, Nat.add_zero, Nat.add_zero]
    by_cases hp : 1 ≤ p
    · rw [if_p hp]
      have hs : a + b = (p - 1) + q := Nat.succ.inj (by
        change a + b + 1 = p - 1 + q + 1
        rw [Nat.add_right_comm (p - 1) q 1, Nat.sub_add_cancel hp, ← h, Nat.add_right_comm])
      rw [su3Mult_leading a b (p - 1) q hs]
      by_cases ha : a = p - 1
      · by_cases hb : b = q
        · rw [if_p ⟨ha, hb⟩, if_p ⟨by rw [ha, Nat.sub_add_cancel hp], hb⟩]
        · rw [if_n (fun q => hb q.2), if_n (fun q => hb q.2)]
      · rw [if_n (fun q => ha q.1), if_n (fun ⟨h1, _⟩ => ha (by
            have : a + 1 = (p - 1) + 1 := by rw [h1, Nat.sub_add_cancel hp]
            exact Nat.succ.inj this))]
    · have hp0 : p = 0 := Nat.eq_zero_of_not_pos (fun hpos => hp hpos)
      subst hp0
      rw [if_n hp, if_n]
      intro ⟨h1, _⟩; exact Nat.succ_ne_zero a h1

theorem multBar_ntl : ∀ (b p q : Nat), p + q + 1 = b →
    multBar b p q = if p = 1 then q + 1 else 0
  | 0, _, _, h => absurd h (Nat.succ_ne_zero _)
  | b + 1, p, q, h => by
    simp only [multBar]
    have h3 : multBar b (p + 1) q = 0 :=
      multBar_support b (p + 1) q (by
        rw [Nat.add_right_comm p 1 q]
        have := Nat.succ.inj h
        rw [this]; exact Nat.lt_succ_self b)
    rw [h3, Nat.add_zero]
    have h2 : (if 1 ≤ p then multBar b (p - 1) (q + 1) else 0) =
        if p = 1 then 1 else 0 := by
      by_cases hp : 1 ≤ p
      · rw [if_p hp]
        have hs : p - 1 + (q + 1) = b := Nat.succ.inj (by
          change p - 1 + (q + 1) + 1 = b + 1
          rw [Nat.add_comm q 1, ← Nat.add_assoc, Nat.sub_add_cancel hp, h])
        rw [multBar_leading b (p - 1) (q + 1) hs]
        by_cases hp1 : p = 1
        · subst hp1; simp
        · have : p - 1 ≠ 0 := by
            intro h0; apply hp1
            have := Nat.sub_add_cancel hp; rw [h0, Nat.zero_add] at this; exact this.symm
          rw [if_n this, if_n hp1]
      · have hp1 : p ≠ 1 := fun e => by subst e; exact hp (Nat.le_refl 1)
        rw [if_n hp, if_n hp1]
    rw [h2]
    by_cases hq : 1 ≤ q
    · rw [if_p hq]
      have hs : p + (q - 1) + 1 = b := Nat.succ.inj (by
        change p + (q - 1) + 1 + 1 = b + 1
        rw [Nat.add_assoc p (q - 1) 1, Nat.sub_add_cancel hq, h])
      rw [multBar_ntl b p (q - 1) hs]
      by_cases hp1 : p = 1
      · rw [if_p hp1, if_p hp1, if_p hp1, Nat.sub_add_cancel hq]
      · rw [if_n hp1, if_n hp1, if_n hp1]
    · have hq0 : q = 0 := Nat.eq_zero_of_not_pos (fun hpos => hq hpos)
      subst hq0; rw [if_n hq, Nat.zero_add]

/-- **Theorem (Exact All-`(p,q)` Next-to-Leading `SU(3)` Multiplicity, Left Sector):**
`m_{p+1, q}(p, q+2) = q + 1` for all `p, q : Nat`. -/
theorem su3Mult_ntl_left : ∀ (p q : Nat), su3Mult p (q + 2) (p + 1) q = q + 1
  | 0, q => by
    simp only [su3Mult, multBar_ntl (q + 2) 1 q (by
      calc 1 + q + 1 = q + 1 + 1 := by rw [Nat.add_comm 1 q]
        _ = q + 2 := Nat.add_assoc q 1 1), ↓reduceIte]
  | p + 1, q => by
    simp only [su3Mult]
    have hp : 1 ≤ p + 2 := Nat.le_add_left 1 (p + 1)
    rw [if_p hp, show p + 2 - 1 = p + 1 from rfl]
    have h2 : (if 1 ≤ q then su3Mult p (q + 2) (p + 3) (q - 1) else 0) = 0 := by
      split
      · rename_i hq
        have hs : p + (q + 2) = (p + 3) + (q - 1) := by
          calc p + (q + 2) = p + (q - 1 + 1 + 2) := by rw [Nat.sub_add_cancel hq]
            _ = p + (q - 1 + 3) := by rw [Nat.add_assoc (q - 1) 1 2]
            _ = p + (3 + (q - 1)) := by rw [Nat.add_comm (q - 1) 3]
            _ = (p + 3) + (q - 1) := (Nat.add_assoc p 3 (q - 1)).symm
        rw [su3Mult_leading p (q + 2) (p + 3) (q - 1) hs, if_n]
        intro ⟨h1, _⟩
        exact absurd h1 (Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide)))
      · rfl
    have h3 : su3Mult p (q + 2) (p + 2) (q + 1) = 0 :=
      su3Mult_support p (q + 2) (p + 2) (q + 1) (by
        have : (p + 2) + (q + 1) = p + (q + 2) + 1 := by
          calc (p + 2) + (q + 1) = p + (2 + (q + 1)) := Nat.add_assoc p 2 (q + 1)
            _ = p + ((q + 1) + 2) := by rw [Nat.add_comm 2 (q + 1)]
            _ = p + (q + 2 + 1) := by rw [Nat.add_right_comm q 1 2]
            _ = p + (q + 2) + 1 := (Nat.add_assoc p (q + 2) 1).symm
        rw [this]; exact Nat.lt_succ_self _)
    rw [h2, h3, Nat.add_zero, Nat.add_zero, su3Mult_ntl_left p q]

/-- **Theorem (Exact All-`(p,q)` Next-to-Leading `SU(3)` Multiplicity, Right Sector):**
`m_{p, q+1}(p+2, q) = p + 1` for all `p, q : Nat`. -/
theorem su3Mult_ntl_right : ∀ (p q : Nat), su3Mult (p + 2) q p (q + 1) = p + 1
  | 0, q => by
    have hrec1 : su3Mult 2 q 0 (q + 1) =
        su3Mult 1 q 1 q + su3Mult 1 q 0 (q + 2) := by
      change (if 1 ≤ 0 then su3Mult 1 q (0 - 1) (q + 1) else 0) +
          (if 1 ≤ q + 1 then su3Mult 1 q (0 + 1) (q + 1 - 1) else 0) +
          su3Mult 1 q 0 (q + 2) = _
      rw [if_n (by decide : ¬ (1 ≤ 0)), if_p (Nat.succ_le_succ (Nat.zero_le q)),
          Nat.zero_add, Nat.add_sub_cancel]
    have h3 : su3Mult 1 q 0 (q + 2) = 0 :=
      su3Mult_support 1 q 0 (q + 2) (by
        rw [Nat.zero_add, Nat.add_comm 1 q]; exact Nat.lt_succ_self (q + 1))
    have hrec2 : su3Mult 1 q 1 q =
        multBar q 0 q + (if 1 ≤ q then multBar q 2 (q - 1) else 0) + multBar q 1 (q + 1) := by
      change (if 1 ≤ 1 then multBar q (1 - 1) q else 0) +
          (if 1 ≤ q then multBar q (1 + 1) (q - 1) else 0) +
          multBar q 1 (q + 1) = _
      rw [if_p (Nat.le_refl 1)]
    have h_a : multBar q 0 q = 1 := by
      rw [multBar_leading q 0 q (Nat.zero_add q), if_p rfl]
    have h_b : (if 1 ≤ q then multBar q 2 (q - 1) else 0) = 0 := by
      split
      · rename_i hq
        exact multBar_support q 2 (q - 1) (by
          rw [show 2 + (q - 1) = q + 1 from by
            calc 2 + (q - 1) = 1 + (1 + (q - 1)) := Nat.add_assoc 1 1 (q - 1)
              _ = 1 + q := by rw [Nat.add_comm 1 (q - 1), Nat.sub_add_cancel hq]
              _ = q + 1 := Nat.add_comm 1 q]
          exact Nat.lt_succ_self q)
      · rfl
    have h_c : multBar q 1 (q + 1) = 0 :=
      multBar_support q 1 (q + 1) (by
        have : 1 + (q + 1) = q + 2 := by
          rw [Nat.add_comm 1 (q + 1), Nat.add_assoc q 1 1]
        rw [this]
        exact Nat.lt_trans (Nat.lt_succ_self q) (Nat.lt_succ_self (q + 1)))
    rw [hrec1, h3, Nat.add_zero, hrec2, h_a, h_b, h_c]
  | p + 1, q => by
    have hrec : su3Mult (p + 3) q (p + 1) (q + 1) =
        su3Mult (p + 2) q p (q + 1) +
        su3Mult (p + 2) q (p + 2) q +
        su3Mult (p + 2) q (p + 1) (q + 2) := by
      change (if 1 ≤ p + 1 then su3Mult (p + 2) q (p + 1 - 1) (q + 1) else 0) +
          (if 1 ≤ q + 1 then su3Mult (p + 2) q (p + 1 + 1) (q + 1 - 1) else 0) +
          su3Mult (p + 2) q (p + 1) (q + 2) = _
      rw [if_p (Nat.succ_le_succ (Nat.zero_le p)), if_p (Nat.succ_le_succ (Nat.zero_le q)),
          Nat.add_sub_cancel, Nat.add_sub_cancel]
    rw [hrec]
    have h1 := su3Mult_ntl_right p q
    have h2 : su3Mult (p + 2) q (p + 2) q = 1 := by
      rw [su3Mult_leading (p + 2) q (p + 2) q rfl, if_p ⟨rfl, rfl⟩]
    have h3 : su3Mult (p + 2) q (p + 1) (q + 2) = 0 :=
      su3Mult_support (p + 2) q (p + 1) (q + 2) (by
        have : (p + 1) + (q + 2) = ((p + 2) + q) + 1 := by
          calc (p + 1) + (q + 2) = (p + 1) + (q + 1 + 1) := by rw [Nat.add_assoc q 1 1]
            _ = ((p + 1) + (q + 1)) + 1 := (Nat.add_assoc (p + 1) (q + 1) 1).symm
            _ = (((p + 1) + q) + 1) + 1 := by rw [← Nat.add_assoc (p + 1) q 1]
            _ = ((p + 2) + q) + 1 := by rw [Nat.add_right_comm (p + 1) q 1]
        rw [this]; exact Nat.lt_succ_self _)
    rw [h1, h2, h3, Nat.add_zero]

end WilsonCone
