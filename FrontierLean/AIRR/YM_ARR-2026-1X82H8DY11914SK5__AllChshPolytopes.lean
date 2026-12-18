/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-1X82H8DY11914SK5/
  Paper: A Four-Stage Max-Flow Min-Cut and Polymatroid-Intersection Resolution of Pironio's Conjecture on All CHSH Polytopes
  Source: papers/2026/12/1X/ARR-2026-1X82H8DY11914SK5/src/lean/AllChshPolytopes.lean (2026-12-18)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  AllChshPolytopes.lean
  Pure-Init Lean 4.36.0 formalization of:
    1. Constructive Ford-Fulkerson Max-Flow Min-Cut on arbitrary finite Nat-capacitated networks
    2. Complete All-Dimension Resolution of Pironio (2014) Conjecture 2 for L[(2, v2), (w1, w2)]
       over arbitrary integer-scaled rational no-signalling behaviors
    3. Universal 12-term CHSH facet irredundancy identity
    4. Universal -1/2 no-signalling CHSH lower bound (2*I + D >= 0)
    5. 1D Helly interval theorem grounding the unified proof of Pironio Theorem 1
    6. All-n (n >= 3) three-polymatroid Helly barrier recovering Pironio Theorem 4 violations

  Zero Mathlib, zero sorry, zero admit, zero native_decide.
  All theorems depend only on standard Lean axioms <= {propext, Quot.sound}.
-/

namespace AllChshPolytopes

/-! ## Section 1: Finite Sums over Fin n -> Int -/

def finSum : (n : Nat) -> (Fin n -> Int) -> Int
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f (Fin.last n)

theorem finSum_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih]

theorem finSum_add (n : Nat) (f g : Fin n -> Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, ih]
    omega

theorem finSum_sub (n : Nat) (f g : Fin n -> Int) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, ih]
    omega

theorem finSum_neg (n : Nat) (f : Fin n -> Int) :
    finSum n (fun i => -f i) = -finSum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, ih]
    omega

theorem finSum_congr {n : Nat} {f g : Fin n -> Int} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h]

theorem finSum_eq_zero {n : Nat} {f : Fin n -> Int} (h : ∀ i, f i = 0) :
    finSum n f = 0 := by
  rw [finSum_congr h, finSum_zero]

theorem finSum_nonneg {n : Nat} {f : Fin n -> Int} (h : ∀ i, 0 ≤ f i) :
    0 ≤ finSum n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [finSum]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    omega

theorem finSum_le {n : Nat} {f g : Fin n -> Int} (h : ∀ i, f i ≤ g i) :
    finSum n f ≤ finSum n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [finSum]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    omega

theorem finSum_split_bool (n : Nat) (p : Fin n -> Bool) (f : Fin n -> Int) :
    finSum n f =
      finSum n (fun i => if p i then f i else 0) +
      finSum n (fun i => if !p i then f i else 0) := by
  rw [← finSum_add]
  apply finSum_congr
  intro i
  cases p i <;> simp

theorem finSum_swap (m n : Nat) (f : Fin m -> Fin n -> Int) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp [finSum, finSum_zero]
  | succ m ih =>
    simp only [finSum, ih]
    rw [← finSum_add]

theorem finSum_ite_eq (n : Nat) (k : Fin n) (c : Int) :
    finSum n (fun i => if i = k then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [finSum]
    by_cases hk : k = Fin.last n
    · subst hk
      have h0 : finSum n (fun i : Fin n => if i.castSucc = Fin.last n then c else 0) = 0 := by
        apply finSum_eq_zero
        intro i
        have hne : i.castSucc ≠ Fin.last n := by
          intro h
          have hv := congrArg Fin.val h
          simp [Fin.castSucc, Fin.last] at hv
          omega
        simp [hne]
      simp [h0]
    · have hlt : k.val < n := by
        have h1 := k.isLt
        have h2 : k.val ≠ n := fun hv => hk (Fin.ext hv)
        omega
      let k' : Fin n := ⟨k.val, hlt⟩
      have hcast : k'.castSucc = k := Fin.ext rfl
      have h1 : finSum n (fun i : Fin n => if i.castSucc = k then c else 0) = c := by
        have hcongr : ∀ i : Fin n, (if i.castSucc = k then c else 0) = (if i = k' then c else 0) := by
          intro i
          by_cases heq : i = k'
          · subst heq; simp [hcast]
          · have hne : i.castSucc ≠ k := by
              intro h
              apply heq
              exact Fin.ext (by simpa [k'] using congrArg Fin.val h)
            simp [heq, hne]
        rw [finSum_congr hcongr]
        exact ih k'
      have hne2 : Fin.last n ≠ k := fun h => hk h.symm
      simp [h1, hne2]

theorem finSum_two (f : Fin 2 -> Int) : finSum 2 f = f 0 + f 1 := by
  simp [finSum]

theorem finSum_single_le {n : Nat} {f : Fin n -> Int} (h : ∀ i, 0 ≤ f i) (k : Fin n) :
    f k ≤ finSum n f := by
  have hle : finSum n (fun i => if i = k then f k else 0) ≤ finSum n f := by
    apply finSum_le
    intro i
    split
    · next hi => subst hi; exact Int.le_refl _
    · exact h i
  rw [finSum_ite_eq] at hle
  exact hle

/-! ## Section 2: Constructive Max-Flow Min-Cut on Arbitrary Finite Networks -/

structure FlowNetwork (n : Nat) where
  cap : Fin n -> Fin n -> Nat
  s : Fin n
  t : Fin n
  hst : s ≠ t

structure ValidFlow {n : Nat} (G : FlowNetwork n) (f : Fin n -> Fin n -> Int) : Prop where
  skew : ∀ u v, f u v = -f v u
  cap_le : ∀ u v, f u v ≤ (G.cap u v : Int)
  cons : ∀ v, v ≠ G.s -> v ≠ G.t -> finSum n (fun u => f v u) = 0

def flowVal {n : Nat} (G : FlowNetwork n) (f : Fin n -> Fin n -> Int) : Int :=
  finSum n (fun v => f G.s v)

def cutCap {n : Nat} (G : FlowNetwork n) (U : Fin n -> Bool) : Int :=
  finSum n (fun u =>
    if U u then
      finSum n (fun v => if !U v then (G.cap u v : Int) else 0)
    else 0)

def cutFlow {n : Nat} (f : Fin n -> Fin n -> Int) (U : Fin n -> Bool) : Int :=
  finSum n (fun u =>
    if U u then
      finSum n (fun v => if !U v then f u v else 0)
    else 0)

theorem skew_diag {n : Nat} {f : Fin n -> Fin n -> Int}
    (hskew : ∀ u v, f u v = -f v u) (u : Fin n) : f u u = 0 := by
  have h := hskew u u
  omega

theorem sum_internal_skew_zero {n : Nat} (f : Fin n -> Fin n -> Int)
    (hskew : ∀ u v, f u v = -f v u) (U : Fin n -> Bool) :
    finSum n (fun u => if U u then finSum n (fun v => if U v then f u v else 0) else 0) = 0 := by
  let S := finSum n (fun u => if U u then finSum n (fun v => if U v then f u v else 0) else 0)
  have h1 : S = finSum n (fun u => finSum n (fun v => if U u && U v then f u v else 0)) := by
    apply finSum_congr
    intro u
    cases hu : U u
    · simp [finSum_zero]
    · simp
  have h2 : S = -S := by
    conv => lhs; rw [h1]
    rw [finSum_swap]
    have h3 : finSum n (fun v => finSum n (fun u => if U u && U v then f u v else 0)) =
              finSum n (fun v => finSum n (fun u => -(if U v && U u then f v u else 0))) := by
      apply finSum_congr
      intro v
      apply finSum_congr
      intro u
      cases hu : U u <;> cases hv : U v <;> simp [hskew u v]
    rw [h3]
    have h4 : finSum n (fun v => finSum n (fun u => -(if U v && U u then f v u else 0))) =
              -finSum n (fun v => finSum n (fun u => if U v && U u then f v u else 0)) := by
      rw [← finSum_neg]
      apply finSum_congr
      intro v
      exact finSum_neg n _
    rw [h4, ← h1]
  omega

theorem flowVal_eq_cutFlow {n : Nat} (G : FlowNetwork n) (f : Fin n -> Fin n -> Int)
    (hf : ValidFlow G f) (U : Fin n -> Bool) (hUs : U G.s = true) (hUt : U G.t = false) :
    flowVal G f = cutFlow f U := by
  have hsum : finSum n (fun u => if U u then finSum n (fun v => f u v) else 0) = flowVal G f := by
    have hcongr : ∀ u : Fin n,
        (if U u then finSum n (fun v => f u v) else 0) =
        (if u = G.s then flowVal G f else 0) := by
      intro u
      by_cases hus : u = G.s
      · subst hus; simp [hUs, flowVal]
      · by_cases hut : u = G.t
        · subst hut; simp [hUt, hus]
        · have hc := hf.cons u hus hut
          cases U u <;> simp [hus, hc]
    rw [finSum_congr hcongr]
    exact finSum_ite_eq n G.s (flowVal G f)
  have hsplit :
      finSum n (fun u => if U u then finSum n (fun v => f u v) else 0) =
      finSum n (fun u => if U u then finSum n (fun v => if U v then f u v else 0) else 0) +
      cutFlow f U := by
    unfold cutFlow
    rw [← finSum_add]
    apply finSum_congr
    intro u
    cases hu : U u
    · simp
    · simp only [↓reduceIte]
      exact finSum_split_bool n U (fun v => f u v)
  rw [sum_internal_skew_zero f hf.skew U] at hsplit
  omega

theorem weak_duality {n : Nat} (G : FlowNetwork n) (f : Fin n -> Fin n -> Int)
    (hf : ValidFlow G f) (U : Fin n -> Bool) (hUs : U G.s = true) (hUt : U G.t = false) :
    flowVal G f ≤ cutCap G U := by
  rw [flowVal_eq_cutFlow G f hf U hUs hUt]
  apply finSum_le
  intro u
  cases U u
  · exact Int.le_refl 0
  · simp only [↓reduceIte]
    apply finSum_le
    intro v
    cases U v
    · simp only [Bool.not_false, ↓reduceIte]; exact hf.cap_le u v
    · exact Int.le_refl 0

theorem flowVal_eq_cutCap_of_saturated {n : Nat} (G : FlowNetwork n) (f : Fin n -> Fin n -> Int)
    (hf : ValidFlow G f) (U : Fin n -> Bool) (hUs : U G.s = true) (hUt : U G.t = false)
    (hsat : ∀ u v, U u = true -> U v = false -> f u v = (G.cap u v : Int)) :
    flowVal G f = cutCap G U := by
  rw [flowVal_eq_cutFlow G f hf U hUs hUt]
  apply finSum_congr
  intro u
  cases hu : U u
  · simp
  · simp only [↓reduceIte]
    apply finSum_congr
    intro v
    cases hv : U v
    · simp [hsat u v hu hv]
    · simp

/-! ### Residual Graph, Reachability, Simple Augmenting Paths, and Termination -/

def hasResEdge {n : Nat} (G : FlowNetwork n) (f : Fin n -> Fin n -> Int) (u v : Fin n) : Bool :=
  decide (f u v < (G.cap u v : Int))

def existsFin : (n : Nat) -> (Fin n -> Bool) -> Bool
  | 0, _ => false
  | n + 1, p => existsFin n (fun i => p i.castSucc) || p (Fin.last n)

def findFin? : (n : Nat) -> (Fin n -> Bool) -> Option (Fin n)
  | 0, _ => none
  | n + 1, p =>
    match findFin? n (fun i => p i.castSucc) with
    | some i => some i.castSucc
    | none => if p (Fin.last n) then some (Fin.last n) else none

theorem findFin?_some {n : Nat} {p : Fin n -> Bool} {x : Fin n}
    (h : findFin? n p = some x) : p x = true := by
  induction n with
  | zero => simp [findFin?] at h
  | succ n ih =>
    simp only [findFin?] at h
    cases hrec : findFin? n (fun i => p i.castSucc) with
    | some i =>
      rw [hrec] at h
      injection h with hx
      subst hx
      exact ih hrec
    | none =>
      rw [hrec] at h
      by_cases hp : p (Fin.last n) = true
      · simp [hp] at h
        subst h
        exact hp
      · simp [hp] at h

theorem findFin?_none {n : Nat} {p : Fin n -> Bool}
    (h : findFin? n p = none) (x : Fin n) : p x = false := by
  induction n with
  | zero => exact Fin.elim0 x
  | succ n ih =>
    simp only [findFin?] at h
    cases hrec : findFin? n (fun i => p i.castSucc) with
    | some i => rw [hrec] at h; contradiction
    | none =>
      rw [hrec] at h
      have hlast : p (Fin.last n) = false := by
        cases hpl : p (Fin.last n)
        · rfl
        · simp [hpl] at h
      by_cases hx : x = Fin.last n
      · subst hx; exact hlast
      · have hlt : x.val < n := by
          have := x.isLt
          have hne : x.val ≠ n := fun hv => hx (Fin.ext hv)
          omega
        let x' : Fin n := ⟨x.val, hlt⟩
        have hcast : x'.castSucc = x := Fin.ext rfl
        rw [← hcast]
        exact ih hrec x'

theorem existsFin_true {n : Nat} {p : Fin n -> Bool} (x : Fin n) (hx : p x = true) :
    existsFin n p = true := by
  induction n with
  | zero => exact Fin.elim0 x
  | succ n ih =>
    simp only [existsFin]
    by_cases hlast : x = Fin.last n
    · subst hlast; simp [hx]
    · have hlt : x.val < n := by
        have := x.isLt
        have hne : x.val ≠ n := fun hv => hlast (Fin.ext hv)
        omega
      let x' : Fin n := ⟨x.val, hlt⟩
      have hcast : x'.castSucc = x := Fin.ext rfl
      have h1 : existsFin n (fun i => p i.castSucc) = true := ih x' (by simpa [hcast] using hx)
      simp [h1]

theorem existsFin_false {n : Nat} {p : Fin n -> Bool} (h : existsFin n p = false) (x : Fin n) :
    p x = false := by
  cases hpx : p x
  · rfl
  · have := existsFin_true x hpx
    rw [h] at this
    contradiction

theorem existsFin_eq_false_of_all {n : Nat} {p : Fin n -> Bool} (h : ∀ x, p x = false) :
    existsFin n p = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [existsFin, ih (fun i => h i.castSucc), h (Fin.last n)]

theorem exists_of_existsFin {n : Nat} {p : Fin n -> Bool} (h : existsFin n p = true) :
    ∃ x, p x = true := by
  cases hf : findFin? n p with
  | some x => exact ⟨x, findFin?_some hf⟩
  | none =>
    have hfalse := existsFin_eq_false_of_all (findFin?_none hf)
    rw [hfalse] at h; contradiction

def reachStep {n : Nat} (G : FlowNetwork n) (f : Fin n -> Fin n -> Int)
    (prev : Fin n -> Bool) (v : Fin n) : Bool :=
  prev v || existsFin n (fun u => prev u && hasResEdge G f u v)

def reachK {n : Nat} (G : FlowNetwork n) (f : Fin n -> Fin n -> Int) : Nat -> Fin n -> Bool
  | 0 => fun v => decide (v = G.s)
  | k + 1 => reachStep G f (reachK G f k)

theorem reachK_mono {n : Nat} (G : FlowNetwork n) (f : Fin n -> Fin n -> Int)
    (k : Nat) (v : Fin n) (h : reachK G f k v = true) :
    reachK G f (k + 1) v = true := by
  simp [reachK, reachStep, h]

theorem reachK_s {n : Nat} (G : FlowNetwork n) (f : Fin n -> Fin n -> Int) (k : Nat) :
    reachK G f k G.s = true := by
  induction k with
  | zero => simp [reachK]
  | succ k ih => exact reachK_mono G f k G.s ih

theorem reachK_step_edge {n : Nat} (G : FlowNetwork n) (f : Fin n -> Fin n -> Int)
    (k : Nat) {u v : Fin n} (hu : reachK G f k u = true) (he : hasResEdge G f u v = true) :
    reachK G f (k + 1) v = true := by
  simp only [reachK, reachStep]
  have h1 : existsFin n (fun w => reachK G f k w && hasResEdge G f w v) = true :=
    existsFin_true u (by simp [hu, he])
  simp [h1]

def countTrue : (n : Nat) -> (Fin n -> Bool) -> Nat
  | 0, _ => 0
  | n + 1, p => countTrue n (fun i => p i.castSucc) + if p (Fin.last n) then 1 else 0

theorem countTrue_le (n : Nat) (p : Fin n -> Bool) : countTrue n p ≤ n := by
  induction n with
  | zero => simp [countTrue]
  | succ n ih =>
    simp only [countTrue]
    have h1 := ih (fun i => p i.castSucc)
    cases p (Fin.last n) <;> simp <;> omega

theorem countTrue_mono_le {n : Nat} {p q : Fin n -> Bool}
    (h : ∀ i, p i = true -> q i = true) : countTrue n p ≤ countTrue n q := by
  induction n with
  | zero => simp [countTrue]
  | succ n ih =>
    simp only [countTrue]
    have h1 := ih (fun i => h i.castSucc)
    cases hp : p (Fin.last n)
    · cases q (Fin.last n) <;> simp <;> omega
    · have hq := h (Fin.last n) hp
      simp [hq]
      omega

theorem countTrue_strict_lt {n : Nat} {p q : Fin n -> Bool}
    (h : ∀ i, p i = true -> q i = true) (x : Fin n) (hp : p x = false) (hq : q x = true) :
    countTrue n p < countTrue n q := by
  induction n with
  | zero => exact Fin.elim0 x
  | succ n ih =>
    simp only [countTrue]
    by_cases hlast : x = Fin.last n
    · subst hlast
      have h1 := countTrue_mono_le (fun i => h i.castSucc)
      simp [hp, hq]
      omega
    · have hlt : x.val < n := by
        have := x.isLt
        have hne : x.val ≠ n := fun hv => hlast (Fin.ext hv)
        omega
      let x' : Fin n := ⟨x.val, hlt⟩
      have hcast : x'.castSucc = x := Fin.ext rfl
      have h1 := ih (fun i => h i.castSucc) x' (by simpa [hcast] using hp) (by simpa [hcast] using hq)
      cases hpl : p (Fin.last n)
      · cases q (Fin.last n) <;> simp <;> omega
      · have hql := h (Fin.last n) hpl
        simp [hql]
        omega

theorem reachK_closed_of_eq {n : Nat} (G : FlowNetwork n) (f : Fin n -> Fin n -> Int)
    (k : Nat) (heq : ∀ v, reachK G f (k + 1) v = reachK G f k v) (m : Nat) :
    ∀ v, reachK G f (k + m) v = reachK G f k v := by
  induction m with
  | zero => intro v; rfl
  | succ m ih =>
    intro v
    have hstep : reachK G f (k + m + 1) v = reachStep G f (reachK G f (k + m)) v := rfl
    rw [show k + (m + 1) = k + m + 1 by omega, hstep]
    have hfn : reachK G f (k + m) = reachK G f k := funext ih
    rw [hfn]
    exact heq v

theorem reachK_fixed_at_n {n : Nat} (G : FlowNetwork n) (f : Fin n -> Fin n -> Int)
    (u v : Fin n) (hu : reachK G f n u = true) (he : hasResEdge G f u v = true) :
    reachK G f n v = true := by
  have h0 : 1 ≤ countTrue n (reachK G f 0) := by
    have hlt := countTrue_strict_lt (p := fun _ => false) (q := reachK G f 0)
      (fun _ h => by contradiction) G.s rfl (reachK_s G f 0)
    have hzero : countTrue n (fun _ => false) = 0 := by
      clear hlt hu he u v G f
      induction n with
      | zero => rfl
      | succ n ih => simp [countTrue, ih]
    omega
  have hgrow : ∀ k, k ≤ n ->
      (∃ j, j < k ∧ ∀ w, reachK G f (j + 1) w = reachK G f j w) ∨
      k + 1 ≤ countTrue n (reachK G f k) := by
    intro k
    induction k with
    | zero => intro _; right; omega
    | succ k ih =>
      intro hk
      cases ih (by omega) with
      | inl hex =>
        rcases hex with ⟨j, hjk, hfix⟩
        exact Or.inl ⟨j, by omega, hfix⟩
      | inr hcnt =>
        cases hnew : findFin? n (fun w => reachK G f (k + 1) w && !reachK G f k w) with
        | some w =>
          have hw := findFin?_some hnew
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw
          have hlt := countTrue_strict_lt (reachK_mono G f k) w hw.2 hw.1
          exact Or.inr (by omega)
        | none =>
          left
          refine ⟨k, by omega, fun w => ?_⟩
          have hnw := findFin?_none hnew w
          cases hk1 : reachK G f (k + 1) w
          · cases hk0 : reachK G f k w
            · rfl
            · have := reachK_mono G f k w hk0; rw [hk1] at this; contradiction
          · cases hk0 : reachK G f k w
            · simp [hk1, hk0] at hnw
            · rfl
  cases hgrow n (Nat.le_refl n) with
  | inl hex =>
    rcases hex with ⟨j, hjn, hfix⟩
    have hm : j + (n - j) = n := by omega
    have hu' : reachK G f j u = true := by
      have := reachK_closed_of_eq G f j hfix (n - j) u
      rw [hm] at this
      rw [← this]; exact hu
    have hv1 : reachK G f (j + 1) v = true := reachK_step_edge G f j hu' he
    have hvj : reachK G f j v = true := by rw [← hfix v]; exact hv1
    have hvn := reachK_closed_of_eq G f j hfix (n - j) v
    rw [hm] at hvn
    rw [hvn]; exact hvj
  | inr hcnt =>
    have hle := countTrue_le n (reachK G f n)
    omega

inductive ResPath {n : Nat} (G : FlowNetwork n) (f : Fin n -> Fin n -> Int) (s : Fin n) :
    Fin n -> List (Fin n) -> Prop where
  | single : ResPath G f s s [s]
  | snoc {u v : Fin n} {p : List (Fin n)} :
      ResPath G f s u p -> hasResEdge G f u v = true -> ResPath G f s v (p ++ [v])

theorem resPath_of_reachK {n : Nat} (G : FlowNetwork n) (f : Fin n -> Fin n -> Int)
    (k : Nat) (v : Fin n) (hv : reachK G f k v = true) :
    ∃ p, ResPath G f G.s v p := by
  induction k generalizing v with
  | zero =>
    simp [reachK] at hv
    subst hv
    exact ⟨[G.s], ResPath.single⟩
  | succ k ih =>
    simp only [reachK, reachStep, Bool.or_eq_true] at hv
    cases hv with
    | inl hprev => exact ih v hprev
    | inr hex =>
      rcases exists_of_existsFin hex with ⟨u, hu⟩
      simp only [Bool.and_eq_true] at hu
      rcases ih u hu.1 with ⟨p, hp⟩
      exact ⟨p ++ [v], ResPath.snoc hp hu.2⟩

def pathEdges {α : Type} : List α -> List (α × α)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: pathEdges (b :: rest)

theorem pathEdges_append_single {α : Type} (p : List α) (u v : α)
    (hlast : p.getLast? = some u) :
    pathEdges (p ++ [v]) = pathEdges p ++ [(u, v)] := by
  induction p with
  | nil => simp at hlast
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp at hlast
      subst hlast
      simp [pathEdges]
    | cons b rest' =>
      have hlast' : (b :: rest').getLast? = some u := by simpa using hlast
      have hrec := ih hlast'
      change (a, b) :: pathEdges ((b :: rest') ++ [v]) = (a, b) :: (pathEdges (b :: rest') ++ [(u, v)])
      rw [hrec]

theorem resPath_last {n : Nat} {G : FlowNetwork n} {f : Fin n -> Fin n -> Int}
    {s v : Fin n} {p : List (Fin n)} (hp : ResPath G f s v p) :
    p.getLast? = some v := by
  induction hp with
  | single => rfl
  | snoc _ _ _ => simp

def noDup {α : Type} [DecidableEq α] : List α -> Prop
  | [] => True
  | a :: rest => (a ∉ rest) ∧ noDup rest

theorem resPath_split_at_mem {n : Nat} {G : FlowNetwork n} {f : Fin n -> Fin n -> Int}
    {s v : Fin n} {p : List (Fin n)} (hp : ResPath G f s v p)
    {x : Fin n} (hx : x ∈ p) :
    ∃ p1, ResPath G f s x p1 ∧ p1.length ≤ p.length := by
  induction hp with
  | single =>
    simp at hx
    subst hx
    exact ⟨[_], ResPath.single, Nat.le_refl _⟩
  | @snoc u v p' hp' he ih =>
    simp only [List.mem_append, List.mem_singleton] at hx
    cases hx with
    | inl hmem =>
      rcases ih hmem with ⟨p1, hp1, hle⟩
      exact ⟨p1, hp1, by simp; omega⟩
    | inr heq =>
      subst heq
      exact ⟨p' ++ [x], ResPath.snoc hp' he, Nat.le_refl _⟩

theorem noDup_append_left {α : Type} [DecidableEq α] {l : List α} {z : α}
    (h : noDup (l ++ [z])) : noDup l := by
  induction l with
  | nil => trivial
  | cons c cs ih =>
    simp only [List.cons_append, noDup, List.mem_append, List.mem_singleton] at h
    exact ⟨fun hc => h.1 (Or.inl hc), ih h.2⟩

theorem noDup_snoc {α : Type} [DecidableEq α] {l : List α} {z : α}
    (hnd : noDup l) (hz : z ∉ l) : noDup (l ++ [z]) := by
  induction l with
  | nil => simp [noDup]
  | cons c cs ih =>
    simp only [noDup] at hnd
    simp only [List.mem_cons, not_or] at hz
    simp only [List.cons_append, noDup, List.mem_append, List.mem_singleton, not_or]
    exact ⟨⟨hnd.1, fun hc => hz.1 hc.symm⟩, ih hnd.2 hz.2⟩

theorem resPath_nodup_split {n : Nat} {G : FlowNetwork n} {f : Fin n -> Fin n -> Int}
    {s w : Fin n} {r : List (Fin n)} (hr : ResPath G f s w r)
    (hndr : noDup r) {v : Fin n} (hmv : v ∈ r) :
    ∃ r1, ResPath G f s v r1 ∧ noDup r1 := by
  induction hr with
  | single =>
    simp at hmv; subst hmv
    exact ⟨[_], ResPath.single, hndr⟩
  | @snoc a b r' hr' heb ihr =>
    simp only [List.mem_append, List.mem_singleton] at hmv
    cases hmv with
    | inl hm => exact ihr (noDup_append_left hndr) hm
    | inr heq => subst heq; exact ⟨r' ++ [v], ResPath.snoc hr' heb, hndr⟩

def memFin {n : Nat} (x : Fin n) : List (Fin n) -> Bool
  | [] => false
  | a :: rest => decide (x = a) || memFin x rest

theorem memFin_eq_true {n : Nat} {x : Fin n} {l : List (Fin n)} :
    memFin x l = true -> x ∈ l := by
  induction l with
  | nil => intro h; cases h
  | cons a rest ih =>
    intro h
    simp only [memFin, Bool.or_eq_true, decide_eq_true_eq] at h
    cases h with
    | inl heq => subst heq; exact List.Mem.head _
    | inr hrest => exact List.Mem.tail _ (ih hrest)

theorem memFin_eq_false {n : Nat} {x : Fin n} {l : List (Fin n)} :
    memFin x l = false -> x ∉ l := by
  induction l with
  | nil => intro _ hm; cases hm
  | cons a rest ih =>
    intro h hm
    simp only [memFin, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
    cases hm with
    | head => exact h.1 rfl
    | tail _ hm' => exact ih h.2 hm'

theorem exists_simple_resPath {n : Nat} (G : FlowNetwork n) (f : Fin n -> Fin n -> Int)
    {s v : Fin n} {p : List (Fin n)} (hp : ResPath G f s v p) :
    ∃ q, ResPath G f s v q ∧ noDup q := by
  suffices h : ∀ len (v : Fin n) (p : List (Fin n)), p.length ≤ len ->
      ResPath G f s v p -> ∃ q, ResPath G f s v q ∧ noDup q from h p.length v p (Nat.le_refl _) hp
  intro len
  induction len with
  | zero =>
    intro v p hlen hp
    cases hp <;> simp at hlen
  | succ len ih =>
    intro v p hlen hp
    cases hp with
    | single =>
      exact ⟨[_], ResPath.single, by simp [noDup]⟩
    | @snoc u _ p' hp' he =>
      cases hm1 : memFin v p' with
      | true =>
        rcases resPath_split_at_mem hp' (memFin_eq_true hm1) with ⟨p1, hp1, hle1⟩
        have hlen' : p1.length ≤ len := by simp at hlen; omega
        exact ih v p1 hlen' hp1
      | false =>
        have hlen' : p'.length ≤ len := by simp at hlen; omega
        rcases ih u p' hlen' hp' with ⟨q', hq', hnd'⟩
        cases hm2 : memFin v q' with
        | true => exact resPath_nodup_split hq' hnd' (memFin_eq_true hm2)
        | false => exact ⟨q' ++ [v], ResPath.snoc hq' he, noDup_snoc hnd' (memFin_eq_false hm2)⟩

def edgeDelta {n : Nat} : List (Fin n × Fin n) -> Fin n -> Fin n -> Int
  | [], _, _ => 0
  | (a, b) :: rest, u, v =>
    (if a = u && b = v then 1 else 0) - (if a = v && b = u then 1 else 0) + edgeDelta rest u v

theorem edgeDelta_skew {n : Nat} (es : List (Fin n × Fin n)) (u v : Fin n) :
    edgeDelta es u v = -edgeDelta es v u := by
  induction es with
  | nil => simp [edgeDelta]
  | cons e rest ih =>
    rcases e with ⟨a, b⟩
    simp only [edgeDelta, ih]
    omega

theorem edgeDelta_append {n : Nat} (es1 es2 : List (Fin n × Fin n)) (u v : Fin n) :
    edgeDelta (es1 ++ es2) u v = edgeDelta es1 u v + edgeDelta es2 u v := by
  induction es1 with
  | nil => simp [edgeDelta]
  | cons e rest ih =>
    rcases e with ⟨a, b⟩
    simp only [List.cons_append, edgeDelta, ih]
    omega

theorem edgeDelta_single_sum {n : Nat} (a b w : Fin n) :
    finSum n (fun v => (if a = w && b = v then (1 : Int) else 0) -
                       (if a = v && b = w then (1 : Int) else 0)) =
    (if w = a then 1 else 0) - (if w = b then 1 else 0) := by
  rw [finSum_sub]
  have h1 : finSum n (fun v => if a = w && b = v then (1 : Int) else 0) =
            if w = a then 1 else 0 := by
    by_cases hwa : w = a
    · subst hwa
      have hc : ∀ v : Fin n, (if w = w && b = v then (1 : Int) else 0) =
                             (if v = b then 1 else 0) := by
        intro v
        by_cases hvb : v = b
        · subst hvb; simp
        · have hne : b ≠ v := fun h => hvb h.symm
          simp [hvb, hne]
      rw [finSum_congr hc, finSum_ite_eq]
      simp
    · have hne : a ≠ w := fun h => hwa h.symm
      simp only [hwa, ↓reduceIte]
      apply finSum_eq_zero
      intro v; simp [hne]
  have h2 : finSum n (fun v => if a = v && b = w then (1 : Int) else 0) =
            if w = b then 1 else 0 := by
    by_cases hwb : w = b
    · subst hwb
      have hc : ∀ v : Fin n, (if a = v && w = w then (1 : Int) else 0) =
                             (if v = a then 1 else 0) := by
        intro v
        by_cases hva : v = a
        · subst hva; simp
        · have hne : a ≠ v := fun h => hva h.symm
          simp [hva, hne]
      rw [finSum_congr hc, finSum_ite_eq]
      simp
    · have hne : b ≠ w := fun h => hwb h.symm
      simp only [hwb, ↓reduceIte]
      apply finSum_eq_zero
      intro v; simp [hne]
  rw [h1, h2]

theorem resPath_edgeDelta_sum {n : Nat} {G : FlowNetwork n} {f : Fin n -> Fin n -> Int}
    {s v : Fin n} {p : List (Fin n)} (hp : ResPath G f s v p) (w : Fin n) :
    finSum n (fun u => edgeDelta (pathEdges p) w u) =
    (if w = s then 1 else 0) - (if w = v then 1 else 0) := by
  induction hp with
  | single =>
    simp [pathEdges, edgeDelta, finSum_zero]
  | @snoc u v p' hp' he ih =>
    rw [pathEdges_append_single p' u v (resPath_last hp')]
    have hcongr : ∀ x : Fin n,
        edgeDelta (pathEdges p' ++ [(u, v)]) w x =
        edgeDelta (pathEdges p') w x + edgeDelta [(u, v)] w x := fun x => edgeDelta_append _ _ w x
    rw [finSum_congr hcongr, finSum_add, ih]
    have h1 : finSum n (fun x => edgeDelta [(u, v)] w x) =
              (if w = u then 1 else 0) - (if w = v then 1 else 0) := by
      have hc : ∀ x : Fin n, edgeDelta [(u, v)] w x =
          (if u = w && v = x then (1 : Int) else 0) - (if u = x && v = w then (1 : Int) else 0) := by
        intro x; simp [edgeDelta]
      rw [finSum_congr hc]
      exact edgeDelta_single_sum u v w
    rw [h1]
    omega

theorem mem_pathEdges_mem_list {α : Type} {l : List α} {a b : α}
    (h : (a, b) ∈ pathEdges l) : a ∈ l ∧ b ∈ l := by
  induction l with
  | nil => simp [pathEdges] at h
  | cons x rest ih =>
    cases rest with
    | nil => simp [pathEdges] at h
    | cons y rest' =>
      simp only [pathEdges, List.mem_cons] at h
      cases h with
      | inl heq =>
        injection heq with ha hb
        subst ha; subst hb
        simp
      | inr htail =>
        rcases ih htail with ⟨ha, hb⟩
        exact ⟨List.mem_cons_of_mem x ha, List.mem_cons_of_mem x hb⟩

theorem pathEdges_nodup_unique {n : Nat} {l : List (Fin n)} (hnd : noDup l)
    (u v : Fin n) :
    (edgeDelta (pathEdges l) u v = 1 ∧ (u, v) ∈ pathEdges l) ∨
    (edgeDelta (pathEdges l) u v = -1 ∧ (v, u) ∈ pathEdges l) ∨
    edgeDelta (pathEdges l) u v = 0 := by
  induction l with
  | nil => right; right; rfl
  | cons x rest ih =>
    cases rest with
    | nil => right; right; rfl
    | cons y rest' =>
      simp only [noDup] at hnd
      have hxnot : x ∉ (y :: rest') := hnd.1
      have htail := ih hnd.2
      simp only [pathEdges, edgeDelta]
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩
        have hxy : x ≠ y := fun h => hxnot (by simp [h])
        have hrest0 : edgeDelta (pathEdges (y :: rest')) x y = 0 := by
          rcases htail with ⟨_, hm⟩ | ⟨_, hm⟩ | h0
          · exact (hxnot (mem_pathEdges_mem_list hm).1).elim
          · exact (hxnot (mem_pathEdges_mem_list hm).2).elim
          · exact h0
        left
        refine ⟨?_, List.mem_cons_self⟩
        simp [hxy, hrest0]
      · by_cases h2 : x = v ∧ y = u
        · rcases h2 with ⟨rfl, rfl⟩
          have hxy : x ≠ y := fun h => hxnot (by simp [h])
          have hrest0 : edgeDelta (pathEdges (y :: rest')) y x = 0 := by
            rcases htail with ⟨_, hm⟩ | ⟨_, hm⟩ | h0
            · exact (hxnot (mem_pathEdges_mem_list hm).2).elim
            · exact (hxnot (mem_pathEdges_mem_list hm).1).elim
            · exact h0
          right; left
          refine ⟨?_, List.mem_cons_self⟩
          simp [hxy, hrest0]
        · have hb1 : (x = u && y = v) = false := by
            cases hx : decide (x = u) <;> cases hy : decide (y = v) <;> simp_all
          have hb2 : (x = v && y = u) = false := by
            cases hx : decide (x = v) <;> cases hy : decide (y = u) <;> simp_all
          simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, Int.sub_self, Int.zero_add]
          rcases htail with ⟨he, hm⟩ | ⟨he, hm⟩ | h0
          · left; exact ⟨he, List.mem_cons_of_mem _ hm⟩
          · right; left; exact ⟨he, List.mem_cons_of_mem _ hm⟩
          · right; right; exact h0

theorem resPath_edges_valid {n : Nat} {G : FlowNetwork n} {f : Fin n -> Fin n -> Int}
    {s v : Fin n} {p : List (Fin n)} (hp : ResPath G f s v p)
    {a b : Fin n} (hm : (a, b) ∈ pathEdges p) :
    hasResEdge G f a b = true := by
  induction hp with
  | single => simp [pathEdges] at hm
  | @snoc u v p' hp' he ih =>
    rw [pathEdges_append_single p' u v (resPath_last hp')] at hm
    simp only [List.mem_append, List.mem_singleton] at hm
    cases hm with
    | inl hm' => exact ih hm'
    | inr heq =>
      injection heq with ha hb
      subst ha; subst hb
      exact he

theorem augment_valid {n : Nat} (G : FlowNetwork n) (f : Fin n -> Fin n -> Int)
    (hf : ValidFlow G f) {p : List (Fin n)}
    (hp : ResPath G f G.s G.t p) (hnd : noDup p) :
    let f' := fun u v => f u v + edgeDelta (pathEdges p) u v
    ValidFlow G f' ∧ flowVal G f' = flowVal G f + 1 := by
  intro f'
  constructor
  · constructor
    · intro u v
      simp only [f']
      have h1 := hf.skew u v
      have h2 := edgeDelta_skew (pathEdges p) u v
      omega
    · intro u v
      simp only [f']
      rcases pathEdges_nodup_unique hnd u v with ⟨he, hm⟩ | ⟨he, _⟩ | he
      · have hres := resPath_edges_valid hp hm
        simp only [hasResEdge, decide_eq_true_eq] at hres
        omega
      · have hc := hf.cap_le u v
        omega
      · have hc := hf.cap_le u v
        omega
    · intro w hws hwt
      simp only [f']
      rw [finSum_add, hf.cons w hws hwt, resPath_edgeDelta_sum hp w]
      simp [hws, hwt]
  · simp only [flowVal, f']
    rw [finSum_add, resPath_edgeDelta_sum hp G.s]
    simp [G.hst]

/-- **Constructive Ford-Fulkerson Max-Flow Min-Cut Theorem (All Finite Networks):**
    For every finite Nat-capacitated directed network `G`, there exists a valid flow `f`
    and an `(s, t)`-cut `U` whose capacities coincide: `flowVal G f = cutCap G U`. -/
theorem constructive_max_flow_min_cut {n : Nat} (G : FlowNetwork n) :
    ∃ (f : Fin n -> Fin n -> Int) (U : Fin n -> Bool),
      ValidFlow G f ∧ U G.s = true ∧ U G.t = false ∧ flowVal G f = cutCap G U := by
  let U0 : Fin n -> Bool := fun v => decide (v = G.s)
  have hU0s : U0 G.s = true := by simp [U0]
  have hU0t : U0 G.t = false := by simp [U0, G.hst.symm]
  have hloop : ∀ (fuel : Nat) (f : Fin n -> Fin n -> Int),
      ValidFlow G f ->
      cutCap G U0 - flowVal G f ≤ (fuel : Int) ->
      ∃ (f' : Fin n -> Fin n -> Int) (U : Fin n -> Bool),
        ValidFlow G f' ∧ U G.s = true ∧ U G.t = false ∧ flowVal G f' = cutCap G U := by
    intro fuel
    induction fuel with
    | zero =>
      intro f hf hgap
      have hle := weak_duality G f hf U0 hU0s hU0t
      exact ⟨f, U0, hf, hU0s, hU0t, by omega⟩
    | succ fuel ih =>
      intro f hf hgap
      cases ht : reachK G f n G.t with
      | false =>
        refine ⟨f, reachK G f n, hf, reachK_s G f n, ht, ?_⟩
        apply flowVal_eq_cutCap_of_saturated G f hf (reachK G f n) (reachK_s G f n) ht
        intro u v hu hv
        have hle := hf.cap_le u v
        by_cases hlt : f u v < (G.cap u v : Int)
        · have he : hasResEdge G f u v = true := by simp [hasResEdge, hlt]
          have hv' := reachK_fixed_at_n G f u v hu he
          rw [hv] at hv'; contradiction
        · omega
      | true =>
        rcases resPath_of_reachK G f n G.t ht with ⟨p, hp⟩
        rcases exists_simple_resPath G f hp with ⟨q, hq, hnd⟩
        rcases augment_valid G f hf hq hnd with ⟨hf', hval'⟩
        exact ih (fun u v => f u v + edgeDelta (pathEdges q) u v) hf' (by omega)
  have hzero_valid : ValidFlow G (fun _ _ => 0) :=
    ⟨fun _ _ => rfl, fun u v => Int.natCast_nonneg (G.cap u v), fun _ _ _ => finSum_zero n⟩
  have hzero_val : flowVal G (fun _ _ => 0) = 0 := finSum_zero n
  have hU0_nonneg : 0 ≤ cutCap G U0 := by
    have := weak_duality G (fun _ _ => 0) hzero_valid U0 hU0s hU0t
    omega
  exact hloop (cutCap G U0).toNat (fun _ _ => 0) hzero_valid (by omega)

/-! ## Section 3: Exact All-Dimension Reduction for Pironio (2014) Conjecture 2 -/

structure NSBehavior (v2 w1 w2 : Nat) where
  D : Nat
  hD : 0 < D
  P11 : Fin 2 -> Fin w1 -> Nat
  P12 : Fin 2 -> Fin w2 -> Nat
  P21 : Fin v2 -> Fin w1 -> Nat
  P22 : Fin v2 -> Fin w2 -> Nat
  norm11 : finSum 2 (fun a => finSum w1 (fun b => (P11 a b : Int))) = (D : Int)
  norm12 : finSum 2 (fun a => finSum w2 (fun b => (P12 a b : Int))) = (D : Int)
  norm21 : finSum v2 (fun a => finSum w1 (fun b => (P21 a b : Int))) = (D : Int)
  norm22 : finSum v2 (fun a => finSum w2 (fun b => (P22 a b : Int))) = (D : Int)
  nsA1 : ∀ a : Fin 2, finSum w1 (fun b => (P11 a b : Int)) = finSum w2 (fun b => (P12 a b : Int))
  nsA2 : ∀ a : Fin v2, finSum w1 (fun b => (P21 a b : Int)) = finSum w2 (fun b => (P22 a b : Int))
  nsB1 : ∀ b : Fin w1, finSum 2 (fun a => (P11 a b : Int)) = finSum v2 (fun a => (P21 a b : Int))
  nsB2 : ∀ b : Fin w2, finSum 2 (fun a => (P12 a b : Int)) = finSum v2 (fun a => (P22 a b : Int))

def pA1 {v2 w1 w2 : Nat} (P : NSBehavior v2 w1 w2) : Int :=
  finSum w1 (fun b => (P.P11 0 b : Int))

def chshExpr {v2 w1 w2 : Nat} (P : NSBehavior v2 w1 w2)
    (S : Fin v2 -> Bool) (T1 : Fin w1 -> Bool) (T2 : Fin w2 -> Bool) : Int :=
  finSum w1 (fun b1 => if T1 b1 then (P.P11 0 b1 : Int) else 0) +
  finSum v2 (fun a2 => if S a2 then
    finSum w1 (fun b1 => if !T1 b1 then (P.P21 a2 b1 : Int) else 0) else 0) +
  finSum v2 (fun a2 => if !S a2 then
    finSum w2 (fun b2 => if !T2 b2 then (P.P22 a2 b2 : Int) else 0) else 0) +
  finSum w2 (fun b2 => if T2 b2 then (P.P12 0 b2 : Int) else 0) -
  pA1 P

def IsProper {k : Nat} (S : Fin k -> Bool) : Prop :=
  (∃ i, S i = true) ∧ (∃ j, S j = false)

def isProperBool {k : Nat} (S : Fin k -> Bool) : Bool :=
  existsFin k S && existsFin k (fun i => !S i)

theorem isProper_of_bool {k : Nat} {S : Fin k -> Bool} (h : isProperBool S = true) :
    IsProper S := by
  simp only [isProperBool, Bool.and_eq_true] at h
  rcases exists_of_existsFin h.1 with ⟨i, hi⟩
  rcases exists_of_existsFin h.2 with ⟨j, hj⟩
  exact ⟨⟨i, hi⟩, ⟨j, by cases hSj : S j <;> simp [hSj] at hj ⊢⟩⟩

theorem not_isProper_of_bool_false {k : Nat} {S : Fin k -> Bool} (h : isProperBool S = false) :
    ¬IsProper S := by
  intro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  have h1 : existsFin k S = true := existsFin_true i hi
  have h2 : existsFin k (fun x => !S x) = true := existsFin_true j (by simp [hj])
  simp [isProperBool, h1, h2] at h

structure LocalCoupling {v2 w1 w2 : Nat} (P : NSBehavior v2 w1 w2) where
  M1 : Fin v2 -> Fin w1 -> Int
  M2 : Fin v2 -> Fin w2 -> Int
  M1_nonneg : ∀ a2 b1, 0 ≤ M1 a2 b1
  M1_le : ∀ a2 b1, M1 a2 b1 ≤ (P.P21 a2 b1 : Int)
  M2_nonneg : ∀ a2 b2, 0 ≤ M2 a2 b2
  M2_le : ∀ a2 b2, M2 a2 b2 ≤ (P.P22 a2 b2 : Int)
  marg11 : ∀ b1, finSum v2 (fun a2 => M1 a2 b1) = (P.P11 0 b1 : Int)
  marg12 : ∀ b2, finSum v2 (fun a2 => M2 a2 b2) = (P.P12 0 b2 : Int)
  couple : ∀ a2, finSum w1 (fun b1 => M1 a2 b1) = finSum w2 (fun b2 => M2 a2 b2)

/-- **Theorem L1 (Automatic Complementary Marginals and Coupling):** -/
theorem localCoupling_complementary {v2 w1 w2 : Nat} (P : NSBehavior v2 w1 w2)
    (C : LocalCoupling P) :
    (∀ a2 b1, 0 ≤ (P.P21 a2 b1 : Int) - C.M1 a2 b1) ∧
    (∀ a2 b2, 0 ≤ (P.P22 a2 b2 : Int) - C.M2 a2 b2) ∧
    (∀ b1, finSum v2 (fun a2 => (P.P21 a2 b1 : Int) - C.M1 a2 b1) = (P.P11 1 b1 : Int)) ∧
    (∀ b2, finSum v2 (fun a2 => (P.P22 a2 b2 : Int) - C.M2 a2 b2) = (P.P12 1 b2 : Int)) ∧
    (∀ a2, finSum w1 (fun b1 => (P.P21 a2 b1 : Int) - C.M1 a2 b1) =
           finSum w2 (fun b2 => (P.P22 a2 b2 : Int) - C.M2 a2 b2)) := by
  refine ⟨fun a2 b1 => by have := C.M1_le a2 b1; omega,
          fun a2 b2 => by have := C.M2_le a2 b2; omega, ?_, ?_, ?_⟩
  · intro b1
    rw [finSum_sub, C.marg11 b1, ← P.nsB1 b1, finSum_two]
    omega
  · intro b2
    rw [finSum_sub, C.marg12 b2, ← P.nsB2 b2, finSum_two]
    omega
  · intro a2
    rw [finSum_sub, finSum_sub, P.nsA2 a2, C.couple a2]

theorem finSum_bool_nonneg_1d {m : Nat} (p : Fin m -> Bool) (A : Fin m -> Nat) :
    0 ≤ finSum m (fun i => if p i then (A i : Int) else 0) :=
  finSum_nonneg (fun i => by
    cases p i
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact Int.le_refl 0
    · simp only [↓reduceIte]; exact Int.natCast_nonneg _)

theorem finSum_bool_nat_nonneg {m n : Nat} (p : Fin m -> Bool) (q : Fin n -> Bool)
    (A : Fin m -> Fin n -> Nat) :
    0 ≤ finSum m (fun i => if p i then finSum n (fun j => if q j then (A i j : Int) else 0) else 0) := by
  apply finSum_nonneg
  intro i
  cases p i
  · exact Int.le_refl 0
  · exact finSum_bool_nonneg_1d q (fun j => A i j)

/-- **Theorem L2 (Boundary Cuts Are Always Nonnegative):** -/
theorem boundary_chsh_nonneg {v2 w1 w2 : Nat} (P : NSBehavior v2 w1 w2)
    (S : Fin v2 -> Bool) (T1 : Fin w1 -> Bool) (T2 : Fin w2 -> Bool)
    (hbd : ¬(IsProper S ∧ IsProper T1 ∧ IsProper T2)) :
    0 ≤ chshExpr P S T1 T2 := by
  have hS_empty : (∀ a2, S a2 = false) -> 0 ≤ chshExpr P S T1 T2 := by
    intro hS
    have h2 : finSum v2 (fun a2 => if S a2 then finSum w1 (fun b1 => if !T1 b1 then (P.P21 a2 b1 : Int) else 0) else 0) = 0 :=
      finSum_eq_zero (fun a2 => by simp [hS a2])
    have h3 : finSum v2 (fun a2 => if !S a2 then finSum w2 (fun b2 => if !T2 b2 then (P.P22 a2 b2 : Int) else 0) else 0) =
              finSum w2 (fun b2 => if !T2 b2 then (P.P12 0 b2 : Int) + (P.P12 1 b2 : Int) else 0) := by
      have ha : finSum v2 (fun a2 => if !S a2 then finSum w2 (fun b2 => if !T2 b2 then (P.P22 a2 b2 : Int) else 0) else 0) =
                finSum v2 (fun a2 => finSum w2 (fun b2 => if !T2 b2 then (P.P22 a2 b2 : Int) else 0)) :=
        finSum_congr (fun a2 => by simp [hS a2])
      rw [ha, finSum_swap]
      apply finSum_congr; intro b2
      cases T2 b2
      · simp only [Bool.not_false, ↓reduceIte]
        rw [← P.nsB2 b2, finSum_two]
      · simp [finSum_zero]
    have h4 : finSum w2 (fun b2 => if !T2 b2 then (P.P12 0 b2 : Int) else 0) +
              finSum w2 (fun b2 => if T2 b2 then (P.P12 0 b2 : Int) else 0) = pA1 P := by
      rw [pA1, P.nsA1 0]
      have hs := finSum_split_bool w2 T2 (fun b2 => (P.P12 0 b2 : Int))
      omega
    have h3split :
        finSum w2 (fun b2 => if !T2 b2 then (P.P12 0 b2 : Int) + (P.P12 1 b2 : Int) else 0) =
        finSum w2 (fun b2 => if !T2 b2 then (P.P12 0 b2 : Int) else 0) +
        finSum w2 (fun b2 => if !T2 b2 then (P.P12 1 b2 : Int) else 0) := by
      rw [← finSum_add]; apply finSum_congr; intro b2; cases T2 b2 <;> simp
    have hnn1 := finSum_bool_nonneg_1d T1 (fun b1 => P.P11 0 b1)
    have hnn2 := finSum_bool_nonneg_1d (fun b2 => !T2 b2) (fun b2 => P.P12 1 b2)
    unfold chshExpr
    rw [h2, h3, h3split]
    omega
  have hS_full : (∀ a2, S a2 = true) -> 0 ≤ chshExpr P S T1 T2 := by
    intro hS
    have h3 : finSum v2 (fun a2 => if !S a2 then finSum w2 (fun b2 => if !T2 b2 then (P.P22 a2 b2 : Int) else 0) else 0) = 0 :=
      finSum_eq_zero (fun a2 => by simp [hS a2])
    have h2 : finSum v2 (fun a2 => if S a2 then finSum w1 (fun b1 => if !T1 b1 then (P.P21 a2 b1 : Int) else 0) else 0) =
              finSum w1 (fun b1 => if !T1 b1 then (P.P11 0 b1 : Int) + (P.P11 1 b1 : Int) else 0) := by
      have ha : finSum v2 (fun a2 => if S a2 then finSum w1 (fun b1 => if !T1 b1 then (P.P21 a2 b1 : Int) else 0) else 0) =
                finSum v2 (fun a2 => finSum w1 (fun b1 => if !T1 b1 then (P.P21 a2 b1 : Int) else 0)) :=
        finSum_congr (fun a2 => by simp [hS a2])
      rw [ha, finSum_swap]
      apply finSum_congr; intro b1
      cases T1 b1
      · simp only [Bool.not_false, ↓reduceIte]
        rw [← P.nsB1 b1, finSum_two]
      · simp [finSum_zero]
    have h4 : finSum w1 (fun b1 => if T1 b1 then (P.P11 0 b1 : Int) else 0) +
              finSum w1 (fun b1 => if !T1 b1 then (P.P11 0 b1 : Int) else 0) = pA1 P :=
      (finSum_split_bool w1 T1 (fun b1 => (P.P11 0 b1 : Int))).symm
    have h2split :
        finSum w1 (fun b1 => if !T1 b1 then (P.P11 0 b1 : Int) + (P.P11 1 b1 : Int) else 0) =
        finSum w1 (fun b1 => if !T1 b1 then (P.P11 0 b1 : Int) else 0) +
        finSum w1 (fun b1 => if !T1 b1 then (P.P11 1 b1 : Int) else 0) := by
      rw [← finSum_add]; apply finSum_congr; intro b1; cases T1 b1 <;> simp
    have hnn1 := finSum_bool_nonneg_1d (fun b1 => !T1 b1) (fun b1 => P.P11 1 b1)
    have hnn2 := finSum_bool_nonneg_1d T2 (fun b2 => P.P12 0 b2)
    unfold chshExpr
    rw [h3, h2, h2split]
    omega
  have hT1_full : (∀ b1, T1 b1 = true) -> 0 ≤ chshExpr P S T1 T2 := by
    intro hT1
    have h1 : finSum w1 (fun b1 => if T1 b1 then (P.P11 0 b1 : Int) else 0) = pA1 P := by
      unfold pA1; apply finSum_congr; intro b1; simp [hT1 b1]
    have hnn2 := finSum_bool_nat_nonneg S (fun b1 => !T1 b1) P.P21
    have hnn3 := finSum_bool_nat_nonneg (fun a2 => !S a2) (fun b2 => !T2 b2) P.P22
    have hnn4 := finSum_bool_nonneg_1d T2 (fun b2 => P.P12 0 b2)
    unfold chshExpr
    rw [h1]
    omega
  have hT2_full : (∀ b2, T2 b2 = true) -> 0 ≤ chshExpr P S T1 T2 := by
    intro hT2
    have h4 : finSum w2 (fun b2 => if T2 b2 then (P.P12 0 b2 : Int) else 0) = pA1 P := by
      unfold pA1; rw [P.nsA1 0]; apply finSum_congr; intro b2; simp [hT2 b2]
    have hnn1 := finSum_bool_nonneg_1d T1 (fun b1 => P.P11 0 b1)
    have hnn2 := finSum_bool_nat_nonneg S (fun b1 => !T1 b1) P.P21
    have hnn3 := finSum_bool_nat_nonneg (fun a2 => !S a2) (fun b2 => !T2 b2) P.P22
    unfold chshExpr
    rw [h4]
    omega
  have hT1_empty : (∀ b1, T1 b1 = false) -> 0 ≤ chshExpr P S T1 T2 := by
    intro hT1
    have h1 : finSum w1 (fun b1 => if T1 b1 then (P.P11 0 b1 : Int) else 0) = 0 :=
      finSum_eq_zero (fun b1 => by simp [hT1 b1])
    have h2 : finSum v2 (fun a2 => if S a2 then finSum w1 (fun b1 => if !T1 b1 then (P.P21 a2 b1 : Int) else 0) else 0) =
              finSum v2 (fun a2 => if S a2 then finSum w2 (fun b2 => (P.P22 a2 b2 : Int)) else 0) := by
      apply finSum_congr; intro a2
      cases S a2
      · rfl
      · simp only [↓reduceIte]
        rw [← P.nsA2 a2]
        apply finSum_congr; intro b1; simp [hT1 b1]
    have h23 :
        finSum v2 (fun a2 => if S a2 then finSum w2 (fun b2 => (P.P22 a2 b2 : Int)) else 0) +
        finSum v2 (fun a2 => if !S a2 then finSum w2 (fun b2 => if !T2 b2 then (P.P22 a2 b2 : Int) else 0) else 0) =
        finSum v2 (fun a2 => if S a2 then finSum w2 (fun b2 => if T2 b2 then (P.P22 a2 b2 : Int) else 0) else 0) +
        finSum w2 (fun b2 => if !T2 b2 then (P.P12 0 b2 : Int) + (P.P12 1 b2 : Int) else 0) := by
      have hsplitS :
          finSum v2 (fun a2 => if S a2 then finSum w2 (fun b2 => (P.P22 a2 b2 : Int)) else 0) =
          finSum v2 (fun a2 => if S a2 then finSum w2 (fun b2 => if T2 b2 then (P.P22 a2 b2 : Int) else 0) else 0) +
          finSum v2 (fun a2 => if S a2 then finSum w2 (fun b2 => if !T2 b2 then (P.P22 a2 b2 : Int) else 0) else 0) := by
        rw [← finSum_add]; apply finSum_congr; intro a2
        cases S a2
        · simp
        · simp only [↓reduceIte]; exact finSum_split_bool w2 T2 (fun b2 => (P.P22 a2 b2 : Int))
      have hmerge :
          finSum v2 (fun a2 => if S a2 then finSum w2 (fun b2 => if !T2 b2 then (P.P22 a2 b2 : Int) else 0) else 0) +
          finSum v2 (fun a2 => if !S a2 then finSum w2 (fun b2 => if !T2 b2 then (P.P22 a2 b2 : Int) else 0) else 0) =
          finSum w2 (fun b2 => if !T2 b2 then (P.P12 0 b2 : Int) + (P.P12 1 b2 : Int) else 0) := by
        rw [← finSum_split_bool v2 S (fun a2 => finSum w2 (fun b2 => if !T2 b2 then (P.P22 a2 b2 : Int) else 0))]
        rw [finSum_swap]
        apply finSum_congr; intro b2
        cases T2 b2
        · simp only [Bool.not_false, ↓reduceIte]; rw [← P.nsB2 b2, finSum_two]
        · simp [finSum_zero]
      omega
    have h4 : finSum w2 (fun b2 => if !T2 b2 then (P.P12 0 b2 : Int) else 0) +
              finSum w2 (fun b2 => if T2 b2 then (P.P12 0 b2 : Int) else 0) = pA1 P := by
      rw [pA1, P.nsA1 0]
      have hs := finSum_split_bool w2 T2 (fun b2 => (P.P12 0 b2 : Int))
      omega
    have h3split :
        finSum w2 (fun b2 => if !T2 b2 then (P.P12 0 b2 : Int) + (P.P12 1 b2 : Int) else 0) =
        finSum w2 (fun b2 => if !T2 b2 then (P.P12 0 b2 : Int) else 0) +
        finSum w2 (fun b2 => if !T2 b2 then (P.P12 1 b2 : Int) else 0) := by
      rw [← finSum_add]; apply finSum_congr; intro b2; cases T2 b2 <;> simp
    have hnnA := finSum_bool_nat_nonneg S T2 P.P22
    have hnnB := finSum_bool_nonneg_1d (fun b2 => !T2 b2) (fun b2 => P.P12 1 b2)
    unfold chshExpr
    rw [h1, h2]
    omega
  have hT2_empty : (∀ b2, T2 b2 = false) -> 0 ≤ chshExpr P S T1 T2 := by
    intro hT2
    have h4 : finSum w2 (fun b2 => if T2 b2 then (P.P12 0 b2 : Int) else 0) = 0 :=
      finSum_eq_zero (fun b2 => by simp [hT2 b2])
    have h3 : finSum v2 (fun a2 => if !S a2 then finSum w2 (fun b2 => if !T2 b2 then (P.P22 a2 b2 : Int) else 0) else 0) =
              finSum v2 (fun a2 => if !S a2 then finSum w1 (fun b1 => (P.P21 a2 b1 : Int)) else 0) := by
      apply finSum_congr; intro a2
      cases S a2
      · simp only [Bool.not_false, ↓reduceIte]
        rw [P.nsA2 a2]
        apply finSum_congr; intro b2; simp [hT2 b2]
      · rfl
    have h23 :
        finSum v2 (fun a2 => if S a2 then finSum w1 (fun b1 => if !T1 b1 then (P.P21 a2 b1 : Int) else 0) else 0) +
        finSum v2 (fun a2 => if !S a2 then finSum w1 (fun b1 => (P.P21 a2 b1 : Int)) else 0) =
        finSum v2 (fun a2 => if !S a2 then finSum w1 (fun b1 => if T1 b1 then (P.P21 a2 b1 : Int) else 0) else 0) +
        finSum w1 (fun b1 => if !T1 b1 then (P.P11 0 b1 : Int) + (P.P11 1 b1 : Int) else 0) := by
      have hsplitS :
          finSum v2 (fun a2 => if !S a2 then finSum w1 (fun b1 => (P.P21 a2 b1 : Int)) else 0) =
          finSum v2 (fun a2 => if !S a2 then finSum w1 (fun b1 => if T1 b1 then (P.P21 a2 b1 : Int) else 0) else 0) +
          finSum v2 (fun a2 => if !S a2 then finSum w1 (fun b1 => if !T1 b1 then (P.P21 a2 b1 : Int) else 0) else 0) := by
        rw [← finSum_add]; apply finSum_congr; intro a2
        cases S a2
        · simp only [Bool.not_false, ↓reduceIte]; exact finSum_split_bool w1 T1 (fun b1 => (P.P21 a2 b1 : Int))
        · simp
      have hmerge :
          finSum v2 (fun a2 => if S a2 then finSum w1 (fun b1 => if !T1 b1 then (P.P21 a2 b1 : Int) else 0) else 0) +
          finSum v2 (fun a2 => if !S a2 then finSum w1 (fun b1 => if !T1 b1 then (P.P21 a2 b1 : Int) else 0) else 0) =
          finSum w1 (fun b1 => if !T1 b1 then (P.P11 0 b1 : Int) + (P.P11 1 b1 : Int) else 0) := by
        rw [← finSum_split_bool v2 S (fun a2 => finSum w1 (fun b1 => if !T1 b1 then (P.P21 a2 b1 : Int) else 0))]
        rw [finSum_swap]
        apply finSum_congr; intro b1
        cases T1 b1
        · simp only [Bool.not_false, ↓reduceIte]; rw [← P.nsB1 b1, finSum_two]
        · simp [finSum_zero]
      omega
    have h1 : finSum w1 (fun b1 => if T1 b1 then (P.P11 0 b1 : Int) else 0) +
              finSum w1 (fun b1 => if !T1 b1 then (P.P11 0 b1 : Int) else 0) = pA1 P :=
      (finSum_split_bool w1 T1 (fun b1 => (P.P11 0 b1 : Int))).symm
    have h2split :
        finSum w1 (fun b1 => if !T1 b1 then (P.P11 0 b1 : Int) + (P.P11 1 b1 : Int) else 0) =
        finSum w1 (fun b1 => if !T1 b1 then (P.P11 0 b1 : Int) else 0) +
        finSum w1 (fun b1 => if !T1 b1 then (P.P11 1 b1 : Int) else 0) := by
      rw [← finSum_add]; apply finSum_congr; intro b1; cases T1 b1 <;> simp
    have hnnA := finSum_bool_nat_nonneg (fun a2 => !S a2) T1 P.P21
    have hnnB := finSum_bool_nonneg_1d (fun b1 => !T1 b1) (fun b1 => P.P11 1 b1)
    unfold chshExpr
    rw [h4, h3]
    omega
  cases hS1 : existsFin v2 S with
  | false => exact hS_empty (existsFin_false hS1)
  | true =>
    cases hS0 : existsFin v2 (fun i => !S i) with
    | false =>
      exact hS_full (fun i => by have := existsFin_false hS0 i; cases hi : S i <;> simp [hi] at this ⊢)
    | true =>
      cases hT11 : existsFin w1 T1 with
      | false => exact hT1_empty (existsFin_false hT11)
      | true =>
        cases hT10 : existsFin w1 (fun i => !T1 i) with
        | false =>
          exact hT1_full (fun i => by have := existsFin_false hT10 i; cases hi : T1 i <;> simp [hi] at this ⊢)
        | true =>
          cases hT21 : existsFin w2 T2 with
          | false => exact hT2_empty (existsFin_false hT21)
          | true =>
            cases hT20 : existsFin w2 (fun i => !T2 i) with
            | false =>
              exact hT2_full (fun i => by have := existsFin_false hT20 i; cases hi : T2 i <;> simp [hi] at this ⊢)
            | true =>
              exfalso
              apply hbd
              exact ⟨isProper_of_bool (by simp [isProperBool, hS1, hS0]),
                     isProper_of_bool (by simp [isProperBool, hT11, hT10]),
                     isProper_of_bool (by simp [isProperBool, hT21, hT20])⟩

/-! ### Four-Layer Network Construction and Complete Equivalence -/

def fourLayerN (v2 w1 w2 : Nat) : Nat := w1 + v2 + w2 + 2

def idxS (v2 w1 w2 : Nat) : Fin (fourLayerN v2 w1 w2) := ⟨0, by unfold fourLayerN; omega⟩
def idxB1 {v2 w1 w2 : Nat} (b1 : Fin w1) : Fin (fourLayerN v2 w1 w2) :=
  ⟨1 + b1.val, by unfold fourLayerN; omega⟩
def idxA2 {v2 w1 w2 : Nat} (a2 : Fin v2) : Fin (fourLayerN v2 w1 w2) :=
  ⟨1 + w1 + a2.val, by unfold fourLayerN; omega⟩
def idxB2 {v2 w1 w2 : Nat} (b2 : Fin w2) : Fin (fourLayerN v2 w1 w2) :=
  ⟨1 + w1 + v2 + b2.val, by unfold fourLayerN; omega⟩
def idxT (v2 w1 w2 : Nat) : Fin (fourLayerN v2 w1 w2) :=
  ⟨1 + w1 + v2 + w2, by unfold fourLayerN; omega⟩

def fourLayerCap {v2 w1 w2 : Nat} (P : NSBehavior v2 w1 w2)
    (u v : Fin (fourLayerN v2 w1 w2)) : Nat :=
  if u.val = 0 then
    if h1 : 1 ≤ v.val ∧ v.val < 1 + w1 then P.P11 0 ⟨v.val - 1, by omega⟩ else 0
  else if hu1 : 1 ≤ u.val ∧ u.val < 1 + w1 then
    if hv2 : 1 + w1 ≤ v.val ∧ v.val < 1 + w1 + v2 then
      P.P21 ⟨v.val - (1 + w1), by omega⟩ ⟨u.val - 1, by omega⟩
    else 0
  else if hu2 : 1 + w1 ≤ u.val ∧ u.val < 1 + w1 + v2 then
    if hv3 : 1 + w1 + v2 ≤ v.val ∧ v.val < 1 + w1 + v2 + w2 then
      P.P22 ⟨u.val - (1 + w1), by omega⟩ ⟨v.val - (1 + w1 + v2), by omega⟩
    else 0
  else if hu3 : 1 + w1 + v2 ≤ u.val ∧ u.val < 1 + w1 + v2 + w2 then
    if v.val = 1 + w1 + v2 + w2 then
      P.P12 0 ⟨u.val - (1 + w1 + v2), by omega⟩
    else 0
  else 0

def fourLayerNet {v2 w1 w2 : Nat} (P : NSBehavior v2 w1 w2) : FlowNetwork (fourLayerN v2 w1 w2) where
  cap := fourLayerCap P
  s := idxS v2 w1 w2
  t := idxT v2 w1 w2
  hst := by
    intro h
    have hv := congrArg Fin.val h
    simp [idxS, idxT] at hv
    omega

/-! ### Layer-by-Layer Capacity Evaluation Lemmas -/

private theorem cap_S_S {v2 w1 w2 : Nat} (P : NSBehavior v2 w1 w2) :
    fourLayerCap P (idxS v2 w1 w2) (idxS v2 w1 w2) = 0 := by
  simp [fourLayerCap, idxS]

private theorem cap_S_B1 {v2 w1 w2 : Nat} (P : NSBehavior v2 w1 w2) (b1 : Fin w1) :
    fourLayerCap P (idxS v2 w1 w2) (idxB1 b1) = P.P11 0 b1 := by
  unfold fourLayerCap idxS idxB1
  dsimp only
  split
  · split
    · congr 1; exact Fin.ext (by dsimp; omega)
    · next h => exact absurd ⟨by omega, by omega⟩ h
  · contradiction

private theorem cap_S_A2 {v2 w1 w2 : Nat} (P : NSBehavior v2 w1 w2) (a2 : Fin v2) :
    fourLayerCap P (idxS v2 w1 w2) (idxA2 a2) = 0 := by
  unfold fourLayerCap idxS idxA2
  dsimp only
  split
  · split
    · omega
    · rfl
  · contradiction

private theorem cap_S_B2 {v2 w1 w2 : Nat} (P : NSBehavior v2 w1 w2) (b2 : Fin w2) :
    fourLayerCap P (idxS v2 w1 w2) (idxB2 b2) = 0 := by
  unfold fourLayerCap idxS idxB2
  dsimp only
  split
  · split
    · omega
    · rfl
  · contradiction

private theorem cap_S_T {v2 w1 w2 : Nat} (P : NSBehavior v2 w1 w2) :
    fourLayerCap P (idxS v2 w1 w2) (idxT v2 w1 w2) = 0 := by
  unfold fourLayerCap idxS idxT
  dsimp only
  split
  · split
    · omega
    · rfl
  · contradiction

private theorem cap_B1_zero {v2 w1 w2 : Nat} (P : NSBehavior v2 w1 w2) (b1 : Fin w1)
    (v : Fin (fourLayerN v2 w1 w2)) (hv : ¬(1 + w1 ≤ v.val ∧ v.val < 1 + w1 + v2)) :
    fourLayerCap P (idxB1 b1) v = 0 := by
  unfold fourLayerCap idxB1
  dsimp only
  split
  · omega
  · split
    · rfl
    · next h => exact absurd ⟨by omega, by omega⟩ h

private theorem cap_B1_A2 {v2 w1 w2 : Nat} (P : NSBehavior v2 w1 w2) (b1 : Fin w1) (a2 : Fin v2) :
    fourLayerCap P (idxB1 b1) (idxA2 a2) = P.P21 a2 b1 := by
  unfold fourLayerCap idxB1 idxA2
  dsimp only
  split
  · omega
  · split
    · split
      · congr 1 <;> exact Fin.ext (by dsimp; omega)
      · next h => exact absurd ⟨by omega, by omega⟩ h
    · next h => exact absurd ⟨by omega, by omega⟩ h

private theorem cap_A2_zero {v2 w1 w2 : Nat} (P : NSBehavior v2 w1 w2) (a2 : Fin v2)
    (v : Fin (fourLayerN v2 w1 w2)) (hv : ¬(1 + w1 + v2 ≤ v.val ∧ v.val < 1 + w1 + v2 + w2)) :
    fourLayerCap P (idxA2 a2) v = 0 := by
  unfold fourLayerCap idxA2
  dsimp only
  split
  · omega
  · split
    · omega
    · split
      · rfl
      · next h => exact absurd ⟨by omega, by omega⟩ h

private theorem cap_A2_B2 {v2 w1 w2 : Nat} (P : NSBehavior v2 w1 w2) (a2 : Fin v2) (b2 : Fin w2) :
    fourLayerCap P (idxA2 a2) (idxB2 b2) = P.P22 a2 b2 := by
  unfold fourLayerCap idxA2 idxB2
  dsimp only
  split
  · omega
  · split
    · omega
    · split
      · split
        · congr 1 <;> exact Fin.ext (by dsimp; omega)
        · next h => exact absurd ⟨by omega, by omega⟩ h
      · next h => exact absurd ⟨by omega, by omega⟩ h

private theorem cap_B2_zero {v2 w1 w2 : Nat} (P : NSBehavior v2 w1 w2) (b2 : Fin w2)
    (v : Fin (fourLayerN v2 w1 w2)) (hv : v.val ≠ 1 + w1 + v2 + w2) :
    fourLayerCap P (idxB2 b2) v = 0 := by
  unfold fourLayerCap idxB2
  dsimp only
  split
  · omega
  · split
    · omega
    · split
      · omega
      · split
        · rfl
        · next h => exact absurd ⟨by omega, by omega⟩ h

private theorem cap_B2_T {v2 w1 w2 : Nat} (P : NSBehavior v2 w1 w2) (b2 : Fin w2) :
    fourLayerCap P (idxB2 b2) (idxT v2 w1 w2) = P.P12 0 b2 := by
  unfold fourLayerCap idxB2 idxT
  dsimp only
  split
  · omega
  · split
    · omega
    · split
      · omega
      · split
        · split
          · congr 1; exact Fin.ext (by dsimp; omega)
          · contradiction
        · next h => exact absurd ⟨by omega, by omega⟩ h

private theorem cap_T_any {v2 w1 w2 : Nat} (P : NSBehavior v2 w1 w2)
    (v : Fin (fourLayerN v2 w1 w2)) :
    fourLayerCap P (idxT v2 w1 w2) v = 0 := by
  unfold fourLayerCap idxT
  dsimp only
  split
  · omega
  · split
    · omega
    · split
      · omega
      · split
        · omega
        · rfl

theorem finSum_shift_block (N off len : Nat) (hbound : off + len ≤ N) (g : Fin N -> Int)
    (hzero : ∀ i : Fin N, (i.val < off ∨ off + len ≤ i.val) -> g i = 0) :
    finSum N g = finSum len (fun k => g ⟨off + k.val, by omega⟩) := by
  induction len generalizing g with
  | zero =>
    simp only [finSum]
    exact finSum_eq_zero (fun i => hzero i (by omega))
  | succ len ih =>
    let lastIdx : Fin N := ⟨off + len, by omega⟩
    let g1 : Fin N -> Int := fun i => if i = lastIdx then 0 else g i
    let g2 : Fin N -> Int := fun i => if i = lastIdx then g lastIdx else 0
    have hsplit : finSum N g = finSum N g1 + finSum N g2 := by
      rw [← finSum_add]
      apply finSum_congr
      intro i
      by_cases hi : i = lastIdx
      · subst hi; simp [g1, g2]
      · simp [g1, g2, hi]
    have hg2 : finSum N g2 = g lastIdx := finSum_ite_eq N lastIdx (g lastIdx)
    have hg1 : finSum N g1 = finSum len (fun k => g1 ⟨off + k.val, by omega⟩) := by
      apply ih (by omega) g1
      intro i hi
      by_cases hil : i = lastIdx
      · simp [g1, hil]
      · simp only [g1, hil, ↓reduceIte]
        apply hzero i
        have hne : i.val ≠ off + len := fun hv => hil (Fin.ext hv)
        omega
    have hcongr1 : finSum len (fun k => g1 ⟨off + k.val, by omega⟩) =
                   finSum len (fun k => g ⟨off + k.val, by omega⟩) := by
      apply finSum_congr
      intro k
      have hne : (⟨off + k.val, by omega⟩ : Fin N) ≠ lastIdx := by
        intro heq
        have hv := congrArg Fin.val heq
        simp [lastIdx] at hv
        omega
      simp [g1, hne]
    simp only [finSum]
    rw [hsplit, hg1, hcongr1, hg2]
    rfl

theorem finSum_fourLayer {v2 w1 w2 : Nat} (g : Fin (fourLayerN v2 w1 w2) -> Int) :
    finSum (fourLayerN v2 w1 w2) g =
      g (idxS v2 w1 w2) +
      finSum w1 (fun b1 => g (idxB1 b1)) +
      finSum v2 (fun a2 => g (idxA2 a2)) +
      finSum w2 (fun b2 => g (idxB2 b2)) +
      g (idxT v2 w1 w2) := by
  let N := fourLayerN v2 w1 w2
  let gS : Fin N -> Int := fun i => if i = idxS v2 w1 w2 then g (idxS v2 w1 w2) else 0
  let gB1 : Fin N -> Int := fun i => if 1 ≤ i.val ∧ i.val < 1 + w1 then g i else 0
  let gA2 : Fin N -> Int := fun i => if 1 + w1 ≤ i.val ∧ i.val < 1 + w1 + v2 then g i else 0
  let gB2 : Fin N -> Int := fun i => if 1 + w1 + v2 ≤ i.val ∧ i.val < 1 + w1 + v2 + w2 then g i else 0
  let gT : Fin N -> Int := fun i => if i = idxT v2 w1 w2 then g (idxT v2 w1 w2) else 0
  have hsum : finSum N g = finSum N gS + finSum N gB1 + finSum N gA2 + finSum N gB2 + finSum N gT := by
    rw [← finSum_add, ← finSum_add, ← finSum_add, ← finSum_add]
    apply finSum_congr
    intro i
    have hi := i.isLt
    unfold N fourLayerN at hi
    by_cases h0 : i.val = 0
    · have hiS : i = idxS v2 w1 w2 := Fin.ext h0
      dsimp only [gS, gB1, gA2, gB2, gT]
      simp only [hiS, ↓reduceIte]
      have h1' : ¬(1 ≤ (idxS v2 w1 w2).val ∧ (idxS v2 w1 w2).val < 1 + w1) := fun h => by dsimp [idxS] at h; omega
      have h2' : ¬(1 + w1 ≤ (idxS v2 w1 w2).val ∧ (idxS v2 w1 w2).val < 1 + w1 + v2) := fun h => by dsimp [idxS] at h; omega
      have h3' : ¬(1 + w1 + v2 ≤ (idxS v2 w1 w2).val ∧ (idxS v2 w1 w2).val < 1 + w1 + v2 + w2) := fun h => by dsimp [idxS] at h; omega
      have hT' : idxS v2 w1 w2 ≠ idxT v2 w1 w2 := fun h => by have := congrArg Fin.val h; dsimp [idxS, idxT] at this; omega
      simp only [h1', h2', h3', hT', ↓reduceIte]
      omega
    · by_cases h1 : i.val < 1 + w1
      · have hiS : i ≠ idxS v2 w1 w2 := fun h => h0 (congrArg Fin.val h)
        have hiT : i ≠ idxT v2 w1 w2 := fun h => by have := congrArg Fin.val h; dsimp only [idxT] at this; omega
        have ha : 1 ≤ i.val ∧ i.val < 1 + w1 := ⟨by omega, by omega⟩
        have hb : ¬(1 + w1 ≤ i.val ∧ i.val < 1 + w1 + v2) := fun h => by omega
        have hc : ¬(1 + w1 + v2 ≤ i.val ∧ i.val < 1 + w1 + v2 + w2) := fun h => by omega
        dsimp only [gS, gB1, gA2, gB2, gT]
        simp only [hiS, ha, and_self, hb, hc, hiT, ↓reduceIte]
        omega
      · by_cases h2 : i.val < 1 + w1 + v2
        · have hiS : i ≠ idxS v2 w1 w2 := fun h => h0 (congrArg Fin.val h)
          have hiT : i ≠ idxT v2 w1 w2 := fun h => by have := congrArg Fin.val h; dsimp only [idxT] at this; omega
          have ha : ¬(1 ≤ i.val ∧ i.val < 1 + w1) := fun h => by omega
          have hb : 1 + w1 ≤ i.val ∧ i.val < 1 + w1 + v2 := ⟨by omega, by omega⟩
          have hc : ¬(1 + w1 + v2 ≤ i.val ∧ i.val < 1 + w1 + v2 + w2) := fun h => by omega
          dsimp only [gS, gB1, gA2, gB2, gT]
          simp only [hiS, ha, hb, and_self, hc, hiT, ↓reduceIte]
          omega
        · by_cases h3 : i.val < 1 + w1 + v2 + w2
          · have hiS : i ≠ idxS v2 w1 w2 := fun h => h0 (congrArg Fin.val h)
            have hiT : i ≠ idxT v2 w1 w2 := fun h => by have := congrArg Fin.val h; dsimp only [idxT] at this; omega
            have ha : ¬(1 ≤ i.val ∧ i.val < 1 + w1) := fun h => by omega
            have hb : ¬(1 + w1 ≤ i.val ∧ i.val < 1 + w1 + v2) := fun h => by omega
            have hc : 1 + w1 + v2 ≤ i.val ∧ i.val < 1 + w1 + v2 + w2 := ⟨by omega, by omega⟩
            dsimp only [gS, gB1, gA2, gB2, gT]
            simp only [hiS, ha, hb, hc, and_self, hiT, ↓reduceIte]
            omega
          · have hiT : i = idxT v2 w1 w2 := Fin.ext (by dsimp only [idxT]; omega)
            dsimp only [gS, gB1, gA2, gB2, gT]
            simp only [hiT, ↓reduceIte]
            have hS' : idxT v2 w1 w2 ≠ idxS v2 w1 w2 := fun h => by have := congrArg Fin.val h; dsimp [idxS, idxT] at this; omega
            have h1' : ¬(1 ≤ (idxT v2 w1 w2).val ∧ (idxT v2 w1 w2).val < 1 + w1) := fun h => by dsimp [idxT] at h; omega
            have h2' : ¬(1 + w1 ≤ (idxT v2 w1 w2).val ∧ (idxT v2 w1 w2).val < 1 + w1 + v2) := fun h => by dsimp [idxT] at h; omega
            have h3' : ¬(1 + w1 + v2 ≤ (idxT v2 w1 w2).val ∧ (idxT v2 w1 w2).val < 1 + w1 + v2 + w2) := fun h => by dsimp [idxT] at h; omega
            simp only [hS', h1', h2', h3', ↓reduceIte]
            omega
  have hS : finSum N gS = g (idxS v2 w1 w2) := finSum_ite_eq N _ _
  have hT : finSum N gT = g (idxT v2 w1 w2) := finSum_ite_eq N _ _
  have hB1 : finSum N gB1 = finSum w1 (fun b1 => g (idxB1 b1)) := by
    rw [finSum_shift_block N 1 w1 (by unfold N fourLayerN; omega) gB1
        (fun i hi => by dsimp only [gB1]; split <;> first | (next h => cases hi <;> omega) | rfl)]
    apply finSum_congr; intro b1
    dsimp only [gB1, idxB1]; split
    · rfl
    · next h => exact absurd ⟨by omega, by omega⟩ h
  have hA2 : finSum N gA2 = finSum v2 (fun a2 => g (idxA2 a2)) := by
    rw [finSum_shift_block N (1 + w1) v2 (by unfold N fourLayerN; omega) gA2
        (fun i hi => by dsimp only [gA2]; split <;> first | (next h => cases hi <;> omega) | rfl)]
    apply finSum_congr; intro a2
    dsimp only [gA2, idxA2]; split
    · rfl
    · next h => exact absurd ⟨by omega, by omega⟩ h
  have hB2 : finSum N gB2 = finSum w2 (fun b2 => g (idxB2 b2)) := by
    rw [finSum_shift_block N (1 + w1 + v2) w2 (by unfold N fourLayerN; omega) gB2
        (fun i hi => by dsimp only [gB2]; split <;> first | (next h => cases hi <;> omega) | rfl)]
    apply finSum_congr; intro b2
    dsimp only [gB2, idxB2]; split
    · rfl
    · next h => exact absurd ⟨by omega, by omega⟩ h
  rw [hsum, hS, hB1, hA2, hB2, hT]

/-- **Theorem L3 (Exact Cut-to-CHSH Algebraic Identity, All Dimensions `v2, w1, w2`):** -/
theorem fourLayer_cutCap_eq_chsh {v2 w1 w2 : Nat} (P : NSBehavior v2 w1 w2)
    (U : Fin (fourLayerN v2 w1 w2) -> Bool)
    (hUs : U (idxS v2 w1 w2) = true) (hUt : U (idxT v2 w1 w2) = false) :
    let T1 : Fin w1 -> Bool := fun b1 => !U (idxB1 b1)
    let S : Fin v2 -> Bool := fun a2 => !U (idxA2 a2)
    let T2 : Fin w2 -> Bool := fun b2 => U (idxB2 b2)
    cutCap (fourLayerNet P) U = chshExpr P S T1 T2 + pA1 P := by
  intro T1 S T2
  unfold cutCap
  rw [finSum_fourLayer]
  have hs : (if U (idxS v2 w1 w2) then
      finSum (fourLayerN v2 w1 w2) (fun v => if !U v then (fourLayerCap P (idxS v2 w1 w2) v : Int) else 0) else 0) =
      finSum w1 (fun b1 => if T1 b1 then (P.P11 0 b1 : Int) else 0) := by
    simp only [hUs, ↓reduceIte]
    rw [finSum_fourLayer]
    have hA20 : finSum v2 (fun a2 => if !U (idxA2 a2) then (fourLayerCap P (idxS v2 w1 w2) (idxA2 a2) : Int) else 0) = 0 :=
      finSum_eq_zero (fun a2 => by simp [cap_S_A2])
    have hB20 : finSum w2 (fun b2 => if !U (idxB2 b2) then (fourLayerCap P (idxS v2 w1 w2) (idxB2 b2) : Int) else 0) = 0 :=
      finSum_eq_zero (fun b2 => by simp [cap_S_B2])
    have hB1 : finSum w1 (fun b1 => if !U (idxB1 b1) then (fourLayerCap P (idxS v2 w1 w2) (idxB1 b1) : Int) else 0) =
               finSum w1 (fun b1 => if T1 b1 then (P.P11 0 b1 : Int) else 0) :=
      finSum_congr (fun b1 => by simp [T1, cap_S_B1])
    rw [cap_S_S, cap_S_T, hA20, hB20, hB1]
    simp
  have hB1_out :
      finSum w1 (fun b1 => if U (idxB1 b1) then
        finSum (fourLayerN v2 w1 w2) (fun v => if !U v then (fourLayerCap P (idxB1 b1) v : Int) else 0) else 0) =
      finSum v2 (fun a2 => if S a2 then
        finSum w1 (fun b1 => if !T1 b1 then (P.P21 a2 b1 : Int) else 0) else 0) := by
    have hinner : ∀ b1 : Fin w1,
        (if U (idxB1 b1) then
          finSum (fourLayerN v2 w1 w2) (fun v => if !U v then (fourLayerCap P (idxB1 b1) v : Int) else 0) else 0) =
        finSum v2 (fun a2 => if S a2 then (if !T1 b1 then (P.P21 a2 b1 : Int) else 0) else 0) := by
      intro b1
      cases hub : U (idxB1 b1)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (finSum_eq_zero (fun a2 => by simp [T1, hub])).symm
      · simp only [↓reduceIte]
        rw [finSum_fourLayer]
        have hcap_s : fourLayerCap P (idxB1 b1) (idxS v2 w1 w2) = 0 :=
          cap_B1_zero P b1 _ (fun h => by dsimp only [idxS] at h; omega)
        have hcap_t : fourLayerCap P (idxB1 b1) (idxT v2 w1 w2) = 0 :=
          cap_B1_zero P b1 _ (fun h => by dsimp only [idxT] at h; omega)
        have hzb1 : finSum w1 (fun b1' => if !U (idxB1 b1') then (fourLayerCap P (idxB1 b1) (idxB1 b1') : Int) else 0) = 0 :=
          finSum_eq_zero (fun b1' => by rw [cap_B1_zero P b1 _ (fun h => by dsimp only [idxB1] at h; omega)]; simp)
        have hzb2 : finSum w2 (fun b2 => if !U (idxB2 b2) then (fourLayerCap P (idxB1 b1) (idxB2 b2) : Int) else 0) = 0 :=
          finSum_eq_zero (fun b2 => by rw [cap_B1_zero P b1 _ (fun h => by dsimp only [idxB2] at h; omega)]; simp)
        simp only [hcap_s, hcap_t, hzb1, hzb2, Int.ofNat_zero, ite_self, Int.zero_add, Int.add_zero]
        apply finSum_congr; intro a2
        simp [S, T1, hub, cap_B1_A2]
    rw [finSum_congr hinner, finSum_swap]
    apply finSum_congr; intro a2
    cases S a2
    · simp [finSum_zero]
    · simp
  have hA2_out :
      finSum v2 (fun a2 => if U (idxA2 a2) then
        finSum (fourLayerN v2 w1 w2) (fun v => if !U v then (fourLayerCap P (idxA2 a2) v : Int) else 0) else 0) =
      finSum v2 (fun a2 => if !S a2 then
        finSum w2 (fun b2 => if !T2 b2 then (P.P22 a2 b2 : Int) else 0) else 0) := by
    apply finSum_congr; intro a2
    have hSa : (!S a2) = U (idxA2 a2) := by simp [S]
    rw [hSa]
    cases U (idxA2 a2)
    · rfl
    · simp only [↓reduceIte]
      rw [finSum_fourLayer]
      have hcap_s : fourLayerCap P (idxA2 a2) (idxS v2 w1 w2) = 0 :=
        cap_A2_zero P a2 _ (fun h => by dsimp only [idxS] at h; omega)
      have hcap_t : fourLayerCap P (idxA2 a2) (idxT v2 w1 w2) = 0 :=
        cap_A2_zero P a2 _ (fun h => by dsimp only [idxT] at h; omega)
      have hzb1 : finSum w1 (fun b1 => if !U (idxB1 b1) then (fourLayerCap P (idxA2 a2) (idxB1 b1) : Int) else 0) = 0 :=
        finSum_eq_zero (fun b1 => by rw [cap_A2_zero P a2 _ (fun h => by dsimp only [idxB1] at h; omega)]; simp)
      have hza2 : finSum v2 (fun a2' => if !U (idxA2 a2') then (fourLayerCap P (idxA2 a2) (idxA2 a2') : Int) else 0) = 0 :=
        finSum_eq_zero (fun a2' => by rw [cap_A2_zero P a2 _ (fun h => by dsimp only [idxA2] at h; omega)]; simp)
      simp only [hcap_s, hcap_t, hzb1, hza2, Int.ofNat_zero, ite_self, Int.zero_add, Int.add_zero]
      apply finSum_congr; intro b2
      simp [T2, cap_A2_B2]
  have hB2_out :
      finSum w2 (fun b2 => if U (idxB2 b2) then
        finSum (fourLayerN v2 w1 w2) (fun v => if !U v then (fourLayerCap P (idxB2 b2) v : Int) else 0) else 0) =
      finSum w2 (fun b2 => if T2 b2 then (P.P12 0 b2 : Int) else 0) := by
    apply finSum_congr; intro b2
    simp only [T2]
    by_cases hub : U (idxB2 b2) = true
    · simp only [hub, ↓reduceIte]
      rw [finSum_fourLayer]
      have hcap_s : fourLayerCap P (idxB2 b2) (idxS v2 w1 w2) = 0 :=
        cap_B2_zero P b2 _ (by dsimp only [idxS]; omega)
      have hzb1 : finSum w1 (fun b1 => if !U (idxB1 b1) then (fourLayerCap P (idxB2 b2) (idxB1 b1) : Int) else 0) = 0 :=
        finSum_eq_zero (fun b1 => by rw [cap_B2_zero P b2 _ (by dsimp only [idxB1]; omega)]; simp)
      have hza2 : finSum v2 (fun a2 => if !U (idxA2 a2) then (fourLayerCap P (idxB2 b2) (idxA2 a2) : Int) else 0) = 0 :=
        finSum_eq_zero (fun a2 => by rw [cap_B2_zero P b2 _ (by dsimp only [idxA2]; omega)]; simp)
      have hzb2 : finSum w2 (fun b2' => if !U (idxB2 b2') then (fourLayerCap P (idxB2 b2) (idxB2 b2') : Int) else 0) = 0 :=
        finSum_eq_zero (fun b2' => by rw [cap_B2_zero P b2 _ (by dsimp only [idxB2]; omega)]; simp)
      rw [hcap_s, hzb1, hza2, hzb2, cap_B2_T, hUt]
      simp
    · simp [hub]
  have ht_out : (if U (idxT v2 w1 w2) then
      finSum (fourLayerN v2 w1 w2) (fun v => if !U v then (fourLayerCap P (idxT v2 w1 w2) v : Int) else 0) else 0) = 0 := by
    simp [hUt]
  simp only [fourLayerNet] at *
  rw [hs, hB1_out, hA2_out, hB2_out, ht_out]
  unfold chshExpr
  omega

theorem fourLayer_flow_zero_of_no_edge {v2 w1 w2 : Nat} (P : NSBehavior v2 w1 w2)
    (f : Fin (fourLayerN v2 w1 w2) -> Fin (fourLayerN v2 w1 w2) -> Int)
    (hf : ValidFlow (fourLayerNet P) f)
    (u v : Fin (fourLayerN v2 w1 w2))
    (h1 : fourLayerCap P u v = 0) (h2 : fourLayerCap P v u = 0) :
    f u v = 0 := by
  have ha := hf.cap_le u v
  have hb := hf.cap_le v u
  have hs := hf.skew u v
  simp only [fourLayerNet, h1, h2] at ha hb
  omega

theorem fourLayer_flow_nonneg_forward {v2 w1 w2 : Nat} (P : NSBehavior v2 w1 w2)
    (f : Fin (fourLayerN v2 w1 w2) -> Fin (fourLayerN v2 w1 w2) -> Int)
    (hf : ValidFlow (fourLayerNet P) f)
    (u v : Fin (fourLayerN v2 w1 w2))
    (hrev : fourLayerCap P v u = 0) :
    0 ≤ f u v := by
  have hb := hf.cap_le v u
  have hs := hf.skew u v
  simp only [fourLayerNet, hrev] at hb
  omega

/-- **Theorem L4 (Complete All-Dimension Resolution of Pironio 2014 Conjecture 2 over Q):** -/
theorem pironio_conjecture2_all_dim {v2 w1 w2 : Nat} (P : NSBehavior v2 w1 w2) :
    Nonempty (LocalCoupling P) ↔
      (∀ S T1 T2, IsProper S -> IsProper T1 -> IsProper T2 -> 0 ≤ chshExpr P S T1 T2) := by
  constructor
  · rintro ⟨C⟩ S T1 T2 _ _ _
    have h1 : finSum v2 (fun a2 => if S a2 then finSum w1 (fun b1 => C.M1 a2 b1) else 0) ≤
              finSum w1 (fun b1 => if T1 b1 then (P.P11 0 b1 : Int) else 0) +
              finSum v2 (fun a2 => if S a2 then finSum w1 (fun b1 => if !T1 b1 then (P.P21 a2 b1 : Int) else 0) else 0) := by
      have hsplit :
          finSum v2 (fun a2 => if S a2 then finSum w1 (fun b1 => C.M1 a2 b1) else 0) =
          finSum v2 (fun a2 => if S a2 then finSum w1 (fun b1 => if T1 b1 then C.M1 a2 b1 else 0) else 0) +
          finSum v2 (fun a2 => if S a2 then finSum w1 (fun b1 => if !T1 b1 then C.M1 a2 b1 else 0) else 0) := by
        rw [← finSum_add]; apply finSum_congr; intro a2
        cases S a2
        · simp
        · simp only [↓reduceIte]; exact finSum_split_bool w1 T1 (fun b1 => C.M1 a2 b1)
      have ha : finSum v2 (fun a2 => if S a2 then finSum w1 (fun b1 => if T1 b1 then C.M1 a2 b1 else 0) else 0) ≤
                finSum w1 (fun b1 => if T1 b1 then (P.P11 0 b1 : Int) else 0) := by
        have hle1 : finSum v2 (fun a2 => if S a2 then finSum w1 (fun b1 => if T1 b1 then C.M1 a2 b1 else 0) else 0) ≤
                    finSum v2 (fun a2 => finSum w1 (fun b1 => if T1 b1 then C.M1 a2 b1 else 0)) := by
          apply finSum_le; intro a2
          cases S a2
          · exact finSum_nonneg (fun b1 => by
              cases T1 b1 with
              | false => exact Int.le_refl 0
              | true => exact C.M1_nonneg a2 b1)
          · exact Int.le_refl _
        rw [finSum_swap] at hle1
        have heq : finSum w1 (fun b1 => finSum v2 (fun a2 => if T1 b1 then C.M1 a2 b1 else 0)) =
                   finSum w1 (fun b1 => if T1 b1 then (P.P11 0 b1 : Int) else 0) := by
          apply finSum_congr; intro b1
          cases T1 b1
          · simp [finSum_zero]
          · simpa using C.marg11 b1
        omega
      have hb : finSum v2 (fun a2 => if S a2 then finSum w1 (fun b1 => if !T1 b1 then C.M1 a2 b1 else 0) else 0) ≤
                finSum v2 (fun a2 => if S a2 then finSum w1 (fun b1 => if !T1 b1 then (P.P21 a2 b1 : Int) else 0) else 0) := by
        apply finSum_le; intro a2
        cases S a2
        · exact Int.le_refl _
        · apply finSum_le; intro b1
          cases T1 b1
          · exact C.M1_le a2 b1
          · exact Int.le_refl _
      omega
    have h2 : finSum v2 (fun a2 => if !S a2 then finSum w2 (fun b2 => C.M2 a2 b2) else 0) ≤
              finSum w2 (fun b2 => if T2 b2 then (P.P12 0 b2 : Int) else 0) +
              finSum v2 (fun a2 => if !S a2 then finSum w2 (fun b2 => if !T2 b2 then (P.P22 a2 b2 : Int) else 0) else 0) := by
      have hsplit :
          finSum v2 (fun a2 => if !S a2 then finSum w2 (fun b2 => C.M2 a2 b2) else 0) =
          finSum v2 (fun a2 => if !S a2 then finSum w2 (fun b2 => if T2 b2 then C.M2 a2 b2 else 0) else 0) +
          finSum v2 (fun a2 => if !S a2 then finSum w2 (fun b2 => if !T2 b2 then C.M2 a2 b2 else 0) else 0) := by
        rw [← finSum_add]; apply finSum_congr; intro a2
        cases S a2
        · simp only [Bool.not_false, ↓reduceIte]; exact finSum_split_bool w2 T2 (fun b2 => C.M2 a2 b2)
        · simp
      have ha : finSum v2 (fun a2 => if !S a2 then finSum w2 (fun b2 => if T2 b2 then C.M2 a2 b2 else 0) else 0) ≤
                finSum w2 (fun b2 => if T2 b2 then (P.P12 0 b2 : Int) else 0) := by
        have hle1 : finSum v2 (fun a2 => if !S a2 then finSum w2 (fun b2 => if T2 b2 then C.M2 a2 b2 else 0) else 0) ≤
                    finSum v2 (fun a2 => finSum w2 (fun b2 => if T2 b2 then C.M2 a2 b2 else 0)) := by
          apply finSum_le; intro a2
          cases S a2
          · exact Int.le_refl _
          · exact finSum_nonneg (fun b2 => by
              cases T2 b2 with
              | false => exact Int.le_refl 0
              | true => exact C.M2_nonneg a2 b2)
        rw [finSum_swap] at hle1
        have heq : finSum w2 (fun b2 => finSum v2 (fun a2 => if T2 b2 then C.M2 a2 b2 else 0)) =
                   finSum w2 (fun b2 => if T2 b2 then (P.P12 0 b2 : Int) else 0) := by
          apply finSum_congr; intro b2
          cases T2 b2
          · simp [finSum_zero]
          · simpa using C.marg12 b2
        omega
      have hb : finSum v2 (fun a2 => if !S a2 then finSum w2 (fun b2 => if !T2 b2 then C.M2 a2 b2 else 0) else 0) ≤
                finSum v2 (fun a2 => if !S a2 then finSum w2 (fun b2 => if !T2 b2 then (P.P22 a2 b2 : Int) else 0) else 0) := by
        apply finSum_le; intro a2
        cases S a2
        · apply finSum_le; intro b2
          cases T2 b2
          · exact C.M2_le a2 b2
          · exact Int.le_refl _
        · exact Int.le_refl _
      omega
    have hsum_q :
        finSum v2 (fun a2 => if S a2 then finSum w1 (fun b1 => C.M1 a2 b1) else 0) +
        finSum v2 (fun a2 => if !S a2 then finSum w2 (fun b2 => C.M2 a2 b2) else 0) = pA1 P := by
      have hc2 : finSum v2 (fun a2 => if !S a2 then finSum w2 (fun b2 => C.M2 a2 b2) else 0) =
                 finSum v2 (fun a2 => if !S a2 then finSum w1 (fun b1 => C.M1 a2 b1) else 0) := by
        apply finSum_congr; intro a2; cases S a2 <;> simp [C.couple a2]
      rw [hc2, ← finSum_split_bool v2 S (fun a2 => finSum w1 (fun b1 => C.M1 a2 b1))]
      rw [finSum_swap]
      unfold pA1
      exact finSum_congr C.marg11
    unfold chshExpr
    omega
  · intro hchsh
    rcases constructive_max_flow_min_cut (fourLayerNet P) with ⟨f, U, hf, hUs, hUt, hmax⟩
    have hall : ∀ S T1 T2, 0 ≤ chshExpr P S T1 T2 := by
      intro S T1 T2
      cases hpS : isProperBool S with
      | false => exact boundary_chsh_nonneg P S T1 T2 (fun h => not_isProper_of_bool_false hpS h.1)
      | true =>
        cases hpT1 : isProperBool T1 with
        | false => exact boundary_chsh_nonneg P S T1 T2 (fun h => not_isProper_of_bool_false hpT1 h.2.1)
        | true =>
          cases hpT2 : isProperBool T2 with
          | false => exact boundary_chsh_nonneg P S T1 T2 (fun h => not_isProper_of_bool_false hpT2 h.2.2)
          | true => exact hchsh S T1 T2 (isProper_of_bool hpS) (isProper_of_bool hpT1) (isProper_of_bool hpT2)
    have hcut_ge : pA1 P ≤ cutCap (fourLayerNet P) U := by
      rw [fourLayer_cutCap_eq_chsh P U hUs hUt]
      have := hall (fun a2 => !U (idxA2 a2)) (fun b1 => !U (idxB1 b1)) (fun b2 => U (idxB2 b2))
      omega
    have hval_le : flowVal (fourLayerNet P) f ≤ pA1 P := by
      let Us : Fin (fourLayerN v2 w1 w2) -> Bool := fun v => decide (v = idxS v2 w1 w2)
      have h1 : Us (idxS v2 w1 w2) = true := by simp [Us]
      have h2 : Us (idxT v2 w1 w2) = false := by
        have hne : idxT v2 w1 w2 ≠ idxS v2 w1 w2 := (fourLayerNet P).hst.symm
        simp [Us, hne]
      have hw := weak_duality (fourLayerNet P) f hf Us h1 h2
      rw [fourLayer_cutCap_eq_chsh P Us h1 h2] at hw
      have hUs_b1 : ∀ b1 : Fin w1, Us (idxB1 b1) = false := fun b1 => by
        simp only [Us, decide_eq_false_iff_not]; intro h; have := congrArg Fin.val h; simp [idxB1, idxS] at this
      have hUs_a2 : ∀ a2 : Fin v2, Us (idxA2 a2) = false := fun a2 => by
        simp only [Us, decide_eq_false_iff_not]; intro h; have := congrArg Fin.val h; simp [idxA2, idxS] at this
      have hUs_b2 : ∀ b2 : Fin w2, Us (idxB2 b2) = false := fun b2 => by
        simp only [Us, decide_eq_false_iff_not]; intro h; have := congrArg Fin.val h; simp [idxB2, idxS] at this
      have hch0 : chshExpr P (fun a2 => !Us (idxA2 a2)) (fun b1 => !Us (idxB1 b1)) (fun b2 => Us (idxB2 b2)) = 0 := by
        unfold chshExpr
        simp [hUs_b1, hUs_a2, hUs_b2, finSum_zero, pA1]
      omega
    have hval_eq : flowVal (fourLayerNet P) f = pA1 P := by omega
    have hflow_s_edges : ∀ b1 : Fin w1, f (idxS v2 w1 w2) (idxB1 b1) ≤ (P.P11 0 b1 : Int) := by
      intro b1
      have hle := hf.cap_le (idxS v2 w1 w2) (idxB1 b1)
      dsimp only [fourLayerNet] at hle
      rwa [cap_S_B1] at hle
    have hflow_s_sum : flowVal (fourLayerNet P) f = finSum w1 (fun b1 => f (idxS v2 w1 w2) (idxB1 b1)) := by
      unfold flowVal
      dsimp only [fourLayerNet]
      rw [finSum_fourLayer]
      have hss : f (idxS v2 w1 w2) (idxS v2 w1 w2) = 0 := skew_diag hf.skew _
      have hst : f (idxS v2 w1 w2) (idxT v2 w1 w2) = 0 :=
        fourLayer_flow_zero_of_no_edge P f hf _ _ (cap_S_T P) (cap_T_any P _)
      have hsa2 : finSum v2 (fun a2 => f (idxS v2 w1 w2) (idxA2 a2)) = 0 :=
        finSum_eq_zero (fun a2 =>
          fourLayer_flow_zero_of_no_edge P f hf _ _ (cap_S_A2 P a2) (cap_A2_zero P a2 _ (fun h => by dsimp only [idxS] at h; omega)))
      have hsb2 : finSum w2 (fun b2 => f (idxS v2 w1 w2) (idxB2 b2)) = 0 :=
        finSum_eq_zero (fun b2 =>
          fourLayer_flow_zero_of_no_edge P f hf _ _ (cap_S_B2 P b2) (cap_B2_zero P b2 _ (by dsimp only [idxS]; omega)))
      rw [hss, hst, hsa2, hsb2]; omega
    have hsat_s : ∀ b1 : Fin w1, f (idxS v2 w1 w2) (idxB1 b1) = (P.P11 0 b1 : Int) := by
      intro b1
      have hdiff_nn : ∀ b : Fin w1, 0 ≤ (P.P11 0 b : Int) - f (idxS v2 w1 w2) (idxB1 b) :=
        fun b => by have := hflow_s_edges b; omega
      have hle := finSum_single_le hdiff_nn b1
      rw [finSum_sub] at hle
      have hsum0 : finSum w1 (fun b => (P.P11 0 b : Int)) - finSum w1 (fun b => f (idxS v2 w1 w2) (idxB1 b)) = 0 := by
        unfold pA1 at hval_eq; omega
      have h1 := hflow_s_edges b1
      omega
    have hflow_t_edges : ∀ b2 : Fin w2, f (idxB2 b2) (idxT v2 w1 w2) ≤ (P.P12 0 b2 : Int) := by
      intro b2
      have hle := hf.cap_le (idxB2 b2) (idxT v2 w1 w2)
      dsimp only [fourLayerNet] at hle
      rwa [cap_B2_T] at hle
    have hflow_t_sum : flowVal (fourLayerNet P) f = finSum w2 (fun b2 => f (idxB2 b2) (idxT v2 w1 w2)) := by
      let Ut : Fin (fourLayerN v2 w1 w2) -> Bool := fun v => !decide (v = idxT v2 w1 w2)
      have h1 : Ut (idxS v2 w1 w2) = true := by
        have hne : idxS v2 w1 w2 ≠ idxT v2 w1 w2 := (fourLayerNet P).hst
        simp [Ut, hne]
      have h2 : Ut (idxT v2 w1 w2) = false := by simp [Ut]
      rw [flowVal_eq_cutFlow (fourLayerNet P) f hf Ut h1 h2]
      unfold cutFlow
      rw [finSum_fourLayer]
      have hinner_t : ∀ u : Fin (fourLayerN v2 w1 w2),
          finSum (fourLayerN v2 w1 w2) (fun v => if !Ut v then f u v else 0) = f u (idxT v2 w1 w2) := by
        intro u
        have hc : ∀ v, (if !Ut v then f u v else 0) = (if v = idxT v2 w1 w2 then f u (idxT v2 w1 w2) else 0) := by
          intro v; by_cases hv : v = idxT v2 w1 w2 <;> simp [Ut, hv]
        rw [finSum_congr hc, finSum_ite_eq]
      have hst : f (idxS v2 w1 w2) (idxT v2 w1 w2) = 0 :=
        fourLayer_flow_zero_of_no_edge P f hf _ _ (cap_S_T P) (cap_T_any P _)
      have hb1t : finSum w1 (fun b1 => if Ut (idxB1 b1) then
          finSum (fourLayerN v2 w1 w2) (fun v => if !Ut v then f (idxB1 b1) v else 0) else 0) = 0 :=
        finSum_eq_zero (fun b1 => by
          rw [hinner_t, fourLayer_flow_zero_of_no_edge P f hf _ _
            (cap_B1_zero P b1 _ (fun h => by dsimp only [idxT] at h; omega)) (cap_T_any P _)]
          simp)
      have ha2t : finSum v2 (fun a2 => if Ut (idxA2 a2) then
          finSum (fourLayerN v2 w1 w2) (fun v => if !Ut v then f (idxA2 a2) v else 0) else 0) = 0 :=
        finSum_eq_zero (fun a2 => by
          rw [hinner_t, fourLayer_flow_zero_of_no_edge P f hf _ _
            (cap_A2_zero P a2 _ (fun h => by dsimp only [idxT] at h; omega)) (cap_T_any P _)]
          simp)
      have hb2t : finSum w2 (fun b2 => if Ut (idxB2 b2) then
          finSum (fourLayerN v2 w1 w2) (fun v => if !Ut v then f (idxB2 b2) v else 0) else 0) =
          finSum w2 (fun b2 => f (idxB2 b2) (idxT v2 w1 w2)) := by
        apply finSum_congr; intro b2
        have hne : idxB2 b2 ≠ idxT v2 w1 w2 := fun h => by have := congrArg Fin.val h; simp [idxB2, idxT] at this; omega
        rw [hinner_t]
        simp [Ut, hne]
      rw [h1, h2, hinner_t, hst, hb1t, ha2t, hb2t]
      simp
    have hsat_t : ∀ b2 : Fin w2, f (idxB2 b2) (idxT v2 w1 w2) = (P.P12 0 b2 : Int) := by
      intro b2
      have hdiff_nn : ∀ b : Fin w2, 0 ≤ (P.P12 0 b : Int) - f (idxB2 b) (idxT v2 w1 w2) :=
        fun b => by have := hflow_t_edges b; omega
      have hle := finSum_single_le hdiff_nn b2
      rw [finSum_sub] at hle
      have hsum0 : finSum w2 (fun b => (P.P12 0 b : Int)) - finSum w2 (fun b => f (idxB2 b) (idxT v2 w1 w2)) = 0 := by
        have hp12 := P.nsA1 0
        unfold pA1 at hval_eq
        omega
      have h1 := hflow_t_edges b2
      omega
    refine ⟨{
      M1 := fun a2 b1 => f (idxB1 b1) (idxA2 a2)
      M2 := fun a2 b2 => f (idxA2 a2) (idxB2 b2)
      M1_nonneg := fun a2 b1 =>
        fourLayer_flow_nonneg_forward P f hf _ _ (cap_A2_zero P a2 _ (fun h => by dsimp only [idxB1] at h; omega))
      M1_le := fun a2 b1 => by
        have hle := hf.cap_le (idxB1 b1) (idxA2 a2)
        dsimp only [fourLayerNet] at hle
        rwa [cap_B1_A2] at hle
      M2_nonneg := fun a2 b2 =>
        fourLayer_flow_nonneg_forward P f hf _ _ (cap_B2_zero P b2 _ (by dsimp only [idxA2]; omega))
      M2_le := fun a2 b2 => by
        have hle := hf.cap_le (idxA2 a2) (idxB2 b2)
        dsimp only [fourLayerNet] at hle
        rwa [cap_A2_B2] at hle
      marg11 := fun b1 => by
        have hne_s : idxB1 b1 ≠ (fourLayerNet P).s := fun h => by have := congrArg Fin.val h; simp [fourLayerNet, idxB1, idxS] at this
        have hne_t : idxB1 b1 ≠ (fourLayerNet P).t := fun h => by have := congrArg Fin.val h; simp [fourLayerNet, idxB1, idxT] at this; omega
        have hcons := hf.cons (idxB1 b1) hne_s hne_t
        rw [finSum_fourLayer] at hcons
        have hz_b1 : finSum w1 (fun b1' => f (idxB1 b1) (idxB1 b1')) = 0 :=
          finSum_eq_zero (fun b1' =>
            fourLayer_flow_zero_of_no_edge P f hf _ _
              (cap_B1_zero P b1 _ (fun h => by dsimp only [idxB1] at h; omega))
              (cap_B1_zero P b1' _ (fun h => by dsimp only [idxB1] at h; omega)))
        have hz_b2 : finSum w2 (fun b2 => f (idxB1 b1) (idxB2 b2)) = 0 :=
          finSum_eq_zero (fun b2 =>
            fourLayer_flow_zero_of_no_edge P f hf _ _
              (cap_B1_zero P b1 _ (fun h => by dsimp only [idxB2] at h; omega))
              (cap_B2_zero P b2 _ (by dsimp only [idxB1]; omega)))
        have hz_t : f (idxB1 b1) (idxT v2 w1 w2) = 0 :=
          fourLayer_flow_zero_of_no_edge P f hf _ _
            (cap_B1_zero P b1 _ (fun h => by dsimp only [idxT] at h; omega)) (cap_T_any P _)
        have hskew_s := hf.skew (idxB1 b1) (idxS v2 w1 w2)
        have hss := hsat_s b1
        omega
      marg12 := fun b2 => by
        have hne_s : idxB2 b2 ≠ (fourLayerNet P).s := fun h => by have := congrArg Fin.val h; simp [fourLayerNet, idxB2, idxS] at this
        have hne_t : idxB2 b2 ≠ (fourLayerNet P).t := fun h => by have := congrArg Fin.val h; simp [fourLayerNet, idxB2, idxT] at this; omega
        have hcons := hf.cons (idxB2 b2) hne_s hne_t
        rw [finSum_fourLayer] at hcons
        have hz_s : f (idxB2 b2) (idxS v2 w1 w2) = 0 :=
          fourLayer_flow_zero_of_no_edge P f hf _ _
            (cap_B2_zero P b2 _ (by dsimp only [idxS]; omega)) (cap_S_B2 P b2)
        have hz_b1 : finSum w1 (fun b1 => f (idxB2 b2) (idxB1 b1)) = 0 :=
          finSum_eq_zero (fun b1 =>
            fourLayer_flow_zero_of_no_edge P f hf _ _
              (cap_B2_zero P b2 _ (by dsimp only [idxB1]; omega))
              (cap_B1_zero P b1 _ (fun h => by dsimp only [idxB2] at h; omega)))
        have hz_b2 : finSum w2 (fun b2' => f (idxB2 b2) (idxB2 b2')) = 0 :=
          finSum_eq_zero (fun b2' =>
            fourLayer_flow_zero_of_no_edge P f hf _ _
              (cap_B2_zero P b2 _ (by dsimp only [idxB2]; omega))
              (cap_B2_zero P b2' _ (by dsimp only [idxB2]; omega)))
        have hskew_a2 : finSum v2 (fun a2 => f (idxB2 b2) (idxA2 a2)) =
                        -finSum v2 (fun a2 => f (idxA2 a2) (idxB2 b2)) := by
          rw [← finSum_neg]; apply finSum_congr; intro a2; exact hf.skew _ _
        have hst := hsat_t b2
        omega
      couple := fun a2 => by
        have hne_s : idxA2 a2 ≠ (fourLayerNet P).s := fun h => by have := congrArg Fin.val h; simp [fourLayerNet, idxA2, idxS] at this
        have hne_t : idxA2 a2 ≠ (fourLayerNet P).t := fun h => by have := congrArg Fin.val h; simp [fourLayerNet, idxA2, idxT] at this; omega
        have hcons := hf.cons (idxA2 a2) hne_s hne_t
        rw [finSum_fourLayer] at hcons
        have hz_s : f (idxA2 a2) (idxS v2 w1 w2) = 0 :=
          fourLayer_flow_zero_of_no_edge P f hf _ _
            (cap_A2_zero P a2 _ (fun h => by dsimp only [idxS] at h; omega)) (cap_S_A2 P a2)
        have hz_a2 : finSum v2 (fun a2' => f (idxA2 a2) (idxA2 a2')) = 0 :=
          finSum_eq_zero (fun a2' =>
            fourLayer_flow_zero_of_no_edge P f hf _ _
              (cap_A2_zero P a2 _ (fun h => by dsimp only [idxA2] at h; omega))
              (cap_A2_zero P a2' _ (fun h => by dsimp only [idxA2] at h; omega)))
        have hz_t : f (idxA2 a2) (idxT v2 w1 w2) = 0 :=
          fourLayer_flow_zero_of_no_edge P f hf _ _
            (cap_A2_zero P a2 _ (fun h => by dsimp only [idxT] at h; omega)) (cap_T_any P _)
        have hskew_b1 : finSum w1 (fun b1 => f (idxA2 a2) (idxB1 b1)) =
                        -finSum w1 (fun b1 => f (idxB1 b1) (idxA2 a2)) := by
          rw [← finSum_neg]; apply finSum_congr; intro b1; exact hf.skew _ _
        omega
    }⟩

/-! ## Section 4: Universal Irredundancy Identity, Universal -1/2 Bound, 1D Helly, and 3-Polymatroid Barrier -/

/-- **Theorem L5 (Universal 12-Term CHSH Irredundancy Identity):** -/
theorem chsh_irredundancy_12term_identity (L u b v1 d1 v2 d2 : Int) :
    2 * L * (u + b + v1 + d1 + v2 + d2)
      - 3 * (u * v1 + u * d2 + b * d1 + b * v2)
      + (u * d1 + u * v2 + b * v1 + b * d2) =
    u * (L - v1) + u * (L - d2) + 2 * v1 * (L - u) + 2 * d2 * (L - u) +
    b * (L - d1) + b * (L - v2) + 2 * d1 * (L - b) + 2 * v2 * (L - b) +
    u * d1 + u * v2 + b * v1 + b * d2 := by
  have h1 : u * (L - v1) = u * L - u * v1 := Int.mul_sub u L v1
  have h2 : u * (L - d2) = u * L - u * d2 := Int.mul_sub u L d2
  have h3 : 2 * v1 * (L - u) = 2 * v1 * L - 2 * v1 * u := Int.mul_sub (2 * v1) L u
  have h4 : 2 * d2 * (L - u) = 2 * d2 * L - 2 * d2 * u := Int.mul_sub (2 * d2) L u
  have h5 : b * (L - d1) = b * L - b * d1 := Int.mul_sub b L d1
  have h6 : b * (L - v2) = b * L - b * v2 := Int.mul_sub b L v2
  have h7 : 2 * d1 * (L - b) = 2 * d1 * L - 2 * d1 * b := Int.mul_sub (2 * d1) L b
  have h8 : 2 * v2 * (L - b) = 2 * v2 * L - 2 * v2 * b := Int.mul_sub (2 * v2) L b
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  have hc1 : u * L = L * u := Int.mul_comm u L
  have hc2 : b * L = L * b := Int.mul_comm b L
  have hc3 : 2 * v1 * L = 2 * (L * v1) := by rw [Int.mul_assoc, Int.mul_comm v1 L]
  have hc4 : 2 * d2 * L = 2 * (L * d2) := by rw [Int.mul_assoc, Int.mul_comm d2 L]
  have hc5 : 2 * d1 * L = 2 * (L * d1) := by rw [Int.mul_assoc, Int.mul_comm d1 L]
  have hc6 : 2 * v2 * L = 2 * (L * v2) := by rw [Int.mul_assoc, Int.mul_comm v2 L]
  have hc7 : 2 * v1 * u = 2 * (u * v1) := by rw [Int.mul_assoc, Int.mul_comm v1 u]
  have hc8 : 2 * d2 * u = 2 * (u * d2) := by rw [Int.mul_assoc, Int.mul_comm d2 u]
  have hc9 : 2 * d1 * b = 2 * (b * d1) := by rw [Int.mul_assoc, Int.mul_comm d1 b]
  have hc10 : 2 * v2 * b = 2 * (b * v2) := by rw [Int.mul_assoc, Int.mul_comm v2 b]
  have ha1 : 2 * L * u = 2 * (L * u) := Int.mul_assoc 2 L u
  have ha2 : 2 * L * b = 2 * (L * b) := Int.mul_assoc 2 L b
  have ha3 : 2 * L * v1 = 2 * (L * v1) := Int.mul_assoc 2 L v1
  have ha4 : 2 * L * d1 = 2 * (L * d1) := Int.mul_assoc 2 L d1
  have ha5 : 2 * L * v2 = 2 * (L * v2) := Int.mul_assoc 2 L v2
  have ha6 : 2 * L * d2 = 2 * (L * d2) := Int.mul_assoc 2 L d2
  have hd : 2 * L * (u + b + v1 + d1 + v2 + d2) =
      2 * L * u + 2 * L * b + 2 * L * v1 + 2 * L * d1 + 2 * L * v2 + 2 * L * d2 := by
    simp only [Int.mul_add]
  have he : 3 * (u * v1 + u * d2 + b * d1 + b * v2) =
      3 * (u * v1) + 3 * (u * d2) + 3 * (b * d1) + 3 * (b * v2) := by
    simp only [Int.mul_add]
  rw [hd, he, ha1, ha2, ha3, ha4, ha5, ha6, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10]
  omega

/-- **Theorem L6 (Universal `-1/2` No-Signalling Lower Bound, All Dimensions `v2, w1, w2`):** -/
theorem chsh_universal_lower_bound {v2 w1 w2 : Nat} (P : NSBehavior v2 w1 w2)
    (S : Fin v2 -> Bool) (T1 : Fin w1 -> Bool) (T2 : Fin w2 -> Bool) :
    0 ≤ 2 * chshExpr P S T1 T2 + (P.D : Int) := by
  have hA : 0 ≤ chshExpr P S T1 T2 + pA1 P := by
    unfold chshExpr
    have h1 := finSum_bool_nonneg_1d T1 (fun b1 => P.P11 0 b1)
    have h2 := finSum_bool_nat_nonneg S (fun b1 => !T1 b1) P.P21
    have h3 := finSum_bool_nat_nonneg (fun a2 => !S a2) (fun b2 => !T2 b2) P.P22
    have h4 := finSum_bool_nonneg_1d T2 (fun b2 => P.P12 0 b2)
    omega
  have hB : chshExpr P S T1 T2 + ((P.D : Int) - pA1 P) =
      finSum w1 (fun b1 => if !T1 b1 then (P.P11 1 b1 : Int) else 0) +
      finSum v2 (fun a2 => if !S a2 then finSum w1 (fun b1 => if T1 b1 then (P.P21 a2 b1 : Int) else 0) else 0) +
      finSum v2 (fun a2 => if S a2 then finSum w2 (fun b2 => if T2 b2 then (P.P22 a2 b2 : Int) else 0) else 0) +
      finSum w2 (fun b2 => if !T2 b2 then (P.P12 1 b2 : Int) else 0) := by
    have hp11 : finSum w1 (fun b1 => if T1 b1 then (P.P11 0 b1 : Int) else 0) - pA1 P =
                -finSum w1 (fun b1 => if !T1 b1 then (P.P11 0 b1 : Int) else 0) := by
      have hs := finSum_split_bool w1 T1 (fun b1 => (P.P11 0 b1 : Int))
      unfold pA1; omega
    have hp12 : finSum w2 (fun b2 => if T2 b2 then (P.P12 0 b2 : Int) else 0) - pA1 P =
                -finSum w2 (fun b2 => if !T2 b2 then (P.P12 0 b2 : Int) else 0) := by
      have hs := finSum_split_bool w2 T2 (fun b2 => (P.P12 0 b2 : Int))
      have ha := P.nsA1 0
      unfold pA1; omega
    have hb1 : finSum v2 (fun a2 => if S a2 then finSum w1 (fun b1 => if !T1 b1 then (P.P21 a2 b1 : Int) else 0) else 0) +
               finSum v2 (fun a2 => if !S a2 then finSum w1 (fun b1 => if !T1 b1 then (P.P21 a2 b1 : Int) else 0) else 0) =
               finSum w1 (fun b1 => if !T1 b1 then (P.P11 0 b1 : Int) else 0) +
               finSum w1 (fun b1 => if !T1 b1 then (P.P11 1 b1 : Int) else 0) := by
      rw [← finSum_split_bool v2 S (fun a2 => finSum w1 (fun b1 => if !T1 b1 then (P.P21 a2 b1 : Int) else 0))]
      rw [finSum_swap, ← finSum_add]
      apply finSum_congr; intro b1
      cases T1 b1
      · simp only [Bool.not_false, ↓reduceIte]; rw [← P.nsB1 b1, finSum_two]
      · simp [finSum_zero]
    have hb2 : finSum v2 (fun a2 => if S a2 then finSum w2 (fun b2 => if !T2 b2 then (P.P22 a2 b2 : Int) else 0) else 0) +
               finSum v2 (fun a2 => if !S a2 then finSum w2 (fun b2 => if !T2 b2 then (P.P22 a2 b2 : Int) else 0) else 0) =
               finSum w2 (fun b2 => if !T2 b2 then (P.P12 0 b2 : Int) else 0) +
               finSum w2 (fun b2 => if !T2 b2 then (P.P12 1 b2 : Int) else 0) := by
      rw [← finSum_split_bool v2 S (fun a2 => finSum w2 (fun b2 => if !T2 b2 then (P.P22 a2 b2 : Int) else 0))]
      rw [finSum_swap, ← finSum_add]
      apply finSum_congr; intro b2
      cases T2 b2
      · simp only [Bool.not_false, ↓reduceIte]; rw [← P.nsB2 b2, finSum_two]
      · simp [finSum_zero]
    have hD_eq : (P.D : Int) =
        finSum v2 (fun a2 => if S a2 then finSum w2 (fun b2 => if T2 b2 then (P.P22 a2 b2 : Int) else 0) else 0) +
        finSum v2 (fun a2 => if S a2 then finSum w2 (fun b2 => if !T2 b2 then (P.P22 a2 b2 : Int) else 0) else 0) +
        finSum v2 (fun a2 => if !S a2 then finSum w1 (fun b1 => if T1 b1 then (P.P21 a2 b1 : Int) else 0) else 0) +
        finSum v2 (fun a2 => if !S a2 then finSum w1 (fun b1 => if !T1 b1 then (P.P21 a2 b1 : Int) else 0) else 0) := by
      have h1 : finSum v2 (fun a2 => if S a2 then finSum w2 (fun b2 => if T2 b2 then (P.P22 a2 b2 : Int) else 0) else 0) +
                finSum v2 (fun a2 => if S a2 then finSum w2 (fun b2 => if !T2 b2 then (P.P22 a2 b2 : Int) else 0) else 0) =
                finSum v2 (fun a2 => if S a2 then finSum w1 (fun b1 => (P.P21 a2 b1 : Int)) else 0) := by
        rw [← finSum_add]; apply finSum_congr; intro a2
        cases S a2
        · simp
        · simp only [↓reduceIte]; rw [P.nsA2 a2]; exact (finSum_split_bool w2 T2 (fun b2 => (P.P22 a2 b2 : Int))).symm
      have h2 : finSum v2 (fun a2 => if !S a2 then finSum w1 (fun b1 => if T1 b1 then (P.P21 a2 b1 : Int) else 0) else 0) +
                finSum v2 (fun a2 => if !S a2 then finSum w1 (fun b1 => if !T1 b1 then (P.P21 a2 b1 : Int) else 0) else 0) =
                finSum v2 (fun a2 => if !S a2 then finSum w1 (fun b1 => (P.P21 a2 b1 : Int)) else 0) := by
        rw [← finSum_add]; apply finSum_congr; intro a2
        cases S a2
        · simp only [Bool.not_false, ↓reduceIte]; exact (finSum_split_bool w1 T1 (fun b1 => (P.P21 a2 b1 : Int))).symm
        · simp
      have h3 := finSum_split_bool v2 S (fun a2 => finSum w1 (fun b1 => (P.P21 a2 b1 : Int)))
      have hnorm := P.norm21
      omega
    unfold chshExpr
    omega
  have hB_nn : 0 ≤ chshExpr P S T1 T2 + ((P.D : Int) - pA1 P) := by
    rw [hB]
    have h1 := finSum_bool_nonneg_1d (fun b1 => !T1 b1) (fun b1 => P.P11 1 b1)
    have h2 := finSum_bool_nat_nonneg (fun a2 => !S a2) T1 P.P21
    have h3 := finSum_bool_nat_nonneg S T2 P.P22
    have h4 := finSum_bool_nonneg_1d (fun b2 => !T2 b2) (fun b2 => P.P12 1 b2)
    omega
  omega

/-- **Theorem L7 (1D Helly Interval Theorem, grounding our Unified Proof of Pironio Theorem 1):** -/
theorem helly_1d_intervals {n : Nat} (hn : 0 < n) (L U : Fin n -> Int) :
    (∃ q : Int, ∀ i, L i ≤ q ∧ q ≤ U i) ↔ (∀ i j, L i ≤ U j) := by
  constructor
  · rintro ⟨q, hq⟩ i j
    have hi := (hq i).1
    have hj := (hq j).2
    omega
  · intro hpair
    have hmax : ∀ (m : Nat), 0 < m -> ∀ (A : Fin m -> Int),
        ∃ k : Fin m, ∀ i : Fin m, A i ≤ A k := by
      intro m hm A
      induction m with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero =>
          refine ⟨0, fun i => ?_⟩
          have : i = 0 := Fin.ext (by omega)
          subst this; exact Int.le_refl _
        | succ m' =>
          rcases ih (by omega) (fun i => A i.castSucc) with ⟨k, hk⟩
          by_cases hle : A k.castSucc ≤ A (Fin.last (m' + 1))
          · refine ⟨Fin.last (m' + 1), fun i => ?_⟩
            by_cases hi : i = Fin.last (m' + 1)
            · subst hi; exact Int.le_refl _
            · have hlt : i.val < m' + 1 := by
                have := i.isLt; have hne : i.val ≠ m' + 1 := fun hv => hi (Fin.ext hv); omega
              have h1 := hk ⟨i.val, hlt⟩
              have hc : (⟨i.val, hlt⟩ : Fin (m' + 1)).castSucc = i := Fin.ext rfl
              rw [hc] at h1; omega
          · refine ⟨k.castSucc, fun i => ?_⟩
            by_cases hi : i = Fin.last (m' + 1)
            · subst hi; omega
            · have hlt : i.val < m' + 1 := by
                have := i.isLt; have hne : i.val ≠ m' + 1 := fun hv => hi (Fin.ext hv); omega
              have h1 := hk ⟨i.val, hlt⟩
              have hc : (⟨i.val, hlt⟩ : Fin (m' + 1)).castSucc = i := Fin.ext rfl
              rw [hc] at h1; exact h1
    rcases hmax n hn L with ⟨k, hk⟩
    exact ⟨L k, fun i => ⟨hk i, hpair k i⟩⟩

/-- **Theorem L8 (All-n Three-Polymatroid Helly Barrier, n >= 3):** -/
theorem three_polymatroid_helly_barrier (n : Nat) (_hn : 3 ≤ n) :
    (∀ y1 y2 : Fin n, y1 ≠ y2 ->
      ∃ q : Fin n -> Int,
        (∀ a, 0 ≤ q a ∧ q a ≤ 1) ∧ finSum n q = 2 ∧ q y1 = 1 ∧ q y2 = 1) ∧
    (∀ y1 y2 y3 : Fin n, y1 ≠ y2 -> y1 ≠ y3 -> y2 ≠ y3 ->
      ¬∃ q : Fin n -> Int,
        (∀ a, 0 ≤ q a) ∧ finSum n q = 2 ∧ q y1 = 1 ∧ q y2 = 1 ∧ q y3 = 1) ∧
    ((2 : Int) + ((n : Int) - 1) - (n : Int) - ((n : Int) - 1) + 0 = -((n : Int) - 2)) := by
  refine ⟨?_, ?_, by omega⟩
  · intro y1 y2 hne
    refine ⟨fun a => (if a = y1 then 1 else 0) + (if a = y2 then 1 else 0), ?_, ?_, ?_, ?_⟩
    · intro a
      dsimp only
      split <;> split
      · exfalso; exact hne (by subst_vars; rfl)
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
    · rw [finSum_add, finSum_ite_eq, finSum_ite_eq]; omega
    · dsimp only
      split <;> first | omega | contradiction
    · dsimp only
      split
      · next h => exact absurd h hne.symm
      · split <;> first | omega | contradiction
  · intro y1 y2 y3 h12 h13 h23 ⟨q, hnn, hsum, hq1, hq2, hq3⟩
    have hle : finSum n (fun a => (if a = y1 then (1 : Int) else 0) +
                                  (if a = y2 then (1 : Int) else 0) +
                                  (if a = y3 then (1 : Int) else 0)) ≤ finSum n q := by
      apply finSum_le
      intro a
      have ha := hnn a
      split
      · next h1 =>
        subst h1
        split
        · next h2 => exact absurd h2 h12
        · omega
      · split
        · next h2 =>
          subst h2
          split
          · next h3 => exact absurd h3 h23
          · omega
        · split
          · next h3 => subst h3; omega
          · omega
    rw [finSum_add, finSum_add, finSum_ite_eq, finSum_ite_eq, finSum_ite_eq] at hle
    omega

/-! ## Section 5: Axiom Audit -/

#print axioms constructive_max_flow_min_cut
#print axioms localCoupling_complementary
#print axioms boundary_chsh_nonneg
#print axioms fourLayer_cutCap_eq_chsh
#print axioms pironio_conjecture2_all_dim
#print axioms chsh_irredundancy_12term_identity
#print axioms chsh_universal_lower_bound
#print axioms helly_1d_intervals
#print axioms three_polymatroid_helly_barrier

end AllChshPolytopes
