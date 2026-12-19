/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-3HQ0QT1F6Q9W3BGF/
  Paper: Refutation of Both Extreme-Point Conjectures of Hiai, Kosaki, Petz, and Ruskai for Completely Positive Monotone-Metric Maps and All-Order Extreme-Point Families of K+
  Source: papers/2026/12/3H/ARR-2026-3HQ0QT1F6Q9W3BGF/src/lean/HKPR.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  HKPR.lean — Pure Init-only Lean 4.36.0 formalization of the algebraic,
  rational-margin, and all-order cosine-polynomial core for the resolution
  of both extreme-point conjectures of Hiai, Kosaki, Petz, and Ruskai (2013).

  Zero Mathlib, zero sorry, zero admit, zero native_decide.
  Standard axioms <= {propext, Quot.sound}.
-/

namespace HKPR

/-! ## Section 1: Midpoint Decomposition and Rational Margin Inequalities -/

/-- Exact midpoint identity for affine perturbations x ± eps * (y - x). -/
theorem midpoint_identity (p q x y : Int) :
    ((q - p) * x + p * y) + ((q + p) * x - p * y) = 2 * q * x := by
  have h1 : (q - p) * x + (q + p) * x = 2 * q * x := by
    have : (q - p) * x + (q + p) * x = ((q - p) + (q + p)) * x := by
      rw [← Int.add_mul]
    rw [this]
    have h2 : (q - p) + (q + p) = 2 * q := by omega
    rw [h2]
  omega

/-- Universal Fourier nonnegativity margin for k_+ = (1 - eps) k + eps k_psi.
    With eps = pe / qe > 0 and c = pc / qc > 0, the condition eps <= c / (1 + c)
    is equivalent to pe * (qc + pc) <= qe * pc, which implies
    qe * pc - pe * (pc + qc) >= 0 (cleared-denominator form of 1 - eps*(1 + 1/c) >= 0). -/
theorem fourier_margin_kplus_nonneg
    (pe qe pc qc : Int)
    (h_bound : pe * (qc + pc) ≤ qe * pc) :
    0 ≤ qe * pc - pe * (pc + qc) := by
  have hcomm : pe * (pc + qc) = pe * (qc + pc) := by
    rw [Int.add_comm pc qc]
  omega

/-- Universal Fourier nonnegativity margin for k_- = (1 + eps) k - eps k_psi.
    Under eps <= c / (1 + c) and 0 < pe, 0 < pc, 0 < qc, we have
    qe * pc + pe * pc - pe * qc >= 0 (cleared-denominator form of 1 + eps - eps/c >= 0). -/
theorem fourier_margin_kminus_nonneg
    (pe qe pc qc : Int)
    (hpe : 0 ≤ pe) (hpc : 0 ≤ pc)
    (h_bound : pe * (qc + pc) ≤ qe * pc) :
    0 ≤ qe * pc + pe * pc - pe * qc := by
  have hmul : 0 ≤ pe * pc := Int.mul_nonneg hpe hpc
  have hexp : pe * (qc + pc) = pe * qc + pe * pc := Int.mul_add pe qc pc
  omega

/-- Universal Lowner measure nonnegativity margin for k_- = (1 + eps) k - eps k_psi.
    With C = pC / qC, c = pc / qc > 0, eps = pe / qe > 0, the condition
    eps <= c / (C - c) (cleared: pe * (pC * qc - qC * pc) <= qe * qC * pc)
    implies qe * qC * pc + pe * qC * pc - pe * pC * qc >= 0. -/
theorem lowner_margin_kminus_nonneg
    (pe qe pc qc pC qC : Int)
    (h_bound : pe * (pC * qc - qC * pc) ≤ qe * qC * pc) :
    0 ≤ qe * qC * pc + pe * qC * pc - pe * pC * qc := by
  have hexp : pe * (pC * qc - qC * pc) = pe * (pC * qc) - pe * (qC * pc) :=
    Int.mul_sub pe (pC * qc) (qC * pc)
  have h1 : pe * (pC * qc) = pe * pC * qc := by rw [Int.mul_assoc]
  have h2 : pe * (qC * pc) = pe * qC * pc := by rw [Int.mul_assoc]
  omega

/-- Strict positivity of 1 - eps whenever eps = pe / qe <= c / (1 + c) and 0 < c < 1. -/
theorem one_minus_eps_pos
    (pe qe pc qc : Int)
    (hpe : 0 < pe) (hpc : 0 < pc) (hqc : 0 < qc)
    (h_bound : pe * (qc + pc) ≤ qe * pc) :
    pe < qe := by
  have h1 : pe * qc > 0 := Int.mul_pos hpe hqc
  have hexp : pe * (qc + pc) = pe * qc + pe * pc := Int.mul_add pe qc pc
  have h2 : pe * pc < qe * pc := by omega
  -- Divide by pc > 0 via contradiction
  by_cases h : pe < qe
  · exact h
  · have hge : qe ≤ pe := by omega
    have hmul : qe * pc ≤ pe * pc := Int.mul_le_mul_of_nonneg_right hge (by omega)
    omega

/-! ## Section 2: Concrete Witness Certificates (Theorems 1.2 and 1.3) -/

/-- Theorem 1.2 (BKM witness, lambda = 4, eps = 1/3, C = 5/4):
    For every rational c = pc / qc >= 924 / 1000 (with qc > 0), the witness eps = 1/3
    satisfies both the Fourier margin (>= 3/10) and the Lowner margin (>= 4/5). -/
theorem bkm_witness_margins
    (pc qc : Int) (hqc : 0 < qc)
    (hc_lb : 924 * qc ≤ 1000 * pc) :
    -- Fourier bound: (1/3) * (1 + c) <= c  and margin 1 - (1/3)*(1 + 1/c) >= 3/10
    (1 * (qc + pc) ≤ 3 * pc) ∧
    (3 * (3 * pc) ≤ 10 * (3 * pc - (pc + qc))) ∧
    -- Lowner bound: (1/3) * (5/4 - c) <= c and margin 1 + 1/3 - (1/3)*(5/4)/c >= 4/5
    (1 * (5 * qc - 4 * pc) ≤ 3 * 4 * pc) ∧
    (4 * (12 * pc) ≤ 5 * (12 * pc + 4 * pc - 5 * qc)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- Theorem 1.3 (Dual Stolarsky witness, a = 1, eps = 1/3, C = 2):
    Exact rational cubic certificates:
      (27/4) * (32/27) = 8 = 2^3,  and  (20/19)^3 = 8000/6859. -/
theorem stolarsky_cubic_certificates :
    (27 * 32 = 4 * 27 * 8) ∧ (20 * 20 * 20 = 8000) ∧ (19 * 19 * 19 = 6859) :=
  ⟨rfl, rfl, rfl⟩

/-- Theorem 1.3 (Dual Stolarsky witness, a = 1, eps = 1/3, C = 2):
    For every rational c = pc / qc >= 19 / 20 (with qc > 0), the witness eps = 1/3
    satisfies the Fourier margin >= 6/19 and the Lowner margin >= 12/19. -/
theorem stolarsky_witness_margins
    (pc qc : Int)
    (hc_lb : 19 * qc ≤ 20 * pc) :
    -- Fourier margin: 1 - (1/3)*(1 + 1/c) >= 6/19
    (6 * (3 * pc) ≤ 19 * (3 * pc - (pc + qc))) ∧
    -- Lowner margin: 1 + 1/3 - (1/3)*(2/c) >= 12/19
    (12 * (3 * pc) ≤ 19 * (3 * pc + pc - 2 * qc)) := by
  constructor <;> omega

/-- Exact HKPR Theorem 6.2 match for D = 1:
    With s = sqrt(nu) > 0, w_0 = 1, w_1 = 2s / (1 + s^2), we have
    w_1 / (w_0 + w_1) = 2s / (1 + s)^2 (cleared-denominator identity). -/
theorem hkpr_thm62_exact_match (s : Int) :
    (2 * s) * ((1 + s) * (1 + s)) = ((1 + s * s) + 2 * s) * (2 * s) := by
  have h1 : (1 + s) * (1 + s) = (1 + s * s) + 2 * s := by
    have ha : (1 + s) * (1 + s) = 1 * (1 + s) + s * (1 + s) := Int.add_mul 1 s (1 + s)
    have hb : s * (1 + s) = s * 1 + s * s := Int.mul_add s 1 s
    omega
  rw [h1]
  exact Int.mul_comm (2 * s) ((1 + s * s) + 2 * s)

/-! ## Section 3: All-Order Cosine Polynomial Positivity (Theorem 1.5 Core) -/

/-- Vector addition of two Int lists of equal length (truncating to min length). -/
def listAdd : List Int → List Int → List Int
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x + y) :: listAdd xs ys

theorem listAdd_length (xs ys : List Int) (h : xs.length = ys.length) :
    (listAdd xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      exact congrArg Nat.succ (ih ys (Nat.succ.inj h))

/-- Pointwise positivity of listAdd when one summand is strictly positive
    and the other is nonnegative. -/
theorem listAdd_pos_of_pos_nonneg (xs ys : List Int)
    (hlen : xs.length = ys.length)
    (hxs : ∀ x ∈ xs, 0 < x)
    (hys : ∀ y ∈ ys, 0 ≤ y) :
    ∀ z ∈ listAdd xs ys, 0 < z := by
  induction xs generalizing ys with
  | nil =>
    intro z hz
    cases ys <;> cases hz
  | cons x xs ih =>
    cases ys with
    | nil => cases hlen
    | cons y ys =>
      intro z hz
      cases hz with
      | head =>
        have hx : 0 < x := hxs x List.mem_cons_self
        have hy : 0 ≤ y := hys y List.mem_cons_self
        omega
      | tail _ h =>
        exact ih ys (Nat.succ.inj hlen)
          (fun u hu => hxs u (List.mem_cons_of_mem _ hu))
          (fun v hv => hys v (List.mem_cons_of_mem _ hv)) z h

/-- Pointwise nonnegativity of listAdd when both summands are nonnegative. -/
theorem listAdd_nonneg (xs ys : List Int)
    (hlen : xs.length = ys.length)
    (hxs : ∀ x ∈ xs, 0 ≤ x)
    (hys : ∀ y ∈ ys, 0 ≤ y) :
    ∀ z ∈ listAdd xs ys, 0 ≤ z := by
  induction xs generalizing ys with
  | nil =>
    intro z hz
    cases ys <;> simp [listAdd] at hz
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      intro z hz
      simp [listAdd] at hz
      cases hz with
      | inl h =>
        subst h
        have hx : 0 ≤ x := hxs x (by simp)
        have hy : 0 ≤ y := hys y (by simp)
        omega
      | inr h =>
        apply ih ys (by simp at hlen; exact hlen)
        · intro u hu; exact hxs u (by simp [hu])
        · intro v hv; exact hys v (by simp [hv])
        · exact h

/-- Exact coefficient list of 2 * (sum_{n=0}^p a_n cos(n theta)) * (b0 + b1 cos theta).
    By the identity 2 cos(n theta) cos(theta) = cos((n-1)theta) + cos((n+1)theta) for n >= 1
    and 2 cos(0) cos(theta) = 2 cos(theta):
      - term0 (from 2*b0):  [2*b0*a_0, 2*b0*a_1, ..., 2*b0*a_p, 0]
      - termUp (from n -> n+1): [0, 2*b1*a_0, b1*a_1, ..., b1*a_p]
      - termDown (from n -> n-1 for n >= 1): [b1*a_1, b1*a_2, ..., b1*a_p, 0, 0]
    All three lists have length a.length + 1 when a is nonempty. -/
def mulLinearCos2 (a : List Int) (b0 b1 : Int) : List Int :=
  match a with
  | [] => []
  | a0 :: rest =>
    let term0    := (a0 :: rest).map (fun x => 2 * b0 * x) ++ [0]
    let termUp   := 0 :: (2 * b1 * a0) :: rest.map (fun x => b1 * x)
    let termDown := rest.map (fun x => b1 * x) ++ [0, 0]
    listAdd (listAdd term0 termUp) termDown

theorem mulLinearCos2_length (a : List Int) (ha : a ≠ []) (b0 b1 : Int) :
    (mulLinearCos2 a b0 b1).length = a.length + 1 := by
  cases a with
  | nil => exact absurd rfl ha
  | cons a0 rest =>
    dsimp only [mulLinearCos2]
    have hlen1 : ((a0 :: rest).map (fun x => 2 * b0 * x) ++ [0]).length =
        (0 :: (2 * b1 * a0) :: rest.map (fun x => b1 * x)).length := by
      simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
    have hlen2 : (listAdd ((a0 :: rest).map (fun x => 2 * b0 * x) ++ [0])
        (0 :: (2 * b1 * a0) :: rest.map (fun x => b1 * x))).length =
        (rest.map (fun x => b1 * x) ++ [0, 0]).length := by
      rw [listAdd_length _ _ hlen1]
      simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
    rw [listAdd_length _ _ hlen2, listAdd_length _ _ hlen1]
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]

/-- Helper: adding a list whose entries are > 0 except possibly the last entry (= 0)
    to a list whose entries are >= 0 and whose last entry is > 0 gives ALL entries > 0! -/
private theorem listAdd_all_pos_boundary (xs ys : List Int) (lastX lastY : Int)
    (hlen : xs.length = ys.length)
    (hxs : ∀ x ∈ xs, 0 < x)
    (hys : ∀ y ∈ ys, 0 ≤ y)
    (hlast : 0 < lastX + lastY) :
    ∀ z ∈ listAdd (xs ++ [lastX]) (ys ++ [lastY]), 0 < z := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil =>
      intro z hz
      cases hz with
      | head => exact hlast
      | tail _ h => cases h
    | cons _ _ => cases hlen
  | cons x xs ih =>
    cases ys with
    | nil => cases hlen
    | cons y ys =>
      intro z hz
      cases hz with
      | head =>
        have hx : 0 < x := hxs x List.mem_cons_self
        have hy : 0 ≤ y := hys y List.mem_cons_self
        omega
      | tail _ h =>
        exact ih ys (Nat.succ.inj hlen)
          (fun u hu => hxs u (List.mem_cons_of_mem _ hu))
          (fun v hv => hys v (List.mem_cons_of_mem _ hv)) z h

/-- Helper: splitting a nonempty list as init ++ [last]. -/
private theorem list_nonempty_snoc (l : List Int) (hl : l ≠ []) :
    ∃ init last, l = init ++ [last] := by
  induction l with
  | nil => exact absurd rfl hl
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨[], x, rfl⟩
    | cons y ys =>
      obtain ⟨init, last, h⟩ := ih (fun hc => by cases hc)
      exact ⟨x :: init, last, congrArg (List.cons x) h⟩

/-- MASTER POSITIVITY PRESERVATION THEOREM (Theorem 1.5 core):
    Multiplying any cosine polynomial with strictly positive coefficients
    by (b0 + b1 cos theta) with b0 > 0, b1 > 0 yields a cosine polynomial
    whose EVERY coefficient (from degree 0 through degree p + 1) is STRICTLY POSITIVE. -/
theorem mulLinearCos2_all_pos (a : List Int) (ha : a ≠ []) (b0 b1 : Int)
    (hb0 : 0 < b0) (hb1 : 0 < b1)
    (hpos : ∀ x ∈ a, 0 < x) :
    ∀ y ∈ mulLinearCos2 a b0 b1, 0 < y := by
  cases a with
  | nil => contradiction
  | cons a0 rest =>
    simp only [mulLinearCos2]
    let t0 := (a0 :: rest).map (fun x => 2 * b0 * x) ++ [0]
    let tUp := 0 :: (2 * b1 * a0) :: rest.map (fun x => b1 * x)
    let tDown := rest.map (fun x => b1 * x) ++ [0, 0]
    -- First show every entry of listAdd t0 tUp is strictly positive!
    have h_t0_up_pos : ∀ z ∈ listAdd t0 tUp, 0 < z := by
      -- Split tUp as initUp ++ [lastUp]
      have h_tUp_ne : tUp ≠ [] := List.cons_ne_nil _ _
      obtain ⟨initUp, lastUp, h_tUp_eq⟩ := list_nonempty_snoc tUp h_tUp_ne
      have h_lastUp_pos : 0 < lastUp := by
        have h_snoc_last : ∀ (l : List Int) (x : Int), (l ++ [x]).getLast? = some x := by
          intro l x; induction l with
          | nil => rfl
          | cons _ t ih => cases t with | nil => rfl | cons _ _ => exact ih
        have hgl := congrArg List.getLast? h_tUp_eq
        rw [h_snoc_last initUp lastUp] at hgl
        cases rest with
        | nil =>
          simp only [tUp, List.map_nil, List.getLast?_cons_cons, List.getLast?_singleton,
            Option.some.injEq] at hgl
          subst hgl
          have ha0 : 0 < a0 := hpos a0 List.mem_cons_self
          exact Int.mul_pos (Int.mul_pos (by omega : (0 : Int) < 2) hb1) ha0
        | cons r rs =>
          simp only [tUp, List.map_cons, List.getLast?_cons_cons] at hgl
          have hmem_last : lastUp ∈ (b1 * r :: rs.map (fun x => b1 * x)) :=
            List.mem_of_getLast? hgl
          have hmem_map : lastUp ∈ (r :: rs).map (fun x => b1 * x) := hmem_last
          rw [List.mem_map] at hmem_map
          obtain ⟨u, hu_mem, hu_eq⟩ := hmem_map
          subst hu_eq
          have hu_pos : 0 < u := hpos u (List.mem_cons_of_mem _ hu_mem)
          exact Int.mul_pos hb1 hu_pos
      have h_initUp_nonneg : ∀ y ∈ initUp, 0 ≤ y := by
        intro y hy
        have hmem : y ∈ tUp := by rw [h_tUp_eq]; exact List.mem_append_left _ hy
        simp only [tUp, List.mem_cons, List.mem_map] at hmem
        rcases hmem with rfl | rfl | ⟨u, hu, rfl⟩
        · omega
        · have ha0 : 0 < a0 := hpos a0 List.mem_cons_self
          have h1 : 0 < 2 * b1 * a0 := Int.mul_pos (Int.mul_pos (by omega : (0 : Int) < 2) hb1) ha0
          omega
        · have hu_pos : 0 < u := hpos u (List.mem_cons_of_mem _ hu)
          have h1 : 0 < b1 * u := Int.mul_pos hb1 hu_pos
          omega
      have h_t0_head_pos : ∀ x ∈ (a0 :: rest).map (fun x => 2 * b0 * x), 0 < x := by
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨u, hu, rfl⟩ := hx
        have hu_pos : 0 < u := hpos u hu
        exact Int.mul_pos (Int.mul_pos (by omega : (0 : Int) < 2) hb0) hu_pos
      have hlen_init : ((a0 :: rest).map (fun x => 2 * b0 * x)).length = initUp.length := by
        have h1 : tUp.length = initUp.length + 1 := by
          rw [h_tUp_eq, List.length_append, List.length_cons, List.length_nil]
        have h2 : tUp.length = rest.length + 2 := by
          simp only [tUp, List.length_cons, List.length_map]
        simp only [List.length_map, List.length_cons]
        omega
      rw [h_tUp_eq]
      exact listAdd_all_pos_boundary
        ((a0 :: rest).map (fun x => 2 * b0 * x)) initUp 0 lastUp
        hlen_init h_t0_head_pos h_initUp_nonneg (by omega)
    -- Now add tDown (which is everywhere >= 0) to listAdd t0 tUp!
    have h_tDown_nonneg : ∀ y ∈ tDown, 0 ≤ y := by
      intro y hy
      simp only [tDown, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with ⟨u, hu, rfl⟩ | rfl | rfl
      · have hu_pos : 0 < u := hpos u (List.mem_cons_of_mem _ hu)
        have := Int.mul_pos hb1 hu_pos
        omega
      · omega
      · omega
    have hlen1 : t0.length = tUp.length := by
      simp only [t0, tUp, List.length_append, List.length_map, List.length_cons, List.length_nil]
    have hlen2 : (listAdd t0 tUp).length = tDown.length := by
      rw [listAdd_length t0 tUp hlen1]
      simp only [t0, tDown, List.length_append, List.length_map, List.length_cons, List.length_nil]
    exact listAdd_pos_of_pos_nonneg (listAdd t0 tUp) tDown hlen2 h_t0_up_pos h_tDown_nonneg

/-- Iterated product of linear cosine factors starting from a_0 = [1]. -/
def cosineProduct : List (Int × Int) → List Int
  | [] => [1]
  | (b0, b1) :: fs => mulLinearCos2 (cosineProduct fs) b0 b1

theorem cosineProduct_length (fs : List (Int × Int)) :
    (cosineProduct fs).length = fs.length + 1 := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rcases f with ⟨b0, b1⟩
    dsimp only [cosineProduct]
    have hne : cosineProduct fs ≠ [] := by
      intro h; rw [h] at ih; cases ih
    rw [mulLinearCos2_length _ hne, ih, List.length_cons]

/-- ALL-ORDER COSINE PRODUCT POSITIVITY (Theorem 1.5):
    For EVERY finite list of linear factors (b0 + b1 cos theta) with b0 > 0, b1 > 0,
    the resulting degree-D cosine polynomial has ALL D + 1 coefficients strictly positive. -/
theorem cosineProduct_all_pos (fs : List (Int × Int))
    (hfs : ∀ f ∈ fs, 0 < f.1 ∧ 0 < f.2) :
    ∀ c ∈ cosineProduct fs, 0 < c := by
  induction fs with
  | nil =>
    intro c hc
    cases hc with
    | head => omega
    | tail _ h => cases h
  | cons f fs ih =>
    rcases f with ⟨b0, b1⟩
    dsimp only [cosineProduct]
    have hne : cosineProduct fs ≠ [] := by
      have hlen := cosineProduct_length fs
      intro h; rw [h] at hlen; cases hlen
    have hf : 0 < b0 ∧ 0 < b1 := hfs (b0, b1) List.mem_cons_self
    apply mulLinearCos2_all_pos (cosineProduct fs) hne b0 b1 hf.1 hf.2
    exact ih (fun g hg => hfs g (List.mem_cons_of_mem _ hg))

/-- Concrete binomial family P_D(theta) = (1 + cos theta)^D has ALL D + 1 cosine
    coefficients strictly positive for EVERY D : Nat. -/
def binomialFactors : Nat → List (Int × Int)
  | 0 => []
  | D + 1 => (1, 1) :: binomialFactors D

private theorem binomialFactors_length (D : Nat) : (binomialFactors D).length = D := by
  induction D with
  | zero => rfl
  | succ D ih => exact congrArg Nat.succ ih

private theorem binomialFactors_pos (D : Nat) :
    ∀ f ∈ binomialFactors D, 0 < f.1 ∧ 0 < f.2 := by
  induction D with
  | zero => intro f hf; cases hf
  | succ D ih =>
    intro f hf
    cases hf with
    | head => exact ⟨by omega, by omega⟩
    | tail _ h => exact ih f h

theorem binomial_all_pos (D : Nat) :
    (cosineProduct (binomialFactors D)).length = D + 1 ∧
    ∀ c ∈ cosineProduct (binomialFactors D), 0 < c :=
  ⟨by rw [cosineProduct_length, binomialFactors_length],
   cosineProduct_all_pos (binomialFactors D) (binomialFactors_pos D)⟩

/-! ## Section 4: Finite-Support Normalization Uniqueness (Extremality Core) -/

/-- Sum of an Int list. -/
def listSum : List Int → Int
  | [] => 0
  | x :: xs => x + listSum xs

theorem listSum_map_mul (k : Int) (xs : List Int) :
    listSum (xs.map (fun x => k * x)) = k * listSum xs := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp [listSum, ih, Int.mul_add]

/-- Final normalization-to-uniqueness step of Theorem 1.5:
    If p_plus = (r / q) * p componentwise (cleared: q * pPlus_i = r * p_i),
    with q > 0 and equal positive total mass listSum pPlus = listSum p = S > 0,
    then r = q and hence pPlus = p! -/
theorem extremality_scalar_uniqueness
    (p pPlus : List Int) (r q : Int)
    (hq : 0 < q)
    (hS : 0 < listSum p)
    (hsum : listSum pPlus = listSum p)
    (hscale : pPlus.map (fun x => q * x) = p.map (fun x => r * x)) :
    r = q ∧ pPlus = p := by
  have hrq : r = q := by
    have h1 := congrArg listSum hscale
    rw [listSum_map_mul, listSum_map_mul, hsum] at h1
    -- q * S = r * S with S > 0 => r = q
    by_cases heq : r = q
    · exact heq
    · rcases Int.lt_or_gt_of_ne heq with hlt | hgt
      · have : r * listSum p < q * listSum p := Int.mul_lt_mul_of_pos_right hlt hS
        omega
      · have : q * listSum p < r * listSum p := Int.mul_lt_mul_of_pos_right hgt hS
        omega
  refine ⟨hrq, ?_⟩
  subst hrq
  -- Now pPlus.map (r * ·) = p.map (r * ·) with r > 0 => pPlus = p
  have hinj : ∀ (a b : Int), r * a = r * b → a = b := by
    intro a b hab
    by_cases h : a = b
    · exact h
    · rcases Int.lt_or_gt_of_ne h with hlt | hgt
      · have := Int.mul_lt_mul_of_pos_left hlt hq
        omega
      · have := Int.mul_lt_mul_of_pos_left hgt hq
        omega
  clear hsum hS
  induction pPlus generalizing p with
  | nil =>
    cases p with
    | nil => rfl
    | cons _ _ => simp at hscale
  | cons x xs ih =>
    cases p with
    | nil => simp at hscale
    | cons y ys =>
      simp at hscale
      have hxy : x = y := hinj x y hscale.1
      have hxs : xs = ys := ih ys hscale.2
      rw [hxy, hxs]


/-- Exact rational intermediate identities for Sections 3 and 4:
      4/3 - (5/12)*(1000/924) = 2446/2772 = 1223/1386 > 4/5,
      1 - (1/3)*(1 + 1000/924) = 212/693 > 3/10,
      (33/20)/(3/5) = 11/4 < 8. -/
theorem paper_rational_identities :
    (4 * 924 * 4 - 5 * 1000 = 2446 * 4) ∧
    (2446 = 1223 * 2) ∧ (2772 = 1386 * 2) ∧ (1223 * 5 > 4 * 1386) ∧
    (924 * 3 - (924 + 1000) = 212 * 4) ∧ (212 * 10 > 3 * 693) ∧
    (33 * 5 = 11 * 15) ∧ (20 * 3 = 4 * 15) ∧ (11 < 4 * 8) :=
  ⟨rfl, rfl, rfl, by decide, rfl, by decide, rfl, rfl, by decide⟩

end HKPR
