/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-2AAEGRP6C58VDSYB/
  Paper: The Exact Kazhdan-Lusztig R-Polynomial Stokes Matrix of Beta-Deformed HCIZ Integrals and Proof of Morikawa's Conjecture
  Source: papers/2026/12/2A/ARR-2026-2AAEGRP6C58VDSYB/src/lean/HeckeAlgebra.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

namespace HCIZStokes

/-!
  Universal algebraic theorems for the Dunkl-Euler connection,
  Bruhat-action monotonicity, Iwahori-Hecke intertwining uniqueness,
  and Kazhdan-Lusztig R-polynomial recurrence (pure Init, zero Mathlib).
-/

-- ============================================================
-- 1. Universal Bruhat-action swap identity & monotonicity
-- ============================================================

def dotAction (x y : Nat → Int) (σ : Nat → Nat) : Nat → Int
  | 0 => 0
  | k + 1 => dotAction x y σ k + x k * y (σ k)

def swapAt (σ : Nat → Nat) (a b : Nat) (k : Nat) : Nat :=
  if k = a then σ b else if k = b then σ a else σ k

private theorem swapAt_self_left (σ : Nat → Nat) (a b : Nat) :
    swapAt σ a b a = σ b := by
  simp [swapAt]

private theorem swapAt_self_right (σ : Nat → Nat) (a b : Nat) (hab : a ≠ b) :
    swapAt σ a b b = σ a := by
  have hba : b ≠ a := Ne.symm hab
  simp [swapAt, hba]

private theorem swapAt_other (σ : Nat → Nat) (a b k : Nat) (ha : k ≠ a) (hb : k ≠ b) :
    swapAt σ a b k = σ k := by
  simp [swapAt, ha, hb]

private theorem dotAction_congr_before (x y : Nat → Int) (σ : Nat → Nat) (a b n : Nat)
    (ha : n ≤ a) (hb : n ≤ b) :
    dotAction x y (swapAt σ a b) n = dotAction x y σ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [dotAction]
    rw [swapAt_other σ a b k (by omega) (by omega)]
    rw [ih (by omega) (by omega)]

private theorem dotAction_mid_diff (x y : Nat → Int) (σ : Nat → Nat) (a b t : Nat)
    (hat : a < t) (htb : t ≤ b) :
    dotAction x y σ t - dotAction x y (swapAt σ a b) t =
      x a * (y (σ a) - y (σ b)) := by
  induction t with
  | zero => omega
  | succ k ih =>
    by_cases hka : k = a
    · subst hka
      simp only [dotAction]
      rw [swapAt_self_left σ k b]
      rw [dotAction_congr_before x y σ k b k (by omega) (by omega)]
      rw [Int.mul_sub]
      omega
    · simp only [dotAction]
      rw [swapAt_other σ a b k hka (by omega)]
      have h := ih (by omega) (by omega)
      omega

theorem dotAction_sub_swap (x y : Nat → Int) (σ : Nat → Nat) (a b n : Nat)
    (hab : a < b) (hbn : b < n) :
    dotAction x y σ n - dotAction x y (swapAt σ a b) n =
      (x b - x a) * (y (σ b) - y (σ a)) := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hkb : k = b
    · subst hkb
      have hmid := dotAction_mid_diff x y σ a k k hab (Nat.le_refl k)
      simp only [dotAction]
      rw [swapAt_self_right σ a k (by omega)]
      have h1 : (x k - x a) * (y (σ k) - y (σ a)) =
          x k * y (σ k) - x k * y (σ a) - (x a * y (σ k) - x a * y (σ a)) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have h2 : x a * (y (σ a) - y (σ k)) = x a * y (σ a) - x a * y (σ k) := by
        rw [Int.mul_sub]
      omega
    · simp only [dotAction]
      rw [swapAt_other σ a b k (by omega) hkb]
      have h := ih (by omega)
      omega

theorem bruhat_step_strict_gt (x y : Nat → Int) (σ : Nat → Nat) (a b n : Nat)
    (hab : a < b) (hbn : b < n)
    (hx : x a < x b) (hy : y (σ a) < y (σ b)) :
    dotAction x y (swapAt σ a b) n < dotAction x y σ n := by
  have hdiff := dotAction_sub_swap x y σ a b n hab hbn
  have hpos : 0 < (x b - x a) * (y (σ b) - y (σ a)) :=
    Int.mul_pos (by omega) (by omega)
  omega

theorem transposition_no_collision (x y : Nat → Int) (σ : Nat → Nat) (a b n : Nat)
    (hab : a < b) (hbn : b < n) (hσa : σ a < n) (hσb : σ b < n)
    (hx : ∀ i j, i < j → j < n → x i < x j)
    (hy : ∀ i j, i < j → j < n → y i < y j)
    (hneq : σ a ≠ σ b) :
    dotAction x y σ n ≠ dotAction x y (swapAt σ a b) n := by
  have hxa : x a < x b := hx a b hab hbn
  cases Nat.lt_or_gt_of_ne hneq with
  | inl hlt =>
    have hgt := bruhat_step_strict_gt x y σ a b n hab hbn hxa (hy _ _ hlt hσb)
    omega
  | inr hgt =>
    have hdiff := dotAction_sub_swap x y σ a b n hab hbn
    have hya : 0 < y (σ a) - y (σ b) := by
      have := hy (σ b) (σ a) hgt hσa
      omega
    have hpos : 0 < (x b - x a) * (y (σ a) - y (σ b)) :=
      Int.mul_pos (by omega) hya
    have hneg : (x b - x a) * (y (σ b) - y (σ a)) = -((x b - x a) * (y (σ a) - y (σ b))) := by
      rw [← Int.mul_neg]
      congr 1
      omega
    omega

/-- Transitive closure of strict Bruhat steps implies strict action decrease. -/
inductive BruhatStep (n : Nat) : (Nat → Nat) → (Nat → Nat) → Prop
  | swap (σ : Nat → Nat) (a b : Nat) (hab : a < b) (hbn : b < n) (hσ : σ a < σ b) :
      BruhatStep n σ (swapAt σ a b)

inductive BruhatLt (n : Nat) : (Nat → Nat) → (Nat → Nat) → Prop
  | step {σ ρ} : BruhatStep n σ ρ → BruhatLt n σ ρ
  | trans {σ μ ρ} : BruhatStep n σ μ → BruhatLt n μ ρ → BruhatLt n σ ρ

theorem bruhat_lt_implies_action_gt (x y : Nat → Int) (n : Nat)
    (hx : ∀ i j, i < j → j < n → x i < x j)
    (hy : ∀ i j, i < j → y i < y j)
    {σ ρ : Nat → Nat} (h : BruhatLt n σ ρ) :
    dotAction x y ρ n < dotAction x y σ n := by
  induction h with
  | step hs =>
    cases hs with
    | swap a b hab hbn hσ =>
      exact bruhat_step_strict_gt x y _ a b n hab hbn (hx a b hab hbn) (hy _ _ hσ)
  | trans hs _ ih =>
    cases hs with
    | swap a b hab hbn hσ =>
      have h1 := bruhat_step_strict_gt x y _ a b n hab hbn (hx a b hab hbn) (hy _ _ hσ)
      omega

theorem no_collision_if_bruhat_lt (x y : Nat → Int) (n : Nat)
    (hx : ∀ i j, i < j → j < n → x i < x j)
    (hy : ∀ i j, i < j → y i < y j)
    {σ ρ : Nat → Nat} (h : BruhatLt n σ ρ) :
    dotAction x y σ n ≠ dotAction x y ρ n := by
  have := bruhat_lt_implies_action_gt x y n hx hy h
  omega

/-- No non-minimal Bruhat descendant can precede all intermediate elements on the ray. -/
theorem bruhat_chain_separates (x y : Nat → Int) (n : Nat)
    (hx : ∀ i j, i < j → j < n → x i < x j)
    (hy : ∀ i j, i < j → y i < y j)
    {σ μ ρ : Nat → Nat} (h1 : BruhatLt n σ μ) (h2 : BruhatLt n μ ρ) :
    dotAction x y σ n - dotAction x y μ n < dotAction x y σ n - dotAction x y ρ n ∧
    0 < dotAction x y σ n - dotAction x y μ n := by
  have ha := bruhat_lt_implies_action_gt x y n hx hy h1
  have hb := bruhat_lt_implies_action_gt x y n hx hy h2
  exact ⟨by omega, by omega⟩

-- ============================================================
-- 2. Universal Zero-Curvature Pointwise Identities (cleared denominators)
-- ============================================================

/-- Cleared-denominator identity for [S, C_i] + [T, Y^(i)] = 0 on pair (σ, σ τ_{ij}). -/
theorem zero_curv_SC_plus_TY (x y : Nat → Int) (σ : Nat → Nat) (i j n : Nat)
    (hij : i < j) (hjn : j < n) :
    (dotAction x y σ n - dotAction x y (swapAt σ i j) n) +
      (x i - x j) * (y (swapAt σ i j i) - y (σ i)) = 0 := by
  have hdiff := dotAction_sub_swap x y σ i j n hij hjn
  rw [swapAt_self_left σ i j, hdiff]
  have hneg : (x i - x j) = -(x j - x i) := by omega
  rw [hneg, Int.neg_mul]
  omega

/-- Cleared-denominator identity for formal leading term w_{i,0} = [H_1, Y^(i)] - k C_i = 0. -/
theorem formal_w0_entry_zero (x y : Nat → Int) (σ : Nat → Nat) (i j n : Nat)
    (hij : i < j) (hjn : j < n) :
    (x i - x j) * (y (σ i) - y (swapAt σ i j i)) -
      (dotAction x y σ n - dotAction x y (swapAt σ i j) n) = 0 := by
  have hdiff := dotAction_sub_swap x y σ i j n hij hjn
  rw [swapAt_self_left σ i j, hdiff]
  have hx : x i - x j = -(x j - x i) := by omega
  have hy : y (σ i) - y (σ j) = -(y (σ j) - y (σ i)) := by omega
  rw [hx, hy, Int.neg_mul_neg]
  omega

/-- Cleared-denominator Arnold / partial-fraction identity underlying [C_i, C_j] = 0. -/
theorem arnold_partial_fraction_identity (xi xj xa : Int) :
    (xi - xj) + (xj - xa) + (xa - xi) = 0 := by
  omega

-- ============================================================
-- 3. Universal Intertwining Uniqueness Induction (Theorem 4)
-- ============================================================

/-- Abstract proof of X = T_{w0} from intertwining X (T_j v) = T_{opp j} (X v)
    and base agreement X e_id = T_{w0} e_id. -/
theorem intertwining_uniqueness {V : Type} (G : Nat)
    (len : V → Nat)
    (X Tw0 : V → V)
    (T : Nat → V → V)
    (opp : Nat → Nat)
    (e0 : V)
    (h_base : X e0 = Tw0 e0)
    (h_inter : ∀ j v, j < G → X (T j v) = T (opp j) (X v))
    (h_w0_comm : ∀ j v, j < G → T (opp j) (Tw0 v) = Tw0 (T j v))
    (h_step : ∀ v, 0 < len v → ∃ j u, j < G ∧ len u < len v ∧ T j u = v)
    (h_zero : ∀ v, len v = 0 → v = e0) :
    ∀ v, X v = Tw0 v := by
  intro v
  have haux : ∀ m w, len w ≤ m → X w = Tw0 w := by
    intro m
    induction m with
    | zero =>
      intro w hw
      have h0 : len w = 0 := by omega
      rw [h_zero w h0]
      exact h_base
    | succ m ih =>
      intro w hw
      by_cases h0 : len w = 0
      · rw [h_zero w h0]
        exact h_base
      · have hpos : 0 < len w := by omega
        rcases h_step w hpos with ⟨j, u, hj, hlt, hTu⟩
        have hu : X u = Tw0 u := ih u (by omega)
        calc X w = X (T j u) := by rw [hTu]
          _ = T (opp j) (X u) := h_inter j u hj
          _ = T (opp j) (Tw0 u) := by rw [hu]
          _ = Tw0 (T j u) := h_w0_comm j u hj
          _ = Tw0 w := by rw [hTu]
  exact haux (len v) v (Nat.le_refl (len v))

-- ============================================================
-- 4. Universal Longest-Element Index Conjugation (w0 (i, i+1) w0 = (N-1-i, N-i))
-- ============================================================

def revIdx (n i : Nat) : Nat := n - 1 - i

theorem revIdx_involution (n i : Nat) (hi : i < n) :
    revIdx n (revIdx n i) = i := by
  unfold revIdx
  omega

theorem revIdx_lt (n i : Nat) (hi : i < n) :
    revIdx n i < n := by
  unfold revIdx
  omega

theorem revIdx_strict_anti (n a b : Nat) (hab : a < b) (hbn : b < n) :
    revIdx n b < revIdx n a := by
  unfold revIdx
  omega

theorem revIdx_adj (n i : Nat) (hi : i + 1 < n) :
    revIdx n (i + 1) + 1 = revIdx n i := by
  unfold revIdx
  omega

-- ============================================================
-- 5. Exact Polynomial Ring Z[s] (dense List Int, zero Mathlib)
-- ============================================================

abbrev Poly := List Int

def intIsZero : Int → Bool
  | Int.ofNat 0 => true
  | _ => false

def intEqB : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => Nat.beq a b
  | Int.negSucc a, Int.negSucc b => Nat.beq a b
  | _, _ => false

def pTrim : Poly → Poly
  | [] => []
  | a :: as =>
    match pTrim as with
    | [] => if intIsZero a then [] else [a]
    | bs => a :: bs

def pZero : Poly := []
def pOne : Poly := [1]
def pS : Poly := [0, 1]
def pConst (c : Int) : Poly := if intIsZero c then [] else [c]

def pAddAux : Poly → Poly → Poly
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: pAddAux xs ys

def pAdd (a b : Poly) : Poly := pTrim (pAddAux a b)

def pNeg (a : Poly) : Poly := a.map (fun c => -c)

def pSub (a b : Poly) : Poly := pTrim (pAddAux a (pNeg b))

def pScale (c : Int) (a : Poly) : Poly :=
  if intIsZero c then [] else pTrim (a.map (fun x => c * x))

def pMulAux : Poly → Poly → Poly
  | [], _ => []
  | x :: xs, ys => pAddAux (ys.map (fun y => x * y)) (0 :: pMulAux xs ys)

def pMul (a b : Poly) : Poly := pTrim (pMulAux a b)

def pEvalNegS : Poly → Poly
  | [] => []
  | a :: as => pTrim (a :: pNeg (pEvalNegS as))

def listIntEq : List Int → List Int → Bool
  | [], [] => true
  | x :: xs, y :: ys => intEqB x y && listIntEq xs ys
  | _, _ => false

def pEq (a b : Poly) : Bool := listIntEq (pTrim a) (pTrim b)

def pCoeff (a : Poly) (k : Nat) : Int :=
  match a, k with
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => pCoeff xs k

/-- Matrix over Z[s] represented as List (List Poly) of fixed size m x m. -/
def matZero (m : Nat) : List (List Poly) :=
  List.replicate m (List.replicate m pZero)

def matGet (M : List (List Poly)) (i j : Nat) : Poly :=
  match M.drop i with
  | [] => pZero
  | row :: _ =>
    match row.drop j with
    | [] => pZero
    | v :: _ => v

def matEye (m : Nat) : List (List Poly) :=
  (List.range m).map (fun i =>
    (List.range m).map (fun j => if i = j then pOne else pZero))

def matMul (m : Nat) (A B : List (List Poly)) : List (List Poly) :=
  (List.range m).map (fun i =>
    (List.range m).map (fun j =>
      (List.range m).foldl (fun acc k => pAdd acc (pMul (matGet A i k) (matGet B k j))) pZero))

def matTrans (m : Nat) (A : List (List Poly)) : List (List Poly) :=
  (List.range m).map (fun i =>
    (List.range m).map (fun j => matGet A j i))

def matAdd (m : Nat) (A B : List (List Poly)) : List (List Poly) :=
  (List.range m).map (fun i =>
    (List.range m).map (fun j => pAdd (matGet A i j) (matGet B i j)))

def matScale (m : Nat) (c : Poly) (A : List (List Poly)) : List (List Poly) :=
  (List.range m).map (fun i =>
    (List.range m).map (fun j => pMul c (matGet A i j)))

def matMap (m : Nat) (f : Poly → Poly) (A : List (List Poly)) : List (List Poly) :=
  (List.range m).map (fun i =>
    (List.range m).map (fun j => f (matGet A i j)))

def matEq (m : Nat) (A B : List (List Poly)) : Bool :=
  (List.range m).all (fun i =>
    (List.range m).all (fun j => pEq (matGet A i j) (matGet B i j)))

def matTrace (m : Nat) (A : List (List Poly)) : Poly :=
  (List.range m).foldl (fun acc i => pAdd acc (matGet A i i)) pZero

-- ============================================================
-- 6. Universal 2x2 Hecke & Stokes Factor Identities over Z[s]
-- ============================================================

def E2 (c : Poly) : List (List Poly) := [[pOne, pZero], [c, pOne]]
def P2 : List (List Poly) := [[pZero, pOne], [pOne, pZero]]
def T2 : List (List Poly) := matMul 2 (E2 pS) P2

theorem E2_mul_neg : matEq 2 (matMul 2 (E2 pS) (E2 (pNeg pS))) (matEye 2) = true := by
  decide

theorem T2_hecke_quad :
    matEq 2 (matMul 2 T2 T2) (matAdd 2 (matScale 2 pS T2) (matEye 2)) = true := by
  decide

theorem T2_monodromy_factor :
    matEq 2 (matMul 2 T2 T2) (matMul 2 (E2 pS) (matTrans 2 (E2 pS))) = true := by
  decide

theorem T2_trace_chebyshev :
    pEq (matTrace 2 (matMul 2 (E2 pS) (matTrans 2 (E2 pS)))) [2, 0, 1] = true := by
  decide

theorem E2_wall_crossing :
    matEq 2 (matMul 2 (matMul 2 P2 (E2 pS)) P2)
            (matMul 2 (matMul 2 (matMul 2 (matMul 2 P2 (E2 pS)) P2) (E2 pS)) (E2 (pNeg pS))) = true := by
  decide

theorem E2_intertwine :
    matEq 2 (matMul 2 (E2 pS) (matMul 2 P2 (E2 pS)))
            (matMul 2 (matMul 2 (E2 pS) P2) (E2 pS)) = true := by
  decide

end HCIZStokes
