/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-7JJQ5SEZ5G8G0VRM/
  Paper: Volume-Rank Thresholds, Z_N Center-Vortex Obstructions, and Linear-in-N Global Uniqueness for the SU(N) Lattice Schrodinger Functional
  Source: papers/2026/12/7J/ARR-2026-7JJQ5SEZ5G8G0VRM/lean/SFGlobalMin.lean (2026-12-16)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  SFGlobalMin.lean: Pure-Init Lean 4.36.0 formalization of the algebraic,
  telescopic, Weyl-alcove, and variational-coupling core for:
  Volume-Rank Thresholds, Z_N Center-Vortex Obstructions, and
  Linear-in-N Global Uniqueness for the SU(N) Lattice Schrodinger Functional.

  Zero Mathlib, zero sorry, zero Classical.choice, zero native_decide.
  All declarations depend exclusively on {propext, Quot.sound}.
-/

set_option autoImplicit false

namespace SFGlobalMin

universe u

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    rw [Int.neg_mul_neg] at h2
    exact h2

private theorem mul_two_left (a : Int) : a * 2 = 2 * a := Int.mul_comm a 2
private theorem mul_right_comm_int (a b c : Int) : a * b * c = a * c * b := by
  rw [Int.mul_assoc, Int.mul_comm b c, ← Int.mul_assoc]
private theorem mul_left_comm_int (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← Int.mul_assoc, Int.mul_comm a b, Int.mul_assoc]

/-! ## Section 1: Exact 2D Cylinder Telescopic Bijection on an Arbitrary Group -/

structure GroupLaw (G : Type u) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  mul_inv_self : ∀ a : G, mul a (inv a) = one
  inv_mul_self : ∀ a : G, mul (inv a) a = one

namespace GroupLaw

variable {G : Type u}

theorem inv_mul_cancel_left (g : GroupLaw G) (a b : G) :
    g.mul (g.inv a) (g.mul a b) = b := by
  rw [← g.mul_assoc, g.inv_mul_self, g.one_mul]

theorem mul_inv_cancel_left (g : GroupLaw G) (a b : G) :
    g.mul a (g.mul (g.inv a) b) = b := by
  rw [← g.mul_assoc, g.mul_inv_self, g.one_mul]

theorem mul_inv_cancel_right (g : GroupLaw G) (a b : G) :
    g.mul (g.mul a b) (g.inv b) = a := by
  rw [g.mul_assoc, g.mul_inv_self, g.mul_one]

theorem inv_mul_cancel_right (g : GroupLaw G) (a b : G) :
    g.mul (g.mul a (g.inv b)) b = a := by
  rw [g.mul_assoc, g.inv_mul_self, g.mul_one]

theorem inv_one (g : GroupLaw G) : g.inv g.one = g.one := by
  have h := g.one_mul (g.inv g.one)
  rw [g.mul_inv_self] at h
  exact h.symm

theorem inv_inv (g : GroupLaw G) (a : G) : g.inv (g.inv a) = a := by
  have h : g.mul a (g.mul (g.inv a) (g.inv (g.inv a))) = g.mul a (g.mul (g.inv a) a) := by
    rw [g.mul_inv_self (g.inv a), g.inv_mul_self a]
  rw [mul_inv_cancel_left, mul_inv_cancel_left] at h
  exact h

theorem inv_mul_rev (g : GroupLaw G) (a b : G) :
    g.inv (g.mul a b) = g.mul (g.inv b) (g.inv a) := by
  have h1 : g.mul (g.inv (g.mul a b)) (g.mul (g.mul a b) (g.mul (g.inv b) (g.inv a))) =
            g.mul (g.inv (g.mul a b)) g.one := by
    rw [g.mul_assoc a b, ← g.mul_assoc b (g.inv b) (g.inv a), g.mul_inv_self,
        g.one_mul, g.mul_inv_self]
  rw [inv_mul_cancel_left, g.mul_one] at h1
  exact h1.symm

def pow (g : GroupLaw G) (a : G) : Nat → G
  | 0 => g.one
  | n + 1 => g.mul (pow g a n) a

theorem pow_zero (g : GroupLaw G) (a : G) : pow g a 0 = g.one := rfl

theorem pow_succ (g : GroupLaw G) (a : G) (n : Nat) :
    pow g a (n + 1) = g.mul (pow g a n) a := rfl

def vertInteriorProd (g : GroupLaw G) (U : Nat → G) : Nat → G
  | 0 => g.one
  | k + 1 => g.mul (g.mul (U (k + 1)) (g.inv (U k))) (vertInteriorProd g U k)

theorem vertInteriorProd_telescope (g : GroupLaw G) (U : Nat → G) (k : Nat) :
    vertInteriorProd g U k = g.mul (U k) (g.inv (U 0)) := by
  induction k with
  | zero => simp [vertInteriorProd, g.mul_inv_self]
  | succ m ih =>
    simp only [vertInteriorProd]
    rw [ih, g.mul_assoc, ← g.mul_assoc (g.inv (U m)) (U m) (g.inv (U 0)),
        g.inv_mul_self, g.one_mul]

def colPlaqProd (g : GroupLaw G) (U : Nat → G) (W_cur W_next B1 : G) (tm1 : Nat) : G :=
  g.mul (g.mul (g.mul (g.mul W_cur B1) (g.inv W_next)) (g.inv (U tm1)))
        (vertInteriorProd g U tm1)

theorem colPlaqProd_telescope (g : GroupLaw G) (U : Nat → G) (W_cur W_next B1 : G) (tm1 : Nat) :
    colPlaqProd g U W_cur W_next B1 tm1 =
      g.mul (g.mul (g.mul W_cur B1) (g.inv W_next)) (g.inv (U 0)) := by
  unfold colPlaqProd
  rw [vertInteriorProd_telescope]
  rw [g.mul_assoc, ← g.mul_assoc (g.inv (U tm1)) (U tm1) (g.inv (U 0)),
      g.inv_mul_self, g.one_mul]

def conjCol (g : GroupLaw G) (A1 B1 : G) (W : Nat → G) (x : Nat) : G :=
  let Qx := g.mul (g.mul (g.mul (W x) B1) (g.inv (W (x + 1)))) (g.inv A1)
  g.mul (g.mul (pow g A1 x) Qx) (g.inv (pow g A1 x))

def cylHolonomy (g : GroupLaw G) (A1 B1 : G) (W : Nat → G) : Nat → G
  | 0 => g.one
  | k + 1 => g.mul (cylHolonomy g A1 B1 W k) (conjCol g A1 B1 W k)

theorem cylHolonomy_eq (g : GroupLaw G) (A1 B1 : G) (W : Nat → G) (L : Nat) :
    cylHolonomy g A1 B1 W L =
      g.mul (g.mul (g.mul (W 0) (pow g B1 L)) (g.inv (W L))) (g.inv (pow g A1 L)) := by
  induction L with
  | zero =>
    simp [cylHolonomy, pow, g.mul_one, inv_one, g.mul_inv_self]
  | succ k ih =>
    simp only [cylHolonomy, conjCol]
    rw [ih]
    let X := g.mul (W 0) (pow g B1 k)
    let Ak := pow g A1 k
    let Wk := W k
    let Wkp1 := W (k + 1)
    let Qk := g.mul (g.mul (g.mul Wk B1) (g.inv Wkp1)) (g.inv A1)
    change g.mul (g.mul (g.mul X (g.inv Wk)) (g.inv Ak)) (g.mul (g.mul Ak Qk) (g.inv Ak)) =
           g.mul (g.mul (g.mul (W 0) (pow g B1 (k + 1))) (g.inv Wkp1)) (g.inv (pow g A1 (k + 1)))
    have h1 : g.mul (g.mul (g.mul X (g.inv Wk)) (g.inv Ak)) (g.mul (g.mul Ak Qk) (g.inv Ak)) =
              g.mul (g.mul (g.mul X (g.inv Wk)) Qk) (g.inv Ak) := by
      rw [← g.mul_assoc (g.mul (g.mul X (g.inv Wk)) (g.inv Ak)) (g.mul Ak Qk) (g.inv Ak)]
      rw [g.mul_assoc (g.mul X (g.inv Wk)) (g.inv Ak) (g.mul Ak Qk)]
      rw [inv_mul_cancel_left]
    rw [h1]
    have h2 : g.mul (g.mul X (g.inv Wk)) Qk =
              g.mul (g.mul (g.mul X B1) (g.inv Wkp1)) (g.inv A1) := by
      dsimp [Qk]
      rw [← g.mul_assoc (g.mul X (g.inv Wk)), ← g.mul_assoc (g.mul X (g.inv Wk)),
          ← g.mul_assoc (g.mul X (g.inv Wk)), g.mul_assoc X (g.inv Wk) Wk,
          g.inv_mul_self, g.mul_one]
    rw [h2]
    rw [g.mul_assoc _ (g.inv A1) (g.inv Ak)]
    have hinv : g.mul (g.inv A1) (g.inv Ak) = g.inv (pow g A1 (k + 1)) := by
      dsimp [Ak]; rw [pow_succ, inv_mul_rev]
    have hB : g.mul X B1 = g.mul (W 0) (pow g B1 (k + 1)) := by
      dsimp [X]; rw [g.mul_assoc, ← pow_succ]
    rw [hinv, hB]

theorem cylHolonomy_periodic (g : GroupLaw G) (A1 B1 : G) (W : Nat → G) (L : Nat)
    (hper : W L = W 0) :
    cylHolonomy g A1 B1 W L =
      g.mul (g.mul (g.mul (W 0) (pow g B1 L)) (g.inv (W 0))) (g.inv (pow g A1 L)) := by
  rw [cylHolonomy_eq, hper]

def reconW (g : GroupLaw G) (A1 B1 W0 : G) (Ptilde : Nat → G) : Nat → G
  | 0 => W0
  | x + 1 =>
    let Qx := g.mul (g.mul (g.inv (pow g A1 x)) (Ptilde x)) (pow g A1 x)
    g.mul (g.inv A1) (g.mul (g.inv Qx) (g.mul (reconW g A1 B1 W0 Ptilde x) B1))

theorem reconW_reproduces_conjCol (g : GroupLaw G) (A1 B1 W0 : G) (Ptilde : Nat → G) (x : Nat) :
    conjCol g A1 B1 (reconW g A1 B1 W0 Ptilde) x = Ptilde x := by
  unfold conjCol
  simp only [reconW]
  let Wx := reconW g A1 B1 W0 Ptilde x
  let Ax := pow g A1 x
  let Qx := g.mul (g.mul (g.inv Ax) (Ptilde x)) Ax
  change g.mul (g.mul Ax
      (g.mul (g.mul (g.mul Wx B1) (g.inv (g.mul (g.inv A1) (g.mul (g.inv Qx) (g.mul Wx B1))))) (g.inv A1)))
      (g.inv Ax) = Ptilde x
  have hinv_step :
      g.inv (g.mul (g.inv A1) (g.mul (g.inv Qx) (g.mul Wx B1))) =
      g.mul (g.mul (g.inv (g.mul Wx B1)) Qx) A1 := by
    rw [inv_mul_rev, inv_mul_rev, inv_inv, inv_inv, g.mul_assoc]
  rw [hinv_step]
  have hinner :
      g.mul (g.mul (g.mul Wx B1) (g.mul (g.mul (g.inv (g.mul Wx B1)) Qx) A1)) (g.inv A1) = Qx := by
    rw [← g.mul_assoc (g.mul Wx B1) (g.mul (g.inv (g.mul Wx B1)) Qx) A1]
    rw [mul_inv_cancel_right]
    rw [mul_inv_cancel_left]
  rw [hinner]
  dsimp [Qx]
  rw [← g.mul_assoc Ax (g.mul (g.inv Ax) (Ptilde x)) Ax]
  rw [mul_inv_cancel_right]
  rw [mul_inv_cancel_left]

def prodPtilde (g : GroupLaw G) (Ptilde : Nat → G) : Nat → G
  | 0 => g.one
  | k + 1 => g.mul (prodPtilde g Ptilde k) (Ptilde k)

theorem reconW_holonomy_eq (g : GroupLaw G) (A1 B1 W0 : G) (Ptilde : Nat → G) (L : Nat) :
    cylHolonomy g A1 B1 (reconW g A1 B1 W0 Ptilde) L = prodPtilde g Ptilde L := by
  induction L with
  | zero => rfl
  | succ k ih =>
    simp only [cylHolonomy, prodPtilde]
    rw [ih, reconW_reproduces_conjCol]

theorem reconW_closes_periodically (g : GroupLaw G) (A1 B1 W0 : G) (Ptilde : Nat → G) (L : Nat)
    (hprod : prodPtilde g Ptilde L =
      g.mul (g.mul (g.mul W0 (pow g B1 L)) (g.inv W0)) (g.inv (pow g A1 L))) :
    reconW g A1 B1 W0 Ptilde L = W0 := by
  have h1 := cylHolonomy_eq g A1 B1 (reconW g A1 B1 W0 Ptilde) L
  rw [reconW_holonomy_eq, hprod] at h1
  have h2 : g.mul (g.mul W0 (pow g B1 L)) (g.inv W0) =
            g.mul (g.mul W0 (pow g B1 L)) (g.inv (reconW g A1 B1 W0 Ptilde L)) := by
    have hr := congrArg (fun z => g.mul z (pow g A1 L)) h1
    rw [inv_mul_cancel_right, inv_mul_cancel_right] at hr
    exact hr
  have h3 : g.inv W0 = g.inv (reconW g A1 B1 W0 Ptilde L) := by
    have hl := congrArg (fun z => g.mul (g.inv (g.mul W0 (pow g B1 L))) z) h2
    rw [inv_mul_cancel_left, inv_mul_cancel_left] at hl
    exact hl
  have h4 := congrArg g.inv h3
  rw [inv_inv, inv_inv] at h4
  exact h4.symm

end GroupLaw

/-! ## Section 2: Exact Integer Weyl-Alcove Geometry & Cyclic Shift Automorphism -/

def sumInt (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumInt f n + f n

theorem sumInt_const (c : Int) (n : Nat) :
    sumInt (fun _ => c) n = (n : Int) * c := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih =>
    simp only [sumInt]
    rw [ih]
    have hk : ((k + 1 : Nat) : Int) = (k : Int) + 1 := Int.natCast_succ k
    rw [hk, Int.add_mul, Int.one_mul]

theorem sumInt_split (f : Nat → Int) (a b : Nat) :
    sumInt f (a + b) = sumInt f a + sumInt (fun i => f (a + i)) b := by
  induction b with
  | zero => simp [sumInt]
  | succ k ih =>
    have h : a + (k + 1) = (a + k) + 1 := Nat.add_assoc a k 1
    rw [h]
    simp only [sumInt]
    rw [ih]
    omega

def alcoveVertex (N k i : Nat) : Int :=
  if i < k then -((N : Int) - (k : Int)) else (k : Int)

private theorem alcoveVertex_lt (N k i : Nat) (h : i < k) :
    alcoveVertex N k i = -((N : Int) - (k : Int)) := by
  unfold alcoveVertex
  split
  · rfl
  · omega

private theorem alcoveVertex_ge (N k i : Nat) (h : ¬ i < k) :
    alcoveVertex N k i = (k : Int) := by
  unfold alcoveVertex
  split
  · omega
  · rfl

theorem alcoveVertex_sum_zero (N k : Nat) (hk : k ≤ N) :
    sumInt (alcoveVertex N k) N = 0 := by
  have hsplit : sumInt (alcoveVertex N k) N =
      sumInt (alcoveVertex N k) k + sumInt (fun i => alcoveVertex N k (k + i)) (N - k) := by
    have hN : N = k + (N - k) := (Nat.add_sub_of_le hk).symm
    conv => lhs; arg 2; rw [hN]
    exact sumInt_split (alcoveVertex N k) k (N - k)
  rw [hsplit]
  have h1 : sumInt (alcoveVertex N k) k = (k : Int) * (-((N : Int) - (k : Int))) := by
    have heq : ∀ n, n ≤ k → sumInt (alcoveVertex N k) n = sumInt (fun _ => -((N : Int) - (k : Int))) n := by
      intro n hn
      induction n with
      | zero => rfl
      | succ m ih =>
        simp only [sumInt]
        have hm : m < k := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hn
        rw [ih (Nat.le_of_lt hm)]
        simp [alcoveVertex, hm]
    rw [heq k (Nat.le_refl k), sumInt_const]
  have h2 : sumInt (fun i => alcoveVertex N k (k + i)) (N - k) = ((N - k : Nat) : Int) * (k : Int) := by
    have heq : ∀ n, sumInt (fun i => alcoveVertex N k (k + i)) n = sumInt (fun _ => (k : Int)) n := by
      intro n
      induction n with
      | zero => rfl
      | succ m ih =>
        simp only [sumInt]
        have hnot : ¬ (k + m < k) := by omega
        rw [ih]
        simp [alcoveVertex, hnot]
    rw [heq (N - k), sumInt_const]
  rw [h1, h2]
  have hsub : ((N - k : Nat) : Int) = (N : Int) - (k : Int) := Int.ofNat_sub hk
  rw [hsub, Int.mul_neg, Int.mul_comm ((N : Int) - (k : Int)) (k : Int)]
  omega

theorem vertex_diff_norm_sq (N a b : Nat) (hab : a ≤ b) (hbN : b ≤ N) :
    sumInt (fun i => (alcoveVertex N b i - alcoveVertex N a i) *
                     (alcoveVertex N b i - alcoveVertex N a i)) N =
    (N : Int) * ((b - a : Nat) : Int) * ((N - (b - a) : Nat) : Int) := by
  let f : Nat → Int := fun i =>
    (alcoveVertex N b i - alcoveVertex N a i) * (alcoveVertex N b i - alcoveVertex N a i)
  change sumInt f N = _
  have hN1 : N = (a + (b - a)) + (N - b) := by omega
  have hsplit : sumInt f N =
      sumInt f a + sumInt (fun i => f (a + i)) (b - a) + sumInt (fun i => f (a + (b - a) + i)) (N - b) := by
    conv => lhs; arg 2; rw [hN1]
    rw [sumInt_split, sumInt_split]
  rw [hsplit]
  have hr1 : ∀ n, n ≤ a → sumInt f n = (n : Int) * (((b - a : Nat) : Int) * ((b - a : Nat) : Int)) := by
    intro n hn
    induction n with
    | zero => simp [sumInt]
    | succ m ih =>
      simp only [sumInt]
      have hma : m < a := by omega
      have hmb : m < b := by omega
      rw [ih (by omega)]
      have hfm : f m = ((b - a : Nat) : Int) * ((b - a : Nat) : Int) := by
        dsimp only [f]
        rw [alcoveVertex_lt N b m hmb, alcoveVertex_lt N a m hma]
        have hba : ((b - a : Nat) : Int) = (b : Int) - (a : Int) := Int.ofNat_sub hab
        have hd : -((N : Int) - (b : Int)) - -((N : Int) - (a : Int)) = ((b - a : Nat) : Int) := by
          rw [hba]; clear hsplit ih; omega
        rw [hd]
      rw [hfm]
      have hm : ((m + 1 : Nat) : Int) = (m : Int) + 1 := Int.natCast_succ m
      rw [hm, Int.add_mul, Int.one_mul]
  have hr2 : ∀ n, n ≤ b - a →
      sumInt (fun i => f (a + i)) n =
      (n : Int) * (((N : Int) - ((b - a : Nat) : Int)) * ((N : Int) - ((b - a : Nat) : Int))) := by
    intro n hn
    induction n with
    | zero => simp [sumInt]
    | succ m ih =>
      simp only [sumInt]
      have hmb : a + m < b := by clear hsplit ih hr1; omega
      have hna : ¬ (a + m < a) := by clear hsplit ih hr1; omega
      rw [ih (by clear hsplit ih hr1; omega)]
      have hfm : f (a + m) = ((N : Int) - ((b - a : Nat) : Int)) * ((N : Int) - ((b - a : Nat) : Int)) := by
        dsimp only [f]
        rw [alcoveVertex_lt N b (a + m) hmb, alcoveVertex_ge N a (a + m) hna]
        have hba : ((b - a : Nat) : Int) = (b : Int) - (a : Int) := Int.ofNat_sub hab
        have hd : -((N : Int) - (b : Int)) - (a : Int) = -((N : Int) - ((b - a : Nat) : Int)) := by
          rw [hba]; clear hsplit ih hr1; omega
        rw [hd, Int.neg_mul_neg]
      rw [hfm]
      have hm : ((m + 1 : Nat) : Int) = (m : Int) + 1 := Int.natCast_succ m
      rw [hm, Int.add_mul, Int.one_mul]
  have hr3 : ∀ n, sumInt (fun i => f (a + (b - a) + i)) n =
      (n : Int) * (((b - a : Nat) : Int) * ((b - a : Nat) : Int)) := by
    intro n
    induction n with
    | zero => simp [sumInt]
    | succ m ih =>
      simp only [sumInt]
      have hnb : ¬ (a + (b - a) + m < b) := by clear hsplit ih hr1 hr2; omega
      have hna : ¬ (a + (b - a) + m < a) := by clear hsplit ih hr1 hr2; omega
      rw [ih]
      have hfm : f (a + (b - a) + m) = ((b - a : Nat) : Int) * ((b - a : Nat) : Int) := by
        dsimp only [f]
        rw [alcoveVertex_ge N b (a + (b - a) + m) hnb, alcoveVertex_ge N a (a + (b - a) + m) hna]
        have hba : ((b - a : Nat) : Int) = (b : Int) - (a : Int) := Int.ofNat_sub hab
        rw [hba]
      rw [hfm]
      have hm : ((m + 1 : Nat) : Int) = (m : Int) + 1 := Int.natCast_succ m
      rw [hm, Int.add_mul, Int.one_mul]
  rw [hr1 a (Nat.le_refl a), hr2 (b - a) (Nat.le_refl (b - a)), hr3 (N - b)]
  have hNq : ((N - (b - a) : Nat) : Int) = (N : Int) - ((b - a : Nat) : Int) := Int.ofNat_sub (by omega)
  have hNb : ((N - b : Nat) : Int) = (N : Int) - (a : Int) - ((b - a : Nat) : Int) := by omega
  rw [hNq, hNb]
  let NI : Int := N
  let qI : Int := (b - a : Nat)
  let aI : Int := a
  change aI * (qI * qI) + qI * ((NI - qI) * (NI - qI)) + (NI - aI - qI) * (qI * qI) = NI * qI * (NI - qI)
  have h1 : aI * (qI * qI) + (NI - aI - qI) * (qI * qI) = (NI - qI) * (qI * qI) := by
    have hcoeff : aI + (NI - aI - qI) = NI - qI := by omega
    rw [← Int.add_mul, hcoeff]
  have h2 : aI * (qI * qI) + qI * ((NI - qI) * (NI - qI)) + (NI - aI - qI) * (qI * qI) =
            (aI * (qI * qI) + (NI - aI - qI) * (qI * qI)) + qI * ((NI - qI) * (NI - qI)) := by omega
  rw [h2, h1]
  have h3 : (NI - qI) * (qI * qI) = qI * (NI - qI) * qI := by
    rw [← Int.mul_assoc, Int.mul_comm (NI - qI) qI]
  have h4 : qI * ((NI - qI) * (NI - qI)) = qI * (NI - qI) * (NI - qI) := (Int.mul_assoc _ _ _).symm
  rw [h3, h4, ← Int.mul_add]
  have h5 : qI + (NI - qI) = NI := by omega
  rw [h5, Int.mul_comm (qI * (NI - qI)) NI, Int.mul_assoc]

theorem four_q_N_minus_q_le_sq (N q : Int) :
    4 * q * (N - q) ≤ N * N := by
  have h := int_sq_nonneg (N - 2 * q)
  have hid : (N - 2 * q) * (N - 2 * q) = N * N - 4 * (q * N) + 4 * (q * q) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h1 : N * (2 * q) = 2 * (q * N) := by rw [Int.mul_comm N (2 * q), Int.mul_assoc]
    have h2 : 2 * q * N = 2 * (q * N) := Int.mul_assoc 2 q N
    have h3 : 2 * q * (2 * q) = 4 * (q * q) := by
      rw [Int.mul_assoc, mul_left_comm_int q 2 q, ← Int.mul_assoc]; rfl
    omega
  have hlhs : 4 * q * (N - q) = 4 * (q * N) - 4 * (q * q) := by
    rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc]
  omega

theorem four_q_N_minus_q_odd_le (k q : Int) :
    4 * q * ((2 * k + 1) - q) ≤ (2 * k + 1) * (2 * k + 1) - 1 := by
  have hprod : 0 ≤ (k - q) * (k - q + 1) := by
    by_cases h0 : 0 ≤ k - q
    · exact Int.mul_nonneg h0 (by omega)
    · have h3 := Int.mul_nonneg (by omega : 0 ≤ -(k - q)) (by omega : 0 ≤ -(k - q + 1))
      rw [Int.neg_mul_neg] at h3
      exact h3
  have hexp : (k - q) * (k - q + 1) = k * k - 2 * (k * q) + q * q + k - q := by
    rw [Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one]
    have h1 : q * k = k * q := Int.mul_comm q k
    omega
  have hrhs : (2 * k + 1) * (2 * k + 1) - 1 = 4 * (k * k) + 4 * k := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
    have h1 : 2 * k * (2 * k) = 4 * (k * k) := by
      rw [Int.mul_assoc, mul_left_comm_int k 2 k, ← Int.mul_assoc]; rfl
    omega
  have hlhs : 4 * q * ((2 * k + 1) - q) = 8 * (k * q) + 4 * q - 4 * (q * q) := by
    rw [Int.mul_sub, Int.mul_add, Int.mul_one]
    have h1 : 4 * q * (2 * k) = 8 * (k * q) := by
      rw [Int.mul_assoc, mul_left_comm_int q 2 k, ← Int.mul_assoc, Int.mul_comm q k]; rfl
    have h2 : 4 * q * q = 4 * (q * q) := Int.mul_assoc 4 q q
    omega
  omega

theorem cyclic_shift_norm_sq_identity (N r : Nat) (hr : r ≤ N) (L0 : Int) (phi : Nat → Int)
    (hsum : sumInt phi N = 0) :
    sumInt (fun i =>
      let y := if i < r then (N : Int) * (phi i + L0) - (r : Int) * L0
               else (N : Int) * phi i - (r : Int) * L0
      y * y) N =
    (N : Int) * (N : Int) * sumInt (fun i => phi i * phi i) N +
    2 * (N : Int) * (N : Int) * L0 * sumInt phi r +
    (N : Int) * (L0 * L0) * (r : Int) * ((N : Int) - (r : Int)) := by
  let g : Nat → Int := fun i =>
    let y := if i < r then (N : Int) * (phi i + L0) - (r : Int) * L0
             else (N : Int) * phi i - (r : Int) * L0
    y * y
  change sumInt g N = _
  have hNsplit : N = r + (N - r) := (Nat.add_sub_of_le hr).symm
  have hgsplit : sumInt g N = sumInt g r + sumInt (fun i => g (r + i)) (N - r) := by
    conv => lhs; arg 2; rw [hNsplit]
    exact sumInt_split g r (N - r)
  have hsum_split : sumInt phi r + sumInt (fun i => phi (r + i)) (N - r) = 0 := by
    rw [← sumInt_split, ← hNsplit, hsum]
  have hsq_split : sumInt (fun i => phi i * phi i) N =
      sumInt (fun i => phi i * phi i) r + sumInt (fun i => phi (r + i) * phi (r + i)) (N - r) := by
    conv => lhs; arg 2; rw [hNsplit]
    exact sumInt_split (fun i => phi i * phi i) r (N - r)
  have hpart1 : ∀ n, n ≤ r →
      sumInt g n =
      (N : Int) * (N : Int) * sumInt (fun i => phi i * phi i) n +
      2 * (N : Int) * (((N : Int) - (r : Int)) * L0) * sumInt phi n +
      (n : Int) * ((((N : Int) - (r : Int)) * L0) * (((N : Int) - (r : Int)) * L0)) := by
    intro n hn
    induction n with
    | zero => simp [sumInt]
    | succ m ih =>
      simp only [sumInt]
      have hm : m < r := by omega
      rw [ih (by omega)]
      have hgm : g m = ((N : Int) * phi m + ((N : Int) - (r : Int)) * L0) *
                       ((N : Int) * phi m + ((N : Int) - (r : Int)) * L0) := by
        simp only [g, hm, ↓reduceIte]
        have hlin : (N : Int) * (phi m + L0) - (r : Int) * L0 =
                    (N : Int) * phi m + ((N : Int) - (r : Int)) * L0 := by
          rw [Int.mul_add, Int.sub_mul]; omega
        rw [hlin]
      rw [hgm]
      have hsq : ∀ (NI c p : Int), (NI * p + c) * (NI * p + c) = NI * NI * (p * p) + 2 * NI * c * p + c * c := by
        intro NI c p
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have ha : NI * p * (NI * p) = NI * NI * (p * p) := by
          rw [Int.mul_assoc, mul_left_comm_int p NI p, ← Int.mul_assoc]
        have hb : NI * p * c = NI * c * p := mul_right_comm_int NI p c
        have hc : c * (NI * p) = NI * c * p := by rw [Int.mul_comm c (NI * p), hb]
        have hd : 2 * NI * c * p = NI * c * p + NI * c * p := by
          rw [Int.mul_assoc 2 NI c, Int.mul_assoc 2 (NI * c) p]; omega
        omega
      rw [hsq (N : Int) (((N : Int) - (r : Int)) * L0) (phi m)]
      have hsm : ((m + 1 : Nat) : Int) = (m : Int) + 1 := Int.natCast_succ m
      rw [hsm, Int.mul_add ((N : Int) * (N : Int)),
          Int.mul_add (2 * (N : Int) * (((N : Int) - (r : Int)) * L0)),
          Int.add_mul (m : Int) 1, Int.one_mul]
      omega
  have hpart2 : ∀ n,
      sumInt (fun i => g (r + i)) n =
      (N : Int) * (N : Int) * sumInt (fun i => phi (r + i) * phi (r + i)) n -
      2 * (N : Int) * ((r : Int) * L0) * sumInt (fun i => phi (r + i)) n +
      (n : Int) * (((r : Int) * L0) * ((r : Int) * L0)) := by
    intro n
    induction n with
    | zero => simp [sumInt]
    | succ m ih =>
      simp only [sumInt]
      have hnot : ¬ (r + m < r) := by omega
      rw [ih]
      have hgm : g (r + m) = ((N : Int) * phi (r + m) - (r : Int) * L0) *
                             ((N : Int) * phi (r + m) - (r : Int) * L0) := by
        simp only [g, hnot, ↓reduceIte]
      rw [hgm]
      have hsq : ∀ (NI d p : Int), (NI * p - d) * (NI * p - d) = NI * NI * (p * p) - 2 * NI * d * p + d * d := by
        intro NI d p
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have ha : NI * p * (NI * p) = NI * NI * (p * p) := by
          rw [Int.mul_assoc, mul_left_comm_int p NI p, ← Int.mul_assoc]
        have hb : NI * p * d = NI * d * p := mul_right_comm_int NI p d
        have hc : d * (NI * p) = NI * d * p := by rw [Int.mul_comm d (NI * p), hb]
        have hd : 2 * NI * d * p = NI * d * p + NI * d * p := by
          rw [Int.mul_assoc 2 NI d, Int.mul_assoc 2 (NI * d) p]; omega
        omega
      rw [hsq (N : Int) ((r : Int) * L0) (phi (r + m))]
      have hsm : ((m + 1 : Nat) : Int) = (m : Int) + 1 := Int.natCast_succ m
      rw [hsm, Int.mul_add ((N : Int) * (N : Int)),
          Int.mul_add (2 * (N : Int) * ((r : Int) * L0)),
          Int.add_mul (m : Int) 1, Int.one_mul]
      omega
  rw [hgsplit, hpart1 r (Nat.le_refl r), hpart2 (N - r), hsq_split]
  have htail : sumInt (fun i => phi (r + i)) (N - r) = -sumInt phi r := by omega
  have hNr : ((N - r : Nat) : Int) = (N : Int) - (r : Int) := Int.ofNat_sub hr
  rw [htail, hNr]
  let NI : Int := N
  let rI : Int := r
  let S : Int := sumInt phi r
  let Q1 : Int := sumInt (fun i => phi i * phi i) r
  let Q2 : Int := sumInt (fun i => phi (r + i) * phi (r + i)) (N - r)
  change NI * NI * Q1 + 2 * NI * ((NI - rI) * L0) * S + rI * (((NI - rI) * L0) * ((NI - rI) * L0)) +
         (NI * NI * Q2 - 2 * NI * (rI * L0) * (-S) + (NI - rI) * ((rI * L0) * (rI * L0))) =
         NI * NI * (Q1 + Q2) + 2 * NI * NI * L0 * S + NI * (L0 * L0) * rI * (NI - rI)
  have hlin : 2 * NI * ((NI - rI) * L0) * S - 2 * NI * (rI * L0) * (-S) = 2 * NI * NI * L0 * S := by
    have hneg : 2 * NI * (rI * L0) * (-S) = -(2 * NI * (rI * L0) * S) := Int.mul_neg _ _
    have hsubneg : ∀ u v : Int, u - (-v) = u + v := by intro u v; omega
    rw [hneg, hsubneg]
    have ha : 2 * NI * ((NI - rI) * L0) * S = 2 * NI * L0 * (NI - rI) * S := by
      rw [Int.mul_comm (NI - rI) L0, ← Int.mul_assoc (2 * NI) L0 (NI - rI)]
    have hb : 2 * NI * (rI * L0) * S = 2 * NI * L0 * rI * S := by
      rw [Int.mul_comm rI L0, ← Int.mul_assoc (2 * NI) L0 rI]
    rw [ha, hb, ← Int.add_mul, ← Int.mul_add]
    have hc : (NI - rI) + rI = NI := by omega
    rw [hc, Int.mul_assoc (2 * NI) L0 NI, Int.mul_comm L0 NI, ← Int.mul_assoc (2 * NI) NI L0]
  have hconst :
      rI * (((NI - rI) * L0) * ((NI - rI) * L0)) + (NI - rI) * ((rI * L0) * (rI * L0)) =
      NI * (L0 * L0) * rI * (NI - rI) := by
    have h1 : ((NI - rI) * L0) * ((NI - rI) * L0) = (L0 * L0) * ((NI - rI) * (NI - rI)) := by
      rw [Int.mul_assoc, mul_left_comm_int L0 (NI - rI) L0, ← Int.mul_assoc, Int.mul_comm ((NI - rI) * (NI - rI)) (L0 * L0)]
    have h2 : (rI * L0) * (rI * L0) = (L0 * L0) * (rI * rI) := by
      rw [Int.mul_assoc, mul_left_comm_int L0 rI L0, ← Int.mul_assoc, Int.mul_comm (rI * rI) (L0 * L0)]
    rw [h1, h2]
    have h3 : rI * ((L0 * L0) * ((NI - rI) * (NI - rI))) = (L0 * L0) * rI * (NI - rI) * (NI - rI) := by
      rw [← Int.mul_assoc rI, Int.mul_comm rI (L0 * L0), ← Int.mul_assoc ((L0 * L0) * rI)]
    have h4 : (NI - rI) * ((L0 * L0) * (rI * rI)) = (L0 * L0) * rI * (NI - rI) * rI := by
      rw [← Int.mul_assoc (NI - rI), Int.mul_comm (NI - rI) (L0 * L0),
          ← Int.mul_assoc ((L0 * L0) * (NI - rI)), mul_right_comm_int (L0 * L0) (NI - rI) rI]
    rw [h3, h4, ← Int.mul_add]
    have h5 : (NI - rI) + rI = NI := by omega
    rw [h5, Int.mul_comm _ NI, Int.mul_assoc NI, Int.mul_assoc NI]
  rw [Int.mul_add (NI * NI) Q1 Q2]
  omega

theorem cyclic_shift_vertex_drop_le (N r q : Int)
    (hr1 : 1 ≤ r) (hrN : r < N) :
    let qp := if r ≤ q then q - r else q - r + N
    q * (N - q) - qp * (N - qp) ≤ r * (N - r) := by
  dsimp only
  split
  · rename_i hle
    have hnn : 0 ≤ 2 * r * (q - r) := Int.mul_nonneg (by omega) (by omega)
    have h1 : 2 * r * (q - r) = 2 * (r * q) - 2 * (r * r) := by
      rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc]
    have h2 : (q - r) * (N - (q - r)) = q * N - r * N - q * q + 2 * (r * q) - r * r := by
      have ha : N - (q - r) = N - q + r := by omega
      rw [ha, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub]
      have hc : q * r = r * q := Int.mul_comm q r
      omega
    have h3 : q * (N - q) = q * N - q * q := Int.mul_sub q N q
    have h4 : r * (N - r) = r * N - r * r := Int.mul_sub r N r
    omega
  · rename_i hlt
    have hnn : 0 ≤ 2 * (N - r) * (r - q) := Int.mul_nonneg (by omega) (by omega)
    have h1 : 2 * (N - r) * (r - q) = 2 * (r * N) - 2 * (q * N) - 2 * (r * r) + 2 * (r * q) := by
      rw [Int.mul_sub (2 * (N - r)) r q, Int.mul_sub 2 N r, Int.sub_mul, Int.sub_mul]
      have ha : 2 * N * r = 2 * (r * N) := by rw [Int.mul_assoc, Int.mul_comm N r]
      have hb : 2 * N * q = 2 * (q * N) := by rw [Int.mul_assoc, Int.mul_comm N q]
      have hc : 2 * r * r = 2 * (r * r) := Int.mul_assoc 2 r r
      have hd : 2 * r * q = 2 * (r * q) := Int.mul_assoc 2 r q
      omega
    have hsimp : N - (q - r + N) = r - q := by omega
    rw [hsimp]
    have h2 : (q - r + N) * (r - q) = 2 * (r * q) - q * q - r * r + r * N - q * N := by
      rw [Int.add_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have ha : q * r = r * q := Int.mul_comm q r
      have hb : N * r = r * N := Int.mul_comm N r
      have hc : N * q = q * N := Int.mul_comm N q
      omega
    have h3 : q * (N - q) = q * N - q * q := Int.mul_sub q N q
    have h4 : r * (N - r) = r * N - r * r := Int.mul_sub r N r
    omega

theorem cyclic_shift_vertex_drop_attained (N r : Int) :
    r * (N - r) - (r - r) * (N - (r - r)) = r * (N - r) := by
  have h : r - r = 0 := by omega
  rw [h, Int.zero_mul, Int.sub_zero]

theorem manton_sharp_closed_iff (N M : Int) (hN : 2 ≤ N) :
    (∀ r : Int, 1 ≤ r → r < N → r * (N - r) < M * r) ↔ N ≤ M := by
  constructor
  · intro h
    have h1 := h 1 (by omega) (by omega)
    omega
  · intro hMN r hr1 hrN
    have hpos : 0 < r * (M - N + r) := Int.mul_pos (by omega) (by omega)
    have hid : M * r - r * (N - r) = r * (M - N + r) := by
      rw [Int.mul_comm M r, Int.mul_add, Int.mul_sub, Int.mul_sub]
      omega
    omega

theorem manton_sharp_open_iff (N M : Int) (hN : 2 ≤ N) :
    (∀ r : Int, 1 ≤ r → r < N → r * (N - r) ≤ M * r) ↔ N - 1 ≤ M := by
  constructor
  · intro h
    have h1 := h 1 (by omega) (by omega)
    omega
  · intro hMN r hr1 hrN
    have hnn : 0 ≤ r * (M - N + r) := Int.mul_nonneg (by omega) (by omega)
    have hid : M * r - r * (N - r) = r * (M - N + r) := by
      rw [Int.mul_comm M r, Int.mul_add, Int.mul_sub, Int.mul_sub]
      omega
    omega

/-! ## Section 3: Exact Combinatorial Descent (Quadratic Lemma 9) -/

theorem winding_swap_strict_descent (a b a' b' ma mb L0 : Int)
    (hm : ma - mb ≥ 2)
    (h1 : a' - b' > -L0) (h2 : b - a > -L0) (hL0 : L0 > 0) :
    let x1 := a' + L0 * ma - a
    let x2 := b' + L0 * mb - b
    let y1 := b' + L0 * (mb + 1) - a
    let y2 := a' + L0 * (ma - 1) - b
    y1 * y1 + y2 * y2 < x1 * x1 + x2 * x2 := by
  dsimp only
  let x1 := a' + L0 * ma - a
  let x2 := b' + L0 * mb - b
  let y1 := b' + L0 * (mb + 1) - a
  let y2 := a' + L0 * (ma - 1) - b
  change y1 * y1 + y2 * y2 < x1 * x1 + x2 * x2
  have hsum : x1 + x2 = y1 + y2 := by
    dsimp [x1, x2, y1, y2]; rw [Int.mul_add, Int.mul_sub, Int.mul_one]; omega
  have hident : ∀ u1 u2 v1 v2 : Int, u1 + u2 = v1 + v2 →
      (u1 * u1 + u2 * u2) - (v1 * v1 + v2 * v2) = 2 * ((u1 - v1) * (u1 - v2)) := by
    intro u1 u2 v1 v2 hs
    have hu2 : u2 = v1 + v2 - u1 := by omega
    rw [hu2]
    have hA : (v1 + v2 - u1) * (v1 + v2 - u1) =
              v1 * v1 + v2 * v2 + u1 * u1 + 2 * (v1 * v2) - 2 * (u1 * v1) - 2 * (u1 * v2) := by
      rw [Int.sub_mul (v1 + v2) u1 (v1 + v2 - u1), Int.mul_sub (v1 + v2) (v1 + v2) u1,
          Int.mul_sub u1 (v1 + v2) u1, Int.add_mul v1 v2 (v1 + v2), Int.mul_add v1 v1 v2,
          Int.mul_add v2 v1 v2, Int.add_mul v1 v2 u1, Int.mul_add u1 v1 v2]
      have c1 : v2 * v1 = v1 * v2 := Int.mul_comm v2 v1
      have c2 : v1 * u1 = u1 * v1 := Int.mul_comm v1 u1
      have c3 : v2 * u1 = u1 * v2 := Int.mul_comm v2 u1
      omega
    have hB : (u1 - v1) * (u1 - v2) = u1 * u1 - u1 * v2 - u1 * v1 + v1 * v2 := by
      rw [Int.sub_mul u1 v1 (u1 - v2), Int.mul_sub u1 u1 v2, Int.mul_sub v1 u1 v2]
      have c1 : v1 * u1 = u1 * v1 := Int.mul_comm v1 u1
      omega
    omega
  have hid := hident x1 x2 y1 y2 hsum
  have hd1 : x1 - y1 = (a' - b') + L0 * (ma - mb - 1) := by
    dsimp [x1, y1]
    have hdist : L0 * ma - L0 * (mb + 1) = L0 * (ma - mb - 1) := by
      rw [Int.mul_add, Int.mul_one, Int.mul_sub, Int.mul_sub, Int.mul_one]; omega
    omega
  have hd2 : x1 - y2 = L0 + (b - a) := by
    dsimp [x1, y2]; rw [Int.mul_sub, Int.mul_one]; omega
  have hmul : L0 ≤ L0 * (ma - mb - 1) := by
    have hnn : 0 ≤ L0 * (ma - mb - 2) := Int.mul_nonneg (by omega) (by omega)
    have hd : L0 * (ma - mb - 1) - L0 = L0 * (ma - mb - 2) := by
      have hm1 : ma - mb - 2 = (ma - mb - 1) - 1 := by omega
      rw [hm1, Int.mul_sub L0 (ma - mb - 1) 1, Int.mul_one]
    omega
  have hp1 : 0 < x1 - y1 := by omega
  have hp2 : 0 < x1 - y2 := by omega
  have hpos : 0 < (x1 - y1) * (x1 - y2) := Int.mul_pos hp1 hp2
  omega

theorem order_inversion_strict_descent (a b a' b' : Int)
    (hab : a < b) (hinv : a' > b') :
    (b' - a) * (b' - a) + (a' - b) * (a' - b) <
    (a' - a) * (a' - a) + (b' - b) * (b' - b) := by
  have hpos : 0 < (a' - b') * (b - a) := Int.mul_pos (by omega) (by omega)
  have h1 : (a' - a) * (a' - a) = a' * a' - 2 * (a' * a) + a * a := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; have := Int.mul_comm a a'; omega
  have h2 : (b' - b) * (b' - b) = b' * b' - 2 * (b' * b) + b * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; have := Int.mul_comm b b'; omega
  have h3 : (b' - a) * (b' - a) = b' * b' - 2 * (b' * a) + a * a := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; have := Int.mul_comm a b'; omega
  have h4 : (a' - b) * (a' - b) = a' * a' - 2 * (a' * b) + b * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; have := Int.mul_comm b a'; omega
  have h5 : (a' - b') * (b - a) = a' * b - a' * a - b' * b + b' * a := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  omega

/-! ## Section 4: Variational Flipped-Plaquette Coupling Identity & Universal Linear Closure -/

theorem flip_coupling_complete_square (N M x h : Int) :
    (N + M - 1) * (((N - 1) * x - N * h) * ((N - 1) * x - N * h) + (M - 1) * N * (h * h)) =
    (N - 1) * (N - 1) * (M - 1) * (x * x) +
    N * (((N + M - 1) * h - (N - 1) * x) * ((N + M - 1) * h - (N - 1) * x)) := by
  have hgen : ∀ K a : Int,
      K * ((a - N * h) * (a - N * h) + (K - N) * N * (h * h)) =
      (K - N) * (a * a) + N * ((K * h - a) * (K * h - a)) := by
    intro K a
    have hL : (a - N * h) * (a - N * h) + (K - N) * N * (h * h) =
              a * a - 2 * (a * N * h) + K * (N * (h * h)) := by
      rw [Int.sub_mul a (N * h) (a - N * h), Int.mul_sub a a (N * h), Int.mul_sub (N * h) a (N * h),
          Int.sub_mul K N N, Int.sub_mul (K * N) (N * N) (h * h)]
      have c1 : a * (N * h) = a * N * h := (Int.mul_assoc a N h).symm
      have c2 : N * h * a = a * N * h := by rw [Int.mul_comm (N * h) a, Int.mul_assoc]
      have c3 : N * h * (N * h) = N * (N * (h * h)) := by rw [Int.mul_assoc, mul_left_comm_int h N h]
      have c4 : K * N * (h * h) = K * (N * (h * h)) := Int.mul_assoc K N (h * h)
      have c5 : N * N * (h * h) = N * (N * (h * h)) := Int.mul_assoc N N (h * h)
      omega
    have hR : N * ((K * h - a) * (K * h - a)) =
              K * (K * (N * (h * h))) - 2 * (K * (a * N * h)) + N * (a * a) := by
      rw [Int.sub_mul (K * h) a (K * h - a), Int.mul_sub (K * h) (K * h) a, Int.mul_sub a (K * h) a,
          Int.mul_sub N, Int.mul_sub N, Int.mul_sub N]
      have c1 : N * (K * h * (K * h)) = K * (K * (N * (h * h))) := by
        have ha : K * h * (K * h) = K * (K * (h * h)) := by rw [Int.mul_assoc, mul_left_comm_int h K h]
        rw [ha, mul_left_comm_int N K, mul_left_comm_int N K]
      have c2 : N * (K * h * a) = K * (a * N * h) := by
        rw [Int.mul_assoc K h a, mul_left_comm_int N K (h * a), Int.mul_comm h a,
            mul_left_comm_int N a h, Int.mul_assoc a N h]
      have c3 : N * (a * (K * h)) = K * (a * N * h) := by rw [Int.mul_comm a (K * h)]; exact c2
      omega
    rw [hL, hR, Int.mul_add K, Int.mul_sub K, Int.sub_mul K N (a * a)]
    have c1 : K * (2 * (a * N * h)) = 2 * (K * (a * N * h)) := mul_left_comm_int K 2 _
    omega
  have hM : M - 1 = (N + M - 1) - N := by omega
  have hinst := hgen (N + M - 1) ((N - 1) * x)
  have ha2 : ((N + M - 1) - N) * (((N - 1) * x) * ((N - 1) * x)) =
             (N - 1) * (N - 1) * (M - 1) * (x * x) := by
    rw [← hM]
    have hsq : (N - 1) * x * ((N - 1) * x) = (N - 1) * (N - 1) * (x * x) := by
      rw [Int.mul_assoc, mul_left_comm_int x (N - 1) x, ← Int.mul_assoc]
    rw [hsq, Int.mul_comm (M - 1), mul_right_comm_int ((N - 1) * (N - 1)) (x * x) (M - 1)]
  calc (N + M - 1) * (((N - 1) * x - N * h) * ((N - 1) * x - N * h) + (M - 1) * N * (h * h))
      = (N + M - 1) * (((N - 1) * x - N * h) * ((N - 1) * x - N * h) + ((N + M - 1) - N) * N * (h * h)) := by
          rw [hM]
    _ = ((N + M - 1) - N) * (((N - 1) * x) * ((N - 1) * x)) +
        N * (((N + M - 1) * h - (N - 1) * x) * ((N + M - 1) * h - (N - 1) * x)) := hinst
    _ = (N - 1) * (N - 1) * (M - 1) * (x * x) +
        N * (((N + M - 1) * h - (N - 1) * x) * ((N + M - 1) * h - (N - 1) * x)) := by
          rw [ha2]

theorem flip_coupling_lower_bound (N M x h : Int) (hN : 0 ≤ N) :
    (N - 1) * (N - 1) * (M - 1) * (x * x) ≤
    (N + M - 1) * (((N - 1) * x - N * h) * ((N - 1) * x - N * h) + (M - 1) * N * (h * h)) := by
  rw [flip_coupling_complete_square]
  have hsq : 0 ≤ N * (((N + M - 1) * h - (N - 1) * x) * ((N + M - 1) * h - (N - 1) * x)) :=
    Int.mul_nonneg hN (int_sq_nonneg _)
  omega

theorem flip_concave_endpoint_ge_two (s D C_num C_den : Int)
    (hs0 : 0 ≤ s) (hsD : s ≤ D) (hC : C_den ≤ C_num) (hCd : 0 < C_den) :
    2 * C_den * D * D ≤
    C_den * D * D + C_den * D * s + C_num * (D * D - s * s) := by
  have h1 : 0 ≤ D - s := by omega
  have ha : C_den * D ≤ C_num * D := Int.mul_le_mul_of_nonneg_right hC (by omega)
  have hb : 0 ≤ C_num * s := Int.mul_nonneg (by omega) hs0
  have h2 : 0 ≤ C_num * (D + s) - C_den * D := by
    rw [Int.mul_add]; omega
  have hprod : 0 ≤ (D - s) * (C_num * (D + s) - C_den * D) := Int.mul_nonneg h1 h2
  have hexp : (D - s) * (C_num * (D + s) - C_den * D) =
              C_num * (D * D - s * s) - C_den * D * D + C_den * D * s := by
    rw [Int.mul_sub (D - s) (C_num * (D + s)) (C_den * D)]
    have c1 : (D - s) * (C_num * (D + s)) = C_num * (D * D - s * s) := by
      rw [mul_left_comm_int (D - s) C_num (D + s)]
      congr 1
      rw [Int.sub_mul D s (D + s), Int.mul_add D D s, Int.mul_add s D s]
      have cs : s * D = D * s := Int.mul_comm s D
      omega
    have c2 : (D - s) * (C_den * D) = C_den * D * D - C_den * D * s := by
      rw [Int.sub_mul D s (C_den * D), Int.mul_comm D (C_den * D), Int.mul_comm s (C_den * D)]
    omega
  have h2lhs : 2 * C_den * D * D = 2 * (C_den * D * D) := by
    rw [Int.mul_assoc 2 C_den D, Int.mul_assoc 2 (C_den * D) D]
  omega

theorem flip_coupling_ge_one (N M : Int) (hN : 4 ≤ N) (hM : 12 * N ≤ 5 * M) :
    2 * (N + M - 1) ≤ (N - 1) * (M - 1) := by
  have hM10 : 10 ≤ M := by omega
  have hprod : 7 ≤ (N - 3) * (M - 3) := by
    have h1 : 1 * 7 ≤ (N - 3) * (M - 3) :=
      Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    omega
  have hid : (N - 1) * (M - 1) - 2 * (N + M - 1) = (N - 3) * (M - 3) - 6 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub,
        Int.mul_one, Int.one_mul]
    omega
  omega

theorem coupling_plus_half_linear_lb (N M : Int) (hN : 10 ≤ N) (hM : 12 * N ≤ 5 * M) :
    24 * N * (N + M - 1) < 35 * ((N - 1) * (M - 1) + (N + M - 1)) := by
  have hsimp : (N - 1) * (M - 1) + (N + M - 1) = N * M := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.one_mul]; omega
  rw [hsimp]
  have hNM : 12 * (N * N) ≤ 5 * (N * M) := by
    have hle := Int.mul_le_mul_of_nonneg_left hM (by omega : 0 ≤ N)
    have c1 : N * (12 * N) = 12 * (N * N) := mul_left_comm_int N 12 N
    have c2 : N * (5 * M) = 5 * (N * M) := mul_left_comm_int N 5 M
    rw [c1, c2] at hle
    exact hle
  have hNN : 100 ≤ N * N := by
    have hle := Int.mul_le_mul hN hN (by omega) (by omega)
    omega
  have hlhs : 24 * N * (N + M - 1) = 24 * (N * N) + 24 * (N * M) - 24 * N := by
    rw [Int.mul_sub, Int.mul_add, Int.mul_one, Int.mul_assoc 24 N N, Int.mul_assoc 24 N M]
  omega

theorem universal_vortex_closure_N_ge_10 (N M : Int) (hN : 10 ≤ N)
    (hM : 98696 * N ≤ 40000 * M) :
    5 * (192 * (N - 1) + 35 * N) < 3 * 192 * M := by
  have hmul : 576 * (98696 * N) ≤ 576 * (40000 * M) :=
    Int.mul_le_mul_of_nonneg_left hM (by omega)
  omega

theorem cos_theta_gt_three_fifths (N : Int) (hN : 10 ≤ N) :
    9 * (6 * N) < 25 * (6 * N - 35) := by
  omega

theorem su3_M8_no_flip_rational :
    (98697 : Int) * 10 < 17 * 60000 := by
  omega

theorem su3_M1_witness_pos : (2 : Int) * 2 < 5 := by
  omega

/-- Uniform M = 1 Manton cyclic-shift obstruction gap numerator:
    for every N >= 3, 25 N^2 - 100 N + 81 >= 6 > 0, certifying
    E_M[V^(0)] - E_M[U^(0)] = 2 pi^2 (25 N^2 - 100 N + 81) / (25 N^2) > 0. -/
theorem manton_M1_gap_pos (N : Int) (hN : 3 ≤ N) :
    6 ≤ 25 * (N * N) - 100 * N + 81 := by
  by_cases h3 : N = 3
  · subst h3; omega
  · have h4 : 4 ≤ N := by omega
    have hprod : 0 ≤ N * (N - 4) := Int.mul_nonneg (by omega) (by omega)
    have hid : 25 * (N * N) - 100 * N = 25 * (N * (N - 4)) := by
      rw [Int.mul_sub, Int.mul_sub]
      have h1 : 25 * (N * 4) = 100 * N := by
        rw [Int.mul_comm N 4, ← Int.mul_assoc]; rfl
      rw [h1]
    omega

end SFGlobalMin
