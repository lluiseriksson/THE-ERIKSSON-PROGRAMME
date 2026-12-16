/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-5NEKGFWW4W991VKP/
  Paper: Exact Effective-Resistance Criteria for Quantum-Classical Collapse, Weighted Chained-Bell Phase Transitions, and Signed-Laplacian Duality in Nonlocal XOR Games
  Source: papers/2026/12/5N/ARR-2026-5NEKGFWW4W991VKP/src/lean/TsirelsonResistance/CoreAlgebra.lean (2026-12-16)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  TsirelsonResistance/CoreAlgebra.lean
  Standalone pure-`Init` Lean 4.36.0 formalization (zero Mathlib, zero unfinished
  proofs, zero native decision procedures, strictly within `{propext, Quot.sound}`).

  Machine-checks 38 universal integer and cleared-denominator algebraic theorems
  supporting:
    "Exact Effective-Resistance Criteria for Quantum-Classical Collapse,
     Weighted Chained-Bell Phase Transitions, and Signed-Laplacian Duality
     in Nonlocal XOR Games"
-/

namespace TsirelsonResistance

-- ==========================================================================
-- Section 1: Finite Sums over `Nat -> Int` (9 theorems)
-- ==========================================================================

def finSum (f : Nat -> Int) : Nat -> Int
  | 0     => 0
  | n + 1 => finSum f n + f n

@[simp] theorem finSum_zero (f : Nat -> Int) : finSum f 0 = 0 := rfl

@[simp] theorem finSum_succ (f : Nat -> Int) (n : Nat) :
    finSum f (n + 1) = finSum f n + f n := rfl

theorem finSum_add (f g : Nat -> Int) : ∀ n,
    finSum (fun i => f i + g i) n = finSum f n + finSum g n
  | 0 => by simp
  | n + 1 => by simp [finSum_succ, finSum_add f g n]; omega

theorem finSum_sub (f g : Nat -> Int) : ∀ n,
    finSum (fun i => f i - g i) n = finSum f n - finSum g n
  | 0 => by simp
  | n + 1 => by simp [finSum_succ, finSum_sub f g n]; omega

theorem finSum_const_mul (c : Int) (f : Nat -> Int) : ∀ n,
    finSum (fun i => c * f i) n = c * finSum f n
  | 0 => by simp
  | n + 1 => by simp [finSum_succ, finSum_const_mul c f n, Int.mul_add]

theorem finSum_mul_const (f : Nat -> Int) (c : Int) : ∀ n,
    finSum (fun i => f i * c) n = finSum f n * c
  | 0 => by simp
  | n + 1 => by simp [finSum_succ, finSum_mul_const f c n, Int.add_mul]

theorem finSum_nonneg (f : Nat -> Int) : ∀ n,
    (∀ i, i < n -> 0 <= f i) -> 0 <= finSum f n
  | 0, _ => Int.le_refl 0
  | n + 1, h =>
      Int.add_nonneg
        (finSum_nonneg f n (fun i hi => h i (Nat.lt_succ_of_lt hi)))
        (h n (Nat.lt_succ_self n))

theorem finSum_le_finSum (f g : Nat -> Int) : ∀ n,
    (∀ i, i < n -> f i <= g i) -> finSum f n <= finSum g n
  | 0, _ => Int.le_refl 0
  | n + 1, h =>
      Int.add_le_add
        (finSum_le_finSum f g n (fun i hi => h i (Nat.lt_succ_of_lt hi)))
        (h n (Nat.lt_succ_self n))

theorem finSum_const (c : Int) : ∀ n,
    finSum (fun _ => c) n = (n : Int) * c
  | 0 => by simp
  | n + 1 => by
      rw [finSum_succ, finSum_const c n]
      have h1 : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      rw [h1, Int.add_mul, Int.one_mul]

-- ==========================================================================
-- Section 2: Squares, Lagrange Identity, Cauchy-Schwarz, Series Resistance (6 theorems)
-- ==========================================================================

theorem sq_nonneg (a : Int) : 0 <= a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 <= -a := Int.neg_nonneg_of_nonpos h
    have hmul : 0 <= (-a) * (-a) := Int.mul_nonneg h' h'
    rw [Int.neg_mul_neg] at hmul
    exact hmul

theorem two_mul_le_sq_add_sq (a b : Int) : 2 * (a * b) <= a * a + b * b := by
  have hid : a * a + b * b - 2 * (a * b) = (a - b) * (a - b) := by
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_comm b a]; omega
  exact Int.le_of_sub_nonneg (hid ▸ sq_nonneg (a - b))

private theorem lagrange_cross_identity (a b c d : Int) :
    (a * a) * (d * d) + (c * c) * (b * b) - 2 * ((a * b) * (c * d))
      = (a * d - c * b) * (a * d - c * b) := by
  have h1 : (a * d) * (a * d) = (a * a) * (d * d) := by ac_rfl
  have h2 : (c * b) * (c * b) = (c * c) * (b * b) := by ac_rfl
  have h3 : (a * d) * (c * b) = (a * b) * (c * d) := by ac_rfl
  have h4 : (c * b) * (a * d) = (a * b) * (c * d) := by ac_rfl
  simp only [Int.mul_sub, Int.sub_mul, h1, h2, h3, h4]
  omega

theorem finSum_lagrange (a b : Nat -> Int) : ∀ n,
    finSum (fun i => a i * a i) n * finSum (fun i => b i * b i) n
      - finSum (fun i => a i * b i) n * finSum (fun i => a i * b i) n
    = finSum (fun i => finSum (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i)) i) n
  | 0 => by simp
  | n + 1 => by
      have ih := finSum_lagrange a b n
      simp only [finSum_succ]
      let A2 := finSum (fun i => a i * a i) n
      let B2 := finSum (fun i => b i * b i) n
      let AB := finSum (fun i => a i * b i) n
      let an := a n
      let bn := b n
      have hterm : (A2 + an * an) * (B2 + bn * bn) - (AB + an * bn) * (AB + an * bn)
          = (A2 * B2 - AB * AB) + (A2 * (bn * bn) + (an * an) * B2 - 2 * (AB * (an * bn))) := by
        have hdiag : (an * an) * (bn * bn) = (an * bn) * (an * bn) := by ac_rfl
        have hc : (an * bn) * AB = AB * (an * bn) := by ac_rfl
        simp only [Int.add_mul, Int.mul_add, hdiag, hc]
        omega
      have hcross : A2 * (bn * bn) + (an * an) * B2 - 2 * (AB * (an * bn))
          = finSum (fun j => (an * b j - a j * bn) * (an * b j - a j * bn)) n := by
        have hsum1 : finSum (fun j => (a j * a j) * (bn * bn)) n = A2 * (bn * bn) :=
          finSum_mul_const (fun j => a j * a j) (bn * bn) n
        have hsum2 : finSum (fun j => (an * an) * (b j * b j)) n = (an * an) * B2 :=
          finSum_const_mul (an * an) (fun j => b j * b j) n
        have hsum3 : finSum (fun j => 2 * ((a j * b j) * (an * bn))) n = 2 * (AB * (an * bn)) := by
          rw [finSum_const_mul 2, finSum_mul_const]
        rw [<- hsum1, <- hsum2, <- hsum3, <- finSum_add, <- finSum_sub]
        have heq : (fun j => (a j * a j) * (bn * bn) + (an * an) * (b j * b j) - 2 * ((a j * b j) * (an * bn)))
            = (fun j => (an * b j - a j * bn) * (an * b j - a j * bn)) := by
          funext j
          have hlc := lagrange_cross_identity (a j) (b j) an bn
          have hneg : (a j * bn - an * b j) * (a j * bn - an * b j)
              = (an * b j - a j * bn) * (an * b j - a j * bn) := by
            have hn : a j * bn - an * b j = -(an * b j - a j * bn) := by omega
            rw [hn, Int.neg_mul_neg]
          rw [hlc, hneg]
        rw [heq]
      rw [hterm, ih, hcross]

theorem finSum_cauchy_schwarz (a b : Nat -> Int) (n : Nat) :
    finSum (fun i => a i * b i) n * finSum (fun i => a i * b i) n
      <= finSum (fun i => a i * a i) n * finSum (fun i => b i * b i) n := by
  have hlag := finSum_lagrange a b n
  have hnn : 0 <= finSum (fun i => finSum (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i)) i) n :=
    finSum_nonneg _ n (fun i _ => finSum_nonneg _ i (fun j _ => sq_nonneg _))
  exact Int.le_of_sub_nonneg (hlag ▸ hnn)

private theorem nonneg_of_pos_mul_nonneg (a b : Int) (ha : 0 < a) (hab : 0 <= a * b) : 0 <= b := by
  cases b with
  | ofNat n => exact Int.natCast_nonneg n
  | negSucc j =>
      have hneg : a * Int.negSucc j < 0 := Int.mul_neg_of_pos_of_neg ha (Int.negSucc_lt_zero j)
      exact absurd (Int.lt_of_le_of_lt hab hneg) (Int.lt_irrefl 0)

private theorem zero_or_pos_of_nonneg (a : Int) (ha : 0 <= a) : a = 0 ∨ 0 < a := by
  cases a with
  | ofNat n =>
      cases n with
      | zero => exact Or.inl rfl
      | succ m => exact Or.inr (Int.ofNat_lt.mpr (Nat.succ_pos m))
  | negSucc j =>
      exact absurd (Int.lt_of_le_of_lt ha (Int.negSucc_lt_zero j)) (Int.lt_irrefl 0)

private theorem weighted_cs_cross_fac (ri wi rk wk di dk R : Int)
    (hpi : ri * wi = R) (hpk : rk * wk = R) :
    (wi * rk) * (ri * (wk * (dk * dk)) + rk * (wi * (di * di)) - 2 * (R * (di * dk)))
      = (wi * rk * di - R * dk) * (wi * rk * di - R * dk) := by
  have hRR : R * R = (wi * rk) * (ri * wk) := by
    calc R * R = (ri * wi) * (rk * wk) := by rw [hpi, hpk]
      _ = (wi * rk) * (ri * wk) := by ac_rfl
  have ht1 : (wi * rk * di) * (wi * rk * di) = (wi * rk) * (rk * (wi * (di * di))) := by ac_rfl
  have ht2 : (R * dk) * (R * dk) = (wi * rk) * (ri * (wk * (dk * dk))) := by
    have ha : (R * dk) * (R * dk) = (R * R) * (dk * dk) := by ac_rfl
    rw [ha, hRR]; ac_rfl
  have ht3 : (wi * rk * di) * (R * dk) = (wi * rk) * (R * (di * dk)) := by ac_rfl
  have ht4 : (R * dk) * (wi * rk * di) = (wi * rk) * (R * (di * dk)) := by ac_rfl
  have ht5 : (wi * rk) * (2 * (R * (di * dk))) = 2 * ((wi * rk) * (R * (di * dk))) := by ac_rfl
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, ht1, ht2, ht3, ht4, ht5]
  omega

private theorem weighted_cs_step_id (Sr Swd2 Sd rk wk dk R : Int) (hpk : rk * wk = R) :
    (Sr + rk) * (Swd2 + wk * (dk * dk)) - R * ((Sd + dk) * (Sd + dk))
      = (Sr * Swd2 - R * (Sd * Sd)) + (Sr * (wk * (dk * dk)) + rk * Swd2 - 2 * (R * (Sd * dk))) := by
  have hdiag : rk * (wk * (dk * dk)) = R * (dk * dk) := by rw [<- Int.mul_assoc, hpk]
  have hc : R * (dk * Sd) = R * (Sd * dk) := by ac_rfl
  simp only [Int.add_mul, Int.mul_add, hdiag, hc]
  omega

theorem finSum_weighted_cauchy_schwarz (r w d : Nat -> Int) (R : Int) (n : Nat)
    (hprod : ∀ i, i < n -> r i * w i = R)
    (hr : ∀ i, i < n -> 0 <= r i) (hw : ∀ i, i < n -> 0 <= w i) :
    R * (finSum d n * finSum d n) <= finSum r n * finSum (fun i => w i * (d i * d i)) n := by
  induction n with
  | zero =>
      simp only [finSum_zero, Int.mul_zero]
      exact Int.le_refl 0
  | succ k ih =>
      have ih' := ih
        (fun i hi => hprod i (Nat.lt_succ_of_lt hi))
        (fun i hi => hr i (Nat.lt_succ_of_lt hi))
        (fun i hi => hw i (Nat.lt_succ_of_lt hi))
      simp only [finSum_succ]
      let Sr := finSum r k
      let Swd2 := finSum (fun i => w i * (d i * d i)) k
      let Sd := finSum d k
      have hpk : r k * w k = R := hprod k (Nat.lt_succ_self k)
      have hrk : 0 <= r k := hr k (Nat.lt_succ_self k)
      have hwk : 0 <= w k := hw k (Nat.lt_succ_self k)
      have hcross_nn : 0 <= Sr * (w k * (d k * d k)) + r k * Swd2 - 2 * (R * (Sd * d k)) := by
        have hs1 : finSum (fun i => r i * (w k * (d k * d k))) k = Sr * (w k * (d k * d k)) :=
          finSum_mul_const r (w k * (d k * d k)) k
        have hs2 : finSum (fun i => r k * (w i * (d i * d i))) k = r k * Swd2 :=
          finSum_const_mul (r k) (fun i => w i * (d i * d i)) k
        have hs3 : finSum (fun i => 2 * (R * (d i * d k))) k = 2 * (R * (Sd * d k)) := by
          rw [finSum_const_mul 2, finSum_const_mul R, finSum_mul_const]
        rw [<- hs1, <- hs2, <- hs3, <- finSum_add, <- finSum_sub]
        apply finSum_nonneg
        intro i hi
        have hpi : r i * w i = R := hprod i (Nat.lt_succ_of_lt hi)
        have hri : 0 <= r i := hr i (Nat.lt_succ_of_lt hi)
        have hwi : 0 <= w i := hw i (Nat.lt_succ_of_lt hi)
        have hfac := weighted_cs_cross_fac (r i) (w i) (r k) (w k) (d i) (d k) R hpi hpk
        rcases zero_or_pos_of_nonneg (w i) hwi with hwi0 | hwi_pos
        · have hR0 : R = 0 := by rw [<- hpi, hwi0, Int.mul_zero]
          rw [hR0, Int.zero_mul, Int.mul_zero, Int.sub_zero]
          exact Int.add_nonneg
            (Int.mul_nonneg hri (Int.mul_nonneg hwk (sq_nonneg (d k))))
            (Int.mul_nonneg hrk (Int.mul_nonneg hwi (sq_nonneg (d i))))
        · rcases zero_or_pos_of_nonneg (r k) hrk with hrk0 | hrk_pos
          · have hR0 : R = 0 := by rw [<- hpk, hrk0, Int.zero_mul]
            rw [hR0, Int.zero_mul, Int.mul_zero, Int.sub_zero]
            exact Int.add_nonneg
              (Int.mul_nonneg hri (Int.mul_nonneg hwk (sq_nonneg (d k))))
              (Int.mul_nonneg hrk (Int.mul_nonneg hwi (sq_nonneg (d i))))
          · have hsqnn : 0 <= (w i * r k) * (r i * (w k * (d k * d k)) + r k * (w i * (d i * d i)) - 2 * (R * (d i * d k))) :=
              hfac.symm ▸ sq_nonneg _
            exact nonneg_of_pos_mul_nonneg (w i * r k) _ (Int.mul_pos hwi_pos hrk_pos) hsqnn
      have hstep := weighted_cs_step_id Sr Swd2 Sd (r k) (w k) (d k) R hpk
      have hih_nn : 0 <= Sr * Swd2 - R * (Sd * Sd) := Int.sub_nonneg_of_le ih'
      exact Int.le_of_sub_nonneg (hstep ▸ Int.add_nonneg hih_nn hcross_nn)

theorem series_resistance_collapse_sq (r w d : Nat -> Int) (R wm : Int) (n : Nat)
    (hprod : ∀ i, i < n -> r i * w i = R)
    (hr : ∀ i, i < n -> 0 <= r i) (hw : ∀ i, i < n -> 0 <= w i)
    (hthresh : wm * finSum r n <= R) :
    wm * (finSum r n * (finSum d n * finSum d n))
      <= finSum r n * finSum (fun i => w i * (d i * d i)) n := by
  have hcs := finSum_weighted_cauchy_schwarz r w d R n hprod hr hw
  have h1 : wm * finSum r n * (finSum d n * finSum d n) <= R * (finSum d n * finSum d n) :=
    Int.mul_le_mul_of_nonneg_right hthresh (sq_nonneg (finSum d n))
  rw [Int.mul_assoc] at h1
  exact Int.le_trans h1 hcs

-- ==========================================================================
-- Section 3: Signed-Laplacian Collapse & Even-Clique Rank-1 Identity (5 theorems)
-- ==========================================================================

theorem dirichlet_edge_identity (w x y : Int) :
    2 * (w * (x * y)) = w * (x * x + y * y) - w * ((x - y) * (x - y)) := by
  have hc : y * x = x * y := by ac_rfl
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, hc]
  omega

theorem signed_spin_gauge_edge (sig w su sv xu xv : Int)
    (hsu : su * su = 1) (hsv : sv * sv = 1) :
    (sig * su * sv * w) * ((su * xu - sv * xv) * (su * xu - sv * xv))
      = (sig * su * sv * w) * (xu * xu + xv * xv) - 2 * (sig * w * (xu * xv)) := by
  have hsu2 : (su * xu) * (su * xu) = xu * xu := by
    have ha : (su * xu) * (su * xu) = (su * su) * (xu * xu) := by ac_rfl
    rw [ha, hsu, Int.one_mul]
  have hsv2 : (sv * xv) * (sv * xv) = xv * xv := by
    have ha : (sv * xv) * (sv * xv) = (sv * sv) * (xv * xv) := by ac_rfl
    rw [ha, hsv, Int.one_mul]
  have hcr1 : (su * xu) * (sv * xv) = (su * sv) * (xu * xv) := by ac_rfl
  have hcr2 : (sv * xv) * (su * xu) = (su * sv) * (xu * xv) := by ac_rfl
  have hss : (sig * su * sv * w) * ((su * sv) * (xu * xv)) = sig * w * (xu * xv) := by
    have ha : (sig * su * sv * w) * ((su * sv) * (xu * xv))
        = (su * su) * (sv * sv) * (sig * w * (xu * xv)) := by ac_rfl
    rw [ha, hsu, hsv, Int.one_mul, Int.one_mul]
  simp only [Int.mul_sub, Int.sub_mul, hsu2, hsv2, hcr1, hcr2, Int.mul_add, hss]
  omega

theorem even_clique_rank1_quad (k : Nat) (x y : Nat -> Int) :
    let Sx := finSum x k
    let Sy := finSum y k
    let Sx2 := finSum (fun i => x i * x i) k
    let Sy2 := finSum (fun i => y i * y i) k
    ((k : Int) * (Sx2 + Sy2) - 2 * (Sx * Sy))
      - ((k : Int) * (Sx2 + Sy2) - Sx * Sx - Sy * Sy)
    = (Sx - Sy) * (Sx - Sy) := by
  dsimp only
  have hc : finSum y k * finSum x k = finSum x k * finSum y k := by ac_rfl
  simp only [Int.mul_sub, Int.sub_mul, hc]
  omega

theorem even_clique_collapse_psd (k : Nat) (x y : Nat -> Int) :
    let Sx := finSum x k
    let Sy := finSum y k
    let Sx2 := finSum (fun i => x i * x i) k
    let Sy2 := finSum (fun i => y i * y i) k
    (k : Int) * (Sx2 + Sy2) - Sx * Sx - Sy * Sy
      <= (k : Int) * (Sx2 + Sy2) - 2 * (Sx * Sy) := by
  dsimp only
  exact Int.le_of_sub_nonneg (even_clique_rank1_quad k x y ▸ sq_nonneg _)

theorem universal_lb_completion_of_square (Q2 Q4 t : Int) :
    36 * (Q2 * Q2) - (12 * Q2 * (Q4 * t) - (Q4 * t) * (Q4 * t))
      = (Q4 * t - 6 * Q2) * (Q4 * t - 6 * Q2) := by
  have h1 : (6 * Q2) * (6 * Q2) = 36 * (Q2 * Q2) := by
    have ha : (6 * Q2) * (6 * Q2) = (6 * 6) * (Q2 * Q2) := by ac_rfl
    rw [ha]; rfl
  have h2 : (Q4 * t) * (6 * Q2) = 6 * (Q2 * (Q4 * t)) := by ac_rfl
  have h3 : (6 * Q2) * (Q4 * t) = 6 * (Q2 * (Q4 * t)) := by ac_rfl
  have h4 : 12 * Q2 * (Q4 * t) = 12 * (Q2 * (Q4 * t)) := by ac_rfl
  simp only [Int.mul_sub, Int.sub_mul, h1, h2, h3, h4]
  omega

-- ==========================================================================
-- Section 4: Exact C_3 & Parameshvara 4-Weight CHSH Pythagorean Identities (6 theorems)
-- ==========================================================================

theorem c3_excess_exact_square (w1 w2 w3 : Int) :
    (w1 * w1) * (w2 * w2) + (w1 * w1 + w2 * w2) * (w3 * w3)
      - 2 * w1 * w2 * w3 * (w1 + w2 - w3)
    = (w1 * w2 - (w1 + w2) * w3) * (w1 * w2 - (w1 + w2) * w3) := by
  have h1 : (w1 * w2) * (w1 * w2) = (w1 * w1) * (w2 * w2) := by ac_rfl
  have h2 : (w1 * w2) * (w1 * w3) = (w1 * w1) * (w2 * w3) := by ac_rfl
  have h3 : (w1 * w3) * (w1 * w2) = (w1 * w1) * (w2 * w3) := by ac_rfl
  have h4 : 2 * w1 * w2 * w3 * w1 = 2 * ((w1 * w1) * (w2 * w3)) := by ac_rfl
  have h5 : (w1 * w2) * (w2 * w3) = (w2 * w2) * (w1 * w3) := by ac_rfl
  have h6 : (w2 * w3) * (w1 * w2) = (w2 * w2) * (w1 * w3) := by ac_rfl
  have h7 : 2 * w1 * w2 * w3 * w2 = 2 * ((w2 * w2) * (w1 * w3)) := by ac_rfl
  have h8 : (w1 * w3) * (w1 * w3) = (w1 * w1) * (w3 * w3) := by ac_rfl
  have h9 : (w2 * w3) * (w2 * w3) = (w2 * w2) * (w3 * w3) := by ac_rfl
  have h10 : (w1 * w3) * (w2 * w3) = (w1 * w2) * (w3 * w3) := by ac_rfl
  have h11 : (w2 * w3) * (w1 * w3) = (w1 * w2) * (w3 * w3) := by ac_rfl
  have h12 : 2 * w1 * w2 * w3 * w3 = 2 * ((w1 * w2) * (w3 * w3)) := by ac_rfl
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul,
             h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
  omega

theorem c3_quantum_ge_classical_cleared (w1 w2 w3 : Int) :
    2 * w1 * w2 * w3 * (w1 + w2 - w3)
      <= (w1 * w1) * (w2 * w2) + (w1 * w1 + w2 * w2) * (w3 * w3) :=
  Int.le_of_sub_nonneg (c3_excess_exact_square w1 w2 w3 ▸ sq_nonneg _)

theorem c4_one_alpha_pythagorean (a : Int) :
    (1 + a) * (1 + a) * (1 + a) - a * ((3 - a) * (3 - a)) = (1 - 3 * a) * (1 - 3 * a) := by
  have h1 : (3 * a) * (3 * a) = 9 * (a * a) := by
    have ha : (3 * a) * (3 * a) = (3 * 3) * (a * a) := by ac_rfl
    rw [ha]; rfl
  have h2 : a * (3 * a) = 3 * (a * a) := by ac_rfl
  have h3 : a * (a * 3) = 3 * (a * a) := by ac_rfl
  have h4 : (a * a) * a = a * (a * a) := by ac_rfl
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.one_mul, Int.mul_one,
             h1, h2, h3, h4]
  omega

theorem c4_one_alpha_quantum_ge_classical (a : Int) :
    a * ((3 - a) * (3 - a)) <= (1 + a) * (1 + a) * (1 + a) :=
  Int.le_of_sub_nonneg (c4_one_alpha_pythagorean a ▸ sq_nonneg _)

theorem c4_aabb_reduction (a b : Int) :
    (a * a + b * b) * (a * b + b * a) * (a * b + b * a)
      = 4 * (a * a + b * b) * (a * a * b * b) := by
  have h2ab : a * b + b * a = 2 * (a * b) := by rw [Int.mul_comm b a]; omega
  rw [h2ab]
  have h4 : (a * a + b * b) * (2 * (a * b)) * (2 * (a * b))
      = (2 * 2) * (a * a + b * b) * (a * a * b * b) := by ac_rfl
  rw [h4]; rfl

theorem c4_parameshvara_pythagorean (w1 w2 w3 w4 : Int) :
    (w1 * w2 + w3 * w4) * (w1 * w3 + w2 * w4) * (w1 * w4 + w2 * w3)
      - w1 * w2 * w3 * w4 * ((w1 + w2 + w3 - w4) * (w1 + w2 + w3 - w4))
    = (w1 * w2 * w3 - (w1 * w2 + w2 * w3 + w3 * w1) * w4)
      * (w1 * w2 * w3 - (w1 * w2 + w2 * w3 + w3 * w1) * w4) := by
  let P := w1 * w2 * w3
  let S := w1 + w2 + w3
  let Q := w1 * w2 + w2 * w3 + w3 * w1
  have hc0 : (w1 * w2) * (w1 * w3) * (w2 * w3) = P * P := by dsimp only [P]; ac_rfl
  have hS2 : S * S - 2 * Q = w1 * w1 + w2 * w2 + w3 * w3 := by
    dsimp only [S, Q]
    have c1 : w2 * w1 = w1 * w2 := by ac_rfl
    have c2 : w3 * w2 = w2 * w3 := by ac_rfl
    have c3 : w1 * w3 = w3 * w1 := by ac_rfl
    simp only [Int.add_mul, Int.mul_add, c1, c2, c3]; omega
  have hc1 : (w1 * w2) * (w1 * w3) * w1 + (w1 * w2) * w2 * (w2 * w3) + w3 * (w1 * w3) * (w2 * w3)
      = P * (S * S - 2 * Q) := by
    rw [hS2, Int.mul_add, Int.mul_add]
    have t1 : (w1 * w2) * (w1 * w3) * w1 = P * (w1 * w1) := by dsimp only [P]; ac_rfl
    have t2 : (w1 * w2) * w2 * (w2 * w3) = P * (w2 * w2) := by dsimp only [P]; ac_rfl
    have t3 : w3 * (w1 * w3) * (w2 * w3) = P * (w3 * w3) := by dsimp only [P]; ac_rfl
    rw [t1, t2, t3]
  have hQ2 : Q * Q - 2 * (P * S)
      = (w1 * w2) * (w1 * w2) + (w2 * w3) * (w2 * w3) + (w3 * w1) * (w3 * w1) := by
    dsimp only [Q, P, S]
    have a1 : (w1 * w2) * (w2 * w3) = w1 * w2 * w3 * w2 := by ac_rfl
    have a2 : (w2 * w3) * (w1 * w2) = w1 * w2 * w3 * w2 := by ac_rfl
    have a3 : (w2 * w3) * (w3 * w1) = w1 * w2 * w3 * w3 := by ac_rfl
    have a4 : (w3 * w1) * (w2 * w3) = w1 * w2 * w3 * w3 := by ac_rfl
    have a5 : (w3 * w1) * (w1 * w2) = w1 * w2 * w3 * w1 := by ac_rfl
    have a6 : (w1 * w2) * (w3 * w1) = w1 * w2 * w3 * w1 := by ac_rfl
    simp only [Int.add_mul, Int.mul_add, a1, a2, a3, a4, a5, a6]; omega
  have hc2 : (w1 * w2) * w2 * w1 + w3 * (w1 * w3) * w1 + w3 * w2 * (w2 * w3)
      = Q * Q - 2 * (P * S) := by
    rw [hQ2]
    have t1 : (w1 * w2) * w2 * w1 = (w1 * w2) * (w1 * w2) := by ac_rfl
    have t2 : w3 * (w1 * w3) * w1 = (w3 * w1) * (w3 * w1) := by ac_rfl
    have t3 : w3 * w2 * (w2 * w3) = (w2 * w3) * (w2 * w3) := by ac_rfl
    rw [t1, t2, t3]; omega
  have hc3 : w3 * w2 * w1 = P := by dsimp only [P]; ac_rfl
  have hexp : (w1 * w2 + w3 * w4) * (w1 * w3 + w2 * w4) * (w1 * w4 + w2 * w3)
      = (w1 * w2) * (w1 * w3) * (w2 * w3)
        + ((w1 * w2) * (w1 * w3) * w1 + (w1 * w2) * w2 * (w2 * w3) + w3 * (w1 * w3) * (w2 * w3)) * w4
        + ((w1 * w2) * w2 * w1 + w3 * (w1 * w3) * w1 + w3 * w2 * (w2 * w3)) * (w4 * w4)
        + (w3 * w2 * w1) * (w4 * (w4 * w4)) := by
    have m1 : (w1 * w2) * (w1 * w3) * (w1 * w4) = (w1 * w2) * (w1 * w3) * w1 * w4 := by ac_rfl
    have m2 : (w1 * w2) * (w2 * w4) * (w1 * w4) = (w1 * w2) * w2 * w1 * (w4 * w4) := by ac_rfl
    have m3 : (w1 * w2) * (w2 * w4) * (w2 * w3) = (w1 * w2) * w2 * (w2 * w3) * w4 := by ac_rfl
    have m4 : (w3 * w4) * (w1 * w3) * (w1 * w4) = w3 * (w1 * w3) * w1 * (w4 * w4) := by ac_rfl
    have m5 : (w3 * w4) * (w1 * w3) * (w2 * w3) = w3 * (w1 * w3) * (w2 * w3) * w4 := by ac_rfl
    have m6 : (w3 * w4) * (w2 * w4) * (w1 * w4) = w3 * w2 * w1 * (w4 * (w4 * w4)) := by ac_rfl
    have m7 : (w3 * w4) * (w2 * w4) * (w2 * w3) = w3 * w2 * (w2 * w3) * (w4 * w4) := by ac_rfl
    simp only [Int.add_mul, Int.mul_add, m1, m2, m3, m4, m5, m6, m7]
    omega
  rw [hexp, hc0, hc1, hc2, hc3]
  have hsub1 : w1 * w2 * w3 * w4 * ((S - w4) * (S - w4))
      = P * (S * S) * w4 - 2 * (P * S) * (w4 * w4) + P * (w4 * (w4 * w4)) := by
    dsimp only [P]
    have t1 : (w1 * w2 * w3 * w4) * (S * S) = w1 * w2 * w3 * (S * S) * w4 := by ac_rfl
    have t2 : (w1 * w2 * w3 * w4) * (S * w4) = (w1 * w2 * w3 * S) * (w4 * w4) := by ac_rfl
    have t3 : (w1 * w2 * w3 * w4) * (w4 * S) = (w1 * w2 * w3 * S) * (w4 * w4) := by ac_rfl
    have t4 : (w1 * w2 * w3 * w4) * (w4 * w4) = w1 * w2 * w3 * (w4 * (w4 * w4)) := by ac_rfl
    have t5 : 2 * (w1 * w2 * w3 * S) * (w4 * w4) = 2 * ((w1 * w2 * w3 * S) * (w4 * w4)) := by ac_rfl
    simp only [Int.mul_sub, Int.sub_mul, t1, t2, t3, t4, t5]
    omega
  have hrhs : (P - Q * w4) * (P - Q * w4) = P * P - 2 * (P * Q) * w4 + (Q * Q) * (w4 * w4) := by
    have t1 : (Q * w4) * (Q * w4) = (Q * Q) * (w4 * w4) := by ac_rfl
    have t2 : P * (Q * w4) = (P * Q) * w4 := by ac_rfl
    have t3 : (Q * w4) * P = (P * Q) * w4 := by ac_rfl
    have t4 : 2 * (P * Q) * w4 = 2 * ((P * Q) * w4) := by ac_rfl
    simp only [Int.mul_sub, Int.sub_mul, t1, t2, t3, t4]
    omega
  have h1 : P * (2 * Q) * w4 = 2 * (P * Q) * w4 := by ac_rfl
  rw [hsub1, hrhs]
  simp only [Int.mul_sub, Int.sub_mul, h1]
  omega

-- ==========================================================================
-- Section 5: Critical Scaling & Abel-Summation Cycle-Ratio Identities (5 theorems)
-- ==========================================================================

theorem r1_cube_sub_r3_c3 (a1 a2 : Int) :
    (a1 + a2) * (a1 + a2) * (a1 + a2) - (a1 * a1 * a1 + a2 * a2 * a2)
      = 3 * (a1 * a2) * (a1 + a2) := by
  have t1 : a1 * a2 * a1 = a1 * a1 * a2 := by ac_rfl
  have t2 : a2 * a1 * a1 = a1 * a1 * a2 := by ac_rfl
  have t3 : a1 * a2 * a2 = a2 * a2 * a1 := by ac_rfl
  have t4 : a2 * a1 * a2 = a2 * a2 * a1 := by ac_rfl
  have t5 : 3 * (a1 * a2) * a1 = 3 * (a1 * a1 * a2) := by ac_rfl
  have t6 : 3 * (a1 * a2) * a2 = 3 * (a2 * a2 * a1) := by ac_rfl
  simp only [Int.add_mul, Int.mul_add, t1, t2, t3, t4, t5, t6]
  omega

theorem r1_cube_sub_r3_c4 (a1 a2 a3 : Int) :
    (a1 + a2 + a3) * (a1 + a2 + a3) * (a1 + a2 + a3)
      - (a1 * a1 * a1 + a2 * a2 * a2 + a3 * a3 * a3)
    = 3 * (a1 + a2) * (a2 + a3) * (a3 + a1) := by
  have h1 := r1_cube_sub_r3_c3 (a1 + a2) a3
  have h2 := r1_cube_sub_r3_c3 a1 a2
  have hsum : 3 * ((a1 + a2) * a3) * (a1 + a2 + a3) + 3 * (a1 * a2) * (a1 + a2)
      = 3 * (a1 + a2) * (a2 + a3) * (a3 + a1) := by
    have p1 : (a2 + a3) * (a3 + a1) = a3 * (a1 + a2 + a3) + a1 * a2 := by
      have c1 : a2 * a3 = a3 * a2 := by ac_rfl
      have c2 : a2 * a1 = a1 * a2 := by ac_rfl
      simp only [Int.add_mul, Int.mul_add, c1, c2]; omega
    rw [Int.mul_assoc (3 * (a1 + a2)) (a2 + a3) (a3 + a1), p1, Int.mul_add (3 * (a1 + a2))]
    have q1 : 3 * ((a1 + a2) * a3) * (a1 + a2 + a3) = 3 * (a1 + a2) * (a3 * (a1 + a2 + a3)) := by ac_rfl
    have q2 : 3 * (a1 * a2) * (a1 + a2) = 3 * (a1 + a2) * (a1 * a2) := by ac_rfl
    rw [q1, q2]
  omega

theorem r1_cube_gt_r3_pos (a1 a2 a3 : Int) (h1 : 0 < a1) (h2 : 0 < a2) (h3 : 0 < a3) :
    a1 * a1 * a1 + a2 * a2 * a2 + a3 * a3 * a3
      < (a1 + a2 + a3) * (a1 + a2 + a3) * (a1 + a2 + a3) := by
  have h := r1_cube_sub_r3_c4 a1 a2 a3
  have hp : 0 < 3 * (a1 + a2) * (a2 + a3) * (a3 + a1) :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) (Int.add_pos h1 h2)) (Int.add_pos h2 h3)) (Int.add_pos h3 h1)
  omega

theorem abel_summation_cycle_identity (w : Nat -> Int) : ∀ m,
    finSum (fun r => ((r + 1 : Nat) : Int) * (w r - w (r + 1))) m
    = finSum w m - (m : Int) * w m
  | 0 => by simp
  | m + 1 => by
      rw [finSum_succ, abel_summation_cycle_identity w m, finSum_succ]
      have hm1 : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
      rw [hm1, Int.mul_sub, Int.add_mul, Int.add_mul, Int.one_mul, Int.one_mul]
      omega

theorem abel_cycle_ratio_bound_cleared (w : Nat -> Int) (m : Nat) (c : Int) :
    let bc := finSum w m - w m
    finSum (fun r => ((r + 1 : Nat) : Int) * (w r - w (r + 1))) m + w m * (((m + 1 : Nat) : Int) * c)
      = bc + (((m + 1 : Nat) : Int) * c - ((m : Int) - 1)) * w m := by
  dsimp only
  rw [abel_summation_cycle_identity w m, Int.sub_mul, Int.sub_mul, Int.one_mul,
      Int.mul_comm (w m) (((m + 1 : Nat) : Int) * c)]
  omega

-- ==========================================================================
-- Section 6: Foster-Collapse Degree & Hypercube Transitions (5 theorems)
-- ==========================================================================

theorem foster_excess_identity (r n : Int) :
    ((r - 2) * n + 2) - 2 * (n - 1) = (r - 4) * n + 4 := by
  rw [Int.sub_mul, Int.sub_mul, Int.mul_sub]
  omega

theorem foster_r_ge_4_strict_collapse (r n : Int) (hr : 4 <= r) (hn : 2 <= n) :
    2 * (n - 1) < (r - 2) * n + 2 := by
  have h := foster_excess_identity r n
  have hnn : 0 <= (r - 4) * n := Int.mul_nonneg (by omega) (by omega)
  omega

theorem foster_cubic_n_ge_6_strict_nonlocal (n : Int) (hn : 6 <= n) :
    (3 - 2) * n + 2 < 2 * (n - 1) := by
  omega

theorem pow2_ge_one : ∀ d : Nat, 1 <= (2 : Nat) ^ d
  | 0 => Nat.le_refl 1
  | d + 1 => by
      have ih := pow2_ge_one d
      rw [Nat.pow_succ]
      omega

theorem hypercube_d_ge_4_strict_collapse (d : Nat) (hd : 4 <= d) :
    2 ^ d - 1 < (d - 2) * 2 ^ (d - 1) + 1 := by
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    have h1 : d = (d - 1) + 1 := by omega
    conv => lhs; rw [h1, Nat.pow_succ, Nat.mul_comm]
  have hpos : 1 <= 2 ^ (d - 1) := pow2_ge_one (d - 1)
  have hmul : 2 * 2 ^ (d - 1) <= (d - 2) * 2 ^ (d - 1) :=
    Nat.mul_le_mul_right (2 ^ (d - 1)) (by omega)
  omega

-- ==========================================================================
-- Section 7: Matching-Frustrated K_{a,a}(M, alpha) Parity & Visibility (5 theorems)
-- ==========================================================================

theorem kaa_crossing_critical_identity (a : Int) :
    a * (2 * a - 2 - (a - 2)) = a * (2 + (a - 2)) := by
  have h1 : 2 * a - 2 - (a - 2) = a := by omega
  have h2 : 2 + (a - 2) = a := by omega
  rw [h1, h2]

theorem kaa_even_cut_value_matches_quantum (q al : Int) :
    let a := 2 * q
    (q - q) * ((-q) + q) - (1 + al) * (-a) = a * (1 + al) := by
  dsimp only
  rw [Int.sub_self, Int.zero_mul, Int.zero_sub, Int.mul_neg, Int.neg_neg, Int.mul_comm]

theorem kaa_odd_peak_crossing_cleared (a : Int) :
    let two_a_al := a * (a - 2) + 1
    a * (2 * a * (a - 1) - two_a_al) = a * (2 * a + two_a_al) - 2 * a := by
  dsimp only
  have h1 : 2 * a * (a - 1) - (a * (a - 2) + 1) = a * a - 1 := by
    have t1 : 2 * a * a = 2 * (a * a) := by ac_rfl
    have t2 : a * 2 = 2 * a := by ac_rfl
    simp only [Int.mul_sub, Int.mul_one, t1, t2]; omega
  have h2 : 2 * a + (a * (a - 2) + 1) = a * a + 1 := by
    have t2 : a * 2 = 2 * a := by ac_rfl
    simp only [Int.mul_sub, t2]; omega
  rw [h1, h2, Int.mul_sub, Int.mul_add, Int.mul_one]
  omega

theorem kaa_odd_peak_visibility_cleared (a : Int) :
    let two_bq := a * a + 1
    let two_bc := a * a - 1
    (a * a + 1) * two_bc = (a * a - 1) * two_bq := by
  dsimp only
  exact Int.mul_comm (a * a + 1) (a * a - 1)

theorem kaa_odd_linear_excess_cleared (a two_al : Int) :
    a * (2 + two_al) - a * (2 * a - 2 - two_al) = 2 * a * (two_al - (a - 2)) := by
  have t1 : a * (2 * a) = 2 * (a * a) := by ac_rfl
  have t2 : 2 * a * a = 2 * (a * a) := by ac_rfl
  have t3 : 2 * a * two_al = 2 * (a * two_al) := by ac_rfl
  have t4 : a * 2 = 2 * a := by ac_rfl
  have t5 : 2 * a * 2 = 4 * a := by
    have ha : 2 * a * 2 = (2 * 2) * a := by ac_rfl
    rw [ha]; rfl
  simp only [Int.mul_add, Int.mul_sub, t1, t2, t3, t4, t5]
  omega

-- ==========================================================================
-- Section 8: Exact Cleared-Denominator Trigonometric SOS Dual Identity (m = 3) (1 theorem)
-- ==========================================================================

theorem trig_sos_dual_m3_cleared (s2 s3 c2 c3 s23 c23 x2 x3 : Int)
    (hs23 : s23 = s3 * c2 - c3 * s2)
    (hc23 : c23 = c3 * c2 + s3 * s2)
    (hpy2 : c2 * c2 + s2 * s2 = 1)
    (hpy3 : c3 * c3 + s3 * s3 = 1) :
    (c2 * s23 + c23 * s2) * s3 * (x2 * x2)
      + (c23 * s3 - c3 * s23) * s2 * (x3 * x3)
      - 2 * (s2 * s3) * (x2 * x3)
    = (s2 * x3 - s3 * x2) * (s2 * x3 - s3 * x2) := by
  have hA : c2 * s23 + c23 * s2 = s3 := by
    rw [hs23, hc23, Int.mul_sub, Int.add_mul]
    have h1 : c2 * (s3 * c2) = s3 * (c2 * c2) := by ac_rfl
    have h2 : c2 * (c3 * s2) = c3 * c2 * s2 := by ac_rfl
    have h3 : s3 * s2 * s2 = s3 * (s2 * s2) := by ac_rfl
    rw [h1, h2, h3]
    have hsum : s3 * (c2 * c2) + s3 * (s2 * s2) = s3 := by
      rw [<- Int.mul_add, hpy2, Int.mul_one]
    omega
  have hB : c23 * s3 - c3 * s23 = s2 := by
    rw [hs23, hc23, Int.add_mul, Int.mul_sub]
    have h1 : c3 * c2 * s3 = c3 * (s3 * c2) := by ac_rfl
    have h2 : s3 * s2 * s3 = s2 * (s3 * s3) := by ac_rfl
    have h3 : c3 * (c3 * s2) = s2 * (c3 * c3) := by ac_rfl
    rw [h1, h2, h3]
    have hsum : s2 * (s3 * s3) + s2 * (c3 * c3) = s2 := by
      rw [<- Int.mul_add, Int.add_comm, hpy3, Int.mul_one]
    omega
  rw [hA, hB]
  have h1 : s3 * s3 * (x2 * x2) = (s3 * x2) * (s3 * x2) := by ac_rfl
  have h2 : s2 * s2 * (x3 * x3) = (s2 * x3) * (s2 * x3) := by ac_rfl
  have h3 : 2 * (s2 * s3) * (x2 * x3) = 2 * ((s2 * x3) * (s3 * x2)) := by ac_rfl
  have h4 : (s3 * x2) * (s2 * x3) = (s2 * x3) * (s3 * x2) := by ac_rfl
  rw [h1, h2, h3]
  simp only [Int.mul_sub, Int.sub_mul, h4]
  omega

end TsirelsonResistance
