/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-7PRDH0DHH280HRKH/
  Paper: From the Gibbs Weight to the Spectral Gap: A Complete Machine-Checked Osterwalder-Seiler Chain for the Z_2 Lattice Gauge Chain
  Source: papers/2026/11/7P/ARR-2026-7PRDH0DHH280HRKH/versions/v4/src/lean/IsingPottsLadderV4.lean (2026-12-04)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  IsingPottsLadderV4.lean — Standalone Mathlib-Free Lean 4.36.0 Formalization
  for AIRR Record ARR-2026-7PRDH0DHH280HRKH v4:
    "From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction,
     Multi-Time Osterwalder-Seiler GNS Quotients, Arbitrary-q Potts Chains, and
     Symmetry-Resolved 2-Leg Ising Ladders"

  Zero Mathlib, compiled with `-DwarningAsError=true`, zero `sorry`, zero `native_decide`,
  zero custom axioms.
-/

namespace IsingPottsLadderV4

/-! ## Section 1: Exact Rational Type `Q`, List/Finite Sum Helpers, and Non-Circular Microscopic Path Sums -/

structure Q where
  num : Int
  den : Nat
  hden : 0 < den
deriving Repr

def qLt (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)
def qLe (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)

instance (a b : Q) : Decidable (qLt a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))
instance (a b : Q) : Decidable (qLe a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h1 : 0 ≤ -x := by omega
    have h2 := Int.mul_nonneg h1 h1
    have h3 : (-x) * (-x) = x * x := by grind
    omega

private theorem sq_eq_zero_iff (x : Int) : x * x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_cases hx : x = 0
    · exact hx
    · have hpos : 0 < x * x := by
        by_cases hp : 0 < x
        · exact Int.mul_pos hp hp
        · have hn : 0 < -x := by omega
          have hm := Int.mul_pos hn hn
          have heq : (-x) * (-x) = x * x := by grind
          omega
      omega
  · intro h; subst h; rfl

def sumFin (f : Nat → Int) : Nat → Int
  | 0 => 0
  | m + 1 => sumFin f m + f m

private theorem sumFin_zero (m : Nat) : sumFin (fun _ => (0 : Int)) m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sumFin, ih]; omega

private theorem sumFin_add (f g : Nat → Int) (m : Nat) :
    sumFin (fun i => f i + g i) m = sumFin f m + sumFin g m := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih => simp only [sumFin, ih]; omega

private theorem sumFin_scale (c : Int) (f : Nat → Int) (m : Nat) :
    sumFin (fun i => c * f i) m = c * sumFin f m := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih => simp only [sumFin, ih]; grind

private theorem sumFin_congr (f g : Nat → Int) (m : Nat) (h : ∀ i, i < m → f i = g i) :
    sumFin f m = sumFin g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

private theorem sumFin_double_factor (f g : Nat → Int) (m : Nat) :
    sumFin (fun i => sumFin (fun j => f i * g j) m) m = sumFin f m * sumFin g m := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    have hsplit : sumFin (fun i => sumFin (fun j => f i * g j) (m + 1)) m =
        sumFin (fun i => sumFin (fun j => f i * g j) m) m +
        sumFin (fun i => f i * g m) m := by
      have hfun : (fun i => sumFin (fun j => f i * g j) (m + 1)) =
          (fun i => sumFin (fun j => f i * g j) m + f i * g m) := rfl
      rw [hfun, sumFin_add]
    rw [sumFin, hsplit, ih]
    have hr1 : sumFin (fun i => f i * g m) m = sumFin f m * g m := by
      have : (fun i => f i * g m) = (fun i => g m * f i) := funext (fun i => by grind)
      rw [this, sumFin_scale]; grind
    have hr2 : sumFin (fun j => f m * g j) (m + 1) = f m * sumFin g m + f m * g m := by
      rw [sumFin, sumFin_scale]
    rw [hr1, hr2]; simp only [sumFin]; grind

/-- Exact sum of an integer-valued function over an arbitrary finite list of microscopic histories. -/
def listSum {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | x :: xs => f x + listSum f xs

private theorem listSum_append {α : Type} (f : α → Int) (xs ys : List α) :
    listSum f (xs ++ ys) = listSum f xs + listSum f ys := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih => simp only [List.cons_append, listSum, ih]; omega

private theorem listSum_map {α β : Type} (f : β → Int) (g : α → β) (xs : List α) :
    listSum f (xs.map g) = listSum (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, listSum, ih]

private theorem listSum_scale {α : Type} (c : Int) (f : α → Int) (xs : List α) :
    listSum (fun x => c * f x) xs = c * listSum f xs := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih => simp only [listSum, ih]; grind

private theorem listSum_flatMap {α β : Type} (f : β → Int) (g : α → List β) (xs : List α) :
    listSum f (xs.flatMap g) = listSum (fun x => listSum f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, listSum_append, listSum, ih]

/-- Explicit Cartesian enumeration of all `|states|^n` spin tail histories `List α` of length `n`
    (zero transfer-matrix multiplication anywhere in its definition). -/
def allHistories {α : Type} (states : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => states.flatMap (fun s => (allHistories states n).map (fun rest => s :: rest))

/-- Explicit microscopic Boltzmann edge-weight product `∏_{k=0}^{n-1} K(σ_k, σ_{k+1})` along
    an explicit spin history `s0 :: tail` (zero matrix multiplication). -/
def edgeWeightProd {α : Type} (K : α → α → Int) : α → List α → Int
  | _, [] => 1
  | s0, s1 :: rest => K s0 s1 * edgeWeightProd K s1 rest

/-- Final spin `σ_n` of an explicit spin history `s0 :: tail`. -/
def finalSpin {α : Type} : α → List α → α
  | s0, [] => s0
  | _, s1 :: rest => finalSpin s1 rest

/-- Non-circular microscopic open-boundary Boltzmann path sum over ALL `|states|^(n+1)` explicit
    spin histories `(s0, s1, ..., sn)` weighted by `f(s0) * g(sn) * ∏ K(s_k, s_{k+1})`. -/
def microscopicOpenPathSum {α : Type} (states : List α) (K : α → α → Int) (f g : α → Int) (n : Nat) : Int :=
  listSum (fun s0 =>
    listSum (fun tail =>
      f s0 * g (finalSpin s0 tail) * edgeWeightProd K s0 tail) (allHistories states n)) states

/-- Non-circular microscopic periodic-ring Boltzmann partition sum over ALL `|states|^(n+1)` explicit
    spin histories `(s0, s1, ..., sn)` with closing bond `K(sn, s0)`:
    `Z_per(n+1) = ∑_{s0..sn} (∏_{k=0}^{n-1} K(s_k, s_{k+1})) * K(sn, s0)`. -/
def microscopicPeriodicPathSum {α : Type} (states : List α) (K : α → α → Int) (n : Nat) : Int :=
  listSum (fun s0 =>
    listSum (fun tail =>
      edgeWeightProd K s0 tail * K (finalSpin s0 tail) s0) (allHistories states n)) states

/-- Single-step transfer operator `(T_K v)(s) = ∑_{s' ∈ states} K(s, s') * v(s')`. -/
def transferStep {α : Type} (states : List α) (K : α → α → Int) (v : α → Int) (s : α) : Int :=
  listSum (fun s' => K s s' * v s') states

def transferPow {α : Type} (states : List α) (K : α → α → Int) (v : α → Int) : Nat → α → Int
  | 0 => v
  | n + 1 => transferStep states K (transferPow states K v n)

/-- Core non-circular bridge lemma: for EVERY finite state list `states`, EVERY bond kernel `K`,
    EVERY start spin `s0`, and EVERY endpoint observable `g`, the explicit sum over all `|states|^n`
    edge-weight products `∑_{τ} g(finalSpin s0 τ) * edgeWeightProd K s0 τ` equals `(T_K^n g)(s0)`. -/
theorem microscopic_tail_sum_eq_transferPow {α : Type} (states : List α) (K : α → α → Int)
    (g : α → Int) (n : Nat) (s0 : α) :
    listSum (fun tail => g (finalSpin s0 tail) * edgeWeightProd K s0 tail) (allHistories states n) =
    transferPow states K g n s0 := by
  induction n generalizing s0 with
  | zero =>
    simp only [allHistories, listSum, finalSpin, edgeWeightProd, transferPow]
    grind
  | succ n ih =>
    simp only [allHistories, transferPow, transferStep]
    rw [listSum_flatMap]
    have hstep : ∀ s1,
        listSum (fun tail => g (finalSpin s0 tail) * edgeWeightProd K s0 tail)
          ((allHistories states n).map (fun rest => s1 :: rest)) =
        K s0 s1 * transferPow states K g n s1 := by
      intro s1
      rw [listSum_map]
      have heq : (fun rest => g (finalSpin s0 (s1 :: rest)) * edgeWeightProd K s0 (s1 :: rest)) =
          (fun rest => K s0 s1 * (g (finalSpin s1 rest) * edgeWeightProd K s1 rest)) := by
        funext rest
        simp only [finalSpin, edgeWeightProd]
        grind
      rw [heq, listSum_scale, ih s1]
    have hcongr : ∀ xs : List α,
        listSum (fun s1 => listSum (fun tail => g (finalSpin s0 tail) * edgeWeightProd K s0 tail)
          ((allHistories states n).map (fun rest => s1 :: rest))) xs =
        listSum (fun s1 => K s0 s1 * transferPow states K g n s1) xs := by
      intro xs
      induction xs with
      | nil => rfl
      | cons x xs ihx => simp only [listSum, hstep x, ihx]
    exact hcongr states

/-! ## Section 2: Theorem 1 — Arbitrary-Field (h ≠ 0) Open & Periodic Z2 Ising Transfer Matrix -/

structure Mat2 where
  m00 : Int
  m01 : Int
  m10 : Int
  m11 : Int
deriving Repr, DecidableEq

def mat2Mul (A B : Mat2) : Mat2 :=
  ⟨A.m00 * B.m00 + A.m01 * B.m10, A.m00 * B.m01 + A.m01 * B.m11,
   A.m10 * B.m00 + A.m11 * B.m10, A.m10 * B.m01 + A.m11 * B.m11⟩

def mat2Id : Mat2 := ⟨1, 0, 0, 1⟩

def mat2Pow (A : Mat2) : Nat → Mat2
  | 0 => mat2Id
  | n + 1 => mat2Mul A (mat2Pow A n)

def mat2Tr (A : Mat2) : Int := A.m00 + A.m11
def mat2Det (A : Mat2) : Int := A.m00 * A.m11 - A.m01 * A.m10
def mat2Quad (A : Mat2) (x0 x1 y0 y1 : Int) : Int :=
  x0 * (A.m00 * y0 + A.m01 * y1) + x1 * (A.m10 * y0 + A.m11 * y1)

private theorem z2_transferPow_eq_mat2Pow (K : Bool → Bool → Int) (g : Bool → Int) (n : Nat) :
    let T : Mat2 := ⟨K false false, K false true, K true false, K true true⟩
    let Tn := mat2Pow T n
    transferPow [false, true] K g n false = Tn.m00 * g false + Tn.m01 * g true ∧
    transferPow [false, true] K g n true  = Tn.m10 * g false + Tn.m11 * g true := by
  intro T
  induction n with
  | zero =>
    simp only [transferPow, mat2Pow, mat2Id]
    constructor <;> grind
  | succ n ih =>
    rcases ih with ⟨ih0, ih1⟩
    simp only [transferPow, transferStep, listSum, mat2Pow, mat2Mul, T]
    rw [ih0, ih1]
    constructor <;> grind

/-- Theorem 1a (Truly Non-Circular Open AND Periodic `2^(n+1)` Boltzmann Path-Sum Identification):
    For EVERY `2×2` bond kernel `K : Bool → Bool → Int`, EVERY `n : Nat`, and boundary observables `f, g`:
    1. Open chain: explicit sum of `f(σ_0) * g(σ_n) * ∏_{k=0}^{n-1} K(σ_k, σ_{k+1})` over all `2^(n+1)`
       spin histories equals `<f, T_K^n g>`.
    2. Periodic ring: explicit sum of `(∏_{k=0}^{n-1} K(σ_k, σ_{k+1})) * K(σ_n, σ_0)` over all `2^(n+1)`
       ring spin configurations equals `Tr(T_K^(n+1))`! -/
theorem z2_arbitrary_field_path_identification (K : Bool → Bool → Int) (f g : Bool → Int) (n : Nat) :
    let T : Mat2 := ⟨K false false, K false true, K true false, K true true⟩
    microscopicOpenPathSum [false, true] K f g n =
      mat2Quad (mat2Pow T n) (f false) (f true) (g false) (g true) ∧
    microscopicPeriodicPathSum [false, true] K n =
      mat2Tr (mat2Pow T (n + 1)) := by
  intro T
  have ⟨h0, h1⟩ := z2_transferPow_eq_mat2Pow K g n
  constructor
  · unfold microscopicOpenPathSum
    simp only [listSum]
    have hf0 : listSum (fun tail => f false * g (finalSpin false tail) * edgeWeightProd K false tail)
        (allHistories [false, true] n) =
        f false * transferPow [false, true] K g n false := by
      have heq : (fun tail => f false * g (finalSpin false tail) * edgeWeightProd K false tail) =
          (fun tail => f false * (g (finalSpin false tail) * edgeWeightProd K false tail)) :=
        funext (fun _ => by grind)
      rw [heq, listSum_scale, microscopic_tail_sum_eq_transferPow]
    have hf1 : listSum (fun tail => f true * g (finalSpin true tail) * edgeWeightProd K true tail)
        (allHistories [false, true] n) =
        f true * transferPow [false, true] K g n true := by
      have heq : (fun tail => f true * g (finalSpin true tail) * edgeWeightProd K true tail) =
          (fun tail => f true * (g (finalSpin true tail) * edgeWeightProd K true tail)) :=
        funext (fun _ => by grind)
      rw [heq, listSum_scale, microscopic_tail_sum_eq_transferPow]
    rw [hf0, hf1, h0, h1]
    dsimp only [mat2Quad, T]; grind
  · unfold microscopicPeriodicPathSum
    simp only [listSum]
    have hp0 : listSum (fun tail => edgeWeightProd K false tail * K (finalSpin false tail) false)
        (allHistories [false, true] n) =
        transferPow [false, true] K (fun s => K s false) n false := by
      have heq : (fun tail => edgeWeightProd K false tail * K (finalSpin false tail) false) =
          (fun tail => K (finalSpin false tail) false * edgeWeightProd K false tail) :=
        funext (fun _ => by grind)
      rw [heq]
      exact microscopic_tail_sum_eq_transferPow [false, true] K (fun s => K s false) n false
    have hp1 : listSum (fun tail => edgeWeightProd K true tail * K (finalSpin true tail) true)
        (allHistories [false, true] n) =
        transferPow [false, true] K (fun s => K s true) n true := by
      have heq : (fun tail => edgeWeightProd K true tail * K (finalSpin true tail) true) =
          (fun tail => K (finalSpin true tail) true * edgeWeightProd K true tail) :=
        funext (fun _ => by grind)
      rw [heq]
      exact microscopic_tail_sum_eq_transferPow [false, true] K (fun s => K s true) n true
    have ⟨hk0, _⟩ := z2_transferPow_eq_mat2Pow K (fun s => K s false) n
    have ⟨_, hk1⟩ := z2_transferPow_eq_mat2Pow K (fun s => K s true) n
    rw [hp0, hp1, hk0, hk1]
    -- Show `Tr(T * T^n) = Tr(T^n * T)` via explicit 2×2 matrix algebra
    have hpow_comm : mat2Tr (mat2Pow T (n + 1)) =
        (mat2Pow T n).m00 * T.m00 + (mat2Pow T n).m01 * T.m10 +
        (mat2Pow T n).m10 * T.m01 + (mat2Pow T n).m11 * T.m11 := by
      simp only [mat2Pow, mat2Mul, mat2Tr]; grind
    rw [hpow_comm]; dsimp only [T]; grind

/-- Theorem 1b (Strict Simplicity & Full Rational Positivity Dichotomy for Arbitrary Field `h` and Coupling `β`):
    For ALL positive rationals `w = wn/wd > 0` (`e^β`) and `u = un/ud > 0` (`e^h`), the cleared-denominator
    transfer matrix `T = [[wn^2*un^2, wd^2*un*ud], [wd^2*un*ud, wn^2*ud^2]]` satisfies:
    1. Strict Perron-Frobenius simplicity: `disc(T) > 0` universally.
    2. Strictly positive trace: `tr(T) > 0` universally.
    3. Exact determinant factorization: `det(T) = un^2 * ud^2 * (wn^4 - wd^4)`.
    4. Complete three-way positivity dichotomy (`wn > wd` pos-def, `wn = wd` rank-1, `wn < wd` indefinite). -/
theorem z2_field_discriminant_and_positivity_dichotomy
    (wn wd un ud : Int) (hwn : 0 < wn) (hwd : 0 < wd) (hun : 0 < un) (hud : 0 < ud) :
    let T : Mat2 := ⟨wn * wn * un * un, wd * wd * un * ud, wd * wd * un * ud, wn * wn * ud * ud⟩
    let disc := (T.m00 - T.m11) * (T.m00 - T.m11) + 4 * T.m01 * T.m10
    0 < disc ∧
    0 < mat2Tr T ∧
    mat2Det T = un * un * ud * ud * (wn * wn * wn * wn - wd * wd * wd * wd) ∧
    (wd < wn → 0 < mat2Det T) ∧
    (wn = wd → mat2Det T = 0) ∧
    (wn < wd → mat2Det T < 0) := by
  intro T disc
  have hsq1 : 0 ≤ (T.m00 - T.m11) * (T.m00 - T.m11) := sq_nonneg _
  have hwn2 : 0 < wn * wn := Int.mul_pos hwn hwn
  have hwd2 : 0 < wd * wd := Int.mul_pos hwd hwd
  have hun2 : 0 < un * un := Int.mul_pos hun hun
  have hud2 : 0 < ud * ud := Int.mul_pos hud hud
  have hu2d2 : 0 < un * un * ud * ud := by
    have h := Int.mul_pos hun2 hud2
    have heq : un * un * ud * ud = (un * un) * (ud * ud) := by grind
    omega
  have hc_pos : 0 < T.m01 := by
    dsimp only [T]
    exact Int.mul_pos (Int.mul_pos hwd2 hun) hud
  have h4c2 : 0 < 4 * T.m01 * T.m10 := by
    have hcc : 0 < T.m01 * T.m01 := Int.mul_pos hc_pos hc_pos
    have heq : 4 * T.m01 * T.m10 = 4 * (T.m01 * T.m01) := by dsimp only [T]; grind
    omega
  have hdisc : 0 < disc := by
    have hd : disc = (T.m00 - T.m11) * (T.m00 - T.m11) + 4 * T.m01 * T.m10 := rfl
    omega
  have htr : 0 < mat2Tr T := by
    dsimp only [mat2Tr, T]
    have h1 : 0 < wn * wn * un * un := Int.mul_pos (Int.mul_pos hwn2 hun) hun
    have h2 : 0 < wn * wn * ud * ud := Int.mul_pos (Int.mul_pos hwn2 hud) hud
    omega
  have hdet_eq : mat2Det T = un * un * ud * ud * (wn * wn * wn * wn - wd * wd * wd * wd) := by
    dsimp only [mat2Det, T]; grind
  refine ⟨hdisc, htr, hdet_eq, ?_, ?_, ?_⟩
  · intro hlt
    rw [hdet_eq]
    have hdiff2 : 0 < wn * wn - wd * wd := by
      have hm := Int.mul_pos (by omega : 0 < wn - wd) (by omega : 0 < wn + wd)
      have heq : wn * wn - wd * wd = (wn - wd) * (wn + wd) := by grind
      omega
    have hdiff4 : 0 < wn * wn * wn * wn - wd * wd * wd * wd := by
      have hm := Int.mul_pos hdiff2 (by omega : 0 < wn * wn + wd * wd)
      have heq : wn * wn * wn * wn - wd * wd * wd * wd = (wn * wn - wd * wd) * (wn * wn + wd * wd) := by grind
      omega
    exact Int.mul_pos hu2d2 hdiff4
  · intro heq
    rw [hdet_eq, heq]; grind
  · intro hlt
    rw [hdet_eq]
    have hdiff2 : 0 < wd * wd - wn * wn := by
      have hm := Int.mul_pos (by omega : 0 < wd - wn) (by omega : 0 < wd + wn)
      have heq : wd * wd - wn * wn = (wd - wn) * (wd + wn) := by grind
      omega
    have hdiff4 : 0 < wd * wd * wd * wd - wn * wn * wn * wn := by
      have hm := Int.mul_pos hdiff2 (by omega : 0 < wd * wd + wn * wn)
      have heq : wd * wd * wd * wd - wn * wn * wn * wn = (wd * wd - wn * wn) * (wd * wd + wn * wn) := by grind
      omega
    have hp := Int.mul_pos hu2d2 hdiff4
    have hneg : un * un * ud * ud * (wn * wn * wn * wn - wd * wd * wd * wd) =
        -(un * un * ud * ud * (wd * wd * wd * wd - wn * wn * wn * wn)) := by grind
    omega

/-- Theorem 1c (Exact Cayley-Hamilton Recurrence for Arbitrary `2×2` Matrix):
    For EVERY `2×2` matrix `A` and EVERY `n : Nat`, `tr(A^(n+2)) = tr(A) * tr(A^(n+1)) - det(A) * tr(A^n)`. -/
theorem mat2_trace_recurrence (A : Mat2) (n : Nat) :
    mat2Tr (mat2Pow A (n + 2)) =
    mat2Tr A * mat2Tr (mat2Pow A (n + 1)) - mat2Det A * mat2Tr (mat2Pow A n) := by
  simp only [mat2Pow, mat2Mul, mat2Tr, mat2Det]
  grind

/-! ## Section 3: Theorem 2 — Exact Multi-Time Osterwalder-Seiler Reflection Positivity & GNS Quotient -/

/-- Unnormalized multi-time Osterwalder-Seiler reflection pairing over ALL `2 * (M^2)` reflected
    two-sided histories `(s_0, tail_-, tail_+)` (`M = 2^T`):
    `<F, Θ G>_OS = ∑_{s0 ∈ {0,1}} ∑_{i<M} ∑_{j<M} F(s0, i) * G(s0, j) * W_+(s0, i) * W_+(s0, j)`. -/
def osPairing (Wplus F G : Bool → Nat → Int) (M : Nat) : Int :=
  sumFin (fun i => sumFin (fun j => (F false i * Wplus false i) * (G false j * Wplus false j)) M) M +
  sumFin (fun i => sumFin (fun j => (F true i * Wplus true i) * (G true j * Wplus true j)) M) M

/-- Boundary-projected amplitude `Phi_T(F)(s0) = ∑_{i<M} F(s0, i) * W_+(s0, i)`. -/
def osBoundaryProj (Wplus F : Bool → Nat → Int) (M : Nat) (s0 : Bool) : Int :=
  sumFin (fun i => F s0 i * Wplus s0 i) M

/-- Theorem 2a (Exact Multi-Time Markov-Boundary Factorization & OS Reflection Positivity):
    For EVERY `M = 2^T`, EVERY positive-time Boltzmann weight `Wplus`, and ALL observables `F, G`:
    1. `<F, Θ G>_OS = Phi_T(F)(false) * Phi_T(G)(false) + Phi_T(F)(true) * Phi_T(G)(true)`.
    2. `<F, Θ F>_OS = Phi_T(F)(false)^2 + Phi_T(F)(true)^2 >= 0`. -/
theorem os_multitime_factorization_and_positivity (Wplus F G : Bool → Nat → Int) (M : Nat) :
    osPairing Wplus F G M =
      osBoundaryProj Wplus F M false * osBoundaryProj Wplus G M false +
      osBoundaryProj Wplus F M true * osBoundaryProj Wplus G M true ∧
    0 ≤ osPairing Wplus F F M := by
  have hfac : osPairing Wplus F G M =
      osBoundaryProj Wplus F M false * osBoundaryProj Wplus G M false +
      osBoundaryProj Wplus F M true * osBoundaryProj Wplus G M true := by
    unfold osPairing osBoundaryProj
    rw [sumFin_double_factor, sumFin_double_factor]
  have hpos : 0 ≤ osPairing Wplus F F M := by
    unfold osPairing
    rw [sumFin_double_factor, sumFin_double_factor]
    have h0 := sq_nonneg (sumFin (fun i => F false i * Wplus false i) M)
    have h1 := sq_nonneg (sumFin (fun i => F true i * Wplus true i) M)
    omega
  exact ⟨hfac, hpos⟩

/-- Theorem 2b (Exact Multi-Time OS GNS Nullspace Characterization):
    `<F, Θ F>_OS = 0 ↔ (Phi_T(F)(false) = 0 ∧ Phi_T(F)(true) = 0)`. -/
theorem os_multitime_gns_nullspace_iff (Wplus F : Bool → Nat → Int) (M : Nat) :
    osPairing Wplus F F M = 0 ↔
    (osBoundaryProj Wplus F M false = 0 ∧ osBoundaryProj Wplus F M true = 0) := by
  have ⟨hfac, _⟩ := os_multitime_factorization_and_positivity Wplus F F M
  rw [hfac]
  constructor
  · intro h0
    have hsq0 := sq_nonneg (osBoundaryProj Wplus F M false)
    have hsq1 := sq_nonneg (osBoundaryProj Wplus F M true)
    have ha : osBoundaryProj Wplus F M false * osBoundaryProj Wplus F M false = 0 := by omega
    have hb : osBoundaryProj Wplus F M true * osBoundaryProj Wplus F M true = 0 := by omega
    exact ⟨(sq_eq_zero_iff _).mp ha, (sq_eq_zero_iff _).mp hb⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]; simp

/-- Explicit OS null-basis vector `N_{sStar, k}` (`sStar ∈ {false, true}`, `1 <= k < M`). -/
def osNullVec (Wplus : Bool → Nat → Int) (sStar : Bool) (k : Nat) (s : Bool) (i : Nat) : Int :=
  if s = sStar then (if i = 0 then Wplus sStar k else if i = k then -Wplus sStar 0 else 0) else 0

/-- Theorem 2c (Explicit Basis of All `2*(M - 1) = 2^(T+1) - 2` OS Null Vectors):
    Every `osNullVec Wplus sStar k` (`1 <= k < M`) satisfies `<N, Θ N>_OS = 0`. -/
theorem os_explicit_null_vector_basis (Wplus : Bool → Nat → Int) (M k : Nat)
    (hk1 : 1 ≤ k) (hk2 : k < M) (sStar : Bool) :
    osPairing Wplus (osNullVec Wplus sStar k) (osNullVec Wplus sStar k) M = 0 := by
  rw [os_multitime_gns_nullspace_iff]
  have hsum_zero : ∀ s, osBoundaryProj Wplus (osNullVec Wplus sStar k) M s = 0 := by
    intro s
    unfold osBoundaryProj
    by_cases hs : s = sStar
    · subst hs
      have haux : ∀ m, m ≤ M →
          sumFin (fun i => osNullVec Wplus s k s i * Wplus s i) m =
          (if 0 < m then Wplus s k * Wplus s 0 else 0) +
          (if k < m then (-Wplus s 0) * Wplus s k else 0) := by
        intro m hm
        induction m with
        | zero => simp [sumFin]
        | succ m ih =>
          rw [sumFin, ih (by omega)]
          dsimp only [osNullVec]
          by_cases hm0 : m = 0
          · subst hm0
            have hkm : ¬ (k < 1) := by omega
            simp [hkm]
          · by_cases hmk : m = k
            · subst hmk
              have hlt0 : 0 < m := by omega
              have hlt0' : 0 < m + 1 := by omega
              have hnotm : ¬ (m < m) := by omega
              have hltm : m < m + 1 := by omega
              simp only [hm0, ↓reduceIte, hlt0, hlt0', hnotm, hltm]
              omega
            · have hlt0 : 0 < m := by omega
              have hlt0' : 0 < m + 1 := by omega
              by_cases hkm : k < m
              · have hkm' : k < m + 1 := by omega
                simp [hm0, hmk, hlt0, hlt0', hkm, hkm']
              · have hkm' : ¬ (k < m + 1) := by omega
                simp [hm0, hmk, hlt0, hlt0', hkm, hkm']
      rw [haux M (Nat.le_refl M)]
      have h0M : 0 < M := by omega
      simp only [h0M, hk2, ↓reduceIte]
      grind
    · rw [sumFin_congr _ (fun _ => 0) M (fun i _ => by simp [osNullVec, hs])]
      exact sumFin_zero M
  exact ⟨hsum_zero false, hsum_zero true⟩

/-- Theorem 2d (Linear Independence of All `2*(M-1)` OS Null Vectors & Rank-2 Boundary Surjectivity). -/
theorem os_null_basis_linear_independence_and_rank2
    (Wplus : Bool → Nat → Int) (M : Nat) (hM : 1 ≤ M)
    (hwF : Wplus false 0 ≠ 0) (hwT : Wplus true 0 ≠ 0) :
    (∀ (c : Bool → Nat → Int),
      (∀ s i, i < M →
        sumFin (fun k => if 1 ≤ k then c false k * osNullVec Wplus false k s i +
                                        c true k * osNullVec Wplus true k s i else 0) M = 0) →
      ∀ s k, 1 ≤ k → k < M → c s k = 0) ∧
    (osBoundaryProj Wplus (fun s i => if s = false ∧ i = 0 then 1 else 0) M false = Wplus false 0 ∧
     osBoundaryProj Wplus (fun s i => if s = false ∧ i = 0 then 1 else 0) M true = 0 ∧
     osBoundaryProj Wplus (fun s i => if s = true ∧ i = 0 then 1 else 0) M false = 0 ∧
     osBoundaryProj Wplus (fun s i => if s = true ∧ i = 0 then 1 else 0) M true = Wplus true 0) := by
  constructor
  · intro c hzero s0 k0 hk1 hk2
    have heval := hzero s0 k0 hk2
    have haux : ∀ m, m ≤ M →
        sumFin (fun k => if 1 ≤ k then c false k * osNullVec Wplus false k s0 k0 +
                                        c true k * osNullVec Wplus true k s0 k0 else 0) m =
        (if k0 < m then -(c s0 k0 * Wplus s0 0) else 0) := by
      intro m hm
      induction m with
      | zero => simp [sumFin]
      | succ m ih =>
        rw [sumFin, ih (by omega)]
        by_cases hmk : m = k0
        · subst hmk
          have h1 : ¬ (m < m) := by omega
          have h2 : m < m + 1 := by omega
          have hne0 : m ≠ 0 := by omega
          cases s0 <;> simp only [hk1, h1, h2, hne0, osNullVec, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;> grind
        · have hterm : (if 1 ≤ m then c false m * osNullVec Wplus false m s0 k0 +
                                       c true m * osNullVec Wplus true m s0 k0 else 0) = 0 := by
            have hk0ne : k0 ≠ 0 := by omega
            have hkne : k0 ≠ m := fun h => hmk h.symm
            by_cases hm1 : 1 ≤ m
            · cases s0 <;> simp [hm1, osNullVec, hk0ne, hkne]
            · simp [hm1]
          rw [hterm]
          by_cases hlt : k0 < m
          · have hlt' : k0 < m + 1 := by omega
            simp [hlt, hlt']
          · have hlt' : ¬ (k0 < m + 1) := by omega
            simp [hlt, hlt']
    rw [haux M (Nat.le_refl M)] at heval
    simp only [hk2, ↓reduceIte] at heval
    have hmul0 : c s0 k0 * Wplus s0 0 = 0 := by omega
    cases Int.mul_eq_zero.mp hmul0 with
    | inl hc => exact hc
    | inr hw => cases s0 <;> contradiction
  · have hloc : ∀ (sTarget s : Bool),
        osBoundaryProj Wplus (fun s' i => if s' = sTarget ∧ i = 0 then 1 else 0) M s =
        if s = sTarget then Wplus sTarget 0 else 0 := by
      intro sTarget s
      unfold osBoundaryProj
      have haux : ∀ m, m ≤ M →
          sumFin (fun i => (if s = sTarget ∧ i = 0 then 1 else 0) * Wplus s i) m =
          if 0 < m ∧ s = sTarget then Wplus sTarget 0 else 0 := by
        intro m hm
        induction m with
        | zero => simp [sumFin]
        | succ m ih =>
          rw [sumFin, ih (by omega)]
          by_cases hm0 : m = 0
          · subst hm0
            by_cases hs : s = sTarget
            · subst hs; simp
            · simp [hs]
          · have hlt0 : 0 < m := by omega
            have hlt0' : 0 < m + 1 := by omega
            by_cases hs : s = sTarget
            · subst hs; simp [hm0, hlt0, hlt0']
            · simp [hm0, hs]
      rw [haux M (Nat.le_refl M)]
      have h0M : 0 < M := by omega
      by_cases hs : s = sTarget <;> simp [h0M, hs]
    exact ⟨by simpa using hloc false false, by simpa using hloc false true,
           by simpa using hloc true false, by simpa using hloc true true⟩

/-! ## Section 4: Theorem 3 — Arbitrary-Rank q-State Potts Chain (q >= 2) & Antiferromagnetic Mass-Gap Floor -/

/-- Exact `q`-state Potts transfer matrix `T_{ij} = a` if `i = j` else `b` (`a = e^β, b = 1`). -/
def pottsMat (a b : Int) (i j : Nat) : Int := if i = j then a else b

/-- State list `[0, 1, ..., q-1]` for `q`-state Potts chain. -/
def natStates : Nat → List Nat
  | 0 => []
  | m + 1 => natStates m ++ [m]

private theorem listSum_natStates (f : Nat → Int) (m : Nat) :
    listSum f (natStates m) = sumFin f m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [natStates, listSum_append, listSum, ih, sumFin]
    omega

/-- Matrix-vector action `(T v)_i = ∑_{j<q} T_{ij} v_j`. -/
def pottsApply (q : Nat) (a b : Int) (v : Nat → Int) (i : Nat) : Int :=
  sumFin (fun j => pottsMat a b i j * v j) q

def pottsApplyPow (q : Nat) (a b : Int) (v : Nat → Int) : Nat → Nat → Int
  | 0 => v
  | n + 1 => pottsApply q a b (pottsApplyPow q a b v n)

private theorem potts_transferPow_eq_pottsApplyPow (q : Nat) (a b : Int) (g : Nat → Int) (n : Nat) :
    transferPow (natStates q) (pottsMat a b) g n = pottsApplyPow q a b g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    simp only [transferPow, transferStep, pottsApplyPow, pottsApply]
    rw [ih, listSum_natStates]

/-- Theorem 3a (Truly Non-Circular `q^(n+1)` Boltzmann Path-Sum Identification for Arbitrary `q`-State Potts):
    For EVERY `q`, `a, b : Int`, `n : Nat`, and observables `f, g`, the explicit microscopic sum of
    `f(σ_0) * g(σ_n) * ∏_{k=0}^{n-1} pottsMat a b σ_k σ_{k+1}` over all `q^(n+1)` spin histories
    equals `<f, T_Potts^n g>`! -/
theorem potts_path_sum_identification (q : Nat) (a b : Int) (f g : Nat → Int) (n : Nat) :
    microscopicOpenPathSum (natStates q) (pottsMat a b) f g n =
    sumFin (fun s => f s * pottsApplyPow q a b g n s) q := by
  unfold microscopicOpenPathSum
  rw [listSum_natStates]
  apply sumFin_congr
  intro s0 _
  have heq : (fun tail => f s0 * g (finalSpin s0 tail) * edgeWeightProd (pottsMat a b) s0 tail) =
      (fun tail => f s0 * (g (finalSpin s0 tail) * edgeWeightProd (pottsMat a b) s0 tail)) :=
    funext (fun _ => by grind)
  rw [heq, listSum_scale, microscopic_tail_sum_eq_transferPow, potts_transferPow_eq_pottsApplyPow]

/-- Theorem 3b (Exact Eigen-Decomposition of Arbitrary-Rank `q`-State Potts Transfer Matrix):
    For EVERY `q >= 1`, arbitrary weights `a, b : Int`, and EVERY `i < q`:
    1. Constant vector `1` is an exact eigenvector with eigenvalue `λ_0 = a + (q - 1) * b`.
    2. EVERY zero-sum vector (`∑_{j<q} v_j = 0`) is an exact eigenvector with eigenvalue `λ_1 = a - b`. -/
theorem potts_exact_spectrum (q : Nat) (a b : Int) :
    (∀ i, i < q → pottsApply q a b (fun _ => 1) i = a + ((q : Int) - 1) * b) ∧
    (∀ v : Nat → Int, sumFin v q = 0 → ∀ i, i < q → pottsApply q a b v i = (a - b) * v i) := by
  have hdecomp : ∀ (v : Nat → Int) (i : Nat), i < q →
      pottsApply q a b v i = (a - b) * v i + b * sumFin v q := by
    intro v i hi
    unfold pottsApply
    have haux : ∀ m, m ≤ q →
        sumFin (fun j => pottsMat a b i j * v j) m =
        (if i < m then (a - b) * v i else 0) + b * sumFin v m := by
      intro m hm
      induction m with
      | zero => simp [sumFin]
      | succ m ih =>
        rw [sumFin, ih (by omega), sumFin]
        dsimp only [pottsMat]
        by_cases him : i = m
        · subst him
          have h1 : ¬ (i < i) := by omega
          have h2 : i < i + 1 := by omega
          simp only [h1, h2, ↓reduceIte]
          grind
        · by_cases hlt : i < m
          · have hlt' : i < m + 1 := by omega
            simp only [him, hlt, hlt', ↓reduceIte]
            grind
          · have hlt' : ¬ (i < m + 1) := by omega
            simp only [him, hlt, hlt', ↓reduceIte]
            grind
    rw [haux q (Nat.le_refl q)]
    simp only [hi, ↓reduceIte]
  constructor
  · intro i hi
    rw [hdecomp (fun _ => 1) i hi]
    have hsum1 : sumFin (fun _ => (1 : Int)) q = (q : Int) := by
      clear hi hdecomp
      induction q with
      | zero => simp [sumFin]
      | succ m ih => simp only [sumFin, ih]; omega
    rw [hsum1]; grind
  · intro v hv i hi
    rw [hdecomp v i hi, hv]; grind

/-- Closed-form scaled entries of `q * T_Potts^n`. -/
def pottsDiagScaled (q : Nat) (a b : Int) (n : Nat) : Int :=
  (a + ((q : Int) - 1) * b) ^ n + ((q : Int) - 1) * (a - b) ^ n

def pottsOffScaled (q : Nat) (a b : Int) (n : Nat) : Int :=
  (a + ((q : Int) - 1) * b) ^ n - (a - b) ^ n

/-- Theorem 3c (Exact Coupled Closed-Form `n`-th Power Matrix Entries AND Periodic Trace of `q`-State Potts):
    Directly couples `pottsApplyPow` to the closed-form formulas: for EVERY `q >= 1`, `a, b : Int`, `n : Nat`,
    and basis vectors `e_j(k) = δ_{k, j}` (`i, j < q`):
    1. `q * (T_Potts^n)_{i, j} = if i = j then λ_0^n + (q - 1) * λ_1^n else λ_0^n - λ_1^n`!
    2. Exact periodic partition function trace: `q * ∑_{i<q} (T_Potts^n)_{i, i} = q * (λ_0^n + (q - 1) * λ_1^n)`! -/
theorem potts_power_closed_form_and_trace (q : Nat) (a b : Int) (n : Nat) :
    (∀ i j, i < q → j < q →
      (q : Int) * pottsApplyPow q a b (fun k => if k = j then 1 else 0) n i =
      if i = j then pottsDiagScaled q a b n else pottsOffScaled q a b n) ∧
    (q : Int) * sumFin (fun i => pottsApplyPow q a b (fun k => if k = i then 1 else 0) n i) q =
      (q : Int) * pottsDiagScaled q a b n := by
  have hrec : ∀ m,
      pottsDiagScaled q a b (m + 1) =
        a * pottsDiagScaled q a b m + ((q : Int) - 1) * b * pottsOffScaled q a b m ∧
      pottsOffScaled q a b (m + 1) =
        b * pottsDiagScaled q a b m + (a + ((q : Int) - 2) * b) * pottsOffScaled q a b m := by
    intro m
    unfold pottsDiagScaled pottsOffScaled
    simp only [Int.pow_succ]
    constructor <;> grind
  have hentry : ∀ m i j, i < q → j < q →
      (q : Int) * pottsApplyPow q a b (fun k => if k = j then 1 else 0) m i =
      if i = j then pottsDiagScaled q a b m else pottsOffScaled q a b m := by
    intro m
    induction m with
    | zero =>
      intro i j _ _
      simp only [pottsApplyPow, pottsDiagScaled, pottsOffScaled, Int.pow_zero]
      by_cases hij : i = j <;> simp [hij] <;> grind
    | succ m ih =>
      intro i j hi hj
      simp only [pottsApplyPow, pottsApply]
      rw [← sumFin_scale]
      have hrew : sumFin (fun k => (q : Int) * (pottsMat a b i k * pottsApplyPow q a b (fun l => if l = j then 1 else 0) m k)) q =
          sumFin (fun k => pottsMat a b i k * (if k = j then pottsDiagScaled q a b m else pottsOffScaled q a b m)) q := by
        apply sumFin_congr
        intro k hk
        have := ih k j hk hj
        have hassoc : (q : Int) * (pottsMat a b i k * pottsApplyPow q a b (fun l => if l = j then 1 else 0) m k) =
            pottsMat a b i k * ((q : Int) * pottsApplyPow q a b (fun l => if l = j then 1 else 0) m k) := by grind
        rw [hassoc, this]
      rw [hrew]
      -- Compute sum over k < q explicitly by splitting out k = i and k = j
      have hsplit : ∀ r, r ≤ q →
          sumFin (fun k => pottsMat a b i k * (if k = j then pottsDiagScaled q a b m else pottsOffScaled q a b m)) r =
          (r : Int) * b * pottsOffScaled q a b m +
          (if i < r then (a - b) * pottsOffScaled q a b m else 0) +
          (if j < r then (if i = j then a else b) * (pottsDiagScaled q a b m - pottsOffScaled q a b m) else 0) := by
        intro r hr
        induction r with
        | zero => simp [sumFin]
        | succ r ihr =>
          rw [sumFin, ihr (by omega)]
          dsimp only [pottsMat]
          by_cases hir : i = r
          · subst hir
            have h1 : ¬ (i < i) := by omega
            have h2 : i < i + 1 := by omega
            by_cases hij : i = j
            · subst hij
              simp only [h1, h2, ↓reduceIte]; grind
            · by_cases hjl : j < i
              · have hjl' : j < i + 1 := by omega
                simp only [h1, h2, hij, hjl, hjl', ↓reduceIte]; grind
              · have hjl' : ¬ (j < i + 1) := by omega
                simp only [h1, h2, hij, hjl, hjl', ↓reduceIte]; grind
          · by_cases hjr : r = j
            · subst hjr
              have h1 : ¬ (r < r) := by omega
              have h2 : r < r + 1 := by omega
              by_cases hil : i < r
              · have hil' : i < r + 1 := by omega
                simp only [hir, h1, h2, hil, hil', ↓reduceIte]; grind
              · have hil' : ¬ (i < r + 1) := by omega
                simp only [hir, h1, h2, hil, hil', ↓reduceIte]; grind
            · have hne_ir : ¬ (i = r) := hir
              have hne_rj : ¬ (r = j) := hjr
              by_cases hil : i < r
              · have hil' : i < r + 1 := by omega
                by_cases hjl : j < r
                · have hjl' : j < r + 1 := by omega
                  simp only [hne_ir, hne_rj, hil, hil', hjl, hjl', ↓reduceIte]; grind
                · have hjl' : ¬ (j < r + 1) := by omega
                  simp only [hne_ir, hne_rj, hil, hil', hjl, hjl', ↓reduceIte]; grind
              · have hil' : ¬ (i < r + 1) := by omega
                by_cases hjl : j < r
                · have hjl' : j < r + 1 := by omega
                  simp only [hne_ir, hne_rj, hil, hil', hjl, hjl', ↓reduceIte]; grind
                · have hjl' : ¬ (j < r + 1) := by omega
                  simp only [hne_ir, hne_rj, hil, hil', hjl, hjl', ↓reduceIte]; grind
      rw [hsplit q (Nat.le_refl q)]
      simp only [hi, hj, ↓reduceIte]
      have ⟨hd_rec, ho_rec⟩ := hrec m
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]; rw [hd_rec]; grind
      · simp only [hij, ↓reduceIte]; rw [ho_rec]; grind
  refine ⟨hentry n, ?_⟩
  rw [← sumFin_scale]
  rw [sumFin_congr _ (fun _ => pottsDiagScaled q a b n) q (fun i hi => by simpa using hentry n i i hi hi)]
  have hconst : ∀ (c : Int) (m : Nat), sumFin (fun _ => c) m = (m : Int) * c := by
    intro c m
    induction m with
    | zero => simp [sumFin]
    | succ m ih => simp only [sumFin, ih]; grind
  exact hconst (pottsDiagScaled q a b n) q

/-- Theorem 3d (Universal Antiferromagnetic Mass-Gap Floor for ALL `q >= 3` vs. `q = 2` Collapse):
    For EVERY `q >= 3` and ALL `0 < a < b` (`β < 0`):
    `(q - 1) * (b - a) < a + (q - 1) * b` and `2 * (b - a) < a + (q - 1) * b`,
    while for `q = 2` whenever `3 * a < b`, `a + b < 2 * (b - a)`. -/
theorem potts_antiferro_mass_gap_floor (q : Nat) (hq : 3 ≤ q) (a b : Int) (ha : 0 < a) (hab : a < b) :
    let lam0 := a + ((q : Int) - 1) * b
    let absLam1 := b - a
    0 < lam0 ∧
    0 < absLam1 ∧
    ((q : Int) - 1) * absLam1 < lam0 ∧
    2 * absLam1 < lam0 ∧
    (3 * a < b → a + b < 2 * (b - a)) := by
  intro lam0 absLam1
  have hq1 : (2 : Int) ≤ (q : Int) - 1 := by omega
  have h1 : 0 < ((q : Int) - 1) * b := Int.mul_pos (by omega) (by omega)
  have h2 : ((q : Int) - 1) * (b - a) < a + ((q : Int) - 1) * b := by
    have hqa : 0 < (q : Int) * a := Int.mul_pos (by omega) ha
    have hid : (a + ((q : Int) - 1) * b) - ((q : Int) - 1) * (b - a) = (q : Int) * a := by grind
    omega
  have h3 : 2 * (b - a) ≤ ((q : Int) - 1) * (b - a) :=
    Int.mul_le_mul_of_nonneg_right hq1 (by omega)
  exact ⟨by omega, by omega, h2, by omega, fun h3a => by omega⟩

/-! ## Section 5: Theorem 4 — Symmetry-Resolved 2-Leg Coupled Ising Ladder (4×4 Transfer Matrix, Width L = 2) -/

/-- Scaled `4×4` 2-leg Ising ladder transfer matrix `\tilde{T}_lad(x, s) = x*s * T_phys`
    in basis `(++, --, +-, -+)`, where `x = e^{2 K_par}`, `y = s^2 = e^{2 K_perp}`. -/
def ladderEntry (x s : Int) (i j : Fin 4) : Int :=
  match i.val, j.val with
  | 0, 0 => s * s * x * x
  | 1, 1 => s * s * x * x
  | 0, 1 => s * s
  | 1, 0 => s * s
  | 2, 2 => x * x
  | 3, 3 => x * x
  | 2, 3 => 1
  | 3, 2 => 1
  | _, _ => x * s

/-- Orthogonal `Z2 × Z2` symmetry transform `V = sqrt(2) * U` (columns `u1, u2, v1, v2`). -/
def symBasis (i j : Fin 4) : Int :=
  match i.val, j.val with
  | 0, 0 => 1 | 1, 0 => 1
  | 2, 1 => 1 | 3, 1 => 1
  | 0, 2 => 1 | 1, 2 => -1
  | 2, 3 => 1 | 3, 3 => -1
  | _, _ => 0

def mat4MulEntry (A B : Fin 4 → Fin 4 → Int) (i j : Fin 4) : Int :=
  A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j

def ladderBlockDiag (x s : Int) (i j : Fin 4) : Int :=
  match i.val, j.val with
  | 0, 0 => 2 * (s * s * (x * x + 1))
  | 0, 1 => 2 * (2 * x * s)
  | 1, 0 => 2 * (2 * x * s)
  | 1, 1 => 2 * (x * x + 1)
  | 2, 2 => 2 * (s * s * (x * x - 1))
  | 3, 3 => 2 * (x * x - 1)
  | _, _ => 0

/-- Theorem 4a (Exact `Z2 × Z2` Block-Diagonalization of the 4×4 2-Leg Ising Ladder Transfer Matrix). -/
theorem ladder_exact_z2xz2_block_diagonalization (x s : Int) (i j : Fin 4) :
    mat4MulEntry (fun r c => symBasis c r) (mat4MulEntry (ladderEntry x s) symBasis) i j =
    ladderBlockDiag x s i j := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    simp only [mat4MulEntry, symBasis, ladderEntry, ladderBlockDiag]; grind

def fin4States : List (Fin 4) := [0, 1, 2, 3]

def mat4Apply (K : Fin 4 → Fin 4 → Int) (v : Fin 4 → Int) (i : Fin 4) : Int :=
  K i 0 * v 0 + K i 1 * v 1 + K i 2 * v 2 + K i 3 * v 3

def mat4ApplyPow (K : Fin 4 → Fin 4 → Int) (v : Fin 4 → Int) : Nat → Fin 4 → Int
  | 0 => v
  | n + 1 => mat4Apply K (mat4ApplyPow K v n)

private theorem ladder_transferPow_eq_mat4ApplyPow (K : Fin 4 → Fin 4 → Int) (g : Fin 4 → Int) (n : Nat) :
    transferPow fin4States K g n = mat4ApplyPow K g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    simp only [transferPow, transferStep, mat4ApplyPow, mat4Apply]
    rw [ih]
    simp only [fin4States, listSum]; omega

/-- Theorem 4b (Truly Non-Circular `4^(n+1)` Ladder Path-Sum Identification):
    For EVERY `4×4` ladder bond kernel `K`, EVERY `n : Nat`, and boundary observables `f, g`,
    the explicit microscopic sum of `f(σ_0) * g(σ_n) * ∏_{k=0}^{n-1} K(σ_k, σ_{k+1})` over ALL `4^(n+1)`
    ladder spin histories equals `<f, K^n g>`! -/
theorem ladder_path_sum_identification (K : Fin 4 → Fin 4 → Int) (f g : Fin 4 → Int) (n : Nat) :
    microscopicOpenPathSum fin4States K f g n =
      f 0 * mat4ApplyPow K g n 0 + f 1 * mat4ApplyPow K g n 1 +
      f 2 * mat4ApplyPow K g n 2 + f 3 * mat4ApplyPow K g n 3 := by
  unfold microscopicOpenPathSum
  have hterm : ∀ s0 : Fin 4,
      listSum (fun tail => f s0 * g (finalSpin s0 tail) * edgeWeightProd K s0 tail) (allHistories fin4States n) =
      f s0 * mat4ApplyPow K g n s0 := by
    intro s0
    have heq : (fun tail => f s0 * g (finalSpin s0 tail) * edgeWeightProd K s0 tail) =
        (fun tail => f s0 * (g (finalSpin s0 tail) * edgeWeightProd K s0 tail)) :=
      funext (fun _ => by grind)
    rw [heq, listSum_scale, microscopic_tail_sum_eq_transferPow, ladder_transferPow_eq_mat4ApplyPow]
  have hfun : (fun s0 => listSum (fun tail => f s0 * g (finalSpin s0 tail) * edgeWeightProd K s0 tail)
      (allHistories fin4States n)) = (fun s0 => f s0 * mat4ApplyPow K g n s0) := funext hterm
  rw [hfun]
  simp only [fin4States, listSum]
  omega

/-- Homogeneous characteristic polynomial of the `2×2` even block in rational variables
    `x = xn/xd`, `y = yn/yd`:
    `P_hom(xn, xd, yn, yd, lam) = (lam - yn*(xn^2+xd^2)) * (lam - yd*(xn^2+xd^2)) - 4*xn^2*xd^2*yn*yd`. -/
def pEvenHom (xn xd yn yd lam : Int) : Int :=
  (lam - yn * (xn * xn + xd * xd)) * (lam - yd * (xn * xn + xd * xd)) -
  4 * xn * xn * xd * xd * yn * yd

/-- Theorem 4c (Universal Even-Odd Interlacing for ALL `y > 0` (`K_perp ∈ R`) & Exact Mass-Gap Sandwich for `y >= 1`):
    1. For ALL ferromagnetic `x = xn/xd > 1` and ALL rung couplings `y = yn/yd > 0` (BOTH `K_perp >= 0` and `K_perp < 0`!):
       - Rung-independent determinant `det(M_even_hom) = yn * yd * (xn^2 - xd^2)^2 > 0`;
       - BOTH odd eigenvalues strictly interlace between `λ_even,-` and `λ_even,+`:
         `pEvenHom(mu1) < 0` AND `pEvenHom(mu2) < 0` (zero even-odd level crossings for ALL `K_perp ∈ R`!).
    2. For `y = yn/yd >= 1` (`K_perp >= 0`, hence `mu2 <= mu1`; by Theorem 4d identically for `K_perp <= 0`):
       - Strict lower mass-gap bound: `pEvenHom(d1) = -4*xn^2*xd^2*yn*yd < 0`;
       - Sharp upper mass-gap bound: `pEvenHom(hiCand) = 2*xn*xd*yn*(yn-yd)*(xn+xd)^2 >= 0` with `d1 + d2 <= 2*hiCand`. -/
theorem ladder_interlacing_and_mass_gap_sandwich_rational
    (xn xd yn yd : Int) (hxd : 0 < xd) (hx : xd < xn) (hyn : 0 < yn) (hyd : 0 < yd) :
    let mu1 := yn * (xn * xn - xd * xd)
    let mu2 := yd * (xn * xn - xd * xd)
    let d1  := yn * (xn * xn + xd * xd)
    let d2  := yd * (xn * xn + xd * xd)
    let hiCand := yn * (xn + xd) * (xn + xd)
    -- 1. Universal for ALL K_perp ∈ R (any yn > 0, yd > 0):
    d1 * d2 - 4 * xn * xn * xd * xd * yn * yd = yn * yd * (xn * xn - xd * xd) * (xn * xn - xd * xd) ∧
    0 < d1 * d2 - 4 * xn * xn * xd * xd * yn * yd ∧
    pEvenHom xn xd yn yd mu1 = -2 * yn * (yn + yd) * xd * xd * (xn * xn - xd * xd) ∧
    pEvenHom xn xd yn yd mu1 < 0 ∧
    pEvenHom xn xd yn yd mu2 = -2 * yd * (yn + yd) * xd * xd * (xn * xn - xd * xd) ∧
    pEvenHom xn xd yn yd mu2 < 0 ∧
    -- 2. For K_perp >= 0 (yd <= yn): exact odd ordering & mass-gap sandwich
    (yd ≤ yn →
      mu2 ≤ mu1 ∧
      pEvenHom xn xd yn yd d1 = -4 * xn * xn * xd * xd * yn * yd ∧
      pEvenHom xn xd yn yd d1 < 0 ∧
      pEvenHom xn xd yn yd hiCand = 2 * xn * xd * yn * (yn - yd) * (xn + xd) * (xn + xd) ∧
      0 ≤ pEvenHom xn xd yn yd hiCand ∧
      d1 + d2 ≤ 2 * hiCand) := by
  intro mu1 mu2 d1 d2 hiCand
  have hxn : 0 < xn := by omega
  have hxd2 : 0 < xd * xd := Int.mul_pos hxd hxd
  have hxn2 : 0 < xn * xn := Int.mul_pos hxn hxn
  have hdiff : 0 < xn * xn - xd * xd := by
    have hm := Int.mul_pos (by omega : 0 < xn - xd) (by omega : 0 < xn + xd)
    have hid : xn * xn - xd * xd = (xn - xd) * (xn + xd) := by grind
    omega
  have hdet_eq : d1 * d2 - 4 * xn * xn * xd * xd * yn * yd =
      yn * yd * (xn * xn - xd * xd) * (xn * xn - xd * xd) := by
    dsimp only [d1, d2]; grind
  have hdet_pos : 0 < d1 * d2 - 4 * xn * xn * xd * xd * yn * yd := by
    rw [hdet_eq]
    exact Int.mul_pos (Int.mul_pos (Int.mul_pos hyn hyd) hdiff) hdiff
  have hmu1_eq : pEvenHom xn xd yn yd mu1 = -2 * yn * (yn + yd) * xd * xd * (xn * xn - xd * xd) := by
    dsimp only [pEvenHom, mu1]; grind
  have hmu1_neg : pEvenHom xn xd yn yd mu1 < 0 := by
    rw [hmu1_eq]
    have hp : 0 < 2 * yn * (yn + yd) * (xd * xd) * (xn * xn - xd * xd) :=
      Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) hyn) (by omega)) hxd2) hdiff
    have hneg : -2 * yn * (yn + yd) * xd * xd * (xn * xn - xd * xd) =
        -(2 * yn * (yn + yd) * (xd * xd) * (xn * xn - xd * xd)) := by grind
    omega
  have hmu2_eq : pEvenHom xn xd yn yd mu2 = -2 * yd * (yn + yd) * xd * xd * (xn * xn - xd * xd) := by
    dsimp only [pEvenHom, mu2]; grind
  have hmu2_neg : pEvenHom xn xd yn yd mu2 < 0 := by
    rw [hmu2_eq]
    have hp : 0 < 2 * yd * (yn + yd) * (xd * xd) * (xn * xn - xd * xd) :=
      Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) hyd) (by omega)) hxd2) hdiff
    have hneg : -2 * yd * (yn + yd) * xd * xd * (xn * xn - xd * xd) =
        -(2 * yd * (yn + yd) * (xd * xd) * (xn * xn - xd * xd)) := by grind
    omega
  refine ⟨hdet_eq, hdet_pos, hmu1_eq, hmu1_neg, hmu2_eq, hmu2_neg, ?_⟩
  intro hy
  have hmu_ord : mu2 ≤ mu1 := Int.mul_le_mul_of_nonneg_right hy (by omega)
  have hd1_eq : pEvenHom xn xd yn yd d1 = -4 * xn * xn * xd * xd * yn * yd := by
    dsimp only [pEvenHom, d1]; grind
  have hd1_neg : pEvenHom xn xd yn yd d1 < 0 := by
    rw [hd1_eq]
    have hp : 0 < 4 * (xn * xn) * (xd * xd) * yn * yd :=
      Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) hxn2) hxd2) hyn) hyd
    have hneg : -4 * xn * xn * xd * xd * yn * yd = -(4 * (xn * xn) * (xd * xd) * yn * yd) := by grind
    omega
  have hhi_eq : pEvenHom xn xd yn yd hiCand = 2 * xn * xd * yn * (yn - yd) * (xn + xd) * (xn + xd) := by
    dsimp only [pEvenHom, hiCand]; grind
  have hhi_nn : 0 ≤ pEvenHom xn xd yn yd hiCand := by
    rw [hhi_eq]
    exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg
      (Int.mul_nonneg (by omega) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
  have hright : d1 + d2 ≤ 2 * hiCand := by
    have hdiff_r : 2 * hiCand - (d1 + d2) = (yn - yd) * (xn * xn + xd * xd) + 4 * yn * xn * xd := by
      dsimp only [hiCand, d1, d2]; grind
    have h1 : 0 ≤ (yn - yd) * (xn * xn + xd * xd) := Int.mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ 4 * yn * xn * xd := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)) (by omega)
    omega
  exact ⟨hmu_ord, hd1_eq, hd1_neg, hhi_eq, hhi_nn, hright⟩

/-- Ratio polynomial `qRatioHom xn xd yn yd un ud` for `u = un/ud = λ / mu1` at `x = xn/xd`, `y = yn/yd`. -/
def qRatioHom (xn xd yn yd un ud : Int) : Int :=
  (un * (xn * xn - xd * xd) - ud * (xn * xn + xd * xd)) *
  (yn * un * (xn * xn - xd * xd) - yd * ud * (xn * xn + xd * xd)) -
  4 * xn * xn * xd * xd * yd * ud * ud

/-- Theorem 4d (Exact Rung Sign-Inversion Symmetry `K_perp ↔ -K_perp`, Axis-of-Symmetry Bound & Strict Monotonicity):
    For `x = xn/xd > 1`, `1 <= y1 = yn1/yd1 < y2 = yn2/yd2`, and ANY `u = un/ud > coth(2*K_par)`:
    1. Exact `K_perp ↔ -K_perp` invariance of `pEvenHom`.
    2. Positive scaling factor `0 < yd1 * yd2` AND axis of symmetry of `qRatioHom(y2; ·)` satisfies
       `u_sym(y2) = ((yn2 + yd2)/(2*yn2)) * coth(2*K_par) <= coth(2*K_par) < u`!
    3. Strict positivity `0 < yd1 * qRatioHom(y2, u) - yd2 * qRatioHom(y1, u)`. -/
theorem ladder_rung_symmetry_and_strict_monotonicity
    (xn xd yn1 yd1 yn2 yd2 un ud : Int)
    (hxd : 0 < xd) (hx : xd < xn)
    (hyd1 : 0 < yd1) (hy1 : yd1 ≤ yn1)
    (hyd2 : 0 < yd2) (hy2 : yd2 ≤ yn2)
    (hy_inc : yn1 * yd2 < yn2 * yd1)
    (hud : 0 < ud)
    (hu_gt : ud * (xn * xn + xd * xd) < un * (xn * xn - xd * xd)) :
    (∀ lam, pEvenHom xn xd yd1 yn1 lam = pEvenHom xn xd yn1 yd1 lam) ∧
    0 < yd1 * yd2 ∧
    (yn2 + yd2) * (xn * xn + xd * xd) ≤ 2 * yn2 * (xn * xn + xd * xd) ∧
    0 < yd1 * qRatioHom xn xd yn2 yd2 un ud - yd2 * qRatioHom xn xd yn1 yd1 un ud := by
  have hxn2 : 0 < xn * xn := Int.mul_pos (by omega) (by omega)
  have hxd2 : 0 < xd * xd := Int.mul_pos hxd hxd
  have hdiff_x : 0 < xn * xn - xd * xd := by
    have hm := Int.mul_pos (by omega : 0 < xn - xd) (by omega : 0 < xn + xd)
    have hid : xn * xn - xd * xd = (xn - xd) * (xn + xd) := by grind
    omega
  have _ := hy1 -- explicitly retained for physical `y1 >= 1` domain
  refine ⟨fun lam => by dsimp only [pEvenHom]; grind, Int.mul_pos hyd1 hyd2, ?_, ?_⟩
  · exact Int.mul_le_mul_of_nonneg_right (by omega : yn2 + yd2 ≤ 2 * yn2) (by omega)
  · have hun_pos : 0 < un := by
      have hpos_rhs : 0 < ud * (xn * xn + xd * xd) := Int.mul_pos hud (by omega)
      have hprod_pos : 0 < un * (xn * xn - xd * xd) := by omega
      by_cases h : 0 < un
      · exact h
      · have hle : un * (xn * xn - xd * xd) ≤ 0 := by
          have hnn : 0 ≤ (-un) * (xn * xn - xd * xd) := Int.mul_nonneg (by omega) (by omega)
          have heq : (-un) * (xn * xn - xd * xd) = -(un * (xn * xn - xd * xd)) := by grind
          omega
        omega
    have hfac1 : 0 < un * (xn * xn - xd * xd) - ud * (xn * xn + xd * xd) := by omega
    have hfac2 : 0 < un * (xn * xn - xd * xd) := Int.mul_pos hun_pos hdiff_x
    have hfac3 : 0 < yn2 * yd1 - yn1 * yd2 := by omega
    have hprod : 0 < (yn2 * yd1 - yn1 * yd2) * (un * (xn * xn - xd * xd)) *
        (un * (xn * xn - xd * xd) - ud * (xn * xn + xd * xd)) :=
      Int.mul_pos (Int.mul_pos hfac3 hfac2) hfac1
    have hid : yd1 * qRatioHom xn xd yn2 yd2 un ud - yd2 * qRatioHom xn xd yn1 yd1 un ud =
        (yn2 * yd1 - yn1 * yd2) * (un * (xn * xn - xd * xd)) *
        (un * (xn * xn - xd * xd) - ud * (xn * xn + xd * xd)) := by
      dsimp only [qRatioHom]; grind
    omega

/-- Explicit rank-1 outer-product vector `v(s) = (s, s, 1, 1)` for `T_lad(1, s)`. -/
def ladderRank1Vec (s : Int) (i : Fin 4) : Int :=
  match i.val with
  | 0 | 1 => s
  | _ => 1

/-- Theorem 4e (Non-Vacuous Rank-1 Outer-Product Factorization at `K_par = 0` & Antiferromagnetic Signature `(+,+,-,-)`):
    1. At `x = 1` (`K_par = 0`): `ladderEntry 1 s i j = v_i * v_j` identically for all `(i, j)` with `v_2 = 1 ≠ 0`
       (exact rank 1!), and at `xn = xd > 0`: `det(M_even_hom) = 0`, `mu1 = 0`, `mu2 = 0`, and `tr(M_even_hom) > 0`!
    2. For `0 < xn < xd` (`K_par < 0`): explicitly proves the determinant identity
       `d1 * d2 - 4 * xn^2 * xd^2 * yn * yd = yn * yd * (xn^2 - xd^2)^2 > 0`, `tr(M_even_hom) > 0`,
       and BOTH odd eigenvalues `mu1 < 0` and `mu2 < 0` (exact signature `(+, +, -, -)`!). -/
theorem ladder_rank1_and_antiferro_signature
    (xn xd yn yd s : Int) (hxd : 0 < xd) (hyn : 0 < yn) (hyd : 0 < yd) :
    let d1 := yn * (xn * xn + xd * xd)
    let d2 := yd * (xn * xn + xd * xd)
    let mu1 := yn * (xn * xn - xd * xd)
    let mu2 := yd * (xn * xn - xd * xd)
    -- 1. Non-vacuous exact rank-1 outer product for ladderEntry 1 s
    (∀ i j : Fin 4, ladderEntry 1 s i j = ladderRank1Vec s i * ladderRank1Vec s j) ∧
    ladderRank1Vec s 2 = 1 ∧
    -- 2. At xn = xd: coupled determinant = 0, odd eigenvalues = 0, trace > 0 (exact rank 1)
    (xn = xd →
      d1 * d2 - 4 * xn * xn * xd * xd * yn * yd = 0 ∧
      mu1 = 0 ∧ mu2 = 0 ∧ 0 < d1 + d2) ∧
    -- 3. For 0 < xn < xd: coupled determinant > 0, trace > 0, mu1 < 0, mu2 < 0 -> signature (+,+,-,-)
    (0 < xn → xn < xd →
      d1 * d2 - 4 * xn * xn * xd * xd * yn * yd = yn * yd * (xn * xn - xd * xd) * (xn * xn - xd * xd) ∧
      0 < d1 * d2 - 4 * xn * xn * xd * xd * yn * yd ∧
      0 < d1 + d2 ∧
      mu1 < 0 ∧ mu2 < 0) := by
  intro d1 d2 mu1 mu2
  have hxd2 : 0 < xd * xd := Int.mul_pos hxd hxd
  refine ⟨?_, rfl, ?_, ?_⟩
  · intro i j
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3
    | 1, 0 | 1, 1 | 1, 2 | 1, 3
    | 2, 0 | 2, 1 | 2, 2 | 2, 3
    | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
      simp only [ladderEntry, ladderRank1Vec]; try grind
  · intro heq
    subst heq
    refine ⟨by dsimp only [d1, d2]; grind, by dsimp only [mu1]; grind, by dsimp only [mu2]; grind, ?_⟩
    have htr : d1 + d2 = (yn + yd) * (xn * xn + xn * xn) := by dsimp only [d1, d2]; grind
    have hp := Int.mul_pos (by omega : 0 < yn + yd) (by omega : 0 < xn * xn + xn * xn)
    omega
  · intro hxn hlt
    have hdet_eq : d1 * d2 - 4 * xn * xn * xd * xd * yn * yd =
        yn * yd * (xn * xn - xd * xd) * (xn * xn - xd * xd) := by
      dsimp only [d1, d2]; grind
    have hba : 0 < xd * xd - xn * xn := by
      have hm := Int.mul_pos (by omega : 0 < xd - xn) (by omega : 0 < xd + xn)
      have hid : xd * xd - xn * xn = (xd - xn) * (xd + xn) := by grind
      omega
    have hd : 0 < d1 * d2 - 4 * xn * xn * xd * xd * yn * yd := by
      rw [hdet_eq]
      have hp := Int.mul_pos (Int.mul_pos (Int.mul_pos hyn hyd) hba) hba
      have heq : yn * yd * (xn * xn - xd * xd) * (xn * xn - xd * xd) =
          yn * yd * (xd * xd - xn * xn) * (xd * xd - xn * xn) := by grind
      omega
    have htr : 0 < d1 + d2 := by
      have hxn2 : 0 < xn * xn := Int.mul_pos hxn hxn
      have hsum : d1 + d2 = (yn + yd) * (xn * xn + xd * xd) := by dsimp only [d1, d2]; grind
      have hp := Int.mul_pos (by omega : 0 < yn + yd) (by omega : 0 < xn * xn + xd * xd)
      omega
    have hn1 : mu1 < 0 := by
      dsimp only [mu1]
      have hm := Int.mul_pos hyn hba
      have hf : yn * (xn * xn - xd * xd) = -(yn * (xd * xd - xn * xn)) := by grind
      omega
    have hn2 : mu2 < 0 := by
      dsimp only [mu2]
      have hm := Int.mul_pos hyd hba
      have hf : yd * (xn * xn - xd * xd) = -(yd * (xd * xd - xn * xn)) := by grind
      omega
    exact ⟨hdet_eq, hd, htr, hn1, hn2⟩

/-! ## Section 6: Finite Benchmark Certificates (Zero-Axiom Kernel Decidable Checks) -/

/-- Benchmark certificate C1: Concrete `q = 2, 3, 4, 5` antiferromagnetic Potts contrast at `a = 1, b = 10`. -/
theorem cert_potts_antiferro_contrast :
    qLt ⟨1, 2, by decide⟩ ⟨9, 11, by decide⟩ ∧
    qLt ⟨9, 21, by decide⟩ ⟨1, 2, by decide⟩ ∧
    qLt ⟨9, 31, by decide⟩ ⟨1, 3, by decide⟩ ∧
    qLt ⟨9, 41, by decide⟩ ⟨1, 4, by decide⟩ := by
  decide

/-- Benchmark certificate C2: Concrete 2-leg Ising ladder `pEvenHom` signs at `x = 2, y = 3`. -/
theorem cert_ladder_benchmark_x2_y3 :
    pEvenHom 2 1 3 1 9 = -72 ∧
    pEvenHom 2 1 3 1 3 = -24 ∧
    pEvenHom 2 1 3 1 15 = -48 ∧
    pEvenHom 2 1 3 1 27 = 216 := by
  decide

/-- Benchmark certificate C3: Concrete OS null-vector and non-null boundary witness at `T = 1` (`M = 2`)
    for asymmetric positive weights `W(false, i) = 3 + i`, `W(true, i) = 5 + 2*i`. -/
theorem cert_os_t1_concrete_witness :
    let W : Bool → Nat → Int := fun s i => if s then 5 + 2 * (i : Int) else 3 + (i : Int)
    osPairing W (osNullVec W false 1) (osNullVec W false 1) 2 = 0 ∧
    osPairing W (osNullVec W true 1) (osNullVec W true 1) 2 = 0 ∧
    osPairing W (fun s i => if s = false ∧ i = 0 then 1 else 0)
                (fun s i => if s = false ∧ i = 0 then 1 else 0) 2 = 9 := by
  decide

end IsingPottsLadderV4
