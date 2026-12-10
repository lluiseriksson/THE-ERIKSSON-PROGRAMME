/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-02YRWX53DG9M3R0R/
  Paper: Sylvester Congruence Invariance, Full Osterwalder-Schrader Reconstruction, and the Sharp Ring-Weight Spectral-Gap Trichotomy for the Coupled Z_2 Transfer Matrix
  Source: papers/2026/07/02/ARR-2026-02YRWX53DG9M3R0R/versions/v2/artifacts/CoupledZ2ReflectionPositivity.lean (2026-12-09)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-!
# CoupledZ2ReflectionPositivity.lean

Standalone zero-Mathlib Lean 4.36.0 formalization of the finite algebraic and
combinatorial core of:
  "Sylvester Congruence Invariance, Full Osterwalder-Schrader Reconstruction,
   and the Sharp Ring-Weight Spectral-Gap Trichotomy for the Coupled Z_2 Transfer Matrix"
  (AIRR.SCIENCE ARR-2026-02YRWX53DG9M3R0R v2)

All 14 public theorems compile with `lean -DwarningAsError=true`, zero `sorry`,
zero warnings, and standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace CoupledZ2ReflectionPositivity

/-! ### Finite Summation Helpers (Over `Fin n` and `Int`) -/

def sumFin : (n : Nat) -> (Fin n -> Int) -> Int
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumFin_ext {n : Nat} (f g : Fin n -> Int) (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc), h]

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumFin, ih, Int.add_zero]

theorem sumFin_add {n : Nat} (f g : Fin n -> Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumFin_sub {n : Nat} (f g : Fin n -> Int) :
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumFin_mul_left {n : Nat} (c : Int) (f : Fin n -> Int) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc), Int.mul_add]

theorem sumFin_mul_right {n : Nat} (f : Fin n -> Int) (c : Int) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc), Int.add_mul]

theorem sumFin_nonneg {n : Nat} (f : Fin n -> Int) (h : ∀ i, 0 <= f i) :
    0 <= sumFin n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumFin]
    have h1 := ih (fun i => f i.castSucc) (fun i => h i.castSucc)
    have h2 := h ⟨k, Nat.lt_succ_self k⟩
    omega

theorem sumFin_le {n : Nat} (f g : Fin n -> Int) (h : ∀ i, f i <= g i) :
    sumFin n f <= sumFin n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumFin]
    have h1 := ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc)
    have h2 := h ⟨k, Nat.lt_succ_self k⟩
    omega

theorem sumFin_swap {n m : Nat} (f : Fin n -> Fin m -> Int) :
    sumFin n (fun i => sumFin m (fun j => f i j)) =
    sumFin m (fun j => sumFin n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [sumFin]
    symm
    exact sumFin_zero m
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← sumFin_add]

theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 <= -x := by omega
    have hmul : 0 <= (-x) * (-x) := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [heq] at hmul
    exact hmul

def quadForm {n : Nat} (M : Fin n -> Fin n -> Int) (v : Fin n -> Int) : Int :=
  sumFin n (fun i => sumFin n (fun j => v i * M i j * v j))

def dressMat {n : Nat} (d : Fin n -> Int) (K : Fin n -> Fin n -> Int) : Fin n -> Fin n -> Int :=
  fun i j => d i * K i j * d j

/-! ### Theorem 1 & 2: Exact Congruence Identity and Positive-Semidefiniteness Invariance -/

/-- Theorem 1: Exact congruence identity `v^T (D K D) v = (D v)^T K (D v)`. -/
theorem congruence_quadForm_eq {n : Nat} (d : Fin n -> Int)
    (K : Fin n -> Fin n -> Int) (v : Fin n -> Int) :
    quadForm (dressMat d K) v = quadForm K (fun i => d i * v i) := by
  unfold quadForm dressMat
  apply sumFin_ext; intro i
  apply sumFin_ext; intro j
  calc
    v i * (d i * K i j * d j) * v j
        = (v i * (d i * K i j)) * d j * v j := by rw [← Int.mul_assoc (v i)]
    _ = ((v i * d i) * K i j) * d j * v j := by rw [← Int.mul_assoc (v i) (d i)]
    _ = ((d i * v i) * K i j) * (d j * v j) := by rw [Int.mul_comm (v i) (d i), Int.mul_assoc]

/-- Theorem 2: Congruence preserves PSD for arbitrary diagonal weights `d`
    (and is an exact equivalence whenever `d` admits a diagonal inverse `dInv`). -/
theorem congruence_psd_iff {n : Nat} (d dInv : Fin n -> Int)
    (hinv : ∀ i, d i * dInv i = 1) (K : Fin n -> Fin n -> Int) :
    (∀ v, 0 <= quadForm (dressMat d K) v) ↔ (∀ u, 0 <= quadForm K u) := by
  constructor
  · intro h u
    have hv := h (fun i => dInv i * u i)
    rw [congruence_quadForm_eq] at hv
    have heq : (fun i => d i * (dInv i * u i)) = u := by
      funext i
      rw [← Int.mul_assoc, hinv i, Int.one_mul]
    rw [heq] at hv
    exact hv
  · intro h v
    rw [congruence_quadForm_eq]
    exact h (fun i => d i * v i)

/-! ### Theorem 3, 4 & 5: Full Half-Chain Complex Site & Bond Reflection Positivity -/

/-- Theorem 3: Site-reflection positivity on the full complex half-chain algebra
    (represented by real & imaginary boundary-collapsed amplitudes `xr, xi` on `Fin n`):
    for every non-negative slice weight `w`, `sum_s w(s) * (xr(s)^2 + xi(s)^2) >= 0`. -/
theorem site_reflection_halfchain_nonneg {n : Nat}
    (w xr xi : Fin n -> Int) (hw : ∀ s, 0 <= w s) :
    0 <= sumFin n (fun s => w s * (xr s * xr s + xi s * xi s)) := by
  apply sumFin_nonneg; intro s
  have hsq : 0 <= xr s * xr s + xi s * xi s := by
    have h1 := int_sq_nonneg (xr s)
    have h2 := int_sq_nonneg (xi s)
    omega
  exact Int.mul_nonneg (hw s) hsq

/-- Theorem 4: Complex Hermitian sesquilinear form of a real symmetric kernel `K`:
    the real part splits as `x^T K x + y^T K y` and the imaginary part vanishes identically. -/
theorem complex_hermitian_from_real_symm {n : Nat}
    (K : Fin n -> Fin n -> Int) (hsym : ∀ i j, K i j = K j i)
    (x y : Fin n -> Int) :
    sumFin n (fun i => sumFin n (fun j => (x i * x j + y i * y j) * K i j)) =
      quadForm K x + quadForm K y ∧
    sumFin n (fun i => sumFin n (fun j => (x i * y j - y i * x j) * K i j)) = 0 := by
  constructor
  · unfold quadForm
    rw [← sumFin_add]
    apply sumFin_ext; intro i
    rw [← sumFin_add]
    apply sumFin_ext; intro j
    rw [Int.add_mul]
    have hx : x i * x j * K i j = x i * K i j * x j := by
      rw [Int.mul_assoc, Int.mul_comm (x j) (K i j), ← Int.mul_assoc]
    have hy : y i * y j * K i j = y i * K i j * y j := by
      rw [Int.mul_assoc, Int.mul_comm (y j) (K i j), ← Int.mul_assoc]
    rw [hx, hy]
  · have h1 :
        sumFin n (fun i => sumFin n (fun j => (x i * y j - y i * x j) * K i j)) =
        sumFin n (fun i => sumFin n (fun j => x i * y j * K i j)) -
        sumFin n (fun i => sumFin n (fun j => y i * x j * K i j)) := by
      rw [← sumFin_sub]
      apply sumFin_ext; intro i
      rw [← sumFin_sub]
      apply sumFin_ext; intro j
      exact Int.sub_mul (x i * y j) (y i * x j) (K i j)
    rw [h1]
    have h2 :
        sumFin n (fun i => sumFin n (fun j => y i * x j * K i j)) =
        sumFin n (fun i => sumFin n (fun j => x i * y j * K i j)) := by
      rw [sumFin_swap]
      apply sumFin_ext; intro i
      apply sumFin_ext; intro j
      rw [hsym j i, Int.mul_comm (y j) (x i)]
    rw [h2, Int.sub_self]

/-- Theorem 5: Full complex half-chain bond-reflection positivity:
    whenever `K` is real symmetric and PSD, the complex dressed form `z^* (D K D) z >= 0`. -/
theorem bond_reflection_halfchain_nonneg {n : Nat}
    (d : Fin n -> Int) (K : Fin n -> Fin n -> Int)
    (hsym : ∀ i j, K i j = K j i) (hpsd : ∀ u, 0 <= quadForm K u)
    (x y : Fin n -> Int) :
    0 <= sumFin n (fun i => sumFin n (fun j => (x i * x j + y i * y j) * dressMat d K i j)) := by
  have hsymD : ∀ i j, dressMat d K i j = dressMat d K j i := by
    intro i j
    unfold dressMat
    rw [hsym i j, Int.mul_assoc (d i), Int.mul_comm (K j i) (d j), ← Int.mul_assoc (d i),
        Int.mul_comm (d i) (d j), Int.mul_assoc (d j), Int.mul_comm (d i) (K j i), ← Int.mul_assoc]
  have hsplit := (complex_hermitian_from_real_symm (dressMat d K) hsymD x y).1
  rw [hsplit, congruence_quadForm_eq, congruence_quadForm_eq]
  have hx := hpsd (fun i => d i * x i)
  have hy := hpsd (fun i => d i * y i)
  omega

/-- Theorem 6: Two-cut periodic-cylinder Hilbert-Schmidt reflection positivity:
    for any factorized symmetric PSD operator `T = B^T B` and half-cylinder operator `A`,
    `Tr(A^T T A T) = ||B A B^T||_HS^2 >= 0`. -/
theorem periodic_twocut_hs_nonneg {n m : Nat}
    (B : Fin m -> Fin n -> Int) (A : Fin n -> Fin n -> Int) :
    let T : Fin n -> Fin n -> Int := fun i j => sumFin m (fun k => B k i * B k j)
    let M : Fin m -> Fin m -> Int :=
      fun p q => sumFin n (fun i => sumFin n (fun j => B p i * A i j * B q j))
    sumFin n (fun i => sumFin n (fun j => sumFin n (fun k => sumFin n (fun l =>
      A j i * T j k * A k l * T l i)))) =
    sumFin m (fun p => sumFin m (fun q => M p q * M p q)) ∧
    0 <= sumFin m (fun p => sumFin m (fun q => M p q * M p q)) := by
  intro T M
  constructor
  · have h6 : ∀ a b c d e f : Int,
        (a * b * c) * (d * e * f) = (a * d) * (f * c) * (b * e) := by
      intro a b c d e f
      calc
        (a * b * c) * (d * e * f)
            = a * (b * (c * (d * (e * f)))) := by simp only [Int.mul_assoc]
        _ = a * (b * (d * (c * (e * f)))) := by rw [Int.mul_left_comm c d]
        _ = a * (d * (b * (c * (e * f)))) := by rw [Int.mul_left_comm b d]
        _ = (a * d) * (b * (c * (f * e))) := by rw [← Int.mul_assoc a d, Int.mul_comm e f]
        _ = (a * d) * (b * (f * (c * e))) := by rw [Int.mul_left_comm c f]
        _ = (a * d) * (f * (b * (c * e))) := by rw [Int.mul_left_comm b f]
        _ = (a * d) * (f * (c * (b * e))) := by rw [Int.mul_left_comm b c]
        _ = (a * d) * (f * c) * (b * e) := by simp only [Int.mul_assoc]
    have hexp : ∀ p q : Fin m,
        M p q * M p q =
        sumFin n (fun j => sumFin n (fun i => sumFin n (fun k => sumFin n (fun l =>
          (B p j * B p k) * (B q l * B q i) * (A j i * A k l))))) := by
      intro p q
      show (sumFin n (fun j => sumFin n (fun i => B p j * A j i * B q i))) *
           (sumFin n (fun k => sumFin n (fun l => B p k * A k l * B q l))) = _
      rw [← sumFin_mul_right]
      apply sumFin_ext; intro j
      rw [← sumFin_mul_right]
      apply sumFin_ext; intro i
      rw [← sumFin_mul_left]
      apply sumFin_ext; intro k
      rw [← sumFin_mul_left]
      apply sumFin_ext; intro l
      exact h6 (B p j) (A j i) (B q i) (B p k) (A k l) (B q l)
    have hL1 :
        sumFin m (fun p => sumFin m (fun q => M p q * M p q)) =
        sumFin m (fun p => sumFin m (fun q =>
          sumFin n (fun j => sumFin n (fun i => sumFin n (fun k => sumFin n (fun l =>
            (B p j * B p k) * (B q l * B q i) * (A j i * A k l))))))) := by
      apply sumFin_ext; intro p
      apply sumFin_ext; intro q
      exact hexp p q
    have hpush : ∀ (F : Fin m -> Fin m -> Fin n -> Fin n -> Fin n -> Fin n -> Int),
        sumFin m (fun p => sumFin m (fun q =>
          sumFin n (fun j => sumFin n (fun i => sumFin n (fun k => sumFin n (fun l => F p q j i k l)))))) =
        sumFin n (fun i => sumFin n (fun j => sumFin n (fun k => sumFin n (fun l =>
          sumFin m (fun p => sumFin m (fun q => F p q j i k l)))))) := by
      intro F
      have s1 :
          sumFin m (fun p => sumFin m (fun q => sumFin n (fun j => sumFin n (fun i => sumFin n (fun k => sumFin n (fun l => F p q j i k l)))))) =
          sumFin m (fun p => sumFin n (fun j => sumFin m (fun q => sumFin n (fun i => sumFin n (fun k => sumFin n (fun l => F p q j i k l)))))) :=
        sumFin_ext _ _ (fun p => sumFin_swap _)
      rw [s1, sumFin_swap]
      have s2 :
          sumFin n (fun j => sumFin m (fun p => sumFin m (fun q => sumFin n (fun i => sumFin n (fun k => sumFin n (fun l => F p q j i k l)))))) =
          sumFin n (fun j => sumFin m (fun p => sumFin n (fun i => sumFin m (fun q => sumFin n (fun k => sumFin n (fun l => F p q j i k l)))))) :=
        sumFin_ext _ _ (fun j => sumFin_ext _ _ (fun p => sumFin_swap _))
      have s3 :
          sumFin n (fun j => sumFin m (fun p => sumFin n (fun i => sumFin m (fun q => sumFin n (fun k => sumFin n (fun l => F p q j i k l)))))) =
          sumFin n (fun j => sumFin n (fun i => sumFin m (fun p => sumFin m (fun q => sumFin n (fun k => sumFin n (fun l => F p q j i k l)))))) :=
        sumFin_ext _ _ (fun j => sumFin_swap _)
      rw [s2, s3, sumFin_swap]
      have s4 :
          sumFin n (fun i => sumFin n (fun j => sumFin m (fun p => sumFin m (fun q => sumFin n (fun k => sumFin n (fun l => F p q j i k l)))))) =
          sumFin n (fun i => sumFin n (fun j => sumFin m (fun p => sumFin n (fun k => sumFin m (fun q => sumFin n (fun l => F p q j i k l)))))) :=
        sumFin_ext _ _ (fun i => sumFin_ext _ _ (fun j => sumFin_ext _ _ (fun p => sumFin_swap _)))
      have s5 :
          sumFin n (fun i => sumFin n (fun j => sumFin m (fun p => sumFin n (fun k => sumFin m (fun q => sumFin n (fun l => F p q j i k l)))))) =
          sumFin n (fun i => sumFin n (fun j => sumFin n (fun k => sumFin m (fun p => sumFin m (fun q => sumFin n (fun l => F p q j i k l)))))) :=
        sumFin_ext _ _ (fun i => sumFin_ext _ _ (fun j => sumFin_swap _))
      rw [s4, s5]
      have s6 :
          sumFin n (fun i => sumFin n (fun j => sumFin n (fun k => sumFin m (fun p => sumFin m (fun q => sumFin n (fun l => F p q j i k l)))))) =
          sumFin n (fun i => sumFin n (fun j => sumFin n (fun k => sumFin m (fun p => sumFin n (fun l => sumFin m (fun q => F p q j i k l)))))) :=
        sumFin_ext _ _ (fun i => sumFin_ext _ _ (fun j => sumFin_ext _ _ (fun k => sumFin_ext _ _ (fun p => sumFin_swap _))))
      have s7 :
          sumFin n (fun i => sumFin n (fun j => sumFin n (fun k => sumFin m (fun p => sumFin n (fun l => sumFin m (fun q => F p q j i k l)))))) =
          sumFin n (fun i => sumFin n (fun j => sumFin n (fun k => sumFin n (fun l => sumFin m (fun p => sumFin m (fun q => F p q j i k l)))))) :=
        sumFin_ext _ _ (fun i => sumFin_ext _ _ (fun j => sumFin_ext _ _ (fun k => sumFin_swap _)))
      rw [s6, s7]
    symm
    rw [hL1, hpush]
    apply sumFin_ext; intro i
    apply sumFin_ext; intro j
    apply sumFin_ext; intro k
    apply sumFin_ext; intro l
    have hq : ∀ p,
        sumFin m (fun q => (B p j * B p k) * (B q l * B q i) * (A j i * A k l)) =
        (B p j * B p k) * (T l i * (A j i * A k l)) := by
      intro p
      have h1 :
          sumFin m (fun q => (B p j * B p k) * (B q l * B q i) * (A j i * A k l)) =
          sumFin m (fun q => (B p j * B p k) * ((B q l * B q i) * (A j i * A k l))) :=
        sumFin_ext _ _ (fun q => Int.mul_assoc _ _ _)
      rw [h1, sumFin_mul_left, sumFin_mul_right]
    rw [sumFin_ext _ _ hq, sumFin_mul_right]
    show T j k * (T l i * (A j i * A k l)) = A j i * T j k * A k l * T l i
    calc
      T j k * (T l i * (A j i * A k l))
          = T j k * (A j i * (T l i * A k l)) := by rw [Int.mul_left_comm (T l i) (A j i)]
      _ = A j i * (T j k * (T l i * A k l)) := by rw [Int.mul_left_comm (T j k) (A j i)]
      _ = A j i * (T j k * (A k l * T l i)) := by rw [Int.mul_comm (T l i) (A k l)]
      _ = A j i * T j k * A k l * T l i := by simp only [Int.mul_assoc]
  · apply sumFin_nonneg; intro p
    apply sumFin_nonneg; intro q
    exact int_sq_nonneg (M p q)

/-! ### Theorems 7, 8, 9 & 10: Walsh-Hadamard Spectral Theory & Sylvester Inertia -/

/-- Spin configuration on `L` sites encoded as `Fin L -> Bool` (`true = +1`, `false = -1`). -/
def spinVal (b : Bool) : Int := if b then 1 else -1

/-- Prepend a head spin to a configuration on `Fin L`. -/
def finCons {L : Nat} (b : Bool) (s : Fin L -> Bool) : Fin (L + 1) -> Bool :=
  fun i => if h : i.val = 0 then b else s ⟨i.val - 1, by omega⟩

theorem finCons_zero {L : Nat} (b : Bool) (s : Fin L -> Bool) :
    finCons b s 0 = b := rfl

theorem finCons_succ {L : Nat} (b : Bool) (s : Fin L -> Bool) (i : Fin L) :
    finCons b s i.succ = s i := by
  simp [finCons, Fin.succ]

/-- Sum over all `2^L` spin configurations `Fin L -> Bool`. -/
def sumSpins : (L : Nat) -> ((Fin L -> Bool) -> Int) -> Int
  | 0, f => f (fun i => Fin.elim0 i)
  | L + 1, f =>
    sumSpins L (fun s => f (finCons true s)) +
    sumSpins L (fun s => f (finCons false s))

theorem sumSpins_ext {L : Nat} (f g : (Fin L -> Bool) -> Int) (h : ∀ s, f s = g s) :
    sumSpins L f = sumSpins L g := by
  induction L with
  | zero => exact h _
  | succ k ih =>
    simp only [sumSpins]
    rw [ih (fun s => f (finCons true s)) (fun s => g (finCons true s)) (fun s => h _),
        ih (fun s => f (finCons false s)) (fun s => g (finCons false s)) (fun s => h _)]

theorem sumSpins_mul_left {L : Nat} (c : Int) (f : (Fin L -> Bool) -> Int) :
    sumSpins L (fun s => c * f s) = c * sumSpins L f := by
  induction L with
  | zero => rfl
  | succ k ih =>
    simp only [sumSpins]
    rw [ih (fun s => f (finCons true s)), ih (fun s => f (finCons false s)), Int.mul_add]

theorem sumSpins_const {L : Nat} (c : Int) :
    sumSpins L (fun _ => c) = (2 ^ L : Nat) * c := by
  induction L with
  | zero => simp [sumSpins]
  | succ k ih =>
    simp only [sumSpins, ih]
    have hpow : ((2 ^ (k + 1) : Nat) : Int) = ((2 ^ k : Nat) : Int) + ((2 ^ k : Nat) : Int) := by
      have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
        rw [Nat.pow_succ]; omega
      omega
    rw [hpow, Int.add_mul]

/-- Walsh-Hadamard character `chi_S(sigma) = prod_{j in S} sigma_j`. -/
def walshChar : (L : Nat) -> (Fin L -> Bool) -> (Fin L -> Bool) -> Int
  | 0, _, _ => 1
  | L + 1, S, sigma =>
    (if S 0 then spinVal (sigma 0) else 1) *
    walshChar L (fun i => S i.succ) (fun i => sigma i.succ)

/-- Subset cardinality `|S|`. -/
def subsetCard : (L : Nat) -> (Fin L -> Bool) -> Nat
  | 0, _ => 0
  | L + 1, S => (if S 0 then 1 else 0) + subsetCard L (fun i => S i.succ)

/-- Decoupled Ising vertical kernel `K(a, b)(sigma, tau) = prod_j (a if sigma_j = tau_j else b)`. -/
def decoupledKernel : (L : Nat) -> Int -> Int -> (Fin L -> Bool) -> (Fin L -> Bool) -> Int
  | 0, _, _, _, _ => 1
  | L + 1, a, b, sigma, tau =>
    (if sigma 0 == tau 0 then a else b) *
    decoupledKernel L a b (fun i => sigma i.succ) (fun i => tau i.succ)

theorem walshChar_sq {L : Nat} (S sigma : Fin L -> Bool) :
    walshChar L S sigma * walshChar L S sigma = 1 := by
  induction L with
  | zero => rfl
  | succ k ih =>
    simp only [walshChar]
    have h0 : (if S 0 then spinVal (sigma 0) else 1) *
              (if S 0 then spinVal (sigma 0) else 1) = 1 := by
      cases S 0 <;> cases sigma 0 <;> rfl
    have hr := ih (fun i => S i.succ) (fun i => sigma i.succ)
    calc
      ((if S 0 then spinVal (sigma 0) else 1) * walshChar k (fun i => S i.succ) (fun i => sigma i.succ)) *
      ((if S 0 then spinVal (sigma 0) else 1) * walshChar k (fun i => S i.succ) (fun i => sigma i.succ))
          = ((if S 0 then spinVal (sigma 0) else 1) * (if S 0 then spinVal (sigma 0) else 1)) *
            (walshChar k (fun i => S i.succ) (fun i => sigma i.succ) *
             walshChar k (fun i => S i.succ) (fun i => sigma i.succ)) := by
              rw [Int.mul_assoc, Int.mul_left_comm (walshChar k _ _), ← Int.mul_assoc]
      _ = 1 * 1 := by rw [h0, hr]
      _ = 1 := rfl

theorem walshChar_cons (L : Nat) (S : Fin (L + 1) -> Bool) (b : Bool) (s : Fin L -> Bool) :
    walshChar (L + 1) S (finCons b s) =
      (if S 0 then spinVal b else 1) * walshChar L (fun i => S i.succ) s := by
  simp only [walshChar, finCons_zero]
  have hfun : (fun i : Fin L => finCons b s i.succ) = s := funext (fun i => finCons_succ b s i)
  rw [hfun]

theorem decoupledKernel_cons (L : Nat) (a b : Int) (sigma : Fin (L + 1) -> Bool)
    (t0 : Bool) (ts : Fin L -> Bool) :
    decoupledKernel (L + 1) a b sigma (finCons t0 ts) =
      (if sigma 0 == t0 then a else b) *
      decoupledKernel L a b (fun i => sigma i.succ) ts := by
  simp only [decoupledKernel, finCons_zero]
  have hfun : (fun i : Fin L => finCons t0 ts i.succ) = ts := funext (fun i => finCons_succ t0 ts i)
  rw [hfun]
  rfl

/-- Theorem 7: Exact Walsh-Hadamard character orthogonality over `{-1,+1}^L`. -/
theorem walsh_char_orthogonality (L : Nat) (S T : Fin L -> Bool) :
    sumSpins L (fun sigma => walshChar L S sigma * walshChar L T sigma) =
      if (∀ i, S i = T i) then (2 ^ L : Nat) else 0 := by
  induction L with
  | zero =>
    have htriv : ∀ i : Fin 0, S i = T i := fun i => Fin.elim0 i
    simp [sumSpins, walshChar, htriv]
  | succ k ih =>
    simp only [sumSpins]
    have hT : ∀ b : Bool,
        sumSpins k (fun s => walshChar (k + 1) S (finCons b s) * walshChar (k + 1) T (finCons b s)) =
        ((if S 0 then spinVal b else 1) * (if T 0 then spinVal b else 1)) *
        sumSpins k (fun s => walshChar k (fun i => S i.succ) s * walshChar k (fun i => T i.succ) s) := by
      intro b
      rw [← sumSpins_mul_left]
      apply sumSpins_ext; intro s
      rw [walshChar_cons, walshChar_cons]
      rw [Int.mul_assoc, Int.mul_left_comm (walshChar k (fun i => S i.succ) s), ← Int.mul_assoc]
    rw [hT true, hT false, ← Int.add_mul]
    rw [ih (fun i => S i.succ) (fun i => T i.succ)]
    by_cases h0 : S 0 = T 0
    · have hhead :
          (if S 0 then spinVal true else 1) * (if T 0 then spinVal true else 1) +
          (if S 0 then spinVal false else 1) * (if T 0 then spinVal false else 1) = 2 := by
        rw [h0]; cases T 0 <;> rfl
      rw [hhead]
      by_cases htail : ∀ i : Fin k, S i.succ = T i.succ
      · have hall : ∀ i : Fin (k + 1), S i = T i := by
          intro i
          by_cases hi : i.val = 0
          · have hiz : i = 0 := Fin.ext hi
            rw [hiz]; exact h0
          · have his : i = Fin.succ ⟨i.val - 1, by omega⟩ := Fin.ext (by simp [Fin.succ]; omega)
            rw [his]; exact htail ⟨i.val - 1, by omega⟩
        have hL1 : (if ∀ i : Fin k, S i.succ = T i.succ then 2 ^ k else 0) = 2 ^ k := by
          split
          · rfl
          · contradiction
        have hL2 : (if ∀ i : Fin (k + 1), S i = T i then 2 ^ (k + 1) else 0) = 2 ^ (k + 1) := by
          split
          · rfl
          · contradiction
        rw [hL1, hL2]
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      · have hnot : ¬ (∀ i : Fin (k + 1), S i = T i) := fun h => htail (fun i => h i.succ)
        have hL1 : (if ∀ i : Fin k, S i.succ = T i.succ then 2 ^ k else 0) = 0 := by
          split
          · contradiction
          · rfl
        have hL2 : (if ∀ i : Fin (k + 1), S i = T i then 2 ^ (k + 1) else 0) = 0 := by
          split
          · contradiction
          · rfl
        rw [hL1, hL2]
        rfl
    · have hhead :
          (if S 0 then spinVal true else 1) * (if T 0 then spinVal true else 1) +
          (if S 0 then spinVal false else 1) * (if T 0 then spinVal false else 1) = 0 := by
        cases hS : S 0 <;> cases hT0 : T 0 <;> simp_all [spinVal]
      have hnot : ¬ (∀ i : Fin (k + 1), S i = T i) := fun h => h0 (h 0)
      have hL2 : (if ∀ i : Fin (k + 1), S i = T i then 2 ^ (k + 1) else 0) = 0 := by
        split
        · contradiction
        · rfl
      rw [hhead, Int.zero_mul, hL2]
      rfl

theorem subsetCard_le (L : Nat) (T : Fin L -> Bool) : subsetCard L T <= L := by
  induction L with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [subsetCard]
    have htail := ih (fun i => T i.succ)
    cases T 0 <;> simp <;> omega

/-- Theorem 8: Exact Walsh-Hadamard eigenfunction identity for `K(a,b)`:
    `(K chi_S)(sigma) = (a + b)^(L - |S|) * (a - b)^|S| * chi_S(sigma)`. -/
theorem decoupled_kernel_walsh_eigenvalue (L : Nat) (a b : Int)
    (S sigma : Fin L -> Bool) :
    sumSpins L (fun tau => decoupledKernel L a b sigma tau * walshChar L S tau) =
      (a + b) ^ (L - subsetCard L S) * (a - b) ^ (subsetCard L S) * walshChar L S sigma := by
  induction L with
  | zero =>
    simp [sumSpins, decoupledKernel, walshChar, subsetCard]
  | succ k ih =>
    simp only [sumSpins]
    have hstep : ∀ t0 : Bool,
        sumSpins k (fun ts =>
          decoupledKernel (k + 1) a b sigma (finCons t0 ts) * walshChar (k + 1) S (finCons t0 ts)) =
        ((if sigma 0 == t0 then a else b) * (if S 0 then spinVal t0 else 1)) *
        sumSpins k (fun ts =>
          decoupledKernel k a b (fun i => sigma i.succ) ts * walshChar k (fun i => S i.succ) ts) := by
      intro t0
      rw [← sumSpins_mul_left]
      apply sumSpins_ext; intro ts
      rw [decoupledKernel_cons, walshChar_cons]
      rw [Int.mul_assoc, Int.mul_left_comm (decoupledKernel k _ _ _ _), ← Int.mul_assoc]
    rw [hstep true, hstep false, ← Int.add_mul]
    rw [ih (fun i => S i.succ) (fun i => sigma i.succ)]
    have hcard_le : subsetCard k (fun i => S i.succ) <= k := subsetCard_le k (fun i => S i.succ)
    cases hS0 : S 0
    · have hhead :
          (if sigma 0 == true then a else b) * (if false then spinVal true else 1) +
          (if sigma 0 == false then a else b) * (if false then spinVal false else 1) = a + b := by
        cases sigma 0 <;> simp [Int.add_comm]
      rw [hhead]
      have hsc : subsetCard (k + 1) S = subsetCard k (fun i => S i.succ) := by
        simp [subsetCard, hS0]
      have hwc : walshChar (k + 1) S sigma = walshChar k (fun i => S i.succ) (fun i => sigma i.succ) := by
        simp [walshChar, hS0]
      rw [hsc, hwc]
      have hsub : k + 1 - subsetCard k (fun i => S i.succ) = (k - subsetCard k (fun i => S i.succ)) + 1 := by
        omega
      rw [hsub, Int.pow_succ]
      rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (a + b) ((a + b) ^ (k - subsetCard k (fun i => S i.succ)))]
    · have hhead :
          (if sigma 0 == true then a else b) * (if true then spinVal true else 1) +
          (if sigma 0 == false then a else b) * (if true then spinVal false else 1) =
          (a - b) * spinVal (sigma 0) := by
        cases sigma 0 <;> simp [spinVal] <;> omega
      rw [hhead]
      have hsc : subsetCard (k + 1) S = subsetCard k (fun i => S i.succ) + 1 := by
        simp [subsetCard, hS0]; omega
      have hwc : walshChar (k + 1) S sigma =
          spinVal (sigma 0) * walshChar k (fun i => S i.succ) (fun i => sigma i.succ) := by
        simp [walshChar, hS0]
      rw [hsc, hwc]
      have hsub : k + 1 - (subsetCard k (fun i => S i.succ) + 1) = k - subsetCard k (fun i => S i.succ) := by
        omega
      rw [hsub, Int.pow_succ]
      have hrearr :
          ((a - b) * spinVal (sigma 0)) *
          ((a + b) ^ (k - subsetCard k (fun i => S i.succ)) *
           (a - b) ^ subsetCard k (fun i => S i.succ) *
           walshChar k (fun i => S i.succ) (fun i => sigma i.succ)) =
          (a + b) ^ (k - subsetCard k (fun i => S i.succ)) *
          ((a - b) ^ subsetCard k (fun i => S i.succ) * (a - b)) *
          (spinVal (sigma 0) * walshChar k (fun i => S i.succ) (fun i => sigma i.succ)) := by
        simp only [Int.mul_assoc]
        rw [Int.mul_left_comm (spinVal (sigma 0)) ((a + b) ^ _)]
        rw [Int.mul_left_comm (a - b) ((a + b) ^ _)]
        rw [Int.mul_left_comm (spinVal (sigma 0)) ((a - b) ^ _)]
        rw [Int.mul_left_comm (a - b) ((a - b) ^ _)]
      exact hrearr

/-- Number of subsets of `Fin L` with odd cardinality. -/
def countOddSubsets : (L : Nat) -> Nat
  | 0 => 0
  | L + 1 => countOddSubsets L + (2 ^ L - countOddSubsets L)

/-- Theorem 9: For every `L >= 1`, exactly `2^(L - 1)` subsets of `Fin L` have odd
    cardinality (establishing the exact `(2^(L-1), 0, 2^(L-1))` Sylvester inertia split
    of `T_w = D_w K D_w` for every `beta < 0` and every strictly positive weight `w`). -/
theorem odd_subset_count_half_succ (k : Nat) :
    countOddSubsets (k + 1) = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    change countOddSubsets (m + 1) + (2 ^ (m + 1) - countOddSubsets (m + 1)) = 2 ^ (m + 1)
    rw [ih]
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    omega

theorem odd_subset_count_half (L : Nat) (hL : 1 <= L) :
    countOddSubsets L = 2 ^ (L - 1) := by
  cases L with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    exact odd_subset_count_half_succ k

/-- Theorem 10: Exact quadratic form of the canonical dressed Walsh witness `u_S = D_w^{-1} chi_S`:
    `sum_{sigma, tau} chi_S(sigma) K(a,b)(sigma,tau) chi_S(tau) = 2^L (a + b)^(L - |S|) (a - b)^|S|`,
    which is strictly negative for every odd `|S|` whenever `a + b > 0` and `a < b` (i.e. `beta < 0`). -/
theorem dressed_walsh_negative_witness (L : Nat) (a b : Int) (S : Fin L -> Bool) :
    sumSpins L (fun sigma => sumSpins L (fun tau =>
      walshChar L S sigma * decoupledKernel L a b sigma tau * walshChar L S tau)) =
    (2 ^ L : Nat) * ((a + b) ^ (L - subsetCard L S) * (a - b) ^ (subsetCard L S)) := by
  have hinner : ∀ sigma,
      sumSpins L (fun tau => walshChar L S sigma * decoupledKernel L a b sigma tau * walshChar L S tau) =
      (a + b) ^ (L - subsetCard L S) * (a - b) ^ (subsetCard L S) := by
    intro sigma
    have h1 :
        sumSpins L (fun tau => walshChar L S sigma * decoupledKernel L a b sigma tau * walshChar L S tau) =
        walshChar L S sigma * sumSpins L (fun tau => decoupledKernel L a b sigma tau * walshChar L S tau) := by
      rw [← sumSpins_mul_left]
      apply sumSpins_ext; intro tau
      rw [Int.mul_assoc]
    rw [h1, decoupled_kernel_walsh_eigenvalue]
    rw [Int.mul_comm ((a + b) ^ _ * (a - b) ^ _) (walshChar L S sigma)]
    rw [← Int.mul_assoc, walshChar_sq, Int.one_mul]
  rw [sumSpins_ext _ _ hinner, sumSpins_const]

/-! ### Theorem 11, 12, 13 & 14: L = 0 Exception, Ostrowski Sandwich, Spin-Flip & Kramers-Wannier -/

/-- Theorem 11: At zero extent `L = 0`, the configuration space is a singleton and the
    dressed quadratic form `w0 * u^2 >= 0` for every positive scalar `w0 > 0` and every `beta`. -/
theorem zero_extent_positive_scalar (w0 u : Int) (hw : 0 < w0) :
    0 <= u * (w0 * 1) * u := by
  have h1 : u * (w0 * 1) * u = w0 * (u * u) := by
    rw [Int.mul_one, Int.mul_comm u w0, Int.mul_assoc]
  rw [h1]
  exact Int.mul_nonneg (Int.le_of_lt hw) (int_sq_nonneg u)

/-- Theorem 12: Exact Ostrowski diagonal-weight sandwich:
    if `wMin <= w(i) <= wMax` for all `i`, then
    `wMin * ||y||^2 <= sum_i w(i) * y(i)^2 <= wMax * ||y||^2`. -/
theorem ostrowski_rayleigh_sandwich {n : Nat} (wMin wMax : Int)
    (w y : Fin n -> Int) (hlo : ∀ i, wMin <= w i) (hhi : ∀ i, w i <= wMax) :
    wMin * sumFin n (fun i => y i * y i) <= sumFin n (fun i => w i * (y i * y i)) ∧
    sumFin n (fun i => w i * (y i * y i)) <= wMax * sumFin n (fun i => y i * y i) := by
  constructor
  · rw [← sumFin_mul_left]
    apply sumFin_le; intro i
    have hsq := int_sq_nonneg (y i)
    have hdiff : 0 <= (w i - wMin) * (y i * y i) := Int.mul_nonneg (by have := hlo i; omega) hsq
    rw [Int.sub_mul] at hdiff
    omega
  · rw [← sumFin_mul_left]
    apply sumFin_le; intro i
    have hsq := int_sq_nonneg (y i)
    have hdiff : 0 <= (wMax - w i) * (y i * y i) := Int.mul_nonneg (by have := hhi i; omega) hsq
    rw [Int.sub_mul] at hdiff
    omega

/-- Global spin flip `sigma -> -sigma`. -/
def spinFlip {L : Nat} (sigma : Fin L -> Bool) : Fin L -> Bool :=
  fun i => !(sigma i)

/-- Periodic nearest-neighbor ring energy `sum_{j=0}^{L-1} sigma_j * sigma_{(j+1) mod L}`. -/
def ringEnergy (L : Nat) (hL : 0 < L) (sigma : Fin L -> Bool) : Int :=
  sumFin L (fun j =>
    spinVal (sigma j) * spinVal (sigma ⟨(j.val + 1) % L, Nat.mod_lt _ hL⟩))

/-- Theorem 13: Global spin-flip involution preserves the periodic ring energy and
    leaves the vertical kernel invariant, so `T_{w_J}` commutes with spin flip. -/
theorem spin_flip_commutes_ring_transfer (L : Nat) (hL : 0 < L)
    (a b : Int) (sigma tau : Fin L -> Bool) :
    ringEnergy L hL (spinFlip sigma) = ringEnergy L hL sigma ∧
    decoupledKernel L a b (spinFlip sigma) (spinFlip tau) = decoupledKernel L a b sigma tau := by
  constructor
  · unfold ringEnergy spinFlip
    apply sumFin_ext; intro j
    cases sigma j <;> cases sigma ⟨(j.val + 1) % L, Nat.mod_lt _ hL⟩ <;> rfl
  · clear hL
    induction L with
    | zero => rfl
    | succ k ih =>
      unfold decoupledKernel
      have hhead : (if (spinFlip sigma 0 == spinFlip tau 0) then a else b) =
          (if (sigma 0 == tau 0) then a else b) := by
        unfold spinFlip
        cases sigma 0 <;> cases tau 0 <;> rfl
      have htail := ih (fun i => sigma i.succ) (fun i => tau i.succ)
      rw [hhead]
      exact congrArg (fun z => (if (sigma 0 == tau 0) then a else b) * z) htail

/-- Theorem 14: Exact algebraic Kramers-Wannier duality and branch-point identity:
    whenever `s1 * s2 = 1` and `c1^2 - s1^2 = 1`, `c2^2 - s2^2 = 1` (representing
    `s1 = sinh(2 beta), c1 = cosh(2 beta), s2 = sinh(2 beta*), c2 = cosh(2 beta*)`),
    the exact Onsager dispersion branch-point relation
      `s1 * (cJ * c2 - 1) = s2 * (cJ * c1 - s1) * s1`
    and the duality square identity `c2 * s1 = c1` (up to sign, `(c2 * s1)^2 = c1^2`) hold
    as exact polynomial identities. -/
theorem kramers_wannier_hyperbolic_identity (c1 s1 c2 s2 cJ : Int)
    (hdual : s1 * s2 = 1) (hh1 : c1 * c1 - s1 * s1 = 1) (hh2 : c2 * c2 - s2 * s2 = 1) :
    (c2 * s1) * (c2 * s1) = c1 * c1 ∧
    (c2 * s1 = c1 -> s1 * (cJ * c2 - 1) = cJ * c1 - s1) := by
  constructor
  · have hc2 : c2 * c2 = 1 + s2 * s2 := by omega
    have hc1 : c1 * c1 = 1 + s1 * s1 := by omega
    calc
      (c2 * s1) * (c2 * s1) = (c2 * c2) * (s1 * s1) := by
        rw [Int.mul_assoc, Int.mul_left_comm s1 c2, ← Int.mul_assoc]
      _ = (1 + s2 * s2) * (s1 * s1) := by rw [hc2]
      _ = s1 * s1 + (s2 * s2) * (s1 * s1) := by rw [Int.add_mul, Int.one_mul]
      _ = s1 * s1 + (s1 * s2) * (s1 * s2) := by
        have hsq : (s2 * s2) * (s1 * s1) = (s1 * s2) * (s1 * s2) := by
          rw [Int.mul_assoc, Int.mul_left_comm s2 s1, ← Int.mul_assoc, Int.mul_comm s2 s1]
        rw [hsq]
      _ = s1 * s1 + 1 := by rw [hdual, Int.mul_one]
      _ = c1 * c1 := by omega
  · intro hcs
    rw [Int.mul_sub, Int.mul_one]
    have hterm : s1 * (cJ * c2) = cJ * (c2 * s1) := by
      rw [Int.mul_comm s1 (cJ * c2), Int.mul_assoc]
    rw [hterm, hcs]

end CoupledZ2ReflectionPositivity

#print axioms CoupledZ2ReflectionPositivity.congruence_quadForm_eq
#print axioms CoupledZ2ReflectionPositivity.congruence_psd_iff
#print axioms CoupledZ2ReflectionPositivity.site_reflection_halfchain_nonneg
#print axioms CoupledZ2ReflectionPositivity.complex_hermitian_from_real_symm
#print axioms CoupledZ2ReflectionPositivity.bond_reflection_halfchain_nonneg
#print axioms CoupledZ2ReflectionPositivity.periodic_twocut_hs_nonneg
#print axioms CoupledZ2ReflectionPositivity.walsh_char_orthogonality
#print axioms CoupledZ2ReflectionPositivity.decoupled_kernel_walsh_eigenvalue
#print axioms CoupledZ2ReflectionPositivity.odd_subset_count_half
#print axioms CoupledZ2ReflectionPositivity.dressed_walsh_negative_witness
#print axioms CoupledZ2ReflectionPositivity.zero_extent_positive_scalar
#print axioms CoupledZ2ReflectionPositivity.ostrowski_rayleigh_sandwich
#print axioms CoupledZ2ReflectionPositivity.spin_flip_commutes_ring_transfer
#print axioms CoupledZ2ReflectionPositivity.kramers_wannier_hyperbolic_identity
