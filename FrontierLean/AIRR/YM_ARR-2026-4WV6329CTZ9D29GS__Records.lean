import Init

/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-4WV6329CTZ9D29GS/
  Paper: The size of a branch in the planar uniform spanning tree
  Source: papers/2026/12/4W/ARR-2026-4WV6329CTZ9D29GS/src/lean/Records.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/- A closing step at time i has tag a i equal to the size of its subtree.
   All other steps have tag zero. The initial corner can cut a matched pair. -/
namespace Records

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

theorem total_add (f g : Nat → Nat) (n : Nat) :
    total (fun i => f i + g i) n = total f n + total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

theorem total_zero (n : Nat) : total (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem total_const (c n : Nat) : total (fun _ => c) n = n * c := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Nat.succ_mul]

theorem total_mul (c n : Nat) (f : Nat → Nat) :
    total (fun i => c * f i) n = c * total f n := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, total, Nat.mul_add]

theorem total_congr {f g : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    total f n = total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, h n (Nat.lt_succ_self _), ih (fun i hi => h i (by omega))]

theorem total_mono {f g : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i ≤ g i) :
    total f n ≤ total g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (Nat.lt_succ_self _))

theorem interchange (f : Nat → Nat → Nat) (m n : Nat) :
    total (fun i => total (f i) n) m = total (fun j => total (fun i => f i j) m) n := by
  induction m with
  | zero => exact (total_zero n).symm
  | succ m ih => rw [total, ih, ← total_add]; rfl

def low (h : Nat → Int) : Nat → Int
  | 0 => h 0
  | i+1 => min (low h i) (h (i+1))

theorem low_le (h : Nat → Int) (i j : Nat) (hj : j ≤ i) : low h i ≤ h j := by
  induction i with
  | zero => have : j = 0 := by omega
            rw [this, low]
            exact Int.le_refl _
  | succ i ih =>
    rw [low]
    by_cases q : j = i + 1
    · rw [q]; omega
    · have := ih (by omega); omega

theorem low_gt (h : Nat → Int) (i : Nat) (v : Int)
    (hp : ∀ j, j ≤ i → v < h j) : v < low h i := by
  induction i with
  | zero => exact hp 0 (Nat.le_refl _)
  | succ i ih =>
    rw [low, Int.min_def]
    have := ih (fun j hj => hp j (by omega))
    have := hp (i+1) (Nat.le_refl _)
    split <;> omega

def record (h : Nat → Int) (i : Nat) : Nat :=
  if h (i+1) < low h i then 1 else 0

theorem drop_count (h : Nat → Int) (n : Nat)
    (step : ∀ i, i < n → h i ≤ h (i+1) + 1) :
    (total (record h) n : Int) = h 0 - low h n := by
  induction n with
  | zero => simp [total, low]
  | succ n ih =>
    have prev := ih (fun i hi => step i (by omega))
    have := low_le h n n (Nat.le_refl _)
    have := step n (by omega)
    rw [total, Int.natCast_add, record, low, Int.min_def]
    split <;> split <;> omega

/-- Heights stay strictly above the return level between the opening and closing.
    If the opening lies in the observed interval, its height is the return level. -/
structure Matched (h : Nat → Int) (a : Nat → Nat) (n : Nat) : Prop where
  step : ∀ i, i < n → h i ≤ h (i+1) + 1
  other : ∀ i, i < n → a i = 0 → h i ≤ h (i+1)
  inside : ∀ i, i < n → ∀ j, j ≤ i → i < j + 4 * a i → h (i+1) < h j
  start : ∀ i, i < n → 0 < a i → 4 * a i ≤ i → h (i - 4 * a i) = h (i+1)

theorem is_record {h : Nat → Int} {a : Nat → Nat} {n i : Nat}
    (m : Matched h a n) (hi : i < n) :
    h (i+1) < low h i ↔ i < 4 * a i := by
  constructor
  · intro r
    by_cases ha : a i = 0
    · have := m.other i hi ha
      have := low_le h i i (Nat.le_refl _)
      omega
    · by_cases s : 4 * a i ≤ i
      · have := m.start i hi (by omega) s
        have := low_le h i (i - 4 * a i) (by omega)
        omega
      · omega
  · intro hi'
    exact low_gt h i _ (fun j hj => m.inside i hi j hj (by omega))

theorem matched_count {h : Nat → Int} {a : Nat → Nat} {n : Nat}
    (m : Matched h a n) :
    (total (fun i => if i < 4 * a i then 1 else 0) n : Int) = h 0 - low h n := by
  rw [← drop_count h n m.step]
  apply congrArg Int.ofNat
  apply total_congr
  intro i hi
  simp only [record, is_record m hi]

theorem truncation (w d n : Nat) :
    total (fun i => if i < d then w else 0) n = min n d * w := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, ih]
    by_cases t : n < d
    · rw [ite_eq_left t, Nat.min_eq_left (by omega : n ≤ d),
          Nat.min_eq_left (by omega : n+1 ≤ d), Nat.succ_mul]
    · rw [ite_eq_right t, Nat.min_eq_right (by omega : d ≤ n),
          Nat.min_eq_right (by omega : d ≤ n+1), Nat.add_zero]

/-- A finite ensemble. Multiplicity implements rational probabilities.
    A sampled step has a stationary tag distribution over the window. -/
def Stationary (a : Nat → Nat → Nat) (m n : Nat) : Prop :=
  ∀ i, i < n → ∀ f : Nat → Nat,
    total (fun k => f (a k i)) m = total (fun k => f (a k 0)) m

theorem marked_window {h : Nat → Nat → Int} {a : Nat → Nat → Nat} {m n : Nat}
    (matchAll : ∀ k, k < m → Matched (h k) (a k) (4*n))
    (law : Stationary a m (4*n)) (w : Nat → Nat) :
    total (fun k => total (fun i => record (h k) i * w (a k i)) (4*n)) m =
      4 * total (fun k => min n (a k 0) * w (a k 0)) m := by
  rw [interchange]
  calc
    _ = total (fun i => total (fun k => if i < 4 * a k 0 then w (a k 0) else 0) m) (4*n) := by
      apply total_congr
      intro i hi
      rw [← law i hi (fun v => if i < 4*v then w v else 0)]
      apply total_congr
      intro k hk
      simp only [record, is_record (matchAll k hk) hi]
      split <;> simp
    _ = _ := by
      rw [interchange, ← total_mul]
      apply total_congr
      intro k _
      rw [truncation, Nat.mul_min_mul_left, Nat.mul_assoc]

theorem unmarked_window {h : Nat → Nat → Int} {a : Nat → Nat → Nat} {m n : Nat}
    (matchAll : ∀ k, k < m → Matched (h k) (a k) (4*n))
    (law : Stationary a m (4*n)) :
    total (fun k => (h k 0 - low (h k) (4*n)).toNat) m =
      4 * total (fun k => min n (a k 0)) m := by
  have eq := marked_window matchAll law (fun _ => 1)
  simp only [Nat.mul_one] at eq
  rw [← eq]
  apply total_congr
  intro k hk
  rw [← drop_count _ _ (matchAll k hk).step, Int.toNat_natCast]

/-- A finite second difference isolates a single atom. -/
theorem atom_step (n v : Nat) :
    min n v + min (n+2) v + (if v = n+1 then 1 else 0) = 2 * min (n+1) v := by
  split <;> omega

theorem invert_window (m n : Nat) (a : Nat → Nat) :
    total (fun k => min n (a k)) m + total (fun k => min (n+2) (a k)) m +
      total (fun k => if a k = n+1 then 1 else 0) m =
      2 * total (fun k => min (n+1) (a k)) m := by
  rw [← total_add, ← total_add, ← total_mul]
  exact total_congr (fun k _ => atom_step n (a k))

/-- The box packing estimate with a multiplicity kernel. Each counted root
    charges at least b vertices. Each vertex receives at most d charges. -/
theorem pack (m n b d : Nat) (tag : Nat → Nat) (charge : Nat → Nat → Nat)
    (rows : ∀ x, x < m → b * tag x ≤ total (charge x) n)
    (cols : ∀ z, z < n → total (fun x => charge x z) m ≤ d) :
    b * total tag m ≤ n * d := by
  rw [← total_mul, ← total_const]
  exact Nat.le_trans (total_mono rows) (by rw [interchange]; exact total_mono cols)

end Records
