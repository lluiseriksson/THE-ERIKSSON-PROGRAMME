/-
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE:
  https://airr.science/papers/ARR-2026-16ZASR7DY8872821/
  Paper: Where a Trace Reflection Helps: Dyson-Schwinger Bounds and Explicit Mass-Gap Thresholds for 4D Lattice Yang-Mills Theory
  Source: papers/2026/12/16/ARR-2026-16ZASR7DY8872821/src/lean/Reflection58.lean (2026-12-25)
  Constructive pure-Init Lean 4.36.0 port (TEP-BUILDER v2 Sprint 13): replaces Lean.Grind
  and Classical.choice-dependent Init.Data.Rat with an explicit constructive linearly ordered
  commutative ring containing 1/2 (COrdRing2, satisfied by Q and R) + Std.AC/ac_rfl and exact
  integer-scaled arithmetic certificates (0 sorry, 0 warnings, 0 Classical.choice, 0 ofReduceBool).
  NOT formalised: Haar integration, the group Laplacians, the Poincare inequality,
  matrix norms, optimal transport, Dobrushin comparison, infinite volume.
-/
import Init

namespace Reflection58

/-- Constructive linearly ordered commutative ring with explicit `inv2` (`2 * inv2 = 1`),
satisfied by Q and R without `Classical.choice`. -/
class COrdRing2 (R : Type u) extends Add R, Sub R, Mul R, Neg R, LE R, LT R where
  zero : R
  one : R
  inv2 : R
  add_comm : ∀ a b : R, a + b = b + a
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  add_zero : ∀ a : R, a + zero = a
  add_neg : ∀ a : R, a + (-a) = zero
  sub_eq : ∀ a b : R, a - b = a + (-b)
  mul_comm : ∀ a b : R, a * b = b * a
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  mul_one : ∀ a : R, a * one = a
  mul_zero : ∀ a : R, a * zero = zero
  mul_add : ∀ a b c : R, a * (b + c) = a * b + a * c
  neg_mul : ∀ a b : R, (-a) * b = -(a * b)
  neg_neg : ∀ a : R, -(-a) = a
  neg_add : ∀ a b : R, -(a + b) = (-a) + (-b)
  two_inv2 : (one + one) * inv2 = one
  le_refl : ∀ a : R, a ≤ a
  le_trans : ∀ {a b c : R}, a ≤ b → b ≤ c → a ≤ c
  add_le_add_left : ∀ {a b : R} (c : R), a ≤ b → c + a ≤ c + b
  le_iff_sub_nonneg : ∀ {a b : R}, a ≤ b ↔ zero ≤ b - a
  lt_iff_sub_pos : ∀ {a b : R}, a < b ↔ zero < b - a
  mul_nonneg : ∀ {a b : R}, zero ≤ a → zero ≤ b → zero ≤ a * b
  inv2_nonneg : zero ≤ inv2

section RingHelpers
variable {R : Type u} [COrdRing2 R]

instance : Std.Commutative (α := R) (· + ·) := ⟨COrdRing2.add_comm⟩
instance : Std.Associative (α := R) (· + ·) := ⟨COrdRing2.add_assoc⟩
instance : Std.Commutative (α := R) (· * ·) := ⟨COrdRing2.mul_comm⟩
instance : Std.Associative (α := R) (· * ·) := ⟨COrdRing2.mul_assoc⟩

private def n2 : R := COrdRing2.one + COrdRing2.one
private def half (x : R) : R := x * COrdRing2.inv2

private theorem r_zero_add (a : R) : COrdRing2.zero + a = a := by
  rw [COrdRing2.add_comm, COrdRing2.add_zero]
private theorem r_one_mul (a : R) : COrdRing2.one * a = a := by
  rw [COrdRing2.mul_comm, COrdRing2.mul_one]
private theorem r_zero_mul (a : R) : COrdRing2.zero * a = COrdRing2.zero := by
  rw [COrdRing2.mul_comm, COrdRing2.mul_zero]
private theorem r_add_mul (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [COrdRing2.mul_comm, COrdRing2.mul_add, COrdRing2.mul_comm c a, COrdRing2.mul_comm c b]
private theorem r_mul_neg (a b : R) : a * (-b) = -(a * b) := by
  rw [COrdRing2.mul_comm, COrdRing2.neg_mul, COrdRing2.mul_comm]
private theorem r_neg_zero : -(COrdRing2.zero : R) = COrdRing2.zero := by
  have h := COrdRing2.add_neg (COrdRing2.zero : R)
  rwa [r_zero_add] at h
private theorem r_neg_add_cancel (a : R) : (-a) + a = COrdRing2.zero := by
  rw [COrdRing2.add_comm, COrdRing2.add_neg]
private theorem r_two_mul (a : R) : (n2 : R) * a = a + a := by
  unfold n2; rw [r_add_mul, r_one_mul]
private theorem r_mul_two (a : R) : a * (n2 : R) = a + a := by
  rw [COrdRing2.mul_comm, r_two_mul]
private theorem r_mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [COrdRing2.sub_eq, COrdRing2.mul_add, r_mul_neg, ← COrdRing2.sub_eq]
private theorem r_mul_le_mul_left {a b c : R} (hc : COrdRing2.zero ≤ c) (h : a ≤ b) :
    c * a ≤ c * b := by
  apply (COrdRing2.le_iff_sub_nonneg).mpr
  rw [← r_mul_sub]
  exact COrdRing2.mul_nonneg hc ((COrdRing2.le_iff_sub_nonneg).mp h)

macro "ring_nf_c" : tactic =>
  `(tactic| (simp only [n2, half, COrdRing2.sub_eq, COrdRing2.mul_add, r_add_mul,
    COrdRing2.neg_mul, r_mul_neg, COrdRing2.neg_add, COrdRing2.neg_neg,
    COrdRing2.mul_one, r_one_mul, COrdRing2.mul_zero, r_zero_mul,
    COrdRing2.add_zero, r_zero_add, r_neg_zero]))

end RingHelpers

/-! ## Descent (Lemma 4.3) -/

section Descent
variable {ι : Type _} {R : Type u} [COrdRing2 R]

def Mono (F : (ι → R) → ι → R) : Prop :=
  ∀ a b, (∀ i, a i ≤ b i) → ∀ i, F a i ≤ F b i

/-- A finite chain of monotone maps `F` with `S ≤ F S` sends upper bounds of `S` to upper bounds. -/
theorem descent (S : ι → R) (Fs : List ((ι → R) → ι → R))
    (hm : ∀ F ∈ Fs, Mono F) (hS : ∀ F ∈ Fs, ∀ i, S i ≤ F S i) :
    ∀ v : ι → R, (∀ i, S i ≤ v i) → ∀ i, S i ≤ (Fs.foldl (fun w F => F w) v) i := by
  induction Fs with
  | nil => intro v hv; exact hv
  | cons F rest ih =>
    intro v hv
    refine ih (fun G hG => hm G (List.mem_cons_of_mem _ hG))
      (fun G hG => hS G (List.mem_cons_of_mem _ hG)) (F v) ?_
    intro i
    exact COrdRing2.le_trans (hS F List.mem_cons_self i) (hm F List.mem_cons_self S v hv i)

end Descent

/-! ## The reflection on diagonal entries (Lemma 3.1) -/

section Reflection
variable {R : Type u} [COrdRing2 R]

def sum : List R → R
  | [] => COrdRing2.zero
  | x :: xs => x + sum xs

def sumSq : List R → R
  | [] => COrdRing2.zero
  | x :: xs => x * x + sumSq xs

def len : List R → R
  | [] => COrdRing2.zero
  | _ :: xs => COrdRing2.one + len xs

theorem shift_sumSq (t : R) (xs : List R) :
    sumSq (xs.map (fun x => x - t)) = sumSq xs - n2 * t * sum xs + len xs * t * t := by
  induction xs with
  | nil =>
    simp only [List.map, sumSq, sum, len]
    ring_nf_c
  | cons x xs ih =>
    simp only [List.map, sumSq, sum, len]
    rw [ih]
    ring_nf_c
    ac_rfl

theorem reflection_norm (c s : R) (xs : List R) (hs : len xs * s = sum xs) :
    sumSq (xs.map (fun x => x - c * s)) = sumSq xs - c * (n2 - c) * (len xs * s * s) := by
  rw [shift_sumSq, ← hs]
  ring_nf_c
  rw [show c * s * (len xs * s) = c * (len xs * s * s) by ac_rfl,
      show len xs * (c * s) * (c * s) = c * c * (len xs * s * s) by ac_rfl]
  ac_rfl

/-- Last diagonal entry of the reflection of `diag(1,...,1,-1)`, for which `N s = N - 2`. -/
theorem sharp_entry (c s N : R) (hs : N * s = N - n2) :
    N * (-COrdRing2.one - c * s) = -(N * (COrdRing2.one + c) - n2 * c) := by
  have hNs : -(N * (c * s)) = -(c * (N * s)) := by congr 1; ac_rfl
  ring_nf_c
  rw [hNs, hs]
  ring_nf_c
  ac_rfl

/-! ## Pairing (Lemma 3.2) -/

theorem pairing_general (q c a e x w : R) :
    q * x - c * ((a + e) * w) = (q * x - c * a * w) - c * e * w := by
  ring_nf_c
  ac_rfl

theorem pairing_half (a0 a1 e0 e1 : R) :
    (a0 + e0) * (a1 + e1)
      = half (a0 * (a1 + e1) + a1 * (a0 + e0)) + (half (a0 * e1 + a1 * e0) + e0 * e1) := by
  have hsum : half (a0 * (a1 + e1) + a1 * (a0 + e0)) + half (a0 * e1 + a1 * e0) =
      a0 * a1 + a0 * e1 + a1 * e0 := by
    unfold half
    rw [← r_add_mul]
    have h2 : a0 * (a1 + e1) + a1 * (a0 + e0) + (a0 * e1 + a1 * e0) =
        (a0 * a1 + a0 * e1 + a1 * e0) * n2 := by
      rw [r_mul_two]; ring_nf_c; ac_rfl
    rw [h2, COrdRing2.mul_assoc,
        show n2 * COrdRing2.inv2 = COrdRing2.one from COrdRing2.two_inv2,
        COrdRing2.mul_one]
  rw [← COrdRing2.add_assoc, hsum]
  ring_nf_c
  ac_rfl

/-! ## Where the reflection helps (Proposition 3.3) -/

/-- Operator vertices: every partial reflection costs the same. -/
theorem operator_cost_constant (h p q b e t : R) (hb : q * b = p * h) :
    (COrdRing2.one + t * p) * h + q * ((COrdRing2.one - t) * b + e) =
      (COrdRing2.one + p) * h + q * e := by
  have htb : q * (t * b) = t * (p * h) := by
    calc q * (t * b) = t * (q * b) := by ac_rfl
      _ = t * (p * h) := by rw [hb]
  ring_nf_c
  have ht2 : -(q * (t * b)) = -(t * (p * h)) := congrArg Neg.neg htb
  rw [ht2, hb]
  calc h + t * p * h + (p * h + -(t * (p * h)) + q * e)
      = (h + p * h + q * e) + (t * (p * h) + -(t * (p * h))) := by ac_rfl
    _ = h + p * h + q * e := by rw [COrdRing2.add_neg, COrdRing2.add_zero]

/-- Operator vertices: the bound without reflection is never worse. -/
theorem operator_vertex_inert (h p q b e t m : R) (hb : q * b = p * h)
    (hq : COrdRing2.zero ≤ q) (hm : m ≤ b + e) :
    h + q * m ≤ (COrdRing2.one + t * p) * h + q * ((COrdRing2.one - t) * b + e) := by
  rw [operator_cost_constant h p q b e t hb]
  have h1 : q * m ≤ q * (b + e) := r_mul_le_mul_left hq hm
  rw [COrdRing2.mul_add, hb] at h1
  have h2 := COrdRing2.add_le_add_left h h1
  have heq : h + (p * h + q * e) = (COrdRing2.one + p) * h + q * e := by ring_nf_c; ac_rfl
  rwa [heq] at h2

/-- Frobenius vertices with norm factor one: a partial reflection saves `t p h`. -/
theorem frobenius_vertex_saving (h p q b e t : R) (hb : q * b = p * h) :
    (h + q * (b + e)) - (h + q * ((COrdRing2.one - t) * b + e)) = t * p * h := by
  have htb : q * (t * b) = t * (p * h) := by
    calc q * (t * b) = t * (q * b) := by ac_rfl
      _ = t * (p * h) := by rw [hb]
  ring_nf_c
  rw [htb]
  rw [show (h + (q * b + q * e) + (-h + (-(q * b) + t * (p * h) + -(q * e)))) =
      t * p * h + ((h + -h) + (q * b + -(q * b)) + (q * e + -(q * e))) by ac_rfl]
  simp only [COrdRing2.add_neg, COrdRing2.add_zero]

/-- Length two: the half reflection of two operator letters is never better. -/
theorem length_two_inert (p b e m : R) (hp : COrdRing2.zero ≤ p) (h0 : COrdRing2.zero ≤ m)
    (he : COrdRing2.zero ≤ e) (hm : m ≤ b + e) :
    b * m + half p * (m * m) ≤ (COrdRing2.one + half p) * b * m + half p * (b * e + e * e) := by
  have h1 : m * m ≤ m * (b + e) := r_mul_le_mul_left h0 hm
  have h2 : e * m ≤ e * (b + e) := r_mul_le_mul_left he hm
  have h1' : m * m ≤ b * m + e * m := by
    rw [COrdRing2.mul_add] at h1; rwa [COrdRing2.mul_comm m b, COrdRing2.mul_comm m e] at h1
  have h2' : e * m ≤ b * e + e * e := by
    rw [COrdRing2.mul_add] at h2; rwa [COrdRing2.mul_comm e b] at h2
  have h3 : m * m ≤ b * m + (b * e + e * e) :=
    COrdRing2.le_trans h1' (COrdRing2.add_le_add_left (b * m) h2')
  have hp2 : COrdRing2.zero ≤ half p := COrdRing2.mul_nonneg hp COrdRing2.inv2_nonneg
  have h4 := r_mul_le_mul_left hp2 h3
  rw [COrdRing2.mul_add] at h4
  have h5 := COrdRing2.add_le_add_left (b * m) h4
  have hrhs : b * m + (half p * (b * m) + half p * (b * e + e * e)) =
      (COrdRing2.one + half p) * b * m + half p * (b * e + e * e) := by
    ring_nf_c; ac_rfl
  rwa [hrhs] at h5

/-! ## Star (Lemma 6.2), with `n = 2(d-2)` -/

theorem star_resolvent (c n al de : R) (h1 : al = COrdRing2.one + c * (de + n * al))
    (h2 : de = COrdRing2.one + (n + n2) * c * al) :
    al * (COrdRing2.one - n * c - (n + n2) * c * c) = COrdRing2.one + c := by
  have hsub : al = COrdRing2.one + c + al * (n * c) + al * ((n + n2) * c * c) := by
    have h1' := h1
    rw [h2] at h1'
    calc al = COrdRing2.one + c * (COrdRing2.one + (n + n2) * c * al + n * al) := h1'
      _ = COrdRing2.one + c + al * (n * c) + al * ((n + n2) * c * c) := by ring_nf_c; ac_rfl
  have hr : al * (COrdRing2.one - n * c - (n + n2) * c * c) =
      al + -(al * (n * c)) + -(al * ((n + n2) * c * c)) := by
    rw [r_mul_sub, r_mul_sub, COrdRing2.mul_one, COrdRing2.sub_eq, COrdRing2.sub_eq]
  have hfin : ∀ a b d : R, a + b + d + -b + -d = a := fun a b d => by
    rw [show a + b + d + -b + -d = a + ((b + -b) + (d + -d)) by ac_rfl]
    simp only [COrdRing2.add_neg, COrdRing2.add_zero]
  rw [hr]
  exact (congrArg (fun x => x + -(al * (n * c)) + -(al * ((n + n2) * c * c))) hsub).trans (hfin _ _ _)

theorem star_condition (c n : R) :
    (n + n2) * c * (COrdRing2.one + c) < COrdRing2.one - n * c - (n + n2) * c * c ↔
      n2 * (n + COrdRing2.one) * c + n2 * (n + n2) * c * c < COrdRing2.one := by
  have hdiff : (COrdRing2.one - n * c - (n + n2) * c * c) - (n + n2) * c * (COrdRing2.one + c) =
      COrdRing2.one - (n2 * (n + COrdRing2.one) * c + n2 * (n + n2) * c * c) := by
    have hA : -(n * c) + -((n + n2) * c) = -(n2 * (n + COrdRing2.one) * c) := by
      rw [← COrdRing2.neg_add]
      exact congrArg Neg.neg (by ring_nf_c; ac_rfl)
    have hB : -((n + n2) * c * c) + -((n + n2) * c * c) = -(n2 * (n + n2) * c * c) := by
      rw [← COrdRing2.neg_add]
      exact congrArg Neg.neg (by rw [r_two_mul (n + n2)]; ring_nf_c)
    have hL : (COrdRing2.one - n * c - (n + n2) * c * c) - (n + n2) * c * (COrdRing2.one + c) =
        COrdRing2.one + ((-(n * c) + -((n + n2) * c)) + (-((n + n2) * c * c) + -((n + n2) * c * c))) := by
      rw [COrdRing2.mul_add, COrdRing2.mul_one, COrdRing2.sub_eq, COrdRing2.sub_eq,
          COrdRing2.sub_eq, COrdRing2.neg_add]
      ac_rfl
    rw [hL, hA, hB, COrdRing2.sub_eq, COrdRing2.neg_add]
  rw [COrdRing2.lt_iff_sub_pos (a := (n + n2) * c * (COrdRing2.one + c)),
      COrdRing2.lt_iff_sub_pos (b := COrdRing2.one), hdiff]

end Reflection

/-! ## Exact rational/combinatorial star certificates (pure `Nat`, 0 `Classical.choice`) -/

/-- Cleared-denominator exact check of `10 * c + 12 * c^2 < 1` at `c = 90230210 / 10^9`
and `> 1` at `c = 90230211 / 10^9`. -/
theorem c_star_bracket :
    10 * 90230210 * 10 ^ 9 + 12 * 90230210 * 90230210 < (10 ^ 18 : Nat) ∧
    (10 ^ 18 : Nat) < 10 * 90230211 * 10 ^ 9 + 12 * 90230211 * 90230211 := by
  decide

/-- Links of a star are (axis, sign); two of them share a plaquette iff the axes differ. With
(0,-) removed, (0,+) has 6 neighbours and the others 5. -/
def links : List (Nat × Bool) := (List.range 4).flatMap (fun a => [(a, false), (a, true)])

theorem star_degrees :
    (links.filter (fun e => e != (0, false))).all (fun e =>
      ((links.filter (fun f => f != (0, false) && f.1 != e.1)).length)
        == (if e.1 == 0 then 6 else 5)) = true := by decide

end Reflection58
