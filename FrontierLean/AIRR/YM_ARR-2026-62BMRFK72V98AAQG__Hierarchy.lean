/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-62BMRFK72V98AAQG/
  Paper: Exact Controlled-Gate Clifford Hierarchy Bounds, Universal Dyadic Commutator Collapse, and Exponential Divided-Power Separation
  Source: papers/2026/12/62/ARR-2026-62BMRFK72V98AAQG/src/lean/Hierarchy.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  CliffordJump.Hierarchy - Pure-Init Lean 4.36.0 Formalization (0 Mathlib, 0 Classical.choice)
  of Abstract Qubit Pauli Group Systems, the Clifford Hierarchy C_k, Clifford Closure Laws,
  and Theorem 1 (Universal Dyadic Commutator Collapse: (p^{-1} u p u^{-1})^{2^{k-2}} in P).
-/

namespace CliffordJump

/--
  An abstract Pauli group system `(G, IsPauli)` capturing the exact group-theoretic
  axioms of the n-qubit unitary group `U(2^n)` together with the exact-phase Pauli group
  `P_n = {±1, ±i} · {I, X, Y, Z}^{⊗ n}` for arbitrary `n >= 1`.
-/
structure PauliGroupSystem (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  negOne : G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  inv_mul_cancel : ∀ a : G, mul (inv a) a = one
  mul_inv_cancel : ∀ a : G, mul a (inv a) = one
  negOne_central : ∀ a : G, mul negOne a = mul a negOne
  negOne_sq : mul negOne negOne = one
  IsPauli : G → Prop
  pauli_one : IsPauli one
  pauli_negOne : IsPauli negOne
  pauli_mul : ∀ {p q : G}, IsPauli p → IsPauli q → IsPauli (mul p q)
  pauli_inv : ∀ {p : G}, IsPauli p → IsPauli (inv p)
  pauli_sq_sign : ∀ p : G, IsPauli p → mul p p = one ∨ mul p p = negOne
  pauli_comm_sign : ∀ p q : G, IsPauli p → IsPauli q →
    mul p q = mul q p ∨ mul p q = mul negOne (mul q p)

namespace PauliGroupSystem

variable {G : Type} (S : PauliGroupSystem G)

/-- Conjugation `u * g * u⁻¹`. -/
def conj (u g : G) : G := S.mul (S.mul u g) (S.inv u)

/-- Repeated squaring `pow2 g t = g^(2^t)`. -/
def pow2 (g : G) : Nat → G
  | 0 => g
  | t + 1 => S.mul (pow2 g t) (pow2 g t)

/-- The Clifford hierarchy `InLevel k u` (`C_1 = P`, `C_{k+1} = {u : ∀ p ∈ P, u p u⁻¹ ∈ C_k}`). -/
def InLevel : Nat → G → Prop
  | 0, _ => False
  | 1, u => S.IsPauli u
  | k + 2, u => ∀ p : G, S.IsPauli p → InLevel (k + 1) (S.conj u p)

-- ============================================================================
-- Basic Group Identities
-- ============================================================================

theorem inv_unique (a b : G) (h : S.mul a b = S.one) : b = S.inv a := by
  have h1 : S.mul (S.inv a) (S.mul a b) = S.mul (S.inv a) S.one := congrArg (S.mul (S.inv a)) h
  rw [← S.mul_assoc, S.inv_mul_cancel, S.one_mul, S.mul_one] at h1
  exact h1

theorem inv_one : S.inv S.one = S.one :=
  (S.inv_unique S.one S.one (S.one_mul S.one)).symm

theorem inv_negOne : S.inv S.negOne = S.negOne :=
  (S.inv_unique S.negOne S.negOne S.negOne_sq).symm

theorem inv_inv (a : G) : S.inv (S.inv a) = a :=
  (S.inv_unique (S.inv a) a (S.inv_mul_cancel a)).symm

theorem inv_mul (a b : G) : S.inv (S.mul a b) = S.mul (S.inv b) (S.inv a) := by
  apply (S.inv_unique (S.mul a b) (S.mul (S.inv b) (S.inv a)) _).symm
  rw [S.mul_assoc, ← S.mul_assoc b, S.mul_inv_cancel, S.one_mul, S.mul_inv_cancel]

theorem conj_one (u : G) : S.conj u S.one = S.one := by
  unfold conj; rw [S.mul_one, S.mul_inv_cancel]

theorem conj_negOne (u : G) : S.conj u S.negOne = S.negOne := by
  unfold conj; rw [← S.negOne_central u, S.mul_assoc, S.mul_inv_cancel, S.mul_one]

theorem conj_mul (u a b : G) : S.conj u (S.mul a b) = S.mul (S.conj u a) (S.conj u b) := by
  unfold conj
  calc S.mul (S.mul u (S.mul a b)) (S.inv u)
      = S.mul (S.mul (S.mul u a) S.one) (S.mul b (S.inv u)) := by
          rw [S.mul_one]; simp only [S.mul_assoc]
    _ = S.mul (S.mul (S.mul u a) (S.mul (S.inv u) u)) (S.mul b (S.inv u)) := by
          rw [S.inv_mul_cancel]
    _ = S.mul (S.mul (S.mul u a) (S.inv u)) (S.mul (S.mul u b) (S.inv u)) := by
          simp only [S.mul_assoc]

theorem conj_inv (u a : G) : S.conj u (S.inv a) = S.inv (S.conj u a) := by
  unfold conj
  rw [S.inv_mul, S.inv_mul, S.inv_inv, S.mul_assoc]

theorem conj_comp (u v a : G) : S.conj (S.mul u v) a = S.conj u (S.conj v a) := by
  unfold conj
  rw [S.inv_mul]; simp only [S.mul_assoc]

theorem conj_id (a : G) : S.conj S.one a = a := by
  unfold conj; rw [S.one_mul, S.inv_one, S.mul_one]

theorem conj_cancel_left (u a : G) : S.conj (S.inv u) (S.conj u a) = a := by
  rw [← S.conj_comp, S.inv_mul_cancel, S.conj_id]

theorem conj_cancel_right (u a : G) : S.conj u (S.conj (S.inv u) a) = a := by
  rw [← S.conj_comp, S.mul_inv_cancel, S.conj_id]

theorem pow2_succ_shift (g : G) (t : Nat) : S.pow2 g (t + 1) = S.pow2 (S.mul g g) t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    change S.mul (S.pow2 g (k + 1)) (S.pow2 g (k + 1)) =
      S.mul (S.pow2 (S.mul g g) k) (S.pow2 (S.mul g g) k)
    rw [ih]

/-- Sign factor `s = 1` or `s = -1`: central and satisfies `s * s = 1`. -/
def IsSign (s : G) : Prop := s = S.one ∨ s = S.negOne

theorem isSign_central {s : G} (hs : S.IsSign s) (a : G) : S.mul s a = S.mul a s := by
  cases hs with
  | inl h => subst h; rw [S.one_mul, S.mul_one]
  | inr h => subst h; exact S.negOne_central a

theorem isSign_sq {s : G} (hs : S.IsSign s) : S.mul s s = S.one := by
  cases hs with
  | inl h => subst h; exact S.one_mul S.one
  | inr h => subst h; exact S.negOne_sq

theorem isSign_inv {s : G} (hs : S.IsSign s) : S.inv s = s :=
  (S.inv_unique s s (S.isSign_sq hs)).symm

theorem isSign_pauli {s : G} (hs : S.IsSign s) : S.IsPauli s := by
  cases hs with
  | inl h => subst h; exact S.pauli_one
  | inr h => subst h; exact S.pauli_negOne

theorem isSign_mul {s1 s2 : G} (h1 : S.IsSign s1) (h2 : S.IsSign s2) : S.IsSign (S.mul s1 s2) := by
  cases h1 with
  | inl a =>
    subst a; rw [S.one_mul]; exact h2
  | inr a =>
    subst a
    cases h2 with
    | inl b => subst b; rw [S.mul_one]; exact Or.inr rfl
    | inr b => subst b; rw [S.negOne_sq]; exact Or.inl rfl

theorem isSign_conj {s : G} (hs : S.IsSign s) (u : G) : S.conj u s = s := by
  cases hs with
  | inl h => subst h; exact S.conj_one u
  | inr h => subst h; exact S.conj_negOne u

theorem eq_sign_inv_of_sq_sign {w : G} (hw : S.IsSign (S.mul w w)) :
    ∃ s : G, S.IsSign s ∧ w = S.mul s (S.inv w) := by
  cases hw with
  | inl h =>
    refine ⟨S.one, Or.inl rfl, ?_⟩
    rw [S.one_mul]
    exact S.inv_unique w w h
  | inr h =>
    refine ⟨S.negOne, Or.inr rfl, ?_⟩
    have hmul : S.mul w (S.mul S.negOne w) = S.one := by
      rw [← S.mul_assoc, ← S.negOne_central w, S.mul_assoc, h, S.negOne_sq]
    have hinv : S.mul S.negOne w = S.inv w := S.inv_unique w (S.mul S.negOne w) hmul
    have h2 : S.mul S.negOne (S.mul S.negOne w) = S.mul S.negOne (S.inv w) :=
      congrArg (S.mul S.negOne) hinv
    rw [← S.mul_assoc, S.negOne_sq, S.one_mul] at h2
    exact h2

-- ============================================================================
-- Nested Hierarchy and Clifford Group Closure
-- ============================================================================

/-- The Clifford hierarchy is nested: `C_k ⊆ C_{k+1}` for all `k >= 1`. -/
theorem inLevel_mono : ∀ (k : Nat) (u : G), 1 ≤ k → S.InLevel k u → S.InLevel (k + 1) u
  | 0, _, hk, _ => absurd hk (by omega)
  | 1, u, _, hu => by
    intro p hp
    exact S.pauli_mul (S.pauli_mul hu hp) (S.pauli_inv hu)
  | k + 2, u, _, hu => by
    intro p hp
    exact inLevel_mono (k + 1) (S.conj u p) (by omega) (hu p hp)

/-- `C_2` contains the identity. -/
theorem inLevel_two_one : S.InLevel 2 S.one := by
  intro p hp; rw [S.conj_id]; exact hp

/-- `C_2` is closed under multiplication. -/
theorem inLevel_two_mul {u v : G} (hu : S.InLevel 2 u) (hv : S.InLevel 2 v) :
    S.InLevel 2 (S.mul u v) := by
  intro p hp
  rw [S.conj_comp]
  exact hu _ (hv p hp)

/-- `C_k` (`k >= 2`) is closed under right multiplication by `C_2`. -/
theorem inLevel_mul_right_clifford : ∀ (k : Nat) {u c : G}, 2 ≤ k →
    S.InLevel k u → S.InLevel 2 c → S.InLevel k (S.mul u c)
  | 0, _, _, hk, _, _ => absurd hk (by omega)
  | 1, _, _, hk, _, _ => absurd hk (by omega)
  | 2, _, _, _, hu, hc => S.inLevel_two_mul hu hc
  | k + 3, u, c, _, hu, hc => by
    intro p hp
    rw [S.conj_comp]
    exact hu _ (hc p hp)

/-- If `c ∈ C_2` and `c⁻¹ ∈ C_2`, then `C_k` is also closed under left multiplication by `c`. -/
theorem inLevel_mul_left_clifford : ∀ (k : Nat) {c u : G}, 2 ≤ k →
    S.InLevel 2 c → S.InLevel 2 (S.inv c) → S.InLevel k u → S.InLevel k (S.mul c u)
  | 0, _, _, hk, _, _, _ => absurd hk (by omega)
  | 1, _, _, hk, _, _, _ => absurd hk (by omega)
  | 2, _, _, _, hc, _, hu => S.inLevel_two_mul hc hu
  | k + 3, c, u, _, hc, hcinv, hu => by
    intro p hp
    rw [S.conj_comp]
    have hinner : S.InLevel (k + 2) (S.conj u p) := hu p hp
    have hconj : S.conj c (S.conj u p) = S.mul (S.mul c (S.conj u p)) (S.inv c) := rfl
    rw [hconj]
    have hleft : S.InLevel (k + 2) (S.mul c (S.conj u p)) :=
      inLevel_mul_left_clifford (k + 2) (by omega) hc hcinv hinner
    exact S.inLevel_mul_right_clifford (k + 2) (by omega) hleft hcinv

/-- Multiplying any element of `C_k` (`k >= 1`) on the left or right by a Pauli preserves `C_k`. -/
theorem inLevel_mul_left_pauli : ∀ (k : Nat) {p u : G}, 1 ≤ k →
    S.IsPauli p → S.InLevel k u → S.InLevel k (S.mul p u)
  | 0, _, _, hk, _, _ => absurd hk (by omega)
  | 1, _, _, _, hp, hu => S.pauli_mul hp hu
  | k + 2, _, _, _, hp, hu =>
    S.inLevel_mul_left_clifford (k + 2) (by omega)
      (S.inLevel_mono 1 _ (by omega) hp)
      (S.inLevel_mono 1 _ (by omega) (S.pauli_inv hp)) hu

theorem inLevel_mul_right_pauli : ∀ (k : Nat) {u p : G}, 1 ≤ k →
    S.InLevel k u → S.IsPauli p → S.InLevel k (S.mul u p)
  | 0, _, _, hk, _, _ => absurd hk (by omega)
  | 1, _, _, _, hu, hp => S.pauli_mul hu hp
  | k + 2, _, _, _, hu, hp =>
    S.inLevel_mul_right_clifford (k + 2) (by omega) hu (S.inLevel_mono 1 _ (by omega) hp)

-- ============================================================================
-- Theorem 1: Universal Dyadic Commutator Collapse (ALL n >= 1, ALL k >= 2!)
-- ============================================================================

/--
  Core inductive lemma: if `p` is a Pauli, `w ∈ C_{j+1}`, and `w^2 ∈ {1, -1}`,
  then `(p * w)^(2^j)` is a Pauli (exact Pauli phase)!
-/
theorem dyadic_product_collapse : ∀ (j : Nat) {p w : G},
    S.IsPauli p → S.InLevel (j + 1) w → S.IsSign (S.mul w w) →
    S.IsPauli (S.pow2 (S.mul p w) j)
  | 0, _, _, hp, hw, _ => S.pauli_mul hp hw
  | j + 1, p, w, hp, hw, hwsq => by
    rw [S.pow2_succ_shift]
    obtain ⟨s, hs, hwinv⟩ := S.eq_sign_inv_of_sq_sign hwsq
    have hsq : S.mul (S.mul p w) (S.mul p w) = S.mul (S.mul s p) (S.conj w p) := by
      calc S.mul (S.mul p w) (S.mul p w)
          = S.mul p (S.mul (S.mul w p) w) := by simp only [S.mul_assoc]
        _ = S.mul p (S.mul (S.mul w p) (S.mul s (S.inv w))) := by rw [← hwinv]
        _ = S.mul p (S.mul (S.mul (S.mul w p) s) (S.inv w)) := by simp only [S.mul_assoc]
        _ = S.mul p (S.mul (S.mul s (S.mul w p)) (S.inv w)) := by
            rw [← S.isSign_central hs (S.mul w p)]
        _ = S.mul (S.mul p s) (S.mul (S.mul w p) (S.inv w)) := by simp only [S.mul_assoc]
        _ = S.mul (S.mul s p) (S.conj w p) := by rw [← S.isSign_central hs p]; rfl
    rw [hsq]
    have hp' : S.IsPauli (S.mul s p) := S.pauli_mul (S.isSign_pauli hs) hp
    have hw' : S.InLevel (j + 1) (S.conj w p) := hw p hp
    have hw'sq : S.IsSign (S.mul (S.conj w p) (S.conj w p)) := by
      rw [← S.conj_mul]
      have hpsq : S.IsSign (S.mul p p) := S.pauli_sq_sign p hp
      rw [S.isSign_conj hpsq w]
      exact hpsq
    exact dyadic_product_collapse j hp' hw' hw'sq

/--
  THEOREM 1 (Universal Dyadic Commutator Collapse):
  For EVERY level `k >= 2`, EVERY `u ∈ C_k`, and EVERY Pauli `p ∈ P`,
  the commutator `v = p⁻¹ * u * p * u⁻¹` satisfies `v^(2^(k-2)) ∈ P` (exact Pauli phase),
  i.e., `m(v) <= k - 2` universally, independent of the number of qubits `n`.
-/
theorem dyadic_commutator_collapse (k : Nat) (hk : 2 ≤ k) {u p : G}
    (hu : S.InLevel k u) (hp : S.IsPauli p) :
    S.IsPauli (S.pow2 (S.mul (S.inv p) (S.conj u p)) (k - 2)) := by
  have hk_eq : k = (k - 2) + 2 := by omega
  rw [hk_eq] at hu
  have hw : S.InLevel ((k - 2) + 1) (S.conj u p) := hu p hp
  have hwsq : S.IsSign (S.mul (S.conj u p) (S.conj u p)) := by
    rw [← S.conj_mul]
    have hpsq : S.IsSign (S.mul p p) := S.pauli_sq_sign p hp
    rw [S.isSign_conj hpsq u]
    exact hpsq
  exact S.dyadic_product_collapse (k - 2) (S.pauli_inv hp) hw hwsq

-- ============================================================================
-- Subgroup Transfer Lemma: C_k(G) = iota^{-1}(C_k(H)) for Pauli-Surjective Embeddings
-- ============================================================================

/--
  If `ι : G → H` is a homomorphism of Pauli group systems that preserves and reflects
  `IsPauli` and surjects onto `S₂.IsPauli` (such as the inclusion `U(2^n) ≀ Z_2 ↪ U(2^{n+1})`,
  which contains the entire `(n+1)`-qubit Pauli group `P_{n+1}`), then
  `S₁.InLevel k u ↔ S₂.InLevel k (ι u)` for every `k : Nat` and every `u : G`.
-/
theorem inLevel_iff_of_pauli_surj {H : Type} (S₂ : PauliGroupSystem H) (ι : G → H)
    (h_mul : ∀ a b : G, ι (S.mul a b) = S₂.mul (ι a) (ι b))
    (h_inv : ∀ a : G, ι (S.inv a) = S₂.inv (ι a))
    (h_pres : ∀ {p : G}, S.IsPauli p → S₂.IsPauli (ι p))
    (h_refl : ∀ {g : G}, S₂.IsPauli (ι g) → S.IsPauli g)
    (h_surj : ∀ q : H, S₂.IsPauli q → ∃ p : G, S.IsPauli p ∧ ι p = q) :
    ∀ (k : Nat) (u : G), S.InLevel k u ↔ S₂.InLevel k (ι u) := by
  have h_conj : ∀ u p : G, ι (S.conj u p) = S₂.conj (ι u) (ι p) := by
    intro u p
    unfold conj
    rw [h_mul, h_mul, h_inv]
  intro k
  induction k with
  | zero =>
    intro u; exact Iff.rfl
  | succ k' ih =>
    cases k' with
    | zero =>
      intro u
      exact ⟨fun hu => h_pres hu, fun hu => h_refl hu⟩
    | succ m =>
      intro u
      constructor
      · intro hu q hq
        obtain ⟨p, hp, rfl⟩ := h_surj q hq
        rw [← h_conj]
        exact (ih (S.conj u p)).mp (hu p hp)
      · intro hu p hp
        have h2 : S₂.InLevel (m + 1) (S₂.conj (ι u) (ι p)) := hu (ι p) (h_pres hp)
        rw [← h_conj] at h2
        exact (ih (S.conj u p)).mpr h2

end PauliGroupSystem

end CliffordJump
