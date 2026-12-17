/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-38CFT2ZFBJ8PB80Q/
  Paper: Characteristic Phase Diagram of Stabilizer Genuine Multi-Entropy Collapse: Universal Coxeter Factorization, Semisimple Maschke Collapse, and Minimal Six-Qubit Modular Refutation
  Source: papers/2026/12/38/ARR-2026-38CFT2ZFBJ8PB80Q/src/lean/StabilizerGM/Basic.lean (2026-12-17)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-!
# Basic Finite-Field, Commutator, and Z_4 Pauli Phase Primitives

Pure-`Init` Lean 4.36.0 foundations for:
- Exact finite field `GF4` (char 2, splitting field for `n = 3`).
- Skew-symmetry and zero-diagonal identity for the commutator `[A, D] = A D - D A`
  of any symmetric matrix `A` with any diagonal matrix `D`.
- Disjoint-support identity, mod-4 multiplicity vanishing (`2^(m-k) ≡ 0 (mod 4)` for `m-k >= 2`),
  and exact `Z_4` unnormalized-Pauli phase cancellation lemmas for Boolean Mobius
  expansion on `{0, 1}^{q-1}` (Theorem 1, `p = 2`).
-/

namespace StabilizerGM

/-- The finite field `F_4 = {0, 1, zeta, zeta^2}` with `zeta^2 + zeta + 1 = 0`. -/
inductive GF4 where
  | zero : GF4
  | one  : GF4
  | zeta : GF4
  | zet2 : GF4
  deriving DecidableEq, Repr

namespace GF4

def add : GF4 → GF4 → GF4
  | zero, x => x
  | x, zero => x
  | one, one => zero
  | zeta, zeta => zero
  | zet2, zet2 => zero
  | one, zeta => zet2
  | zeta, one => zet2
  | one, zet2 => zeta
  | zet2, one => zeta
  | zeta, zet2 => one
  | zet2, zeta => one

def mul : GF4 → GF4 → GF4
  | zero, _ => zero
  | _, zero => zero
  | one, x => x
  | x, one => x
  | zeta, zeta => zet2
  | zeta, zet2 => one
  | zet2, zeta => one
  | zet2, zet2 => zeta

def frob : GF4 → GF4
  | zero => zero
  | one  => one
  | zeta => zet2
  | zet2 => zeta

def inv : GF4 → GF4
  | zero => zero
  | one  => one
  | zeta => zet2
  | zet2 => zeta

theorem add_comm (a b : GF4) : add a b = add b a := by
  cases a <;> cases b <;> rfl

theorem add_self (a : GF4) : add a a = zero := by
  cases a <;> rfl

theorem add_assoc (a b c : GF4) : add (add a b) c = add a (add b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem mul_comm (a b : GF4) : mul a b = mul b a := by
  cases a <;> cases b <;> rfl

theorem mul_assoc (a b c : GF4) : mul (mul a b) c = mul a (mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem mul_add (a b c : GF4) : mul a (add b c) = add (mul a b) (mul a c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem frob_invol (a : GF4) : frob (frob a) = a := by
  cases a <;> rfl

theorem mul_inv_self (a : GF4) (h : a ≠ zero) : mul a (inv a) = one := by
  cases a
  · exact False.elim (h rfl)
  · rfl
  · rfl
  · rfl

theorem zeta_cube : mul (mul zeta zeta) zeta = one := rfl

end GF4

/-- Entry `(u, v)` of the commutator `[A, D] = A D - D A` over `Int` for diagonal `D`. -/
def commInt {N : Nat} (A : Fin N → Fin N → Int) (D : Fin N → Int) (u v : Fin N) : Int :=
  A u v * (D v - D u)

/-- For any symmetric matrix `A` over `Int` and any diagonal `D`, `[A, D]` has zero diagonal. -/
theorem commInt_diag_zero {N : Nat} (A : Fin N → Fin N → Int) (D : Fin N → Int) (u : Fin N) :
    commInt A D u u = 0 := by
  unfold commInt
  rw [Int.sub_self, Int.mul_zero]

/-- For any symmetric matrix `A` over `Int` and any diagonal `D`, `[A, D]` is skew-symmetric. -/
theorem commInt_skew {N : Nat} (A : Fin N → Fin N → Int) (hSym : ∀ u v, A u v = A v u)
    (D : Fin N → Int) (u v : Fin N) :
    commInt A D u v + commInt A D v u = 0 := by
  unfold commInt
  rw [hSym v u]
  have h : A u v * (D v - D u) + A u v * (D u - D v) = A u v * ((D v - D u) + (D u - D v)) := by
    rw [Int.mul_add]
  rw [h]
  have h2 : (D v - D u) + (D u - D v) = 0 := by omega
  rw [h2, Int.mul_zero]

/-- Entry `(u, v)` of the commutator `[A, D]` over `GF4` (characteristic 2). -/
def commGF4 {N : Nat} (A : Fin N → Fin N → GF4) (D : Fin N → GF4) (u v : Fin N) : GF4 :=
  GF4.mul (A u v) (GF4.add (D v) (D u))

/-- Over `GF4`, `[A, D]` has identically zero diagonal for every matrix `A` and diagonal `D`. -/
theorem commGF4_diag_zero {N : Nat} (A : Fin N → Fin N → GF4) (D : Fin N → GF4) (u : Fin N) :
    commGF4 A D u u = GF4.zero := by
  unfold commGF4
  rw [GF4.add_self]
  cases A u u <;> rfl

/-- Over `GF4`, `[A, D]` is symmetric (hence alternating, since diagonal is zero) for symmetric `A`. -/
theorem commGF4_symm {N : Nat} (A : Fin N → Fin N → GF4) (hSym : ∀ u v, A u v = A v u)
    (D : Fin N → GF4) (u v : Fin N) :
    commGF4 A D u v = commGF4 A D v u := by
  unfold commGF4
  rw [hSym u v, GF4.add_comm]

/-- Disjoint-support identity for Boolean Mobius terms (Theorem 1, `p = 2`):
    if `T1 ∪ T2 = [m]` (represented as boolean predicates), then their complements
    `X1 = [m] \ T1` and `X2 = [m] \ T2` are completely disjoint. -/
theorem complement_disjoint_of_union_univ {m : Nat} (T1 T2 : Fin m → Bool)
    (hUnion : ∀ i : Fin m, (T1 i || T2 i) = true) :
    ∀ i : Fin m, ((!T1 i) && (!T2 i)) = false := by
  intro i
  have hi := hUnion i
  cases h1 : T1 i <;> cases h2 : T2 i <;> simp_all

/-- Multiplicity `2^(m - k)` is even whenever `k < m`. -/
theorem pow2_even_of_lt (m k : Nat) (h : k < m) : (2 ^ (m - k)) % 2 = 0 := by
  have hpos : m - k ≥ 1 := by omega
  obtain ⟨t, ht⟩ : ∃ t, m - k = t + 1 := ⟨m - k - 1, by omega⟩
  rw [ht, Nat.pow_succ]
  omega

/-- Multiplicity `2^(m - k)` vanishes modulo `4` whenever `k + 2 <= m`
    (kills all single subsets `|T| <= q - 3` in the `Z_4` Boolean Mobius expansion). -/
theorem pow2_mod4_zero_of_ge2 (m k : Nat) (h : k + 2 ≤ m) : (2 ^ (m - k)) % 4 = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, m - k = t + 2 := ⟨m - k - 2, by omega⟩
  rw [ht, Nat.pow_succ, Nat.pow_succ]
  omega

/-- Surviving `|T| = q - 2` cancellation in `Z_4` (Theorem 1, `p = 2`):
    if `eta` satisfies the Hermitian parity condition `eta % 2 = ab % 2`, then
    the single-subset contribution `2 * eta` and the 2-cycle trace contribution `2 * ab`
    cancel identically modulo `4`. -/
theorem z4_single_plus_trace_cancel (eta ab : Nat) (hpar : eta % 2 = ab % 2) :
    (2 * eta + 2 * ab) % 4 = 0 := by
  omega

/-- Surviving cross-term cancellation in `Z_4` on a single overlapping party `k`
    (Theorem 1, `p = 2`): if two commuting stabilizer elements overlap exclusively on party `k`,
    their local symplectic inner product vanishes mod `2`, `(ab12 + ba12) % 2 = 0`,
    so their paired 2-cycle trace contribution `2 * ab12 + 2 * ba12` vanishes modulo `4`. -/
theorem z4_commutator_pair_cancel (ab12 ba12 : Nat) (hcomm : (ab12 + ba12) % 2 = 0) :
    (2 * ab12 + 2 * ba12) % 4 = 0 := by
  omega

/-- All-`q` Coxeter exponent cancellation (Theorem 1):
    for any `q >= 2`, total qudits `N`, and reference-party qudits `Nq`,
    `2^(q-2) * N + 2^(q-2) * Nq + 2^(q-2) * (N - Nq) = 2^(q-1) * N` (when `Nq <= N`). -/
theorem coxeter_exponent_cancellation (q N Nq : Nat) (hq : 2 ≤ q) (hNq : Nq ≤ N) :
    2 ^ (q - 2) * N + 2 ^ (q - 2) * Nq + 2 ^ (q - 2) * (N - Nq) = 2 ^ (q - 1) * N := by
  have h1 : q - 1 = (q - 2) + 1 := by omega
  rw [h1, Nat.pow_succ]
  have h2 : 2 ^ (q - 2) * Nq + 2 ^ (q - 2) * (N - Nq) = 2 ^ (q - 2) * N := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' hNq]
  have h3 : 2 ^ (q - 2) * N + 2 ^ (q - 2) * Nq + 2 ^ (q - 2) * (N - Nq) =
      2 ^ (q - 2) * N + (2 ^ (q - 2) * Nq + 2 ^ (q - 2) * (N - Nq)) := Nat.add_assoc _ _ _
  rw [h3, h2]
  rw [Nat.mul_right_comm, Nat.mul_two]

end StabilizerGM
