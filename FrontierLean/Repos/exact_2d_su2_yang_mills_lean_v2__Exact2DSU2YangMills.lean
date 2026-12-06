/-
  Exact2DSU2YangMills.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization of the exact algebraic,
  combinatorial, gauge-fixing, tree-cotree transport, Chebyshev/Clebsch-Gordan,
  Casimir heat-kernel mode semigroup, and schedule-independence core for
  two-dimensional SU(2) Yang-Mills theory.

  Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)
  License: MIT
  Dependencies: Lean 4.36.0 core (Init) only; 0 Mathlib, 0 sorry, 0 native_decide, 0 custom axioms.
-/

namespace Exact2DSU2YM

/-! ## Section 1: Exact Group Structure, Class Functions, and Concrete SU(2) Subgroup Q8 -/

class SymGroup (G : Type u) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  inv_mul_cancel : ∀ a : G, mul (inv a) a = one
  mul_inv_cancel : ∀ a : G, mul a (inv a) = one

infixl:70 " ⋆ " => SymGroup.mul
prefix:max "⁻¹ᵍ" => SymGroup.inv

section GroupLemmas
variable {G : Type u} [SymGroup G]

theorem mul_left_cancel {a b c : G} (h : a ⋆ b = a ⋆ c) : b = c := by
  have h1 : (⁻¹ᵍ a) ⋆ (a ⋆ b) = (⁻¹ᵍ a) ⋆ (a ⋆ c) := congrArg (SymGroup.mul (⁻¹ᵍ a)) h
  rw [← SymGroup.mul_assoc, ← SymGroup.mul_assoc, SymGroup.inv_mul_cancel,
      SymGroup.one_mul, SymGroup.one_mul] at h1
  exact h1

theorem mul_right_cancel {a b c : G} (h : a ⋆ c = b ⋆ c) : a = b := by
  have h1 : (a ⋆ c) ⋆ (⁻¹ᵍ c) = (b ⋆ c) ⋆ (⁻¹ᵍ c) := congrArg (fun z => z ⋆ (⁻¹ᵍ c)) h
  rw [SymGroup.mul_assoc, SymGroup.mul_assoc, SymGroup.mul_inv_cancel,
      SymGroup.mul_one, SymGroup.mul_one] at h1
  exact h1

theorem inv_one : ⁻¹ᵍ (SymGroup.one : G) = SymGroup.one := by
  apply mul_left_cancel (a := (SymGroup.one : G))
  rw [SymGroup.mul_inv_cancel, SymGroup.mul_one]

theorem inv_inv (a : G) : ⁻¹ᵍ (⁻¹ᵍ a) = a := by
  apply mul_left_cancel (a := ⁻¹ᵍ a)
  rw [SymGroup.mul_inv_cancel, SymGroup.inv_mul_cancel]

theorem mul_inv_rev (a b : G) : ⁻¹ᵍ (a ⋆ b) = (⁻¹ᵍ b) ⋆ (⁻¹ᵍ a) := by
  apply mul_left_cancel (a := a ⋆ b)
  rw [SymGroup.mul_inv_cancel, SymGroup.mul_assoc, ← SymGroup.mul_assoc b (⁻¹ᵍ b),
      SymGroup.mul_inv_cancel, SymGroup.one_mul, SymGroup.mul_inv_cancel]

/-- A function on `G` is a class function if it is invariant under conjugation. -/
def IsClassFn {R : Type v} (f : G → R) : Prop :=
  ∀ h x : G, f (h ⋆ x ⋆ (⁻¹ᵍ h)) = f x

theorem isClassFn_conj_inv {R : Type v} {f : G → R} (hf : IsClassFn f) (h x : G) :
    f ((⁻¹ᵍ h) ⋆ x ⋆ h) = f x := by
  have h0 := hf (⁻¹ᵍ h) x
  rw [inv_inv] at h0
  exact h0

end GroupLemmas

/-- Exact quaternion subgroup Q8 = {±1, ±i, ±j, ±k} ⊂ SU(2), demonstrating
    an inhabited non-abelian concrete group instance in zero-Mathlib Lean 4. -/
inductive Q8 where
  | p1 | m1 | pi | mi | pj | mj | pk | mk
  deriving DecidableEq, Repr

namespace Q8

def mul : Q8 → Q8 → Q8
  | p1, x => x
  | m1, p1 => m1 | m1, m1 => p1 | m1, pi => mi | m1, mi => pi
  | m1, pj => mj | m1, mj => pj | m1, pk => mk | m1, mk => pk
  | pi, p1 => pi | pi, m1 => mi | pi, pi => m1 | pi, mi => p1
  | pi, pj => pk | pi, mj => mk | pi, pk => mj | pi, mk => pj
  | mi, p1 => mi | mi, m1 => pi | mi, pi => p1 | mi, mi => m1
  | mi, pj => mk | mi, mj => pk | mi, pk => pj | mi, mk => mj
  | pj, p1 => pj | pj, m1 => mj | pj, pi => mk | pj, mi => pk
  | pj, pj => m1 | pj, mj => p1 | pj, pk => pi | pj, mk => mi
  | mj, p1 => mj | mj, m1 => pj | mj, pi => pk | mj, mi => mk
  | mj, pj => p1 | mj, mj => m1 | mj, pk => mi | mj, mk => pi
  | pk, p1 => pk | pk, m1 => mk | pk, pi => pj | pk, mi => mj
  | pk, pj => mi | pk, mj => pi | pk, pk => m1 | pk, mk => p1
  | mk, p1 => mk | mk, m1 => pk | mk, pi => mj | mk, mi => pj
  | mk, pj => pi | mk, mj => mi | mk, pk => p1 | mk, mk => m1

def inv : Q8 → Q8
  | p1 => p1 | m1 => m1
  | pi => mi | mi => pi
  | pj => mj | mj => pj
  | pk => mk | mk => pk

/-- Exact matrix trace tr(g) ∈ {-2, 0, 2} for g ∈ Q8 ⊂ SU(2). -/
def trace : Q8 → Int
  | p1 => 2
  | m1 => -2
  | _  => 0

instance : SymGroup Q8 where
  mul := Q8.mul
  one := Q8.p1
  inv := Q8.inv
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_one := by intro a; cases a <;> rfl
  inv_mul_cancel := by intro a; cases a <;> rfl
  mul_inv_cancel := by intro a; cases a <;> rfl

theorem q8_nonabelian : Q8.pi ⋆ Q8.pj ≠ Q8.pj ⋆ Q8.pi := by
  intro h; cases h

theorem q8_trace_isClassFn : IsClassFn Q8.trace := by
  intro h x; cases h <;> cases x <;> rfl

end Q8

/-! ## Section 2: Explicit Equivalences and Local Gauge-Fixing Transformations -/

structure Equiv (α : Type u) (β : Type v) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x : α, invFun (toFun x) = x
  right_inv : ∀ y : β, toFun (invFun y) = y

section LocalGaugeFixing
variable {G : Type u} [SymGroup G]

/-- Three-spoke cyclic K3 disk gauge-fixing equivalence:
    Φ(x, y, z) = (x, x⁻¹y, x⁻¹z), Φ⁻¹(u, v, w) = (u, uv, uw). -/
def threeSpokeGaugeEquiv : Equiv (G × G × G) (G × G × G) where
  toFun := fun ⟨x, y, z⟩ => ⟨x, (⁻¹ᵍ x) ⋆ y, (⁻¹ᵍ x) ⋆ z⟩
  invFun := fun ⟨u, v, w⟩ => ⟨u, u ⋆ v, u ⋆ w⟩
  left_inv := by
    intro ⟨x, y, z⟩
    simp only [← SymGroup.mul_assoc, SymGroup.mul_inv_cancel, SymGroup.one_mul]
  right_inv := by
    intro ⟨u, v, w⟩
    simp only [← SymGroup.mul_assoc, SymGroup.inv_mul_cancel, SymGroup.one_mul]

/-- Exact algebraic factorization of the three unreduced face holonomies
    (x a y⁻¹, y b z⁻¹, z c x⁻¹) under Φ⁻¹(u, v, w) = (u, uv, uw). -/
theorem threeSpoke_holonomies_conjugate (a b c u v w : G) :
    let ⟨x, y, z⟩ := threeSpokeGaugeEquiv.invFun ⟨u, v, w⟩
    (x ⋆ a ⋆ (⁻¹ᵍ y) = u ⋆ (a ⋆ (⁻¹ᵍ v)) ⋆ (⁻¹ᵍ u)) ∧
    (y ⋆ b ⋆ (⁻¹ᵍ z) = u ⋆ (v ⋆ b ⋆ (⁻¹ᵍ w)) ⋆ (⁻¹ᵍ u)) ∧
    (z ⋆ c ⋆ (⁻¹ᵍ x) = u ⋆ (w ⋆ c) ⋆ (⁻¹ᵍ u)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [threeSpokeGaugeEquiv, mul_inv_rev, SymGroup.mul_assoc]
  · simp only [threeSpokeGaugeEquiv, mul_inv_rev, SymGroup.mul_assoc]
  · simp only [threeSpokeGaugeEquiv, SymGroup.mul_assoc]

/-- Class-function density factorization for the cyclic three-spoke disk:
    after pullback by Φ⁻¹, the pure-gauge coordinate `u` drops out identically. -/
theorem threeSpoke_class_density_factorizes {R : Type v}
    (combine : R → R → R → R)
    (K₁ K₂ K₃ : G → R)
    (h1 : IsClassFn K₁) (h2 : IsClassFn K₂) (h3 : IsClassFn K₃)
    (a b c u v w : G) :
    let ⟨x, y, z⟩ := threeSpokeGaugeEquiv.invFun ⟨u, v, w⟩
    combine (K₁ (x ⋆ a ⋆ (⁻¹ᵍ y))) (K₂ (y ⋆ b ⋆ (⁻¹ᵍ z))) (K₃ (z ⋆ c ⋆ (⁻¹ᵍ x))) =
    combine (K₁ (a ⋆ (⁻¹ᵍ v))) (K₂ (v ⋆ b ⋆ (⁻¹ᵍ w))) (K₃ (w ⋆ c)) := by
  have ⟨e1, e2, e3⟩ := threeSpoke_holonomies_conjugate a b c u v w
  dsimp only at e1 e2 e3 ⊢
  rw [e1, e2, e3, h1 u, h2 u, h3 u]

/-- Arbitrary-valence star gauge-fixing equivalence on `G × (I → G)`:
    Φ_I(x, y) = (x, i ↦ x⁻¹ y_i), Φ_I⁻¹(u, v) = (u, i ↦ u v_i). -/
def finiteStarGaugeEquiv (I : Type w) : Equiv (G × (I → G)) (G × (I → G)) where
  toFun := fun ⟨x, y⟩ => ⟨x, fun i => (⁻¹ᵍ x) ⋆ y i⟩
  invFun := fun ⟨u, v⟩ => ⟨u, fun i => u ⋆ v i⟩
  left_inv := by
    intro ⟨x, y⟩
    have hfun : (fun i => x ⋆ ((⁻¹ᵍ x) ⋆ y i)) = y := by
      funext i
      rw [← SymGroup.mul_assoc, SymGroup.mul_inv_cancel, SymGroup.one_mul]
    simp only [hfun]
  right_inv := by
    intro ⟨u, v⟩
    have hfun : (fun i => (⁻¹ᵍ u) ⋆ (u ⋆ v i)) = v := by
      funext i
      rw [← SymGroup.mul_assoc, SymGroup.inv_mul_cancel, SymGroup.one_mul]
    simp only [hfun]

/-- Identity-slice factorization for any diagonally left-invariant function on a star. -/
theorem finiteStar_diag_invariant_slice {I : Type w} {R : Type v}
    (F : G × (I → G) → R)
    (hinv : ∀ (g x : G) (y : I → G), F ⟨g ⋆ x, fun i => g ⋆ y i⟩ = F ⟨x, y⟩)
    (u : G) (v : I → G) :
    F ((finiteStarGaugeEquiv I).invFun ⟨u, v⟩) = F ⟨SymGroup.one, v⟩ := by
  have h1 := hinv u SymGroup.one v
  rw [SymGroup.mul_one] at h1
  exact h1

end LocalGaugeFixing

/-! ## Section 3: Global Rooted Spanning-Tree Gauge Fixing & Simultaneous Facial Holonomy Transport -/

/-- A rooted spanning tree on `n + 1` vertices ordered so every non-root vertex
    has a strictly smaller parent index. -/
structure RootedTreeOrder (n : Nat) where
  parent : Fin (n + 1) → Fin (n + 1)
  parent_zero : parent ⟨0, Nat.zero_lt_succ n⟩ = ⟨0, Nat.zero_lt_succ n⟩
  parent_lt : ∀ k : Fin (n + 1), k.val > 0 → (parent k).val < k.val

section GlobalTreeGauge
variable {G : Type u} [SymGroup G]

/-- Recursive reconstruction of vertex variables from root `v 0` and tree increments
    `v k = x_{p(k)}⁻¹ x_k` (`k > 0`), defined by well-founded recursion on `k.val`. -/
def reconstructVertex {n : Nat} (T : RootedTreeOrder n) (v : Fin (n + 1) → G) :
    (k : Fin (n + 1)) → G
  | k =>
    if h : k.val = 0 then
      v ⟨0, Nat.zero_lt_succ n⟩
    else
      have _ : (T.parent k).val < k.val := T.parent_lt k (Nat.pos_of_ne_zero h)
      reconstructVertex T v (T.parent k) ⋆ v k
termination_by k => k.val

theorem reconstructVertex_zero {n : Nat} (T : RootedTreeOrder n) (v : Fin (n + 1) → G) :
    reconstructVertex T v ⟨0, Nat.zero_lt_succ n⟩ = v ⟨0, Nat.zero_lt_succ n⟩ := by
  unfold reconstructVertex
  rfl

theorem reconstructVertex_pos {n : Nat} (T : RootedTreeOrder n) (v : Fin (n + 1) → G)
    (k : Fin (n + 1)) (hk : k.val ≠ 0) :
    reconstructVertex T v k = reconstructVertex T v (T.parent k) ⋆ v k := by
  conv => lhs; unfold reconstructVertex
  simp [hk]

/-- Forward rooted-tree vertex increment map:
    Ψ_T(x)_0 = x_0, Ψ_T(x)_k = x_{p(k)}⁻¹ x_k for k > 0. -/
def vertexTreeForward {n : Nat} (T : RootedTreeOrder n) (x : Fin (n + 1) → G) :
    Fin (n + 1) → G :=
  fun k => if k.val = 0 then x ⟨0, Nat.zero_lt_succ n⟩ else (⁻¹ᵍ (x (T.parent k))) ⋆ x k

theorem reconstructVertex_forward {n : Nat} (T : RootedTreeOrder n) (x : Fin (n + 1) → G) :
    ∀ k : Fin (n + 1), reconstructVertex T (vertexTreeForward T x) k = x k := by
  have hmain : ∀ m : Nat, ∀ k : Fin (n + 1), k.val = m →
      reconstructVertex T (vertexTreeForward T x) k = x k := by
    intro m
    refine Nat.strongRecOn (motive := fun m => ∀ k : Fin (n + 1), k.val = m →
      reconstructVertex T (vertexTreeForward T x) k = x k) m ?_
    intro m ih k hval
    by_cases h0 : k.val = 0
    · have hk0 : k = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext h0
      subst hk0
      rw [reconstructVertex_zero]
      rfl
    · rw [reconstructVertex_pos T _ k h0]
      have hlt : (T.parent k).val < m := by rw [← hval]; exact T.parent_lt k (Nat.pos_of_ne_zero h0)
      have ihp := ih (T.parent k).val hlt (T.parent k) rfl
      rw [ihp]
      simp only [vertexTreeForward, h0, ↓reduceIte, ← SymGroup.mul_assoc,
                 SymGroup.mul_inv_cancel, SymGroup.one_mul]
  exact fun k => hmain k.val k rfl

theorem forward_reconstructVertex {n : Nat} (T : RootedTreeOrder n) (v : Fin (n + 1) → G) :
    ∀ k : Fin (n + 1), vertexTreeForward T (reconstructVertex T v) k = v k := by
  intro k
  by_cases h0 : k.val = 0
  · have hk0 : k = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext h0
    subst hk0
    simp only [vertexTreeForward, ↓reduceIte]
    exact reconstructVertex_zero T v
  · simp only [vertexTreeForward, h0, ↓reduceIte]
    rw [reconstructVertex_pos T v k h0, ← SymGroup.mul_assoc,
        SymGroup.inv_mul_cancel, SymGroup.one_mul]

/-- Global rooted spanning-tree vertex coordinate equivalence on `Fin (n+1) → G`. -/
def vertexTreeGaugeEquiv {n : Nat} (T : RootedTreeOrder n) :
    Equiv (Fin (n + 1) → G) (Fin (n + 1) → G) where
  toFun := vertexTreeForward T
  invFun := reconstructVertex T
  left_inv := fun x => funext (reconstructVertex_forward T x)
  right_inv := fun v => funext (forward_reconstructVertex T v)

/-- Root-anchored tree-path potential `treePotential T U_T k` built from tree-edge link
    variables `U_T : Fin n → G` (edge `j` connects `parent (j+1) → (j+1)`). -/
def treePotential {n : Nat} (T : RootedTreeOrder n) (U_T : Fin n → G) :
    Fin (n + 1) → G :=
  reconstructVertex T (fun k =>
    if h : k.val = 0 then SymGroup.one
    else U_T ⟨k.val - 1, by omega⟩)

theorem treePotential_zero {n : Nat} (T : RootedTreeOrder n) (U_T : Fin n → G) :
    treePotential T U_T ⟨0, Nat.zero_lt_succ n⟩ = SymGroup.one := by
  unfold treePotential
  rw [reconstructVertex_zero]
  rfl

theorem treePotential_step {n : Nat} (T : RootedTreeOrder n) (U_T : Fin n → G)
    (j : Fin n) :
    let k : Fin (n + 1) := ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    treePotential T U_T k = treePotential T U_T (T.parent k) ⋆ U_T j := by
  intro k
  unfold treePotential
  have hk0 : k.val ≠ 0 := Nat.succ_ne_zero j.val
  rw [reconstructVertex_pos T _ k hk0]
  simp only [hk0, ↓reduceDIte]
  have hsub : (⟨k.val - 1, by omega⟩ : Fin n) = j := by
    apply Fin.ext
    exact Nat.add_sub_cancel j.val 1
  rw [hsub]

/-- Global edge-space tree–cotree gauge-fixing bijection:
    `G^{T} × G^{C} ≃ G^{T} × G^{C}`, fixing tree coordinates `U_T` and transporting
    every cotree edge `e = (src e → dst e)` to its fundamental-cycle holonomy
    `pot U_T (src e) ⋆ U_C e ⋆ (pot U_T (dst e))⁻¹`. -/
def edgeTreeCotreeEquiv {V T_idx C_idx : Type}
    (pot : (T_idx → G) → V → G)
    (src dst : C_idx → V) :
    Equiv ((T_idx → G) × (C_idx → G)) ((T_idx → G) × (C_idx → G)) where
  toFun := fun ⟨U_T, U_C⟩ =>
    ⟨U_T, fun e => pot U_T (src e) ⋆ U_C e ⋆ (⁻¹ᵍ (pot U_T (dst e)))⟩
  invFun := fun ⟨U_T, W_C⟩ =>
    ⟨U_T, fun e => (⁻¹ᵍ (pot U_T (src e))) ⋆ W_C e ⋆ pot U_T (dst e)⟩
  left_inv := by
    intro ⟨U_T, U_C⟩
    have hfun : (fun e => (⁻¹ᵍ (pot U_T (src e))) ⋆
        (pot U_T (src e) ⋆ U_C e ⋆ (⁻¹ᵍ (pot U_T (dst e)))) ⋆ pot U_T (dst e)) = U_C := by
      funext e
      rw [SymGroup.mul_assoc, SymGroup.mul_assoc, SymGroup.inv_mul_cancel, SymGroup.mul_one]
      rw [← SymGroup.mul_assoc, SymGroup.inv_mul_cancel, SymGroup.one_mul]
    simp only [hfun]
  right_inv := by
    intro ⟨U_T, W_C⟩
    have hfun : (fun e => pot U_T (src e) ⋆
        ((⁻¹ᵍ (pot U_T (src e))) ⋆ W_C e ⋆ pot U_T (dst e)) ⋆ (⁻¹ᵍ (pot U_T (dst e)))) = W_C := by
      funext e
      rw [SymGroup.mul_assoc, SymGroup.mul_assoc, SymGroup.mul_inv_cancel, SymGroup.mul_one]
      rw [← SymGroup.mul_assoc, SymGroup.mul_inv_cancel, SymGroup.one_mul]
    simp only [hfun]

/-- An oriented step in a graph walk: edge index `e` traversed forward or backward. -/
structure WalkStep (E : Type) where
  edge : E
  forward : Bool

def stepSrc {V E : Type} (src dst : E → V) (s : WalkStep E) : V :=
  if s.forward then src s.edge else dst s.edge

def stepDst {V E : Type} (src dst : E → V) (s : WalkStep E) : V :=
  if s.forward then dst s.edge else src s.edge

def stepLink {E : Type} (U : E → G) (s : WalkStep E) : G :=
  if s.forward then U s.edge else ⁻¹ᵍ (U s.edge)

/-- Gauge transformation of all link variables `U : E → G` by a vertex field `g : V → G`. -/
def gaugeTransform {V E : Type} (src dst : E → V) (g : V → G) (U : E → G) : E → G :=
  fun e => g (src e) ⋆ U e ⋆ (⁻¹ᵍ (g (dst e)))

theorem stepLink_gaugeTransform {V E : Type} (src dst : E → V) (g : V → G) (U : E → G)
    (s : WalkStep E) :
    stepLink (gaugeTransform src dst g U) s =
      g (stepSrc src dst s) ⋆ stepLink U s ⋆ (⁻¹ᵍ (g (stepDst src dst s))) := by
  cases s with
  | mk e fwd =>
    cases fwd
    · simp [stepLink, stepSrc, stepDst, gaugeTransform, mul_inv_rev, inv_inv, SymGroup.mul_assoc]
    · simp [stepLink, stepSrc, stepDst, gaugeTransform]

/-- Inductive witness that a list of oriented steps forms a connected walk from `u` to `v`. -/
inductive IsWalk {V E : Type} (src dst : E → V) : V → V → List (WalkStep E) → Prop where
  | nil (v : V) : IsWalk src dst v v []
  | cons {u w v : V} (s : WalkStep E) (rest : List (WalkStep E))
      (hs : stepSrc src dst s = u) (hd : stepDst src dst s = w)
      (hrest : IsWalk src dst w v rest) :
      IsWalk src dst u v (s :: rest)

/-- Ordered holonomy product along a walk. -/
def walkHolonomy {E : Type} (U : E → G) : List (WalkStep E) → G
  | [] => SymGroup.one
  | s :: rest => stepLink U s ⋆ walkHolonomy U rest

/-- Simultaneous Walk-Holonomy Transport Theorem:
    Under any global vertex gauge transformation `g : V → G`, every connected walk from `u`
    to `v` transforms by endpoint conjugation `g u ⋆ H_w(U) ⋆ (g v)⁻¹`. -/
theorem walkHolonomy_gaugeTransform {V E : Type} (src dst : E → V) (g : V → G) (U : E → G)
    {u v : V} {w : List (WalkStep E)} (hw : IsWalk src dst u v w) :
    walkHolonomy (gaugeTransform src dst g U) w =
      g u ⋆ walkHolonomy U w ⋆ (⁻¹ᵍ (g v)) := by
  induction hw with
  | nil v =>
    simp only [walkHolonomy, SymGroup.mul_one, SymGroup.mul_inv_cancel]
  | cons s rest hs hd _ ih =>
    simp only [walkHolonomy]
    rw [stepLink_gaugeTransform, ih, hs, hd]
    rename_i u' w' v' _
    have hmid : (⁻¹ᵍ (g w')) ⋆ (g w' ⋆ walkHolonomy U rest ⋆ (⁻¹ᵍ (g v'))) =
        walkHolonomy U rest ⋆ (⁻¹ᵍ (g v')) := by
      rw [← SymGroup.mul_assoc, ← SymGroup.mul_assoc, SymGroup.inv_mul_cancel, SymGroup.one_mul]
    rw [SymGroup.mul_assoc (g u' ⋆ stepLink U s), hmid]
    rw [← SymGroup.mul_assoc, SymGroup.mul_assoc (g u')]

/-- Every closed face walk (`u = v`) has gauge-invariant class-function weight. -/
theorem closedWalk_classFn_gauge_invariant {V E : Type} {R : Type v}
    (src dst : E → V) (g : V → G) (U : E → G)
    (K : G → R) (hK : IsClassFn K)
    {u : V} {w : List (WalkStep E)} (hw : IsWalk src dst u u w) :
    K (walkHolonomy (gaugeTransform src dst g U) w) = K (walkHolonomy U w) := by
  rw [walkHolonomy_gaugeTransform src dst g U hw, hK]

/-- Spanning-Tree Trivialization Theorem:
    Applying `gaugeTransform` with `g = treePotential T U_T` sends EVERY tree edge
    `j : Fin n` (oriented `parent (j+1) → (j+1)`) identically to the group identity `1`. -/
theorem treeEdge_gauged_to_one {n : Nat} (T : RootedTreeOrder n) (U_T : Fin n → G) (j : Fin n) :
    let k : Fin (n + 1) := ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    treePotential T U_T (T.parent k) ⋆ U_T j ⋆ (⁻¹ᵍ (treePotential T U_T k)) = SymGroup.one := by
  intro k
  rw [← treePotential_step T U_T j, SymGroup.mul_inv_cancel]

end GlobalTreeGauge

/-! ## Section 4: Certified Combinatorial Disk Cellulation & Tree–Cotree Counting -/

/-- Exact integer invariants of a certified simple-boundary combinatorial disk cellulation:
    `V = V_int + L`, `E = E_int + L`, `F = F_int` with simple boundary cycle length `L ≥ 1`,
    nonempty interior face set `F_int ≥ 1`, and disk Euler identity `V - E + F = 1`. -/
structure DiskCellulationCounts where
  V_int : Nat
  L : Nat
  E_int : Nat
  F_int : Nat
  hL : L ≥ 1
  hF : F_int ≥ 1
  hEuler : V_int + F_int = E_int + 1

def DiskCellulationCounts.V (C : DiskCellulationCounts) : Nat := C.V_int + C.L
def DiskCellulationCounts.E (C : DiskCellulationCounts) : Nat := C.E_int + C.L

theorem disk_euler_total (C : DiskCellulationCounts) :
    C.V + C.F_int = C.E + 1 := by
  unfold DiskCellulationCounts.V DiskCellulationCounts.E
  have h := C.hEuler
  omega

/-- Regime A (Fixed Boundary Arcs): internal spanning forest has `V_int` edges, leaving
    exact internal cotree size `E_int - V_int = F_int - 1` (dual spanning tree size). -/
theorem regimeA_cotree_count (C : DiskCellulationCounts) :
    C.E_int - C.V_int = C.F_int - 1 ∧ C.V_int ≤ C.E_int := by
  have h1 := C.hEuler
  have h2 := C.hF
  omega

/-- Regime B (All Original Edges): global rooted spanning tree has `|T| = V - 1 = V_int + (L - 1)`
    edges, leaving exact total cotree size `|E \ T| = F_int = 1 + (F_int - 1)`. -/
theorem regimeB_tree_and_cotree_counts (C : DiskCellulationCounts) :
    (C.V - 1 = C.V_int + (C.L - 1)) ∧
    (C.E - (C.V - 1) = C.F_int) ∧
    (C.V - 1 ≤ C.E) := by
  unfold DiskCellulationCounts.V DiskCellulationCounts.E
  have h1 := C.hEuler
  have h2 := C.hL
  have h3 := C.hF
  omega

def singleFaceDisk (L : Nat) (hL : L ≥ 1) : DiskCellulationCounts :=
  ⟨0, L, 0, 1, hL, Nat.le_refl 1, rfl⟩

def threeSpokeK3Disk : DiskCellulationCounts :=
  ⟨1, 3, 3, 3, by omega, by omega, rfl⟩

def fourSpokeW4Disk : DiskCellulationCounts :=
  ⟨1, 4, 4, 4, by omega, by omega, rfl⟩

def grid2x2Disk : DiskCellulationCounts :=
  ⟨1, 8, 4, 4, by omega, by omega, rfl⟩

theorem concrete_disks_verified :
    (threeSpokeK3Disk.V = 4 ∧ threeSpokeK3Disk.E = 6 ∧ threeSpokeK3Disk.E_int - threeSpokeK3Disk.V_int = 2) ∧
    (fourSpokeW4Disk.V = 5 ∧ fourSpokeW4Disk.E = 8 ∧ fourSpokeW4Disk.E_int - fourSpokeW4Disk.V_int = 3) ∧
    (grid2x2Disk.V = 9 ∧ grid2x2Disk.E = 12 ∧ grid2x2Disk.E_int - grid2x2Disk.V_int = 3) := by
  decide

/-! ## Section 5: All-Order Chebyshev U_n, Clebsch–Gordan Product Rule, and Exact Moments -/

/-- Exact Chebyshev polynomial of the second kind `U_n(x)` evaluated over `Int`. -/
def chebU : Nat → Int → Int
  | 0, _ => 1
  | 1, x => 2 * x
  | n + 2, x => 2 * x * chebU (n + 1) x - chebU n x

theorem chebU_one (n : Nat) : chebU n 1 = (n : Int) + 1 := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | k + 2 =>
    have ih1 := chebU_one (k + 1)
    have ih0 := chebU_one k
    simp only [chebU, ih1, ih0]
    omega

def negOnePow : Nat → Int
  | 0 => 1
  | n + 1 => -negOnePow n

theorem chebU_neg_one (n : Nat) : chebU n (-1) = negOnePow n * ((n : Int) + 1) := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | k + 2 =>
    have ih1 := chebU_neg_one (k + 1)
    have ih0 := chebU_neg_one k
    simp only [chebU, negOnePow, ih1, ih0]
    have hcases : negOnePow k = 1 ∨ negOnePow k = -1 := by
      clear ih1 ih0
      induction k with
      | zero => left; rfl
      | succ j ihj =>
        cases ihj with
        | inl h => right; simp [negOnePow, h]
        | inr h => left; simp [negOnePow, h]
    cases hcases with
    | inl h => rw [h]; omega
    | inr h => rw [h]; omega

/-- Sum `∑_{j=0}^{m} U_{n + m - 2j}(x)` defined recursively for `m ≤ n`. -/
def cgSum (n : Nat) : Nat → Int → Int
  | 0, x => chebU n x
  | m + 1, x => chebU (n + m + 1) x + cgSum (n - 1) m x

theorem chebU_mul_two_x (n : Nat) (x : Int) :
    2 * x * chebU (n + 1) x = chebU (n + 2) x + chebU n x := by
  simp only [chebU]
  omega

/-- All-order SU(2) Clebsch–Gordan product rule for Chebyshev `U_n`:
    For all `m ≤ n` and all `x : Int`, `U_n(x) * U_m(x) = ∑_{j=0}^{m} U_{n + m - 2j}(x)`. -/
theorem chebU_clebsch_gordan : ∀ (m n : Nat) (x : Int), m ≤ n →
    chebU n x * chebU m x = cgSum n m x := by
  intro m
  refine Nat.strongRecOn (motive := fun m => ∀ (n : Nat) (x : Int), m ≤ n →
    chebU n x * chebU m x = cgSum n m x) m ?_
  intro m ih n x hmn
  match m with
  | 0 =>
    simp only [chebU, cgSum, Int.mul_one]
  | 1 =>
    cases n with
    | zero => omega
    | succ n' =>
      simp only [chebU, cgSum, Nat.add_sub_cancel]
      have hstep := chebU_mul_two_x n' x
      have hcomm : chebU (n' + 1) x * (2 * x) = 2 * x * chebU (n' + 1) x := Int.mul_comm _ _
      rw [hcomm, hstep]
      omega
  | k + 2 =>
    cases n with
    | zero => omega
    | succ n' =>
      have hk1_lt : k + 1 < k + 2 := Nat.lt_succ_self (k + 1)
      have hk0_lt : k < k + 2 := Nat.lt_trans (Nat.lt_succ_self k) hk1_lt
      have h_add : chebU (n' + 1) x * chebU (k + 2) x =
          (2 * x * chebU (n' + 1) x) * chebU (k + 1) x - chebU (n' + 1) x * chebU k x := by
        simp only [chebU]
        rw [Int.mul_sub]
        have hassoc : chebU (n' + 1) x * (2 * x * chebU (k + 1) x) =
            (2 * x * chebU (n' + 1) x) * chebU (k + 1) x := by
          rw [← Int.mul_assoc, Int.mul_comm (chebU (n' + 1) x) (2 * x)]
        rw [hassoc]
      rw [h_add, chebU_mul_two_x n' x, Int.add_mul]
      have ih_hi := ih (k + 1) hk1_lt (n' + 2) x (by omega)
      have ih_lo := ih (k + 1) hk1_lt n' x (by omega)
      have ih_prev := ih k hk0_lt (n' + 1) x (by omega)
      rw [ih_hi, ih_lo, ih_prev]
      have hhi_eq : cgSum (n' + 2) (k + 1) x =
          chebU (n' + 1 + (k + 1) + 1) x + cgSum (n' + 1) k x := by
        simp only [cgSum]
        have hidx1 : n' + 2 + k + 1 = n' + 1 + (k + 1) + 1 := by omega
        have hidx2 : n' + 2 - 1 = n' + 1 := by omega
        rw [hidx1, hidx2]
      rw [hhi_eq]
      have hlhs : cgSum (n' + 1) (k + 2) x =
          chebU (n' + 1 + (k + 1) + 1) x + cgSum n' (k + 1) x := by
        simp only [cgSum, Nat.add_sub_cancel]
      rw [hlhs]
      omega

/-- First-rail squared-mass moment uniqueness:
    Any sequence satisfying `M 0 = scale` and `(k + 2) * M (k + 1) = (k + 1) * M k`
    satisfies `(k + 1) * M k = scale` for all `k : Nat`. -/
theorem firstRailMoment_closed_form (M : Nat → Int) (scale : Int)
    (h0 : M 0 = scale)
    (hrec : ∀ k : Nat, ((k : Int) + 2) * M (k + 1) = ((k : Int) + 1) * M k) :
    ∀ k : Nat, ((k : Int) + 1) * M k = scale := by
  intro k
  induction k with
  | zero =>
    simp only [Int.ofNat_zero, Int.zero_add, Int.one_mul, h0]
  | succ j ih =>
    have hstep := hrec j
    have hcast : ((j + 1 : Nat) : Int) + 1 = (j : Int) + 2 := by omega
    rw [hcast, hstep, ih]

def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

theorem chooseNat_one (n : Nat) : chooseNat n 1 = n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [chooseNat, ih]; omega

theorem chooseNat_mul_succ_k (n k : Nat) :
    (k + 1) * chooseNat (n + 1) (k + 1) = (n + 1) * chooseNat n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ j => simp [chooseNat]
  | succ m ih =>
    cases k with
    | zero =>
      rw [chooseNat_one (m + 2)]
      simp only [chooseNat, Nat.mul_one]
      omega
    | succ j =>
      have h1 := ih (j + 1)
      have h2 := ih j
      have hpasc : chooseNat (m + 2) (j + 2) = chooseNat (m + 1) (j + 1) + chooseNat (m + 1) (j + 2) := rfl
      rw [hpasc, Nat.mul_add]
      have hsplit : (j + 2) * chooseNat (m + 1) (j + 1) =
          (j + 1) * chooseNat (m + 1) (j + 1) + chooseNat (m + 1) (j + 1) := by
        have : j + 2 = (j + 1) + 1 := rfl
        rw [this, Nat.add_mul, Nat.one_mul]
      rw [hsplit, h2, h1]
      have hch : chooseNat (m + 1) (j + 1) = chooseNat m j + chooseNat m (j + 1) := rfl
      rw [hch]
      have hlhs_r : (m + 1) * chooseNat m j + (chooseNat m j + chooseNat m (j + 1)) +
          (m + 1) * chooseNat m (j + 1) =
          (m + 2) * (chooseNat m j + chooseNat m (j + 1)) := by
        have hstep : ∀ a b : Nat, (m + 2) * (a + b) = (m + 1) * a + a + ((m + 1) * b + b) := by
          intro a b
          have hadd : ∀ c : Nat, (m + 2) * c = (m + 1) * c + c := by
            intro c; rw [show m + 2 = (m + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul]
          rw [Nat.mul_add, hadd a, hadd b]
        rw [hstep]
        omega
      exact hlhs_r

theorem chooseNat_self (r : Nat) : chooseNat r r = 1 := by
  induction r with
  | zero => rfl
  | succ s ihs =>
    have hgt : ∀ a b, a < b → chooseNat a b = 0 := by
      intro a
      induction a with
      | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
      | succ t iht =>
        intro b hb
        cases b with
        | zero => omega
        | succ b' =>
          simp only [chooseNat]
          rw [iht b' (by omega), iht (b' + 1) (by omega)]
    simp only [chooseNat, ihs, hgt s (s + 1) (Nat.lt_succ_self s), Nat.add_zero]

theorem chooseNat_mul_sub (n k : Nat) (hk : k ≤ n) :
    (n + 1 - k) * chooseNat (n + 1) k = (n + 1) * chooseNat n k := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ m ih =>
    cases k with
    | zero => simp [chooseNat]
    | succ j =>
      have hj : j ≤ m := by omega
      by_cases hjm : j + 1 ≤ m
      · have h1 := ih j hj
        have h2 := ih (j + 1) hjm
        have hpasc : chooseNat (m + 2) (j + 1) = chooseNat (m + 1) j + chooseNat (m + 1) (j + 1) := rfl
        have hsub_eq : m + 2 - (j + 1) = m + 1 - j := by omega
        have hsub_step : m + 1 - j = (m + 1 - (j + 1)) + 1 := by omega
        rw [hpasc, hsub_eq, Nat.mul_add, h1]
        have hsplit2 : (m + 1 - j) * chooseNat (m + 1) (j + 1) =
            (m + 1 - (j + 1)) * chooseNat (m + 1) (j + 1) + chooseNat (m + 1) (j + 1) := by
          rw [hsub_step, Nat.add_mul, Nat.one_mul]
        rw [hsplit2, h2]
        have hch : chooseNat (m + 1) (j + 1) = chooseNat m j + chooseNat m (j + 1) := rfl
        rw [hch]
        have hfin : (m + 1) * chooseNat m j + ((m + 1) * chooseNat m (j + 1) +
            (chooseNat m j + chooseNat m (j + 1))) =
            (m + 2) * (chooseNat m j + chooseNat m (j + 1)) := by
          have hstep : ∀ a b : Nat, (m + 2) * (a + b) = (m + 1) * a + a + ((m + 1) * b + b) := by
            intro a b
            have hadd : ∀ c : Nat, (m + 2) * c = (m + 1) * c + c := by
              intro c; rw [show m + 2 = (m + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul]
            rw [Nat.mul_add, hadd a, hadd b]
          rw [hstep]
          omega
        exact hfin
      · have hjeq : j = m := by omega
        subst hjeq
        have hsub_eq : j + 2 - (j + 1) = 1 := by omega
        rw [hsub_eq, Nat.one_mul, chooseNat_self (j + 1), Nat.mul_one]
        have htop : ∀ q : Nat, chooseNat (q + 2) (q + 1) = q + 2 := by
          intro q
          induction q with
          | zero => rfl
          | succ r ihr =>
            have hp : chooseNat (r + 3) (r + 2) = chooseNat (r + 2) (r + 1) + chooseNat (r + 2) (r + 2) := rfl
            rw [hp, ihr, chooseNat_self (r + 2)]
        exact htop j

/-- Exact Weyl Beta-moment recurrence in integer form:
    `(k + 1) * choose(2k + 2, k + 1) = 2 * (2k + 1) * choose(2k, k)`.
    Dividing by `(k + 1)(k + 2) 4^{k+1}` gives the exact even Weyl moment law
    `μ_{2k} = (2/π) ∫_{-1}^{1} x^{2k} √(1 - x²) dx = C_k / 4^k`. -/
theorem weylMoment_centralBinom_recurrence (k : Nat) :
    (k + 1) * chooseNat (2 * k + 2) (k + 1) = 2 * (2 * k + 1) * chooseNat (2 * k) k := by
  have h1 := chooseNat_mul_succ_k (2 * k + 1) k
  have h2 := chooseNat_mul_sub (2 * k) k (by omega)
  have hsub : 2 * k + 1 - k = k + 1 := by omega
  rw [hsub] at h2
  have h2k2 : 2 * k + 2 = 2 * (k + 1) := by omega
  rw [h1, h2k2, Nat.mul_assoc, h2, ← Nat.mul_assoc]

/-! ## Section 6: Casimir Spectrum, Heat-Kernel Semigroup, Migdal Move, and Schedule Independence -/

/-- Exact integer-scaled SU(2) quadratic Casimir `4 c_n = n(n + 2)` and irrep dim `d_n = n + 1`. -/
def casimir4 (n : Nat) : Nat := n * (n + 2)
def irrepDim (n : Nat) : Nat := n + 1

theorem casimir4_zero : casimir4 0 = 0 := rfl
theorem casimir4_eq_sq_sub_one (n : Nat) : casimir4 n + 1 = (irrepDim n) * (irrepDim n) := by
  unfold casimir4 irrepDim
  have h1 : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
  have h2 : n * (n + 2) = n * n + n * 2 := Nat.mul_add n n 2
  have h3 : n * 2 = 2 * n := Nat.mul_comm n 2
  omega

/-- Abstract multiplicative exponential family `e : Time → Val` (with `e 0 = 1` and
    `e (a + b) = e a * e b`) over any commutative multiplicative monoid `R`,
    used to formalize modewise heat-kernel convolution and schedule independence
    without floating-point approximations. -/
structure ExpModel (R : Type u) where
  mul : R → R → R
  one : R
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  expDecay : Nat → R
  expDecay_zero : expDecay 0 = one
  expDecay_add : ∀ a b, mul (expDecay a) (expDecay b) = expDecay (a + b)

/-- A character-mode sequence `f : Nat → R` represents `∑_n d_n f(n) χ_n`
    (storing the reduced coefficient `f(n) = c_n / d_n` so translated character convolution
    `χ_n * χ_m = (δ_{nm}/d_n) χ_n` acts pointwise by multiplication:
    `(∑ d_n a_n χ_n) * (∑ d_m b_m χ_m) = ∑ d_n (a_n b_n) χ_n`). -/
def modeConv {R : Type u} (M : ExpModel R) (a b : Nat → R) : Nat → R :=
  fun n => M.mul (a n) (b n)

/-- Reduced heat-kernel mode coefficient `a_t(n) = e^{-t c_n}` (so `K_t = ∑_n d_n a_t(n) χ_n`). -/
def heatMode {R : Type u} (M : ExpModel R) (t : Nat) : Nat → R :=
  fun n => M.expDecay (t * casimir4 n)

/-- Modewise Heat-Kernel Semigroup & Two-Face Migdal Merge Theorem:
    `K_s * K_t = K_{s + t}` at every irreducible label `n : Nat`. -/
theorem heatMode_semigroup {R : Type u} (M : ExpModel R) (s t n : Nat) :
    modeConv M (heatMode M s) (heatMode M t) n = heatMode M (s + t) n := by
  unfold modeConv heatMode
  rw [M.expDecay_add, ← Nat.add_mul]

/-- Exact Simple-Loop Wilson Expectation Normalization at trivial representation `n = 0`:
    `E[W_0(C)] = heatMode M t 0 = 1`. -/
theorem wilson_trivial_normalization {R : Type u} (M : ExpModel R) (t : Nat) :
    heatMode M t 0 = M.one := by
  unfold heatMode casimir4
  simp only [Nat.zero_mul, Nat.mul_zero, M.expDecay_zero]

/-- Binary face-elimination schedule tree over a face index type `F`. -/
inductive ElimSchedule (F : Type) where
  | leaf : F → ElimSchedule F
  | merge : ElimSchedule F → ElimSchedule F → ElimSchedule F

def ElimSchedule.leaves {F : Type} : ElimSchedule F → List F
  | leaf f => [f]
  | merge l r => l.leaves ++ r.leaves

def listArea {F : Type} (area : F → Nat) : List F → Nat
  | [] => 0
  | f :: fs => area f + listArea area fs

theorem listArea_append {F : Type} (area : F → Nat) (xs ys : List F) :
    listArea area (xs ++ ys) = listArea area xs + listArea area ys := by
  induction xs with
  | nil => simp [listArea]
  | cons x xs ih => simp [listArea, ih]; omega

/-- Recursive Migdal binary-schedule evaluator (leaf = `K_{t_f}`, merge = convolution `*`). -/
def evalScheduleMode {F : Type} {R : Type u} (M : ExpModel R) (area : F → Nat) :
    ElimSchedule F → Nat → R
  | .leaf f => heatMode M (area f)
  | .merge l r => modeConv M (evalScheduleMode M area l) (evalScheduleMode M area r)

/-- Exact Schedule Evaluation Theorem:
    Every binary elimination schedule `S` evaluates identically to `K_{∑_{f ∈ leaves S} t_f}`
    at every irreducible label `n : Nat`. -/
theorem evalScheduleMode_eq_heatMode {F : Type} {R : Type u} (M : ExpModel R)
    (area : F → Nat) (S : ElimSchedule F) (n : Nat) :
    evalScheduleMode M area S n = heatMode M (listArea area S.leaves) n := by
  induction S with
  | leaf f =>
    simp only [evalScheduleMode, ElimSchedule.leaves, listArea, Nat.add_zero]
  | merge l r ihl ihr =>
    simp only [evalScheduleMode, ElimSchedule.leaves, listArea_append]
    unfold modeConv
    rw [ihl, ihr]
    exact heatMode_semigroup M (listArea area l.leaves) (listArea area r.leaves) n

/-- List permutation relation (inductive transitive closure of adjacent swaps). -/
inductive ListPerm {α : Type} : List α → List α → Prop where
  | nil : ListPerm [] []
  | cons (x : α) {l₁ l₂ : List α} : ListPerm l₁ l₂ → ListPerm (x :: l₁) (x :: l₂)
  | swap (x y : α) (l : List α) : ListPerm (y :: x :: l) (x :: y :: l)
  | trans {l₁ l₂ l₃ : List α} : ListPerm l₁ l₂ → ListPerm l₂ l₃ → ListPerm l₁ l₃

theorem listArea_of_perm {F : Type} (area : F → Nat) {l₁ l₂ : List F}
    (hp : ListPerm l₁ l₂) : listArea area l₁ = listArea area l₂ := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [listArea, ih]
  | swap x y l => simp [listArea]; omega
  | trans _ _ ih1 ih2 => exact Eq.trans ih1 ih2

/-- Schedule Independence Theorem:
    Any two binary elimination schedules whose leaf lists are permutations of each other
    produce the exact same amplitude at every irreducible representation label `n`. -/
theorem schedule_amplitude_invariant {F : Type} {R : Type u} (M : ExpModel R)
    (area : F → Nat) (S₁ S₂ : ElimSchedule F)
    (hp : ListPerm S₁.leaves S₂.leaves) (n : Nat) :
    evalScheduleMode M area S₁ n = evalScheduleMode M area S₂ n := by
  rw [evalScheduleMode_eq_heatMode, evalScheduleMode_eq_heatMode, listArea_of_perm area hp]

/-- Constructive Schedule Existence for any nonempty elimination order `f :: fs`. -/
def scheduleOfNonempty {F : Type} (f : F) : List F → ElimSchedule F
  | [] => .leaf f
  | g :: gs => .merge (.leaf f) (scheduleOfNonempty g gs)

theorem scheduleOfNonempty_leaves {F : Type} (f : F) (fs : List F) :
    (scheduleOfNonempty f fs).leaves = f :: fs := by
  induction fs generalizing f with
  | nil => rfl
  | cons g gs ih =>
    simp only [scheduleOfNonempty, ElimSchedule.leaves, ih]
    rfl

theorem scheduleOfNonempty_eval {F : Type} {R : Type u} (M : ExpModel R)
    (area : F → Nat) (f : F) (fs : List F) (n : Nat) :
    evalScheduleMode M area (scheduleOfNonempty f fs) n =
      heatMode M (listArea area (f :: fs)) n := by
  rw [evalScheduleMode_eq_heatMode, scheduleOfNonempty_leaves]

end Exact2DSU2YM
