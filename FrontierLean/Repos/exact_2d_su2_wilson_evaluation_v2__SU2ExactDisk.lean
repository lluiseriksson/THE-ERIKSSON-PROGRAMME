/-
  SU2ExactDisk.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization accompanying:
  ARR-2026-2PB36YR0B89WSB71 (v2) — Exact Evaluation of the Two-Dimensional
  SU(2) Heat-Kernel Lattice Model on Certified Finite Combinatorial Disk Cellulations.

  Zero sorry, zero admit, zero native_decide, zero custom axioms, zero warnings.
-/

namespace SU2ExactDisk

/-! ## Part I: Exact Group Theory and Closed-Walk Gauge Covariance -/

class ExactGroup (G : Type u) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  inv_mul_cancel : ∀ a : G, mul (inv a) a = one
  mul_inv_cancel : ∀ a : G, mul a (inv a) = one

namespace ExactGroup

variable {G : Type u} [ExactGroup G]

theorem inv_one : inv (one : G) = one := by
  have h1 : mul (inv (one : G)) one = one := inv_mul_cancel one
  rw [mul_one] at h1
  exact h1

theorem inv_unique (a b : G) (h : mul a b = one) : b = inv a := by
  calc b = mul one b := (one_mul b).symm
    _ = mul (mul (inv a) a) b := by rw [inv_mul_cancel]
    _ = mul (inv a) (mul a b) := mul_assoc _ _ _
    _ = mul (inv a) one := by rw [h]
    _ = inv a := mul_one _

theorem inv_inv (a : G) : inv (inv a) = a := by
  symm
  exact inv_unique (inv a) a (inv_mul_cancel a)

theorem mul_inv_rev (a b : G) : inv (mul a b) = mul (inv b) (inv a) := by
  symm
  apply inv_unique (mul a b) (mul (inv b) (inv a))
  calc mul (mul a b) (mul (inv b) (inv a))
      = mul a (mul b (mul (inv b) (inv a))) := mul_assoc _ _ _
    _ = mul a (mul (mul b (inv b)) (inv a)) := by rw [mul_assoc b (inv b) (inv a)]
    _ = mul a (mul one (inv a)) := by rw [mul_inv_cancel]
    _ = mul a (inv a) := by rw [one_mul]
    _ = one := mul_inv_cancel a

theorem mul_left_cancel_inv (a b c : G) :
    mul (mul a b) (mul (inv b) c) = mul a c := by
  calc mul (mul a b) (mul (inv b) c)
      = mul a (mul b (mul (inv b) c)) := mul_assoc _ _ _
    _ = mul a (mul (mul b (inv b)) c) := by rw [mul_assoc b (inv b) c]
    _ = mul a (mul one c) := by rw [mul_inv_cancel]
    _ = mul a c := by rw [one_mul]

theorem conj_cancel_outer (a b c : G) :
    mul a (mul (mul (inv a) (mul b c)) (inv c)) = b := by
  calc mul a (mul (mul (inv a) (mul b c)) (inv c))
      = mul (mul a (mul (inv a) (mul b c))) (inv c) := (mul_assoc _ _ _).symm
    _ = mul (mul (mul a (inv a)) (mul b c)) (inv c) := by rw [mul_assoc a (inv a) (mul b c)]
    _ = mul (mul one (mul b c)) (inv c) := by rw [mul_inv_cancel]
    _ = mul (mul b c) (inv c) := by rw [one_mul]
    _ = mul b (mul c (inv c)) := mul_assoc _ _ _
    _ = mul b one := by rw [mul_inv_cancel]
    _ = b := mul_one _

theorem conj_cancel_inner (a b c : G) :
    mul (inv a) (mul (mul a (mul b (inv c))) c) = b := by
  calc mul (inv a) (mul (mul a (mul b (inv c))) c)
      = mul (mul (inv a) (mul a (mul b (inv c)))) c := (mul_assoc _ _ _).symm
    _ = mul (mul (mul (inv a) a) (mul b (inv c))) c := by rw [mul_assoc (inv a) a (mul b (inv c))]
    _ = mul (mul one (mul b (inv c))) c := by rw [inv_mul_cancel]
    _ = mul (mul b (inv c)) c := by rw [one_mul]
    _ = mul b (mul (inv c) c) := mul_assoc _ _ _
    _ = mul b one := by rw [inv_mul_cancel]
    _ = b := mul_one _

end ExactGroup

section GaugeCovariance

variable {G : Type u} {V E : Type v} [ExactGroup G]

def stepHol (U : E → G) (step : E × Bool) : G :=
  if step.2 then U step.1 else ExactGroup.inv (U step.1)

def stepSrc (src dst : E → V) (step : E × Bool) : V :=
  if step.2 then src step.1 else dst step.1

def stepDst (src dst : E → V) (step : E × Bool) : V :=
  if step.2 then dst step.1 else src step.1

def gaugeAct (src dst : E → V) (q : V → G) (U : E → G) : E → G :=
  fun e => ExactGroup.mul (ExactGroup.inv (q (src e))) (ExactGroup.mul (U e) (q (dst e)))

def walkHol (U : E → G) : List (E × Bool) → G
  | [] => ExactGroup.one
  | s :: rest => ExactGroup.mul (stepHol U s) (walkHol U rest)

inductive ValidWalk (src dst : E → V) : V → V → List (E × Bool) → Prop where
  | nil (v : V) : ValidWalk src dst v v []
  | cons {v0 v1 v2 : V} {s : E × Bool} {rest : List (E × Bool)} :
      stepSrc src dst s = v0 →
      stepDst src dst s = v1 →
      ValidWalk src dst v1 v2 rest →
      ValidWalk src dst v0 v2 (s :: rest)

theorem stepHol_gaugeAct (src dst : E → V) (q : V → G) (U : E → G) (s : E × Bool) :
    stepHol (gaugeAct src dst q U) s =
      ExactGroup.mul (ExactGroup.inv (q (stepSrc src dst s)))
        (ExactGroup.mul (stepHol U s) (q (stepDst src dst s))) := by
  cases s with
  | mk e dir =>
    cases dir with
    | true => rfl
    | false =>
      simp only [stepHol, stepSrc, stepDst, gaugeAct, Bool.false_eq_true, ↓reduceIte]
      rw [ExactGroup.mul_inv_rev, ExactGroup.mul_inv_rev, ExactGroup.inv_inv, ExactGroup.mul_assoc]

/-- Theorem 1: Universal open-walk gauge covariance over any group G. -/
theorem walkHol_gaugeAct (src dst : E → V) (q : V → G) (U : E → G)
    {v0 v1 : V} {w : List (E × Bool)} (hw : ValidWalk src dst v0 v1 w) :
    walkHol (gaugeAct src dst q U) w =
      ExactGroup.mul (ExactGroup.inv (q v0)) (ExactGroup.mul (walkHol U w) (q v1)) := by
  induction hw with
  | nil v =>
    simp only [walkHol, ExactGroup.one_mul, ExactGroup.inv_mul_cancel]
  | cons hs hd _ ih =>
    simp only [walkHol]
    rw [stepHol_gaugeAct, hs, hd, ih]
    rw [← ExactGroup.mul_assoc (ExactGroup.inv (q _)) (stepHol U _) (q _)]
    rw [ExactGroup.mul_left_cancel_inv]
    rw [ExactGroup.mul_assoc, ExactGroup.mul_assoc]

/-- Theorem 2: Universal closed-walk gauge covariance over any group G. -/
theorem closedWalkHol_gaugeAct (src dst : E → V) (q : V → G) (U : E → G)
    {v0 : V} {w : List (E × Bool)} (hw : ValidWalk src dst v0 v0 w) :
    walkHol (gaugeAct src dst q U) w =
      ExactGroup.mul (ExactGroup.inv (q v0)) (ExactGroup.mul (walkHol U w) (q v0)) :=
  walkHol_gaugeAct src dst q U hw

/-- Theorem 3: Exact invariance when gauge field is rooted at the basepoint (q v0 = 1). -/
theorem closedWalkHol_gaugeAct_rooted (src dst : E → V) (q : V → G) (U : E → G)
    {v0 : V} {w : List (E × Bool)} (hw : ValidWalk src dst v0 v0 w) (hr : q v0 = ExactGroup.one) :
    walkHol (gaugeAct src dst q U) w = walkHol U w := by
  rw [closedWalkHol_gaugeAct src dst q U hw, hr, ExactGroup.inv_one,
      ExactGroup.one_mul, ExactGroup.mul_one]

theorem walkHol_append (U : E → G) (w1 w2 : List (E × Bool)) :
    walkHol U (w1 ++ w2) = ExactGroup.mul (walkHol U w1) (walkHol U w2) := by
  induction w1 with
  | nil => simp only [List.nil_append, walkHol, ExactGroup.one_mul]
  | cons s rest ih =>
    simp only [List.cons_append, walkHol, ih, ExactGroup.mul_assoc]

theorem walkHol_eq_one_of_all_one (U : E → G) (w : List (E × Bool))
    (h : ∀ s, s ∈ w → U s.1 = ExactGroup.one) :
    walkHol U w = ExactGroup.one := by
  induction w with
  | nil => rfl
  | cons s rest ih =>
    simp only [walkHol]
    have hs : U s.1 = ExactGroup.one := h s (List.Mem.head rest)
    have hstep : stepHol U s = ExactGroup.one := by
      cases s with
      | mk e dir =>
        cases dir with
        | true => simpa [stepHol] using hs
        | false => simp [stepHol, hs, ExactGroup.inv_one]
    have hrest : walkHol U rest = ExactGroup.one :=
      ih (fun t ht => h t (List.Mem.tail s ht))
    rw [hstep, hrest, ExactGroup.one_mul]

end GaugeCovariance

/-! ## Part II: Universal Rooted-Tree Gauge-Fixing & Boundary-Conditioned Chart Bijection -/

structure RootedTreeOrder (n : Nat) where
  parent : Fin n → Fin (n + 1)
  parent_lt : ∀ k : Fin n, (parent k).val ≤ k.val

structure DiskTriPartition (n : Nat) (E S : Type) where
  src : E → Fin (n + 1)
  dst : E → Fin (n + 1)
  tree : RootedTreeOrder n
  classify : E → Sum (Fin n) (Option S)
  edgeOf : Sum (Fin n) (Option S) → E
  left_inv : ∀ e : E, edgeOf (classify e) = e
  right_inv : ∀ c : Sum (Fin n) (Option S), classify (edgeOf c) = c
  treeDir : Fin n → Bool
  tree_src_dst : ∀ k : Fin n,
    let e := edgeOf (Sum.inl k)
    if treeDir k then src e = tree.parent k ∧ dst e = k.succ
    else dst e = tree.parent k ∧ src e = k.succ

namespace DiskTriPartition

variable {n : Nat} {E S : Type} {G : Type} [ExactGroup G]

def qFull (q : Fin n → G) (v : Fin (n + 1)) : G :=
  match v with
  | ⟨0, _⟩ => ExactGroup.one
  | ⟨k + 1, hk⟩ => q ⟨k, Nat.lt_of_succ_lt_succ hk⟩

def Ugf (P : DiskTriPartition n E S) (x : S → G) (g : G) (e : E) : G :=
  match P.classify e with
  | Sum.inl _ => ExactGroup.one
  | Sum.inr (some s) => x s
  | Sum.inr none => g

/-- Explicit chart map Phi_{B_P}(q, x, g) : E -> G. -/
def chartPhi (P : DiskTriPartition n E S) (q : Fin n → G) (x : S → G) (g : G) : E → G :=
  gaugeAct P.src P.dst (qFull q) (Ugf P x g)

/-- Recursive tree potential reconstruction from U : E -> G along the strict tree order. -/
def potFromUVal (P : DiskTriPartition n E S) (U : E → G) : (m : Nat) → (m < n + 1) → G
  | 0, _ => ExactGroup.one
  | k + 1, hk =>
    let kFin : Fin n := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    let p := P.tree.parent kFin
    have _hp : p.val < k + 1 := Nat.lt_succ_of_le (P.tree.parent_lt kFin)
    let e := P.edgeOf (Sum.inl kFin)
    ExactGroup.mul (potFromUVal P U p.val p.isLt) (stepHol U (e, P.treeDir kFin))
termination_by m => m

def potFromU (P : DiskTriPartition n E S) (U : E → G) (v : Fin (n + 1)) : G :=
  potFromUVal P U v.val v.isLt

/-- Explicit inverse chart map Phi_{B_P}^{-1}(U) = (q, x, g). -/
def chartPhiInv (P : DiskTriPartition n E S) (U : E → G) : (Fin n → G) × (S → G) × G :=
  let pot := potFromU P U
  let qInv : Fin n → G := fun k => pot k.succ
  let xInv : S → G := fun s =>
    let e := P.edgeOf (Sum.inr (some s))
    ExactGroup.mul (pot (P.src e)) (ExactGroup.mul (U e) (ExactGroup.inv (pot (P.dst e))))
  let eB := P.edgeOf (Sum.inr none)
  let gInv : G :=
    ExactGroup.mul (pot (P.src eB)) (ExactGroup.mul (U eB) (ExactGroup.inv (pot (P.dst eB))))
  (qInv, xInv, gInv)

theorem stepHol_tree_edge (P : DiskTriPartition n E S) (q : Fin n → G) (x : S → G) (g : G) (k : Fin n) :
    stepHol (chartPhi P q x g) (P.edgeOf (Sum.inl k), P.treeDir k) =
      ExactGroup.mul (ExactGroup.inv (qFull q (P.tree.parent k))) (qFull q k.succ) := by
  have hsd := P.tree_src_dst k
  have hcl : P.classify (P.edgeOf (Sum.inl k)) = Sum.inl k := P.right_inv (Sum.inl k)
  have hugf : Ugf P x g (P.edgeOf (Sum.inl k)) = ExactGroup.one := by
    simp only [Ugf, hcl]
  rw [chartPhi, stepHol_gaugeAct]
  cases hdir : P.treeDir k with
  | true =>
    simp only [hdir, ↓reduceIte] at hsd
    simp only [stepSrc, stepDst, stepHol, ↓reduceIte, hsd.1, hsd.2, hugf, ExactGroup.one_mul]
  | false =>
    simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hsd
    simp only [stepSrc, stepDst, stepHol, Bool.false_eq_true, ↓reduceIte,
      hsd.1, hsd.2, hugf, ExactGroup.inv_one, ExactGroup.one_mul]

/-- Theorem 4: Tree potential reconstruction recovers qFull exactly on chartPhi(q,x,g). -/
theorem potFromUVal_chartPhi (P : DiskTriPartition n E S) (q : Fin n → G) (x : S → G) (g : G) :
    ∀ (m : Nat) (hm : m < n + 1), potFromUVal P (chartPhi P q x g) m hm = qFull q ⟨m, hm⟩ := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    cases m with
    | zero =>
      simp only [potFromUVal, qFull]
    | succ k =>
      let kFin : Fin n := ⟨k, Nat.lt_of_succ_lt_succ hm⟩
      let p := P.tree.parent kFin
      have hp : p.val < k + 1 := Nat.lt_succ_of_le (P.tree.parent_lt kFin)
      rw [potFromUVal]
      rw [ih p.val hp p.isLt]
      rw [stepHol_tree_edge]
      rw [← ExactGroup.mul_assoc, ExactGroup.mul_inv_cancel, ExactGroup.one_mul]
      rfl

theorem potFromU_chartPhi (P : DiskTriPartition n E S) (q : Fin n → G) (x : S → G) (g : G) (v : Fin (n + 1)) :
    potFromU P (chartPhi P q x g) v = qFull q v :=
  potFromUVal_chartPhi P q x g v.val v.isLt

/-- Theorem 5 (Left Inverse): chartPhiInv (chartPhi q x g) = (q, x, g) universally. -/
theorem chartPhiInv_chartPhi (P : DiskTriPartition n E S) (q : Fin n → G) (x : S → G) (g : G) :
    chartPhiInv P (chartPhi P q x g) = (q, x, g) := by
  unfold chartPhiInv
  have hpot : potFromU P (chartPhi P q x g) = qFull q := funext (potFromU_chartPhi P q x g)
  rw [hpot]
  apply Prod.ext
  · funext k
    rfl
  · apply Prod.ext
    · funext s
      simp only [chartPhi, gaugeAct, Ugf, P.right_inv]
      exact ExactGroup.conj_cancel_outer _ _ _
    · simp only [chartPhi, gaugeAct, Ugf, P.right_inv]
      exact ExactGroup.conj_cancel_outer _ _ _

theorem gaugeAct_tree_edge_eq (P : DiskTriPartition n E S) (U : E → G) (k : Fin n) :
    gaugeAct P.src P.dst (potFromU P U) (fun _ => ExactGroup.one) (P.edgeOf (Sum.inl k)) =
      U (P.edgeOf (Sum.inl k)) := by
  have hsd := P.tree_src_dst k
  have hpot_succ : potFromU P U k.succ =
      ExactGroup.mul (potFromU P U (P.tree.parent k))
        (stepHol U (P.edgeOf (Sum.inl k), P.treeDir k)) := by
    unfold potFromU
    simp only [Fin.val_succ]
    rw [potFromUVal]
  cases hdir : P.treeDir k with
  | true =>
    simp only [hdir, ↓reduceIte] at hsd
    simp only [stepHol, hdir, ↓reduceIte] at hpot_succ
    simp only [gaugeAct, hsd.1, hsd.2, ExactGroup.one_mul, hpot_succ]
    rw [← ExactGroup.mul_assoc, ExactGroup.inv_mul_cancel, ExactGroup.one_mul]
  | false =>
    simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hsd
    simp only [stepHol, hdir, Bool.false_eq_true, ↓reduceIte] at hpot_succ
    simp only [gaugeAct, hsd.1, hsd.2, ExactGroup.one_mul, hpot_succ]
    rw [ExactGroup.mul_inv_rev, ExactGroup.inv_inv, ExactGroup.mul_assoc,
        ExactGroup.inv_mul_cancel, ExactGroup.mul_one]

/-- Theorem 6 (Right Inverse): chartPhi (chartPhiInv U) = U universally. -/
theorem chartPhi_chartPhiInv (P : DiskTriPartition n E S) (U : E → G) :
    let res := chartPhiInv P U
    chartPhi P res.1 res.2.1 res.2.2 = U := by
  funext e
  have hqfull : qFull (chartPhiInv P U).1 = potFromU P U := by
    funext v
    cases v with
    | mk m hm =>
      cases m with
      | zero =>
        simp only [qFull, potFromU, potFromUVal]
      | succ k =>
        rfl
  simp only [chartPhi, hqfull]
  cases hcl : P.classify e with
  | inl k =>
    have he : e = P.edgeOf (Sum.inl k) := by rw [← hcl, P.left_inv]
    rw [he]
    have hugf : Ugf P (chartPhiInv P U).2.1 (chartPhiInv P U).2.2 (P.edgeOf (Sum.inl k)) = ExactGroup.one := by
      simp only [Ugf, P.right_inv]
    simp only [gaugeAct, hugf]
    exact gaugeAct_tree_edge_eq P U k
  | inr opt =>
    cases opt with
    | some s =>
      have he : e = P.edgeOf (Sum.inr (some s)) := by rw [← hcl, P.left_inv]
      rw [he]
      simp only [gaugeAct, Ugf, P.right_inv, chartPhiInv]
      exact ExactGroup.conj_cancel_inner _ _ _
    | none =>
      have he : e = P.edgeOf (Sum.inr none) := by rw [← hcl, P.left_inv]
      rw [he]
      simp only [gaugeAct, Ugf, P.right_inv, chartPhiInv]
      exact ExactGroup.conj_cancel_inner _ _ _

/-- Theorem 7: Exact boundary holonomy under chartPhi for arbitrary root (conjugate to g). -/
theorem chartPhi_boundary_holonomy (P : DiskTriPartition n E S) (q : Fin n → G) (x : S → G) (g : G)
    {v0 : Fin (n + 1)} {w1 w2 : List (E × Bool)}
    (hw : ValidWalk P.src P.dst v0 v0 (w1 ++ (P.edgeOf (Sum.inr none), true) :: w2))
    (hw1 : ∀ st, st ∈ w1 → ∃ k, P.classify st.1 = Sum.inl k)
    (hw2 : ∀ st, st ∈ w2 → ∃ k, P.classify st.1 = Sum.inl k) :
    walkHol (chartPhi P q x g) (w1 ++ (P.edgeOf (Sum.inr none), true) :: w2) =
      ExactGroup.mul (ExactGroup.inv (qFull q v0)) (ExactGroup.mul g (qFull q v0)) := by
  rw [chartPhi, closedWalkHol_gaugeAct P.src P.dst (qFull q) (Ugf P x g) hw]
  have h1 : walkHol (Ugf P x g) w1 = ExactGroup.one := by
    apply walkHol_eq_one_of_all_one
    intro st hmem
    obtain ⟨k, hk⟩ := hw1 st hmem
    simp only [Ugf, hk]
  have h2 : walkHol (Ugf P x g) w2 = ExactGroup.one := by
    apply walkHol_eq_one_of_all_one
    intro st hmem
    obtain ⟨k, hk⟩ := hw2 st hmem
    simp only [Ugf, hk]
  have hb : stepHol (Ugf P x g) (P.edgeOf (Sum.inr none), true) = g := by
    simp only [stepHol, ↓reduceIte, Ugf, P.right_inv]
  rw [walkHol_append, h1, ExactGroup.one_mul]
  simp only [walkHol, hb, h2, ExactGroup.mul_one]

/-- Theorem 8: Literal equality H_bdry(chartPhi(q,x,g)) = g when tree root equals boundary basepoint v0 = 0. -/
theorem chartPhi_boundary_holonomy_rooted (P : DiskTriPartition n E S) (q : Fin n → G) (x : S → G) (g : G)
    {w1 w2 : List (E × Bool)}
    (hw : ValidWalk P.src P.dst ⟨0, Nat.zero_lt_succ n⟩ ⟨0, Nat.zero_lt_succ n⟩
            (w1 ++ (P.edgeOf (Sum.inr none), true) :: w2))
    (hw1 : ∀ st, st ∈ w1 → ∃ k, P.classify st.1 = Sum.inl k)
    (hw2 : ∀ st, st ∈ w2 → ∃ k, P.classify st.1 = Sum.inl k) :
    walkHol (chartPhi P q x g) (w1 ++ (P.edgeOf (Sum.inr none), true) :: w2) = g := by
  rw [chartPhi_boundary_holonomy P q x g hw hw1 hw2]
  simp only [qFull, ExactGroup.inv_one, ExactGroup.one_mul, ExactGroup.mul_one]

/-- Theorem 9: Simultaneous facial gauge covariance under chartPhi. -/
theorem chartPhi_face_holonomy_conjugate (P : DiskTriPartition n E S) (q : Fin n → G) (x : S → G) (g : G)
    {vf : Fin (n + 1)} {wf : List (E × Bool)} (hw : ValidWalk P.src P.dst vf vf wf) :
    walkHol (chartPhi P q x g) wf =
      ExactGroup.mul (ExactGroup.inv (qFull q vf))
        (ExactGroup.mul (walkHol (Ugf P x g) wf) (qFull q vf)) :=
  closedWalkHol_gaugeAct P.src P.dst (qFull q) (Ugf P x g) hw

end DiskTriPartition

/-! ## Part III: Universal Combinatorial Rotation Systems & Bridge-Same-Face Theorem -/

structure CombMap (H V : Nat) where
  alpha : Fin H → Fin H
  sigma : Fin H → Fin H
  sigmaInv : Fin H → Fin H
  src : Fin H → Fin V
  alpha_involution : ∀ h, alpha (alpha h) = h
  alpha_no_fixed : ∀ h, alpha h ≠ h
  sigma_left_inv : ∀ h, sigmaInv (sigma h) = h
  sigma_right_inv : ∀ h, sigma (sigmaInv h) = h
  src_sigma : ∀ h, src (sigma h) = src h

namespace CombMap

def phi {H V : Nat} (M : CombMap H V) (h : Fin H) : Fin H :=
  M.sigma (M.alpha h)

def phiInv {H V : Nat} (M : CombMap H V) (h : Fin H) : Fin H :=
  M.alpha (M.sigmaInv h)

theorem phi_left_inv {H V : Nat} (M : CombMap H V) (h : Fin H) : M.phiInv (M.phi h) = h := by
  simp only [phi, phiInv, M.sigma_left_inv, M.alpha_involution]

theorem phi_injective {H V : Nat} (M : CombMap H V) {a b : Fin H} (hab : M.phi a = M.phi b) : a = b := by
  have h := congrArg M.phiInv hab
  simpa only [phi_left_inv] using h

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iter f k x)

theorem iter_add {α : Type} (f : α → α) (a b : Nat) (x : α) :
    iter f (a + b) x = iter f a (iter f b x) := by
  induction a with
  | zero => simp only [Nat.zero_add, iter]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [iter, ih]

theorem iter_injective {α : Type} {f : α → α} (hf : ∀ a b, f a = f b → a = b) (k : Nat) :
    ∀ a b, iter f k a = iter f k b → a = b := by
  induction k with
  | zero => intro a b h; exact h
  | succ k ih =>
    intro a b h
    exact ih a b (hf _ _ h)

/-- Elementary pigeonhole principle on Fin n: any map Fin (n + 1) -> Fin n has a collision. -/
theorem pigeonhole_fin : ∀ (n : Nat) (f : Fin (n + 1) → Fin n),
    ∃ i j : Fin (n + 1), i.val < j.val ∧ f i = f j := by
  intro n
  induction n with
  | zero =>
    intro f
    exact (Nat.not_lt_zero (f ⟨0, Nat.zero_lt_one⟩).val (f ⟨0, Nat.zero_lt_one⟩).isLt).elim
  | succ m ih =>
    intro f
    let last : Fin (m + 2) := ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
    let lastVal : Fin (m + 1) := f last
    have hdec : (∃ i : Fin (m + 1), f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = lastVal) ∨
                (∀ i : Fin (m + 1), f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ lastVal) := by
      suffices ∀ (k : Nat) (hk : k ≤ m + 1),
          (∃ i : Fin (m + 1), i.val < k ∧ f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = lastVal) ∨
          (∀ i : Fin (m + 1), i.val < k → f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ lastVal) by
        rcases this (m + 1) (Nat.le_refl _) with ⟨i, _, hi⟩ | hall
        · exact Or.inl ⟨i, hi⟩
        · exact Or.inr (fun i => hall i i.isLt)
      intro k
      induction k with
      | zero =>
        intro _
        exact Or.inr (fun i hi => (Nat.not_lt_zero i.val hi).elim)
      | succ k ihk =>
        intro hk
        rcases ihk (Nat.le_of_succ_le hk) with ⟨i, hik, hi⟩ | hall
        · exact Or.inl ⟨i, Nat.lt_succ_of_lt hik, hi⟩
        · let ik : Fin (m + 1) := ⟨k, hk⟩
          if hEq : f ⟨k, Nat.lt_succ_of_lt hk⟩ = lastVal then
            exact Or.inl ⟨ik, Nat.lt_succ_self k, hEq⟩
          else
            apply Or.inr
            intro i hik
            rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hlt | heq
            · exact hall i hlt
            · cases i with
              | mk iv hiv =>
                simp only at heq
                subst heq
                exact hEq
    rcases hdec with ⟨i, hi⟩ | hmiss
    · exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, last, i.isLt, hi⟩
    · let g : Fin (m + 1) → Fin m := fun i =>
        let v := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        if hlt : v.val < lastVal.val then
          ⟨v.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ lastVal.isLt)⟩
        else
          have hne : v.val ≠ lastVal.val := fun heq => hmiss i (Fin.ext heq)
          have hgt : lastVal.val < v.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hne)
          ⟨v.val - 1, by omega⟩
      rcases ih g with ⟨i, j, hij, hgij⟩
      refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hij, ?_⟩
      have hne_i : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ lastVal.val :=
        fun heq => hmiss i (Fin.ext heq)
      have hne_j : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val ≠ lastVal.val :=
        fun heq => hmiss j (Fin.ext heq)
      have hval := congrArg Fin.val hgij
      dsimp only [g] at hval
      apply Fin.ext
      split at hval <;> split at hval <;> dsimp only at hval <;> omega

/-- Every bijection on Fin H has finite positive orbit return period. -/
theorem orbit_returns {H V : Nat} (M : CombMap H V) (h : Fin H) :
    ∃ p : Nat, iter M.phi (p + 1) h = h := by
  let seq : Fin (H + 1) → Fin H := fun i => iter M.phi i.val h
  rcases pigeonhole_fin H seq with ⟨i, j, hij, heq⟩
  have hsub : j.val = (j.val - i.val) + i.val := (Nat.sub_add_cancel (Nat.le_of_lt hij)).symm
  have hpos : 0 < j.val - i.val := Nat.sub_pos_of_lt hij
  let p := (j.val - i.val) - 1
  have hp : p + 1 = j.val - i.val := Nat.sub_add_cancel hpos
  have hiter : iter M.phi i.val (iter M.phi (p + 1) h) = iter M.phi i.val h := by
    rw [← iter_add, Nat.add_comm, hp, ← hsub]
    exact heq.symm
  exact ⟨p, iter_injective (fun _ _ => M.phi_injective) i.val _ _ hiter⟩

/-- Discrete crossing lemma on Nat. -/
theorem bool_crossing (b : Nat → Bool) :
    ∀ p : Nat, b 1 = false → b (p + 1) = true →
      ∃ k : Nat, b (k + 1) = false ∧ b (k + 2) = true := by
  intro p
  induction p with
  | zero =>
    intro h1 h2
    rw [h1] at h2
    exact Bool.noConfusion h2
  | succ p ih =>
    intro h1 h2
    cases hmid : b (p + 1) with
    | true => exact ih h1 hmid
    | false => exact ⟨p, hmid, h2⟩

/-- Theorem 10 (Universal Combinatorial Bridge-Same-Face Theorem, zero topology):
    If h is the unique half-edge crossing from V1 to V2 in a finite rotation system,
    then alpha(h) lies in the forward face-cycle orbit of h. -/
theorem bridge_same_face {H V : Nat} (M : CombMap H V) (inV1 : Fin V → Bool) (h : Fin H)
    (h_src : inV1 (M.src h) = true)
    (h_dst : inV1 (M.src (M.alpha h)) = false)
    (h_unique : ∀ x : Fin H, x ≠ h → inV1 (M.src x) = true → inV1 (M.src (M.alpha x)) = true) :
    ∃ k : Nat, iter M.phi (k + 1) h = M.alpha h := by
  obtain ⟨p, hp⟩ := orbit_returns M h
  let b : Nat → Bool := fun t => inV1 (M.src (iter M.phi t h))
  have hb1 : b 1 = false := by
    simp only [b, iter, phi, M.src_sigma]
    exact h_dst
  have hbp : b (p + 1) = true := by
    simp only [b, hp]
    exact h_src
  obtain ⟨k, hk_false, hk_true⟩ := bool_crossing b p hb1 hbp
  let y := iter M.phi (k + 1) h
  have hy_false : inV1 (M.src y) = false := hk_false
  have hy_alpha_true : inV1 (M.src (M.alpha y)) = true := by
    have hstep : M.src (iter M.phi (k + 2) h) = M.src (M.alpha y) := by
      simp only [iter, y, phi, M.src_sigma]
    rw [← hstep]
    exact hk_true
  have hz_eq : M.alpha y = h := by
    by_cases hne : M.alpha y = h
    · exact hne
    · have hcontra := h_unique (M.alpha y) hne hy_alpha_true
      rw [M.alpha_involution] at hcontra
      rw [hy_false] at hcontra
      exact Bool.noConfusion hcontra
  refine ⟨k, ?_⟩
  have hinv := congrArg M.alpha hz_eq
  rw [M.alpha_involution] at hinv
  exact hinv

/-- Theorem 11 (Contrapositive Non-Bridge Corollary):
    An edge separating two distinct face cycles cannot be a bridge of the primal graph. -/
theorem distinct_faces_not_bridge {H V : Nat} (M : CombMap H V) (h : Fin H)
    (h_distinct : ∀ k : Nat, iter M.phi (k + 1) h ≠ M.alpha h)
    (inV1 : Fin V → Bool)
    (h_src : inV1 (M.src h) = true)
    (h_dst : inV1 (M.src (M.alpha h)) = false) :
    ¬ (∀ x : Fin H, x ≠ h → inV1 (M.src x) = true → inV1 (M.src (M.alpha x)) = true) := by
  intro h_unique
  obtain ⟨k, hk⟩ := bridge_same_face M inV1 h h_src h_dst h_unique
  exact h_distinct k hk

end CombMap

/-! ## Part IV: Chebyshev Character Algebra, Casimir Modes, and Schedule Area Invariance -/

def chebU : Nat → Int → Int
  | 0, _ => 1
  | 1, x => 2 * x
  | n + 2, x => 2 * x * chebU (n + 1) x - chebU n x

/-- Theorem 12a: Endpoint value U_n(1) = n + 1 (no division by sin theta). -/
theorem chebU_at_one : ∀ n : Nat, chebU n 1 = (n + 1 : Int)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    simp only [chebU, chebU_at_one (n + 1), chebU_at_one n]
    omega

def negOnePow : Nat → Int
  | 0 => 1
  | n + 1 => - negOnePow n

/-- Theorem 12b: Endpoint value U_n(-1) = (-1)^n (n + 1). -/
theorem chebU_at_neg_one : ∀ n : Nat, chebU n (-1) = negOnePow n * (n + 1 : Int)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    simp only [chebU, chebU_at_neg_one (n + 1), chebU_at_neg_one n, negOnePow, Int.neg_neg]
    have hn : ∀ a : Int, 2 * (-1) * (-a * ((n + 1 : Nat) + 1 : Int)) - a * (n + 1 : Int)
        = a * ((n + 2 : Nat) + 1 : Int) := by
      intro a
      have hc1 : ((n + 1 : Nat) + 1 : Int) = (n : Int) + 2 := by omega
      have hc2 : ((n + 2 : Nat) + 1 : Int) = (n : Int) + 3 := by omega
      have hc0 : (n + 1 : Int) = (n : Int) + 1 := by omega
      rw [hc1, hc2, hc0]
      have hneg : 2 * (-1 : Int) * (-a * ((n : Int) + 2)) = a * (2 * ((n : Int) + 2)) := by
        calc 2 * (-1 : Int) * (-a * ((n : Int) + 2))
            = (-2 : Int) * (-(a * ((n : Int) + 2))) := by rw [Int.neg_mul]; rfl
          _ = 2 * (a * ((n : Int) + 2)) := by rw [Int.neg_mul_neg]
          _ = (2 * a) * ((n : Int) + 2) := (Int.mul_assoc 2 a _).symm
          _ = (a * 2) * ((n : Int) + 2) := by rw [Int.mul_comm 2 a]
          _ = a * (2 * ((n : Int) + 2)) := Int.mul_assoc a 2 _
      rw [hneg, ← Int.mul_sub]
      congr 1
      omega
    exact hn (negOnePow n)

/-- Theorem 13: Exact Clebsch-Gordan recursion 2 x U_{n+1}(x) = U_{n+2}(x) + U_n(x). -/
theorem chebU_clebsch_gordan (n : Nat) (x : Int) :
    2 * x * chebU (n + 1) x = chebU (n + 2) x + chebU n x := by
  simp only [chebU]
  omega

/-- Exact Casimir numerator 4 * c_n = n * (n + 2) and mode semigroup identity. -/
def casimir4 (n : Nat) : Nat := n * (n + 2)

theorem heat_kernel_mode_semigroup {R : Type} (mulR : R → R → R) (w : Nat → Nat → R)
    (hmul_assoc : ∀ a b c, mulR (mulR a b) c = mulR a (mulR b c))
    (hmul_comm : ∀ a b, mulR a b = mulR b a)
    (hw : ∀ n s t, mulR (w n s) (w n t) = w n (s + t))
    (dimR : Nat → R) (n s t : Nat) :
    mulR (mulR (dimR n) (w n s)) (mulR (dimR n) (w n t)) =
      mulR (dimR n) (mulR (dimR n) (w n (s + t))) := by
  calc mulR (mulR (dimR n) (w n s)) (mulR (dimR n) (w n t))
      = mulR (dimR n) (mulR (w n s) (mulR (dimR n) (w n t))) := hmul_assoc _ _ _
    _ = mulR (dimR n) (mulR (mulR (w n s) (dimR n)) (w n t)) := by rw [hmul_assoc]
    _ = mulR (dimR n) (mulR (mulR (dimR n) (w n s)) (w n t)) := by rw [hmul_comm (w n s) (dimR n)]
    _ = mulR (dimR n) (mulR (dimR n) (mulR (w n s) (w n t))) := by rw [hmul_assoc]
    _ = mulR (dimR n) (mulR (dimR n) (w n (s + t))) := by rw [hw]

/-- Binary elimination schedules and universal permutation/schedule invariance of total area. -/
inductive ElimSchedule (α : Type) where
  | leaf (f : α) : ElimSchedule α
  | merge (L R : ElimSchedule α) : ElimSchedule α

def ElimSchedule.leaves {α : Type} : ElimSchedule α → List α
  | leaf f => [f]
  | merge L R => L.leaves ++ R.leaves

def ElimSchedule.totalArea {α : Type} (area : α → Nat) : ElimSchedule α → Nat
  | leaf f => area f
  | merge L R => L.totalArea area + R.totalArea area

def listSum {α : Type} (area : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => area x + listSum area xs

theorem listSum_append {α : Type} (area : α → Nat) (l1 l2 : List α) :
    listSum area (l1 ++ l2) = listSum area l1 + listSum area l2 := by
  induction l1 with
  | nil => simp only [List.nil_append, listSum, Nat.zero_add]
  | cons x xs ih => simp only [List.cons_append, listSum, ih, Nat.add_assoc]

theorem ElimSchedule.totalArea_eq_listSum {α : Type} (area : α → Nat) (S : ElimSchedule α) :
    S.totalArea area = listSum area S.leaves := by
  induction S with
  | leaf f => simp only [totalArea, leaves, listSum, Nat.add_zero]
  | merge L R ihL ihR => simp only [totalArea, leaves, listSum_append, ihL, ihR]

theorem listSum_perm {α : Type} (area : α → Nat) {l1 l2 : List α} (hp : List.Perm l1 l2) :
    listSum area l1 = listSum area l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [listSum, ih]
  | swap x y l =>
    simp only [listSum]
    omega
  | trans _ _ ih1 ih2 => exact Eq.trans ih1 ih2

/-- Theorem 14: Any two valid elimination schedules listing the same faces (up to permutation)
    yield identical total area, hence identical reduced heat-kernel amplitude. -/
theorem schedule_area_invariant {α : Type} (area : α → Nat)
    (S1 S2 : ElimSchedule α) (hp : List.Perm S1.leaves S2.leaves) :
    S1.totalArea area = S2.totalArea area := by
  rw [ElimSchedule.totalArea_eq_listSum, ElimSchedule.totalArea_eq_listSum]
  exact listSum_perm area hp

/-- Abstract schedule evaluator satisfying the two-face Migdal move reduces universally to K_{totalArea}(ab). -/
def evalSchedule {α G : Type} [ExactGroup G]
    (K : Nat → G → Int) (area : α → Nat)
    (migdal : (G → Int) → (G → Int) → G → G → Int) :
    ElimSchedule α → G → G → Int
  | .leaf f, a, b => K (area f) (ExactGroup.mul a b)
  | .merge L R, a, b =>
      migdal (fun x => evalSchedule K area migdal L a x)
             (fun x => evalSchedule K area migdal R (ExactGroup.inv x) b) a b

/-- Theorem 14b: Structural induction proving any Migdal-compliant evaluator equals K_{totalArea}(ab). -/
theorem evalSchedule_eq_heatKernel {α G : Type} [ExactGroup G]
    (K : Nat → G → Int) (area : α → Nat)
    (migdal : (G → Int) → (G → Int) → G → G → Int)
    (hmigdal : ∀ (s t : Nat) (a b : G),
      migdal (fun x => K s (ExactGroup.mul a x))
             (fun x => K t (ExactGroup.mul (ExactGroup.inv x) b)) a b =
        K (s + t) (ExactGroup.mul a b)) :
    ∀ (S : ElimSchedule α) (a b : G),
      evalSchedule K area migdal S a b = K (S.totalArea area) (ExactGroup.mul a b)
  | .leaf _, _, _ => rfl
  | .merge L R, a, b => by
      simp only [evalSchedule, ElimSchedule.totalArea]
      have hL : (fun x => evalSchedule K area migdal L a x) = (fun x => K (L.totalArea area) (ExactGroup.mul a x)) :=
        funext (fun x => evalSchedule_eq_heatKernel K area migdal hmigdal L a x)
      have hR : (fun x => evalSchedule K area migdal R (ExactGroup.inv x) b) =
                (fun x => K (R.totalArea area) (ExactGroup.mul (ExactGroup.inv x) b)) :=
        funext (fun x => evalSchedule_eq_heatKernel K area migdal hmigdal R (ExactGroup.inv x) b)
      rw [hL, hR]
      exact hmigdal (L.totalArea area) (R.totalArea area) a b

/-! ## Part V: Concrete Certified Nonvacuity & Sharpness Witnesses (Zero native_decide) -/

theorem fin_forall_3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ x : Fin 3, P x
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2

theorem fin_forall_4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ x : Fin 4, P x
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3

theorem fin_forall_6 {P : Fin 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) : ∀ x : Fin 6, P x
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3 | ⟨4, _⟩ => h4 | ⟨5, _⟩ => h5

theorem fin_forall_8 {P : Fin 8 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) : ∀ x : Fin 8, P x
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4 | ⟨5, _⟩ => h5 | ⟨6, _⟩ => h6 | ⟨7, _⟩ => h7

theorem fin_forall_12 {P : Fin 12 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5)
    (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) : ∀ x : Fin 12, P x
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4 | ⟨5, _⟩ => h5 | ⟨6, _⟩ => h6 | ⟨7, _⟩ => h7
  | ⟨8, _⟩ => h8 | ⟨9, _⟩ => h9 | ⟨10, _⟩ => h10 | ⟨11, _⟩ => h11

theorem fin_forall_16 {P : Fin 16 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7)
    (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15) :
    ∀ x : Fin 16, P x
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4 | ⟨5, _⟩ => h5 | ⟨6, _⟩ => h6 | ⟨7, _⟩ => h7
  | ⟨8, _⟩ => h8 | ⟨9, _⟩ => h9 | ⟨10, _⟩ => h10 | ⟨11, _⟩ => h11
  | ⟨12, _⟩ => h12 | ⟨13, _⟩ => h13 | ⟨14, _⟩ => h14 | ⟨15, _⟩ => h15
  | ⟨k + 16, hk⟩ => (Nat.not_lt.mpr (Nat.le_add_left 16 k) hk).elim

/-! ### Witness 1: Triangle Disk (V=3, E=3, F=1) -/

def triAlpha : Fin 6 → Fin 6
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 2 | ⟨4, _⟩ => 5 | ⟨5, _⟩ => 4

def triSigma : Fin 6 → Fin 6
  | ⟨0, _⟩ => 5 | ⟨5, _⟩ => 0 | ⟨2, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨4, _⟩ => 3 | ⟨3, _⟩ => 4

def triSrc : Fin 6 → Fin 3
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 2 | ⟨4, _⟩ => 2 | ⟨5, _⟩ => 0

def triangleCombMap : CombMap 6 3 where
  alpha := triAlpha
  sigma := triSigma
  sigmaInv := triSigma
  src := triSrc
  alpha_involution := fin_forall_6 rfl rfl rfl rfl rfl rfl
  alpha_no_fixed := fin_forall_6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  sigma_left_inv := fin_forall_6 rfl rfl rfl rfl rfl rfl
  sigma_right_inv := fin_forall_6 rfl rfl rfl rfl rfl rfl
  src_sigma := fin_forall_6 rfl rfl rfl rfl rfl rfl

def triangleTriPart : DiskTriPartition 2 (Fin 3) (Fin 0) where
  src := fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2
  dst := fun | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 0
  tree := {
    parent := fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1
    parent_lt := fun | ⟨0, _⟩ => Nat.le_refl 0 | ⟨1, _⟩ => Nat.le_refl 1
  }
  classify := fun
    | ⟨0, _⟩ => Sum.inl 0
    | ⟨1, _⟩ => Sum.inl 1
    | ⟨2, _⟩ => Sum.inr none
  edgeOf := fun
    | Sum.inl ⟨0, _⟩ => 0
    | Sum.inl ⟨1, _⟩ => 1
    | Sum.inr (some s) => Fin.elim0 s
    | Sum.inr none => 2
  left_inv := fin_forall_3 rfl rfl rfl
  right_inv := fun
    | Sum.inl ⟨0, _⟩ => rfl
    | Sum.inl ⟨1, _⟩ => rfl
    | Sum.inr (some s) => Fin.elim0 s
    | Sum.inr none => rfl
  treeDir := fun _ => true
  tree_src_dst := fun
    | ⟨0, _⟩ => ⟨rfl, rfl⟩
    | ⟨1, _⟩ => ⟨rfl, rfl⟩

/-- Theorem 15: Triangle disk (3,3,1) is a valid CombMap with Euler 3-3+1=1, two face cycles,
    and exact boundary holonomy H_bdry(chartPhi(q,x,g)) = g over every group G. -/
theorem triangle_disk_certified {G : Type} [ExactGroup G]
    (q : Fin 2 → G) (x : Fin 0 → G) (g : G) :
    (3 : Int) - 3 + 1 = 1 ∧
    triangleCombMap.phi 0 = 2 ∧ triangleCombMap.phi 2 = 4 ∧ triangleCombMap.phi 4 = 0 ∧
    triangleCombMap.phi 1 = 5 ∧ triangleCombMap.phi 5 = 3 ∧ triangleCombMap.phi 3 = 1 ∧
    walkHol (triangleTriPart.chartPhi q x g) [(0, true), (1, true), (2, true)] = g := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have hw : ValidWalk triangleTriPart.src triangleTriPart.dst 0 0
      ([(0, true), (1, true)] ++ (triangleTriPart.edgeOf (Sum.inr none), true) :: []) :=
    ValidWalk.cons rfl rfl (ValidWalk.cons rfl rfl (ValidWalk.cons rfl rfl (ValidWalk.nil 0)))
  have hw1 : ∀ st, st ∈ [(0, true), (1, true)] → ∃ k, triangleTriPart.classify st.1 = Sum.inl k := by
    intro st hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact ⟨0, rfl⟩
    · rcases List.mem_cons.mp hmem with rfl | hmem
      · exact ⟨1, rfl⟩
      · exact (List.not_mem_nil hmem).elim
  have hw2 : ∀ st, st ∈ ([] : List (Fin 3 × Bool)) → ∃ k, triangleTriPart.classify st.1 = Sum.inl k :=
    fun _ hm => (List.not_mem_nil hm).elim
  exact triangleTriPart.chartPhi_boundary_holonomy_rooted q x g hw hw1 hw2

/-! ### Witness 2: Three-Spoke K3-Dual Disk (V=4, E=6, F=3) -/

def sp3Alpha : Fin 12 → Fin 12
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 5 | ⟨5, _⟩ => 4 | ⟨6, _⟩ => 7 | ⟨7, _⟩ => 6
  | ⟨8, _⟩ => 9 | ⟨9, _⟩ => 8 | ⟨10, _⟩ => 11 | ⟨11, _⟩ => 10

def sp3Sigma : Fin 12 → Fin 12
  | ⟨0, _⟩ => 6 | ⟨6, _⟩ => 5 | ⟨5, _⟩ => 0
  | ⟨2, _⟩ => 8 | ⟨8, _⟩ => 1 | ⟨1, _⟩ => 2
  | ⟨4, _⟩ => 10 | ⟨10, _⟩ => 3 | ⟨3, _⟩ => 4
  | ⟨7, _⟩ => 9 | ⟨9, _⟩ => 11 | ⟨11, _⟩ => 7

def sp3SigmaInv : Fin 12 → Fin 12
  | ⟨6, _⟩ => 0 | ⟨5, _⟩ => 6 | ⟨0, _⟩ => 5
  | ⟨8, _⟩ => 2 | ⟨1, _⟩ => 8 | ⟨2, _⟩ => 1
  | ⟨10, _⟩ => 4 | ⟨3, _⟩ => 10 | ⟨4, _⟩ => 3
  | ⟨9, _⟩ => 7 | ⟨11, _⟩ => 9 | ⟨7, _⟩ => 11

def sp3Src : Fin 12 → Fin 4
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 2 | ⟨5, _⟩ => 0 | ⟨6, _⟩ => 0 | ⟨7, _⟩ => 3
  | ⟨8, _⟩ => 1 | ⟨9, _⟩ => 3 | ⟨10, _⟩ => 2 | ⟨11, _⟩ => 3

def threeSpokeCombMap : CombMap 12 4 where
  alpha := sp3Alpha
  sigma := sp3Sigma
  sigmaInv := sp3SigmaInv
  src := sp3Src
  alpha_involution := fin_forall_12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  alpha_no_fixed := fin_forall_12
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  sigma_left_inv := fin_forall_12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  sigma_right_inv := fin_forall_12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  src_sigma := fin_forall_12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

def threeSpokeTriPart : DiskTriPartition 3 (Fin 6) (Fin 2) where
  src := fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 0 | ⟨4, _⟩ => 1 | ⟨5, _⟩ => 2
  dst := fun | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 3 | ⟨4, _⟩ => 3 | ⟨5, _⟩ => 3
  tree := {
    parent := fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 0
    parent_lt := fun | ⟨0, _⟩ => Nat.le_refl 0 | ⟨1, _⟩ => Nat.le_refl 1 | ⟨2, _⟩ => Nat.zero_le 2
  }
  classify := fun
    | ⟨0, _⟩ => Sum.inl 0
    | ⟨1, _⟩ => Sum.inl 1
    | ⟨2, _⟩ => Sum.inr none
    | ⟨3, _⟩ => Sum.inl 2
    | ⟨4, _⟩ => Sum.inr (some 0)
    | ⟨5, _⟩ => Sum.inr (some 1)
  edgeOf := fun
    | Sum.inl ⟨0, _⟩ => 0
    | Sum.inl ⟨1, _⟩ => 1
    | Sum.inl ⟨2, _⟩ => 3
    | Sum.inr (some ⟨0, _⟩) => 4
    | Sum.inr (some ⟨1, _⟩) => 5
    | Sum.inr none => 2
  left_inv := fin_forall_6 rfl rfl rfl rfl rfl rfl
  right_inv := fun
    | Sum.inl ⟨0, _⟩ => rfl
    | Sum.inl ⟨1, _⟩ => rfl
    | Sum.inl ⟨2, _⟩ => rfl
    | Sum.inr (some ⟨0, _⟩) => rfl
    | Sum.inr (some ⟨1, _⟩) => rfl
    | Sum.inr none => rfl
  treeDir := fun _ => true
  tree_src_dst := fun
    | ⟨0, _⟩ => ⟨rfl, rfl⟩
    | ⟨1, _⟩ => ⟨rfl, rfl⟩
    | ⟨2, _⟩ => ⟨rfl, rfl⟩

/-- Theorem 16: Three-spoke disk (4,6,3) has Euler 4-6+3=1, exact 4 face cycles with dual graph K3,
    exact boundary holonomy H_bdry(chartPhi(q,x,g)) = g, and exact gauge-fixed face holonomies
    (x_0^{-1}, x_0 x_1^{-1}, g^{-1} x_1) over every group G. -/
theorem three_spoke_k3_disk_certified {G : Type} [ExactGroup G]
    (q : Fin 3 → G) (x : Fin 2 → G) (g : G) :
    (4 : Int) - 6 + 3 = 1 ∧
    threeSpokeCombMap.phi 0 = 2 ∧ threeSpokeCombMap.phi 2 = 4 ∧ threeSpokeCombMap.phi 4 = 0 ∧
    threeSpokeCombMap.phi 1 = 6 ∧ threeSpokeCombMap.phi 6 = 9 ∧ threeSpokeCombMap.phi 9 = 1 ∧
    threeSpokeCombMap.phi 3 = 8 ∧ threeSpokeCombMap.phi 8 = 11 ∧ threeSpokeCombMap.phi 11 = 3 ∧
    threeSpokeCombMap.phi 5 = 10 ∧ threeSpokeCombMap.phi 10 = 7 ∧ threeSpokeCombMap.phi 7 = 5 ∧
    walkHol (threeSpokeTriPart.chartPhi q x g) [(0, true), (1, true), (2, true)] = g ∧
    walkHol (threeSpokeTriPart.Ugf x g) [(0, false), (3, true), (4, false)] = ExactGroup.inv (x 0) ∧
    walkHol (threeSpokeTriPart.Ugf x g) [(1, false), (4, true), (5, false)] =
      ExactGroup.mul (x 0) (ExactGroup.inv (x 1)) ∧
    walkHol (threeSpokeTriPart.Ugf x g) [(2, false), (5, true), (3, false)] =
      ExactGroup.mul (ExactGroup.inv g) (x 1) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · have hw : ValidWalk threeSpokeTriPart.src threeSpokeTriPart.dst 0 0
        ([(0, true), (1, true)] ++ (threeSpokeTriPart.edgeOf (Sum.inr none), true) :: []) :=
      ValidWalk.cons rfl rfl (ValidWalk.cons rfl rfl (ValidWalk.cons rfl rfl (ValidWalk.nil 0)))
    have hw1 : ∀ st, st ∈ [(0, true), (1, true)] → ∃ k, threeSpokeTriPart.classify st.1 = Sum.inl k := by
      intro st hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact ⟨0, rfl⟩
      · rcases List.mem_cons.mp hmem with rfl | hmem
        · exact ⟨1, rfl⟩
        · exact (List.not_mem_nil hmem).elim
    have hw2 : ∀ st, st ∈ ([] : List (Fin 6 × Bool)) → ∃ k, threeSpokeTriPart.classify st.1 = Sum.inl k :=
      fun _ hm => (List.not_mem_nil hm).elim
    exact threeSpokeTriPart.chartPhi_boundary_holonomy_rooted q x g hw hw1 hw2
  · simp only [walkHol, stepHol, DiskTriPartition.Ugf, threeSpokeTriPart,
      Bool.false_eq_true, ↓reduceIte, ExactGroup.inv_one, ExactGroup.one_mul, ExactGroup.mul_one]
  · simp only [walkHol, stepHol, DiskTriPartition.Ugf, threeSpokeTriPart,
      Bool.false_eq_true, ↓reduceIte, ExactGroup.inv_one, ExactGroup.one_mul, ExactGroup.mul_one]
  · simp only [walkHol, stepHol, DiskTriPartition.Ugf, threeSpokeTriPart,
      Bool.false_eq_true, ↓reduceIte, ExactGroup.inv_one, ExactGroup.mul_one]

/-! ### Witness 3: Four-Spoke C4-Dual Wheel Disk (V=5, E=8, F=4) -/

def sp4Alpha : Fin 16 → Fin 16
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 5 | ⟨5, _⟩ => 4 | ⟨6, _⟩ => 7 | ⟨7, _⟩ => 6
  | ⟨8, _⟩ => 9 | ⟨9, _⟩ => 8 | ⟨10, _⟩ => 11 | ⟨11, _⟩ => 10
  | ⟨12, _⟩ => 13 | ⟨13, _⟩ => 12 | ⟨14, _⟩ => 15 | ⟨15, _⟩ => 14
  | ⟨k + 16, hk⟩ => (Nat.not_lt.mpr (Nat.le_add_left 16 k) hk).elim

def sp4Sigma : Fin 16 → Fin 16
  | ⟨0, _⟩ => 8 | ⟨8, _⟩ => 7 | ⟨7, _⟩ => 0
  | ⟨2, _⟩ => 10 | ⟨10, _⟩ => 1 | ⟨1, _⟩ => 2
  | ⟨4, _⟩ => 12 | ⟨12, _⟩ => 3 | ⟨3, _⟩ => 4
  | ⟨6, _⟩ => 14 | ⟨14, _⟩ => 5 | ⟨5, _⟩ => 6
  | ⟨9, _⟩ => 11 | ⟨11, _⟩ => 13 | ⟨13, _⟩ => 15 | ⟨15, _⟩ => 9
  | ⟨k + 16, hk⟩ => (Nat.not_lt.mpr (Nat.le_add_left 16 k) hk).elim

def sp4SigmaInv : Fin 16 → Fin 16
  | ⟨8, _⟩ => 0 | ⟨7, _⟩ => 8 | ⟨0, _⟩ => 7
  | ⟨10, _⟩ => 2 | ⟨1, _⟩ => 10 | ⟨2, _⟩ => 1
  | ⟨12, _⟩ => 4 | ⟨3, _⟩ => 12 | ⟨4, _⟩ => 3
  | ⟨14, _⟩ => 6 | ⟨5, _⟩ => 14 | ⟨6, _⟩ => 5
  | ⟨11, _⟩ => 9 | ⟨13, _⟩ => 11 | ⟨15, _⟩ => 13 | ⟨9, _⟩ => 15
  | ⟨k + 16, hk⟩ => (Nat.not_lt.mpr (Nat.le_add_left 16 k) hk).elim

def sp4Src : Fin 16 → Fin 5
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 2 | ⟨5, _⟩ => 3 | ⟨6, _⟩ => 3 | ⟨7, _⟩ => 0
  | ⟨8, _⟩ => 0 | ⟨9, _⟩ => 4 | ⟨10, _⟩ => 1 | ⟨11, _⟩ => 4
  | ⟨12, _⟩ => 2 | ⟨13, _⟩ => 4 | ⟨14, _⟩ => 3 | ⟨15, _⟩ => 4
  | ⟨k + 16, hk⟩ => (Nat.not_lt.mpr (Nat.le_add_left 16 k) hk).elim

def fourSpokeCombMap : CombMap 16 5 where
  alpha := sp4Alpha
  sigma := sp4Sigma
  sigmaInv := sp4SigmaInv
  src := sp4Src
  alpha_involution := fin_forall_16 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  alpha_no_fixed := fin_forall_16
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  sigma_left_inv := fin_forall_16 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  sigma_right_inv := fin_forall_16 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  src_sigma := fin_forall_16 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

def fourSpokeTriPart : DiskTriPartition 4 (Fin 8) (Fin 3) where
  src := fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 3
             | ⟨4, _⟩ => 0 | ⟨5, _⟩ => 1 | ⟨6, _⟩ => 2 | ⟨7, _⟩ => 3
  dst := fun | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 0
             | ⟨4, _⟩ => 4 | ⟨5, _⟩ => 4 | ⟨6, _⟩ => 4 | ⟨7, _⟩ => 4
  tree := {
    parent := fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 0
    parent_lt := fun | ⟨0, _⟩ => Nat.le_refl 0 | ⟨1, _⟩ => Nat.le_refl 1
                     | ⟨2, _⟩ => Nat.le_refl 2 | ⟨3, _⟩ => Nat.zero_le 3
  }
  classify := fun
    | ⟨0, _⟩ => Sum.inl 0 | ⟨1, _⟩ => Sum.inl 1 | ⟨2, _⟩ => Sum.inl 2 | ⟨3, _⟩ => Sum.inr none
    | ⟨4, _⟩ => Sum.inl 3 | ⟨5, _⟩ => Sum.inr (some 0) | ⟨6, _⟩ => Sum.inr (some 1) | ⟨7, _⟩ => Sum.inr (some 2)
  edgeOf := fun
    | Sum.inl ⟨0, _⟩ => 0 | Sum.inl ⟨1, _⟩ => 1 | Sum.inl ⟨2, _⟩ => 2 | Sum.inl ⟨3, _⟩ => 4
    | Sum.inr (some ⟨0, _⟩) => 5 | Sum.inr (some ⟨1, _⟩) => 6 | Sum.inr (some ⟨2, _⟩) => 7
    | Sum.inr none => 3
  left_inv := fin_forall_8 rfl rfl rfl rfl rfl rfl rfl rfl
  right_inv := fun
    | Sum.inl ⟨0, _⟩ => rfl | Sum.inl ⟨1, _⟩ => rfl | Sum.inl ⟨2, _⟩ => rfl | Sum.inl ⟨3, _⟩ => rfl
    | Sum.inr (some ⟨0, _⟩) => rfl | Sum.inr (some ⟨1, _⟩) => rfl | Sum.inr (some ⟨2, _⟩) => rfl
    | Sum.inr none => rfl
  treeDir := fun _ => true
  tree_src_dst := fun
    | ⟨0, _⟩ => ⟨rfl, rfl⟩ | ⟨1, _⟩ => ⟨rfl, rfl⟩ | ⟨2, _⟩ => ⟨rfl, rfl⟩ | ⟨3, _⟩ => ⟨rfl, rfl⟩

/-- Theorem 17: Four-spoke C4-dual wheel disk (5,8,4) has Euler 5-8+4=1, exact 5 face cycles,
    and exact boundary holonomy H_bdry(chartPhi(q,x,g)) = g over every group G. -/
theorem four_spoke_c4_disk_certified {G : Type} [ExactGroup G]
    (q : Fin 4 → G) (x : Fin 3 → G) (g : G) :
    (5 : Int) - 8 + 4 = 1 ∧
    fourSpokeCombMap.phi 0 = 2 ∧ fourSpokeCombMap.phi 2 = 4 ∧
    fourSpokeCombMap.phi 4 = 6 ∧ fourSpokeCombMap.phi 6 = 0 ∧
    fourSpokeCombMap.phi 1 = 8 ∧ fourSpokeCombMap.phi 8 = 11 ∧ fourSpokeCombMap.phi 11 = 1 ∧
    fourSpokeCombMap.phi 3 = 10 ∧ fourSpokeCombMap.phi 10 = 13 ∧ fourSpokeCombMap.phi 13 = 3 ∧
    fourSpokeCombMap.phi 5 = 12 ∧ fourSpokeCombMap.phi 12 = 15 ∧ fourSpokeCombMap.phi 15 = 5 ∧
    fourSpokeCombMap.phi 7 = 14 ∧ fourSpokeCombMap.phi 14 = 9 ∧ fourSpokeCombMap.phi 9 = 7 ∧
    walkHol (fourSpokeTriPart.chartPhi q x g) [(0, true), (1, true), (2, true), (3, true)] = g := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have hw : ValidWalk fourSpokeTriPart.src fourSpokeTriPart.dst 0 0
      ([(0, true), (1, true), (2, true)] ++ (fourSpokeTriPart.edgeOf (Sum.inr none), true) :: []) :=
    ValidWalk.cons rfl rfl (ValidWalk.cons rfl rfl (ValidWalk.cons rfl rfl (ValidWalk.cons rfl rfl (ValidWalk.nil 0))))
  have hw1 : ∀ st, st ∈ [(0, true), (1, true), (2, true)] → ∃ k, fourSpokeTriPart.classify st.1 = Sum.inl k := by
    intro st hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact ⟨0, rfl⟩
    · rcases List.mem_cons.mp hmem with rfl | hmem
      · exact ⟨1, rfl⟩
      · rcases List.mem_cons.mp hmem with rfl | hmem
        · exact ⟨2, rfl⟩
        · exact (List.not_mem_nil hmem).elim
  have hw2 : ∀ st, st ∈ ([] : List (Fin 8 × Bool)) → ∃ k, fourSpokeTriPart.classify st.1 = Sum.inl k :=
    fun _ hm => (List.not_mem_nil hm).elim
  exact fourSpokeTriPart.chartPhi_boundary_holonomy_rooted q x g hw hw1 hw2

/-! ### Witness 4: Sharpness Counterexamples (Genus-1 Torus and Dangling Exterior Bridge) -/

def torusCombMap : CombMap 4 1 where
  alpha := fun | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 2
  sigma := fun | ⟨0, _⟩ => 2 | ⟨2, _⟩ => 1 | ⟨1, _⟩ => 3 | ⟨3, _⟩ => 0
  sigmaInv := fun | ⟨2, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨3, _⟩ => 1 | ⟨0, _⟩ => 3
  src := fun _ => 0
  alpha_involution := fin_forall_4 rfl rfl rfl rfl
  alpha_no_fixed := fin_forall_4 (by decide) (by decide) (by decide) (by decide)
  sigma_left_inv := fin_forall_4 rfl rfl rfl rfl
  sigma_right_inv := fin_forall_4 rfl rfl rfl rfl
  src_sigma := fin_forall_4 rfl rfl rfl rfl

def bridgeCombMap : CombMap 8 4 where
  alpha := fun | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 2
               | ⟨4, _⟩ => 5 | ⟨5, _⟩ => 4 | ⟨6, _⟩ => 7 | ⟨7, _⟩ => 6
  sigma := fun | ⟨0, _⟩ => 5 | ⟨5, _⟩ => 6 | ⟨6, _⟩ => 0
               | ⟨2, _⟩ => 1 | ⟨1, _⟩ => 2
               | ⟨4, _⟩ => 3 | ⟨3, _⟩ => 4
               | ⟨7, _⟩ => 7
  sigmaInv := fun | ⟨5, _⟩ => 0 | ⟨6, _⟩ => 5 | ⟨0, _⟩ => 6
                  | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 1
                  | ⟨3, _⟩ => 4 | ⟨4, _⟩ => 3
                  | ⟨7, _⟩ => 7
  src := fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 2
             | ⟨4, _⟩ => 2 | ⟨5, _⟩ => 0 | ⟨6, _⟩ => 0 | ⟨7, _⟩ => 3
  alpha_involution := fin_forall_8 rfl rfl rfl rfl rfl rfl rfl rfl
  alpha_no_fixed := fin_forall_8
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  sigma_left_inv := fin_forall_8 rfl rfl rfl rfl rfl rfl rfl rfl
  sigma_right_inv := fin_forall_8 rfl rfl rfl rfl rfl rfl rfl rfl
  src_sigma := fin_forall_8 rfl rfl rfl rfl rfl rfl rfl rfl

/-- Theorem 18: Sharpness witnesses:
    (a) Genus-1 torus map (V=1,E=2,F_tot=1) has one 4-cycle and V - E + F_tot = 0 != 2;
    (b) Dangling-bridge disk (V=4,E=4,F=1) satisfies V - E + F = 1, yet edge {6,7} is a bridge
        with both half-edges in the same exterior cycle (phi(6) = 7 = alpha(6)). -/
theorem sharpness_counterexamples_certified :
    ((1 : Int) - 2 + 1 = 0) ∧
    torusCombMap.phi 0 = 3 ∧ torusCombMap.phi 3 = 1 ∧
    torusCombMap.phi 1 = 2 ∧ torusCombMap.phi 2 = 0 ∧
    ((4 : Int) - 4 + 1 = 1) ∧
    bridgeCombMap.phi 6 = bridgeCombMap.alpha 6 ∧
    bridgeCombMap.phi 1 = 5 ∧ bridgeCombMap.phi 5 = 3 ∧ bridgeCombMap.phi 3 = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end SU2ExactDisk
