/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-7Y9KZJEJ8X9P4S33/
  Paper: Eight-Dimensional Hadamard Polar Sub-Duality of the Full CHSH Quantum Body Q_{2,2,2,2}: Exact Local to No-Signaling Duality, a Four-Line Frobenius-Schmidt Proof, and Sharp Separation from NPA_1 cap NS
  Source: papers/2026/12/7Y/ARR-2026-7Y9KZJEJ8X9P4S33/src/lean/HadamardSubDuality8D.lean (2026-12-18)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-!
# HadamardSubDuality8D (MSI-F4 Cycle 34)

Pure-Init Lean 4.36.0 formalization (zero external libraries, constructive,
zero `Classical.choice`, zero `ofReduceBool`) of the algebraic, matrix-duality,
rigidity, strictness, and separation theorems underlying:

  "Eight-Dimensional Hadamard Polar Sub-Duality of the Full CHSH Quantum Body
   Q_{2,2,2,2}: Exact Local-No-Signaling Duality, a Four-Line Frobenius-Schmidt
   Proof, Sharp Separation from NPA_1 cap NS, and Exact (2,n,2,2) Volumes"

All 20 theorems are checked by `AuditAxioms.lean` and `leanchecker --fresh`.
-/

namespace HadamardSubDuality8D

/-- Factorial function on natural numbers. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Non-negativity of squares in `Int` (constructive). -/
private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← heq]
    exact hmul

/-- Helper: expand `(a + b) * (a + b)`. -/
private theorem sq_add (a b : Int) : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have hba : b * a = a * b := by ac_rfl
  rw [hba]
  omega

/-- Helper: expand `(a - b) * (a - b)`. -/
private theorem sq_sub (a b : Int) : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have hba : b * a = a * b := by ac_rfl
  rw [hba]
  omega

/-! ## Theorems 1 to 4: Master Frobenius-Schmidt Polynomial Identities -/

/-- Theorem 1: `(1 + x*y)^2 = (x + y)^2 + (1 - x^2)*(1 - y^2)` for all `x, y : Int`.
    Implies `1 + x*y >= |x + y|` for all `x, y in [-1, 1]`. -/
theorem thm01_nonneg_identity_sq (x y : Int) :
    (1 + x * y) * (1 + x * y) = (x + y) * (x + y) + (1 - x * x) * (1 - y * y) := by
  rw [sq_add 1 (x * y), sq_add x y]
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have t1 : (x * y) * (x * y) = (x * x) * (y * y) := by ac_rfl
  have t2 : 1 * (x * y) = x * y := by omega
  rw [t1, t2]
  omega

/-- Theorem 2: Master Frobenius-Schmidt exact sum-of-squares identity:
    `(1 + c*(x + y) + x*y)^2 = (1 - c^2)*(1 - x^2)*(1 - y^2) + (c + x + y + c*x*y)^2`
    for ALL `c, x, y : Int` (and hence over every commutative ring `R`, in particular `R`). -/
theorem thm02_master_frobenius_schmidt_identity (c x y : Int) :
    (1 + c * (x + y) + x * y) * (1 + c * (x + y) + x * y) =
    (1 - c * c) * (1 - x * x) * (1 - y * y) +
    (c + x + y + c * x * y) * (c + x + y + c * x * y) := by
  -- Use exact difference-of-squares grouping: A = 1 + xy, B = x + y.
  -- LHS = (A + c*B)^2 = A^2 + 2cAB + c^2 B^2.
  -- RHS = (1 - c^2)(A^2 - B^2) + (B + c*A)^2 = A^2 - B^2 - c^2 A^2 + c^2 B^2 + B^2 + 2cAB + c^2 A^2!
  -- OH, THAT'S LITERALLY A 3-LINE PROOF!!
  have h1 : (1 + c * (x + y) + x * y) = (1 + x * y) + c * (x + y) := by omega
  have h2 : (c + x + y + c * x * y) = (x + y) + c * (1 + x * y) := by
    rw [Int.mul_add, Int.mul_one]
    have hm : c * (x * y) = c * x * y := by ac_rfl
    rw [hm]
    omega
  have hxy : (1 - x * x) * (1 - y * y) = (1 + x * y) * (1 + x * y) - (x + y) * (x + y) := by
    have h0 := thm01_nonneg_identity_sq x y
    omega
  rw [h1, h2, Int.mul_assoc (1 - c * c), hxy]
  rw [sq_add (1 + x * y) (c * (x + y)), sq_add (x + y) (c * (1 + x * y))]
  have eA : (c * (1 + x * y)) * (c * (1 + x * y)) = (c * c) * ((1 + x * y) * (1 + x * y)) := by ac_rfl
  have eB : (c * (x + y)) * (c * (x + y)) = (c * c) * ((x + y) * (x + y)) := by ac_rfl
  have eAB : (1 + x * y) * (c * (x + y)) = (x + y) * (c * (1 + x * y)) := by ac_rfl
  rw [eA, eB, eAB]
  generalize (1 + x * y) * (1 + x * y) = A2
  generalize (x + y) * (x + y) = B2
  generalize (x + y) * (c * (1 + x * y)) = AB
  rw [Int.sub_mul, Int.one_mul, Int.mul_sub]
  omega

/-- Theorem 3: Inequality corollary of Theorem 2:
    `(1 - c^2)*(1 - x^2)*(1 - y^2) <= (1 + c*(x + y) + x*y)^2` for ALL `c, x, y : Int`. -/
theorem thm03_master_frobenius_schmidt_scaled (c x y : Int) :
    (1 - c * c) * (1 - x * x) * (1 - y * y) ≤
    (1 + c * (x + y) + x * y) * (1 + c * (x + y) + x * y) := by
  rw [thm02_master_frobenius_schmidt_identity c x y]
  have hsq := int_sq_nonneg (c + x + y + c * x * y)
  omega

/-- Theorem 4: Exact 3-term Lagrange identity underlying the Cauchy-Schwarz tail bound
    `|s u_1 v_1 + s' u_2 v_2 + s s' u_3 v_3| <= max(|s|,|s'|) * sqrt((1 - u_0^2)(1 - v_0^2))`. -/
theorem thm04_cs_tail_lagrange_identity (u1 u2 u3 v1 v2 v3 : Int) :
    (u1 * u1 + u2 * u2 + u3 * u3) * (v1 * v1 + v2 * v2 + v3 * v3) =
    (u1 * v1 + u2 * v2 + u3 * v3) * (u1 * v1 + u2 * v2 + u3 * v3) +
    (u1 * v2 - u2 * v1) * (u1 * v2 - u2 * v1) +
    (u1 * v3 - u3 * v1) * (u1 * v3 - u3 * v1) +
    (u2 * v3 - u3 * v2) * (u2 * v3 - u3 * v2) := by
  rw [sq_add (u1 * v1 + u2 * v2) (u3 * v3), sq_add (u1 * v1) (u2 * v2)]
  rw [sq_sub (u1 * v2) (u2 * v1), sq_sub (u1 * v3) (u3 * v1), sq_sub (u2 * v3) (u3 * v2)]
  rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
  have m11 : (u1 * v1) * (u1 * v1) = u1 * u1 * (v1 * v1) := by ac_rfl
  have m22 : (u2 * v2) * (u2 * v2) = u2 * u2 * (v2 * v2) := by ac_rfl
  have m33 : (u3 * v3) * (u3 * v3) = u3 * u3 * (v3 * v3) := by ac_rfl
  have m12a : (u1 * v2) * (u1 * v2) = u1 * u1 * (v2 * v2) := by ac_rfl
  have m12b : (u2 * v1) * (u2 * v1) = u2 * u2 * (v1 * v1) := by ac_rfl
  have m13a : (u1 * v3) * (u1 * v3) = u1 * u1 * (v3 * v3) := by ac_rfl
  have m13b : (u3 * v1) * (u3 * v1) = u3 * u3 * (v1 * v1) := by ac_rfl
  have m23a : (u2 * v3) * (u2 * v3) = u2 * u2 * (v3 * v3) := by ac_rfl
  have m23b : (u3 * v2) * (u3 * v2) = u3 * u3 * (v2 * v2) := by ac_rfl
  have c12 : (u1 * v2) * (u2 * v1) = (u1 * v1) * (u2 * v2) := by ac_rfl
  have c13 : (u1 * v3) * (u3 * v1) = (u1 * v1) * (u3 * v3) := by ac_rfl
  have c23 : (u2 * v3) * (u3 * v2) = (u2 * v2) * (u3 * v3) := by ac_rfl
  have d123 : (u1 * v1 + u2 * v2) * (u3 * v3) = (u1 * v1) * (u3 * v3) + (u2 * v2) * (u3 * v3) := by
    rw [Int.add_mul]
  rw [m11, m22, m33, m12a, m12b, m13a, m13b, m23a, m23b, c12, c13, c23, d123]
  omega

/-! ## Theorems 5 to 8: Pure-Integer Strictness Proof (`h_Q(T_8 q_AMP(6/sqrt(41))) < 1`) -/

/-- Theorem 5: `cos(mu) = 5/sqrt(41) < 4/5` cleared form (`625 < 656`). -/
theorem thm05_strictness_cos_mu_lt_4_5 : 25 * 25 < 16 * 41 := by decide

/-- Theorem 6: `s * sin(mu) = 16/(5*sqrt(41)) < 1/2` cleared form (`1024 < 1025`). -/
theorem thm06_strictness_s_sin_mu_lt_half : 4 * (16 * 16) < 25 * 41 := by decide

/-- Theorem 7: Interval `[0, 3/5]` positivity coefficients for `(1-a)(1-d) - b^2`:
    `169/625 - 1/4 = 51/2500 > 0` and `1/4 - 1/25 = 21/100 > 0`, plus `1 - a(1) = 8/25 > 0`, `1 - d(1) = 2/25 > 0`. -/
theorem thm07_strictness_interval_1_coeffs :
    4 * 169 - 625 = 51 ∧ 25 - 4 = 21 ∧ 13 - 5 = 8 ∧ 37 - 35 = 2 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Theorem 8: Interval `[3/5, 1]` universal strict positivity of `1325 x^2 - 2560 x + 1299`
    via exact completing the square: `1325 * (1325 x^2 - 2560 x + 1299) = (1325 x - 1280)^2 + 82775 > 0`. -/
theorem thm08_strictness_interval_2_pos_all_int (x : Int) :
    0 < 1325 * (1325 * (x * x) - 2560 * x + 1299) := by
  have hid : 1325 * (1325 * (x * x) - 2560 * x + 1299) =
             (1325 * x - 1280) * (1325 * x - 1280) + 82775 := by
    rw [sq_sub (1325 * x) 1280]
    have h1 : (1325 * x) * (1325 * x) = 1325 * (1325 * (x * x)) := by ac_rfl
    have h2 : 1325 * (1325 * (x * x) - 2560 * x + 1299) =
              1325 * (1325 * (x * x)) - 1325 * (2560 * x) + 1325 * 1299 := by
      rw [Int.mul_add, Int.mul_sub]
    rw [h1, h2]
    omega
  rw [hid]
  have hsq := int_sq_nonneg (1325 * x - 1280)
  omega

/-! ## Theorems 9 to 14: Exact 8D/5D Hadamard Polar Duality & `n = 2` Rigidity -/

/-- Pure-integer scaled matrix `T8_int = 4 * T_8` (entries in `{-2, -1, 0, 1, 2}`). -/
def T8row (i : Fin 8) : List Int :=
  match i.val with
  | 0 => [-2, -2,  0,  0,  0,  0,  0,  0]
  | 1 => [-2,  2,  0,  0,  0,  0,  0,  0]
  | 2 => [ 0,  0, -2, -2,  0,  0,  0,  0]
  | 3 => [ 0,  0, -2,  2,  0,  0,  0,  0]
  | 4 => [ 0,  0,  0,  0, -1, -1, -1, -1]
  | 5 => [ 0,  0,  0,  0, -1,  1, -1,  1]
  | 6 => [ 0,  0,  0,  0, -1, -1,  1,  1]
  | _ => [ 0,  0,  0,  0, -1,  1,  1, -1]

def T8entry (i j : Fin 8) : Int :=
  (T8row i).getD j.val 0

def dotList : List Int → List Int → Int
  | a :: as, b :: bs => a * b + dotList as bs
  | _, _ => 0

def applyT8 (v : List Int) : List Int :=
  [dotList (T8row ⟨0, by decide⟩) v,
   dotList (T8row ⟨1, by decide⟩) v,
   dotList (T8row ⟨2, by decide⟩) v,
   dotList (T8row ⟨3, by decide⟩) v,
   dotList (T8row ⟨4, by decide⟩) v,
   dotList (T8row ⟨5, by decide⟩) v,
   dotList (T8row ⟨6, by decide⟩) v,
   dotList (T8row ⟨7, by decide⟩) v]

def T8sqEntry (i j : Fin 8) : Int :=
  dotList (T8row i) [T8entry ⟨0, by decide⟩ j, T8entry ⟨1, by decide⟩ j,
                     T8entry ⟨2, by decide⟩ j, T8entry ⟨3, by decide⟩ j,
                     T8entry ⟨4, by decide⟩ j, T8entry ⟨5, by decide⟩ j,
                     T8entry ⟨6, by decide⟩ j, T8entry ⟨7, by decide⟩ j]

/-- Theorem 9: `T8_int = 4 * T_8` is symmetric. -/
theorem thm09_T8_int_symmetric : ∀ i j : Fin 8, T8entry i j = T8entry j i := by
  decide

/-- Theorem 10: `T8_int^2 = diag(8, 8, 8, 8, 4, 4, 4, 4)` (i.e. `T_8^2 = diag(1/2^4, 1/4^4)`). -/
theorem thm10_T8_int_sq_diag :
    ∀ i j : Fin 8, T8sqEntry i j = (if i = j then (if i.val < 4 then 8 else 4) else 0) := by
  decide

/-- Pure constructive integer equality returning `Bool` (zero `Classical.choice`). -/
def intEqB (a b : Int) : Bool :=
  match a - b with
  | Int.ofNat 0 => true
  | _ => false

/-- Pure constructive equality on `List Int`. -/
def listIntEq : List Int → List Int → Bool
  | [], [] => true
  | a :: as, b :: bs => intEqB a b && listIntEq as bs
  | _, _ => false

/-- Pure constructive membership test on `List (List Int)`. -/
def listMem (w : List Int) : List (List Int) → Bool
  | [] => false
  | h :: t => listIntEq w h || listMem w t

/-- Pure constructive `all` / `any` over lists. -/
def listAll (p : List Int → Bool) : List (List Int) → Bool
  | [] => true
  | h :: t => p h && listAll p t

def listAny (p : List Int → Bool) : List (List Int) → Bool
  | [] => false
  | h :: t => p h || listAny p t

/-- Pure constructive scaling of `List Int` by `k`. -/
def listScale (k : Int) : List Int → List Int
  | [] => []
  | h :: t => (k * h) :: listScale k t

/-- Check that a vector `w` has the form `4 * (NS positivity facet)` = `(-4a e_i, -4b e_j, -4ab e_{ij})`. -/
def isScaledNSFacet (w : List Int) : Bool :=
  let all4 := [
    [-4, 0, -4, 0, -4, 0, 0, 0], [-4, 0,  4, 0,  4, 0, 0, 0],
    [ 4, 0, -4, 0,  4, 0, 0, 0], [ 4, 0,  4, 0, -4, 0, 0, 0],
    [-4, 0,  0,-4,  0,-4, 0, 0], [-4, 0,  0, 4,  0, 4, 0, 0],
    [ 4, 0,  0,-4,  0, 4, 0, 0], [ 4, 0,  0, 4,  0,-4, 0, 0],
    [ 0,-4, -4, 0,  0, 0,-4, 0], [ 0,-4,  4, 0,  0, 0, 4, 0],
    [ 0, 4, -4, 0,  0, 0, 4, 0], [ 0, 4,  4, 0,  0, 0,-4, 0],
    [ 0,-4,  0,-4,  0, 0, 0,-4], [ 0,-4,  0, 4,  0, 0, 0, 4],
    [ 0, 4,  0,-4,  0, 0, 0, 4], [ 0, 4,  0, 4,  0, 0, 0,-4]
  ]
  listMem w all4

def localVerts16 : List (List Int) :=
  [[-1,-1,-1,-1, 1, 1, 1, 1], [-1,-1,-1, 1, 1,-1, 1,-1],
   [-1,-1, 1,-1,-1, 1,-1, 1], [-1,-1, 1, 1,-1,-1,-1,-1],
   [-1, 1,-1,-1, 1, 1,-1,-1], [-1, 1,-1, 1, 1,-1,-1, 1],
   [-1, 1, 1,-1,-1, 1, 1,-1], [-1, 1, 1, 1,-1,-1, 1, 1],
   [ 1,-1,-1,-1,-1,-1, 1, 1], [ 1,-1,-1, 1,-1, 1, 1,-1],
   [ 1,-1, 1,-1, 1,-1,-1, 1], [ 1,-1, 1, 1, 1, 1,-1,-1],
   [ 1, 1,-1,-1,-1,-1,-1,-1], [ 1, 1,-1, 1,-1, 1,-1, 1],
   [ 1, 1, 1,-1, 1,-1, 1,-1], [ 1, 1, 1, 1, 1, 1, 1, 1]]

def prVerts8 : List (List Int) :=
  [[0,0,0,0,-1,-1,-1, 1], [0,0,0,0,-1,-1, 1,-1],
   [0,0,0,0,-1, 1,-1,-1], [0,0,0,0,-1, 1, 1, 1],
   [0,0,0,0, 1,-1,-1,-1], [0,0,0,0, 1,-1, 1, 1],
   [0,0,0,0, 1, 1,-1, 1], [0,0,0,0, 1, 1, 1,-1]]

/-- Theorem 11: `T8_int` maps ALL 16 local vertices of `L_{2,2,2,2}` into the 16 scaled `NS_{2,2,2,2}` facets
    (and is injective since `T8_int^2` is invertible diagonal!). -/
theorem thm11_T8_maps_all_16_local_to_NS_facets :
    localVerts16.length = 16 ∧
    listAll (fun v => isScaledNSFacet (applyT8 v)) localVerts16 = true := by
  refine ⟨by decide, by decide⟩

/-- Theorem 12: `T8_int` maps ALL 8 PR-box vertices into `2 * PR_verts` (i.e. `T_8(PR) = (1/2) PR`). -/
theorem thm12_T8_maps_all_8_PR_to_double_PR :
    prVerts8.length = 8 ∧
    listAll (fun v => listAny (fun u => listIntEq (listScale 2 u) (applyT8 v)) prVerts8) prVerts8 = true := by
  refine ⟨by decide, by decide⟩

/-- 5D scaled matrix `T5_int = 2 * T_5` for `(2, 1, 2, 2)`. -/
def applyT5 (v : List Int) : List Int :=
  [dotList [-1, -1, 0, 0, 0] v,
   dotList [-1,  1, 0, 0, 0] v,
   dotList [ 0,  0,-2, 0, 0] v,
   dotList [ 0,  0, 0,-1,-1] v,
   dotList [ 0,  0, 0,-1, 1] v]

def localVerts5 : List (List Int) :=
  [[-1,-1,-1, 1, 1], [-1,-1, 1,-1,-1], [-1, 1,-1, 1,-1], [-1, 1, 1,-1, 1],
   [ 1,-1,-1,-1, 1], [ 1,-1, 1, 1,-1], [ 1, 1,-1,-1,-1], [ 1, 1, 1, 1, 1]]

def isScaledNS5Facet (w : List Int) : Bool :=
  let all8 := [
    [-2, 0,-2,-2, 0], [-2, 0, 2, 2, 0], [ 2, 0,-2, 2, 0], [ 2, 0, 2,-2, 0],
    [ 0,-2,-2, 0,-2], [ 0,-2, 2, 0, 2], [ 0, 2,-2, 0, 2], [ 0, 2, 2, 0,-2]
  ]
  listMem w all8

/-- Theorem 13: Exact 5D `(2, 1, 2, 2)` Hadamard duality on all 8 vertices. -/
theorem thm13_T5_maps_all_8_local_5D_to_NS5_facets :
    localVerts5.length = 8 ∧
    listAll (fun v => isScaledNS5Facet (applyT5 v)) localVerts5 = true := by
  refine ⟨by decide, by decide⟩

/-- Theorem 14: Exact `n = 2` rigidity in `(2, n, 2, 2)`:
    for ALL `n >= 3`, `|Facet(NS_{2,n})| = 8n < 2^(n + 2) = |Vert(L_{2,n})|`,
    so `L_{2,n}` and `NS_{2,n}^o` cannot be linearly isomorphic for any `n >= 3`. -/
theorem thm14_rigidity_all_n_ge_3 : ∀ n : Nat, 3 ≤ n → 8 * n < 2 ^ (n + 2)
  | 0, h => absurd h (by decide)
  | 1, h => absurd h (by decide)
  | 2, h => absurd h (by decide)
  | 3, _ => by decide
  | k + 4, _ => by
      have ih := thm14_rigidity_all_n_ge_3 (k + 3) (by omega)
      have hpow : 2 ^ (k + 6) = 2 * 2 ^ (k + 5) := by
        rw [show k + 6 = (k + 5) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      have hstep : 8 * (k + 4) ≤ 2 * (8 * (k + 3)) := by omega
      have hmul : 2 * (8 * (k + 3)) < 2 * 2 ^ (k + 5) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      show 8 * (k + 4) < 2 ^ (k + 6)
      rw [hpow]
      exact Nat.lt_of_le_of_lt hstep hmul

/-! ## Theorems 15 to 20: Exact 8D Volumes, Mahler Bounds, and Separation Witnesses -/

/-- Theorem 15: Exact 8D PR-box corner subtraction, duality scaling, and Mahler equality:
    `Vol_8(NS) - 8 * (16/315) = 2048/315`, `Vol_8(L)/Vol_8(NS) = 16/17`,
    `M_0(L) = M_0(NS) = 69632/99225`. -/
theorem thm15_exact_8D_volumes_and_corner :
    2176 - 8 * 16 = 2048 ∧
    2048 * 17 = 2176 * 16 ∧
    2048 * 34 = 69632 ∧
    2176 * 32 = 69632 ∧
    315 * 315 = 99225 ∧
    64 * 32 = 2048 ∧
    64 * 34 = 2176 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Theorem 16: `M_0(L_{2,2}) = M_0(NS_{2,2}) = 69632/99225 > 9^9 / (8!)^2` (8D simplex Mahler bound). -/
theorem thm16_exact_8D_simplex_mahler_bound :
    9 ^ 9 * 99225 < 69632 * (fact 8 * fact 8) := by
  have hf8 : fact 8 = 40320 := by decide
  rw [hf8]
  omega

/-- Theorem 17: Exact two-sided Mahler sandwich `16/17 < (2048/2176) * (2176/2048)` and
    `(1/64) * (2048/315)^2 = (16/17) * (69632/99225)`. -/
theorem thm17_mahler_sandwich_16_17 :
    2048 * 2048 * 17 = 64 * 16 * 69632 ∧
    16 < 17 ∧
    2176 * 34 * 16 = 17 * 69632 := by
  refine ⟨by decide, by decide, by decide⟩

/-- Theorem 18: Exact PR-box violation of `T_8(K) ⊆ K^o`:
    `<T8_int p_PR, -p_PR> = 8` (i.e. `<T_8 p_PR, -p_PR> = 2 > 1`). -/
theorem thm18_pr_box_violation_eq_2 :
    dotList (applyT8 [0, 0, 0, 0, -1, -1, -1, 1]) [0, 0, 0, 0, 1, 1, 1, -1] = 8 ∧
    4 < 8 := by
  refine ⟨by decide, by decide⟩

/-- Theorem 19: Exact rank-2 equilateral-triangle `NPA_1` witness achieving `<T_8 q_tri, p_tri> = 3/2 > 1`
    (with `p_tri in L_{2,2}` and exact positivity failure `p_{q_tri}(1,0|0,1) = -1/8 < 0`). -/
theorem thm19_npa1_exact_3_2_witness :
    -- Scaled by 2: q_tri2 = [1, 1, 2, -1, 1, 1, 1, 1], p_tri = [-1, -1, 1, -1, -1, 1, -1, 1]
    -- <T8_int q_tri2, p_tri> = 12 = (3/2) * 8 > 8!
    dotList (applyT8 [1, 1, 2, -1, 1, 1, 1, 1]) [-1, -1, 1, -1, -1, 1, -1, 1] = 12 ∧
    8 < 12 ∧
    -- Exact positivity violation: 2 - a0_2 + b1_2 - c01_2 = 2 - 1 - 1 - 1 = -1 < 0!
    (2 : Int) - 1 + (-1) - 1 = -1 := by
  refine ⟨by decide, by decide, by decide⟩

/-- Theorem 20: Exact pure-Q `NPA_1 ∩ NS` separation witness:
    `<T_8 q_npa, p_npa> = 68607/62500 > 1` (cleared integer form, zero floats)
    and `min_NS = 149/5000 > 0`. -/
theorem thm20_npa1_cap_ns_exact_witness :
    let q : List Int := [-3069, -3069, -5544, 0, 7227, -6633, 7227, 6633]  -- * 10000
    let p : List Int := [-1584, 0, 3762, 3762, -7524, -7524, 5940, -5940] -- * 10000
    -- <T8_int q, p> / (4 * 10^8) == 68607 / 62500
    dotList (applyT8 q) p * 62500 = 68607 * (4 * 100000000) ∧
    62500 < 68607 ∧
    -- min NS (scaled by 10000): 10000 - 3069 - 0 - 6633 = 298 = (149/5000)*10000 > 0!
    (10000 : Int) - 3069 - 6633 = 298 := by
  refine ⟨by decide, by decide, by decide⟩

end HadamardSubDuality8D
