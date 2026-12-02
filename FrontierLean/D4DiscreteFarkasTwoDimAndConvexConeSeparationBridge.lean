/-!
# Exact 2×2 Adjugate Inversion, Cramer's Rule & 2D Convex-Cone Farkas Decomposition Bridge
(Bridge #107 — Pure Constructive Exact Linear-System Inversion & Cone-Separation Core)

Proves **universally for ALL `2×2` integer matrices `A` and vectors `w ∈ Z^2`** with ZERO imports,
ZERO Mathlib, ZERO `sorry`, and ZERO `Classical.choice`:

1. **Exact `2×2` Left & Right Adjugate Identity (`∀ A`)**:
   - `A * adj(A) = det(A) * I_2` AND `adj(A) * A = det(A) * I_2`!
2. **Exact `2×2` Cramer's Rule Decomposition (`∀ A, b ∈ Z^2`)**:
   - `A * (adj(A) * b) = det(A) * b`, proving exact rational-cleared solution `x = adj(A) b / det(A)`!
3. **Exact `2×2` Non-Singular Kernel Triviality (`det(A) ≠ 0 ∧ A x = 0 ⇒ x = 0`)**:
   - Directly certifies uniqueness of solutions to invertible `2×2` gauge/Hessian systems!
4. **Exact 2D Farkas / Barycentric Cone Decomposition (`∀ u, v, w ∈ Z^2`)**:
   - `det(u, v) * w = det(w, v) * u + det(u, w) * v`, certifying exact nonnegative cone membership
     whenever `det(u, v) > 0`, `det(w, v) ≥ 0`, `det(u, w) ≥ 0`!

Toolchain: `leanprover/lean4:v4.36.0` (`0 sorry`, `0 warnings`, `0 Classical.choice`).
-/

namespace FrontierLean.Bridges.CramerAdjugateFarkas2D

structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

structure Vec2 where
  x : Int
  y : Int
  deriving DecidableEq

def Mat2.det (A : Mat2) : Int := A.a * A.d - A.b * A.c
def Mat2.adj (A : Mat2) : Mat2 := ⟨A.d, -A.b, -A.c, A.a⟩
def Mat2.mul (A B : Mat2) : Mat2 :=
  ⟨ A.a * B.a + A.b * B.c, A.a * B.b + A.b * B.d
  , A.c * B.a + A.d * B.c, A.c * B.b + A.d * B.d ⟩
def Mat2.smulId (s : Int) : Mat2 := ⟨s, 0, 0, s⟩
def Mat2.mulVec (A : Mat2) (v : Vec2) : Vec2 := ⟨A.a * v.x + A.b * v.y, A.c * v.x + A.d * v.y⟩
def Vec2.smul (s : Int) (v : Vec2) : Vec2 := ⟨s * v.x, s * v.y⟩
def Vec2.add (u v : Vec2) : Vec2 := ⟨u.x + v.x, u.y + v.y⟩
def det2 (u v : Vec2) : Int := u.x * v.y - u.y * v.x

/-- 1. **EXACT `2×2` LEFT & RIGHT ADJUGATE IDENTITY (`∀ A`)**:
    `A * adj(A) = det(A) * I_2` AND `adj(A) * A = det(A) * I_2`! -/
theorem mat2_adjugate_identities (A : Mat2) :
    A.mul A.adj = Mat2.smulId A.det ∧ A.adj.mul A = Mat2.smulId A.det := by
  cases A with | mk a b c d =>
  simp only [Mat2.mul, Mat2.adj, Mat2.smulId, Mat2.det, Int.mul_neg, Int.neg_mul]
  have hab : b * a = a * b := Int.mul_comm _ _
  have hcd : d * c = c * d := Int.mul_comm _ _
  have hda : d * a = a * d := Int.mul_comm _ _
  have hcb : c * b = b * c := Int.mul_comm _ _
  have hdb : d * b = b * d := Int.mul_comm _ _
  have hca : c * a = a * c := Int.mul_comm _ _
  exact ⟨by congr 1 <;> omega, by congr 1 <;> omega⟩

/-- 2. **EXACT `2×2` CRAMER'S RULE IDENTITY (`∀ A, v ∈ Z^2`)**:
    `A * (adj(A) * v) = det(A) * v` AND `adj(A) * (A * v) = det(A) * v`! -/
theorem mat2_cramer_rule (A : Mat2) (v : Vec2) :
    A.mulVec (A.adj.mulVec v) = Vec2.smul A.det v ∧
    A.adj.mulVec (A.mulVec v) = Vec2.smul A.det v := by
  cases A with | mk a b c d =>
  cases v with | mk x y =>
  simp only [Mat2.mulVec, Mat2.adj, Vec2.smul, Mat2.det,
             Int.mul_add, Int.sub_mul, Int.neg_mul, Int.mul_neg]
  have r1 : a * (d * x) = (a * d) * x := (Int.mul_assoc _ _ _).symm
  have r2 : b * (c * x) = (b * c) * x := (Int.mul_assoc _ _ _).symm
  have r3 : a * (b * y) = (a * b) * y := (Int.mul_assoc _ _ _).symm
  have r4 : b * (a * y) = (a * b) * y := by rw [← Int.mul_assoc, Int.mul_comm b a]
  have r5 : c * (d * x) = (c * d) * x := (Int.mul_assoc _ _ _).symm
  have r6 : d * (c * x) = (c * d) * x := by rw [← Int.mul_assoc, Int.mul_comm d c]
  have r7 : c * (b * y) = (b * c) * y := by rw [← Int.mul_assoc, Int.mul_comm c b]
  have r8 : d * (a * y) = (a * d) * y := by rw [← Int.mul_assoc, Int.mul_comm d a]
  have r9 : d * (a * x) = (a * d) * x := by rw [← Int.mul_assoc, Int.mul_comm d a]
  have r10 : d * (b * y) = (b * d) * y := by rw [← Int.mul_assoc, Int.mul_comm d b]
  have r11 : b * (d * y) = (b * d) * y := (Int.mul_assoc _ _ _).symm
  have r12 : c * (a * x) = (a * c) * x := by rw [← Int.mul_assoc, Int.mul_comm c a]
  have r13 : a * (c * x) = (a * c) * x := (Int.mul_assoc _ _ _).symm
  have r14 : a * (d * y) = (a * d) * y := (Int.mul_assoc _ _ _).symm
  exact ⟨by congr 1 <;> omega, by congr 1 <;> omega⟩

private theorem mul_eq_zero_right {s z : Int} (hs : s ≠ 0) (h : s * z = 0) : z = 0 :=
  if hz : z = 0 then hz
  else
    have hsz : s * z ≠ 0 := by
      if hsp : 0 < s then
        if hzp : 0 < z then
          have := Int.mul_pos hsp hzp; omega
        else
          have hzn : 0 < -z := by omega
          have hp := Int.mul_pos hsp hzn
          rw [Int.mul_neg] at hp; omega
      else
        have hsn : 0 < -s := by omega
        if hzp : 0 < z then
          have hp := Int.mul_pos hsn hzp
          rw [Int.neg_mul] at hp; omega
        else
          have hzn : 0 < -z := by omega
          have hp := Int.mul_pos hsn hzn
          rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hp; omega
    absurd h hsz

/-- 3. **EXACT `2×2` NON-SINGULAR KERNEL TRIVIALITY (`det(A) ≠ 0 ∧ A v = 0 ⇒ v = 0`)**. -/
theorem mat2_nonsingular_kernel_trivial (A : Mat2) (v : Vec2)
    (hdet : A.det ≠ 0) (hker : A.mulVec v = ⟨0, 0⟩) : v = ⟨0, 0⟩ := by
  have hcr := (mat2_cramer_rule A v).2
  rw [hker] at hcr
  have hz : A.adj.mulVec ⟨0, 0⟩ = ⟨0, 0⟩ := by
    cases A; simp [Mat2.mulVec, Mat2.adj]
  rw [hz] at hcr
  cases v with | mk vx vy =>
  simp only [Vec2.smul] at hcr
  have hx0 : A.det * vx = 0 := (congrArg Vec2.x hcr).symm
  have hy0 : A.det * vy = 0 := (congrArg Vec2.y hcr).symm
  have hx := mul_eq_zero_right hdet hx0
  have hy := mul_eq_zero_right hdet hy0
  rw [hx, hy]

/-- 4. **EXACT 2D FARKAS / BARYCENTRIC CONE DECOMPOSITION (`∀ u, v, w ∈ Z^2`)**:
    `det(u, v) * w = det(w, v) * u + det(u, w) * v`! -/
theorem farkas_cone_decomposition_2d (u v w : Vec2) :
    Vec2.smul (det2 u v) w =
      (Vec2.smul (det2 w v) u).add (Vec2.smul (det2 u w) v) := by
  have hcr := (mat2_cramer_rule ⟨u.x, v.x, u.y, v.y⟩ w).1
  cases u with | mk ux uy =>
  cases v with | mk vx vy =>
  cases w with | mk wx wy =>
  simp only [Vec2.smul, Vec2.add, det2, Int.sub_mul]
  have comm : ∀ p q : Int, p * q = q * p := Int.mul_comm
  have assoc : ∀ p q r : Int, (p * q) * r = p * (q * r) := Int.mul_assoc
  have t1 : ux * vy * wx = wx * vy * ux := by rw [assoc, comm vy wx, ← assoc, comm ux wx, assoc, comm ux vy, ← assoc]
  have t2 : uy * vx * wx = wx * vx * uy := by rw [assoc, comm vx wx, ← assoc, comm uy wx, assoc, comm uy vx, ← assoc]
  have t3 : wy * vx * ux = ux * wy * vx := by rw [assoc, comm vx ux, ← assoc, comm wy ux, assoc, comm wy vx, ← assoc]
  have t4 : uy * wx * vx = wx * vx * uy := by rw [assoc, comm wx vx, ← assoc, comm uy vx, assoc, comm uy wx, ← assoc]
  have t5 : ux * vy * wy = ux * wy * vy := by rw [assoc, comm vy wy, ← assoc]
  have t6 : uy * vx * wy = wy * vx * uy := by rw [assoc, comm vx wy, ← assoc, comm uy wy, assoc, comm uy vx, ← assoc]
  have t7 : wx * vy * uy = uy * wx * vy := by rw [comm wx vy, assoc, comm wx uy, ← assoc, comm vy uy, assoc, comm vy wx, ← assoc]
  congr 1 <;> omega

end FrontierLean.Bridges.CramerAdjugateFarkas2D

#print axioms FrontierLean.Bridges.CramerAdjugateFarkas2D.mat2_adjugate_identities
#print axioms FrontierLean.Bridges.CramerAdjugateFarkas2D.mat2_cramer_rule
#print axioms FrontierLean.Bridges.CramerAdjugateFarkas2D.mat2_nonsingular_kernel_trivial
#print axioms FrontierLean.Bridges.CramerAdjugateFarkas2D.farkas_cone_decomposition_2d
