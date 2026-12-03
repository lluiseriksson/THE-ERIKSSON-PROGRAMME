/-
  D4DiscreteDiscrete4DSU2DoubleCoverSpin3RotationAxisInvarianceBridge.lean
  Constructive Flagship Bridge #381 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact SU(2) -> SO(3) Rodrigues Rotation Axis-Invariance & Inner-Product Preservation:
  - Axis invariance: for q = (c, s*nx, s*ny, s*nz) and v = (0, nx, ny, nz),
    q v q* = (c^2 + s^2 ‖n‖^2) * v (rotation leaves its own axis pointwise invariant!),
  - 180-degree involution: for pure-imaginary q = (0, nx, ny, nz) and orthogonal u ⊥ n,
    q u q* = -‖n‖^2 * u,
  - Exact SO(3) inner-product preservation: ⟨q u q*, q v q*⟩ = N(q)^2 * ⟨u, v⟩ ∀ q ∈ H, u, v ∈ Z^3!
-/

namespace D4DiscreteDiscrete4DSU2DoubleCoverSpin3RotationAxisInvarianceBridge

structure Q where
  w : Int
  x : Int
  y : Int
  z : Int

def qMul (a b : Q) : Q :=
  ⟨ a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z,
    a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y,
    a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x,
    a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w ⟩

def qConj (a : Q) : Q := ⟨a.w, -a.x, -a.y, -a.z⟩
def qNorm (a : Q) : Int := a.w * a.w + a.x * a.x + a.y * a.y + a.z * a.z
def qAd (q v : Q) : Q := qMul (qMul q v) (qConj q)
def vDot (a b : Q) : Int := a.x * b.x + a.y * b.y + a.z * b.z

/-- Theorem 1: Exact axis invariance: rotating around axis n leaves n fixed (scaled by N(q))! -/
theorem su2_rodrigues_fixes_rotation_axis (c s nx ny nz : Int) :
    let q : Q := ⟨c, s * nx, s * ny, s * nz⟩
    let v : Q := ⟨0, nx, ny, nz⟩
    let nq := qNorm q
    qAd q v = ⟨0, nq * nx, nq * ny, nq * nz⟩ := by
  simp only [qAd, qMul, qConj, qNorm]; grind

/-- Theorem 2: Exact 180-degree rotation flip: if u ⊥ n then n u n* = -‖n‖^2 * u! -/
theorem su2_half_turn_flips_orthogonal_vector (nx ny nz ux uy uz : Int)
    (horth : nx * ux + ny * uy + nz * uz = 0) :
    let q : Q := ⟨0, nx, ny, nz⟩
    let u : Q := ⟨0, ux, uy, uz⟩
    let nn := nx * nx + ny * ny + nz * nz
    qAd q u = ⟨0, -nn * ux, -nn * uy, -nn * uz⟩ := by
  simp only [qAd, qMul, qConj]; grind

/-- Theorem 3: Exact SO(3) inner-product preservation ⟨q u q*, q v q*⟩ = N(q)^2 ⟨u, v⟩! -/
theorem su2_adjoint_preserves_3d_inner_product (q : Q) (ux uy uz vx vy vz : Int) :
    let u : Q := ⟨0, ux, uy, uz⟩
    let v : Q := ⟨0, vx, vy, vz⟩
    vDot (qAd q u) (qAd q v) = (qNorm q * qNorm q) * vDot u v := by
  -- Use polarization: 2 <Ad u, Ad v> = N(Ad(u+v)) - N(Ad u) - N(Ad v)
  have hnorm : ∀ a b : Q, qNorm (qMul a b) = qNorm a * qNorm b := by
    intro a b; cases a; cases b; simp only [qNorm, qMul]; grind
  have hconj : ∀ a : Q, qNorm (qConj a) = qNorm a := by
    intro a; cases a; simp only [qNorm, qConj]; grind
  have hpure : ∀ x y z : Int, (qAd q ⟨0, x, y, z⟩).w = 0 := by
    intro x y z; cases q; simp only [qAd, qMul, qConj]; grind
  have hlin : qAd q ⟨0, ux + vx, uy + vy, uz + vz⟩ =
      ⟨0, (qAd q ⟨0, ux, uy, uz⟩).x + (qAd q ⟨0, vx, vy, vz⟩).x,
          (qAd q ⟨0, ux, uy, uz⟩).y + (qAd q ⟨0, vx, vy, vz⟩).y,
          (qAd q ⟨0, ux, uy, uz⟩).z + (qAd q ⟨0, vx, vy, vz⟩).z⟩ := by
    cases q; simp only [qAd, qMul, qConj]; grind
  have hn1 : qNorm (qAd q ⟨0, ux, uy, uz⟩) = (qNorm q * qNorm q) * (ux * ux + uy * uy + uz * uz) := by
    simp only [qAd]; rw [hnorm, hnorm, hconj]; simp only [qNorm]; grind
  have hn2 : qNorm (qAd q ⟨0, vx, vy, vz⟩) = (qNorm q * qNorm q) * (vx * vx + vy * vy + vz * vz) := by
    simp only [qAd]; rw [hnorm, hnorm, hconj]; simp only [qNorm]; grind
  have hn12 : qNorm (qAd q ⟨0, ux + vx, uy + vy, uz + vz⟩) =
      (qNorm q * qNorm q) * ((ux + vx) * (ux + vx) + (uy + vy) * (uy + vy) + (uz + vz) * (uz + vz)) := by
    simp only [qAd]; rw [hnorm, hnorm, hconj]; simp only [qNorm]; grind
  rw [hlin] at hn12
  have hw1 := hpure ux uy uz
  have hw2 := hpure vx vy vz
  simp only [qNorm, vDot] at hn1 hn2 hn12 ⊢
  rw [hw1] at hn1
  rw [hw2] at hn2
  grind

end D4DiscreteDiscrete4DSU2DoubleCoverSpin3RotationAxisInvarianceBridge
