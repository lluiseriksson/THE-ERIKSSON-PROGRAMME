/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-66X1FMKH1F9NPB70/
  Paper: Unitary-Shift Collapse, Fejer-Riesz Polar Duality, Degree-10 Bilocal Facets, and a Four-Dimensional Quantum-versus-Bilocal Volume Comparison in the S3-Symmetric Tripartite (3,2,2) Correlator Body
  Source: papers/2026/12/66/ARR-2026-66X1FMKH1F9NPB70/src/lean/TripartiteMomentBodyDuals.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  TripartiteMomentBodyDuals.lean
  Pure-Init Lean 4.36.0 constructive formalization for the 4D S_3-symmetric
  tripartite (3, 2, 2) Mermin-Svetlichny-WWZB full-correlator moment body:
  (1) Exhaustive 64-strategy local polytope K_L (exact affine 4D cross-polytope,
      all 16 facets = the 16 S_3-symmetric WWZB inequalities, facet-list completeness,
      integer identities behind Vol_4 = 128/27, Vol_4^o = 9/4, M_0 = 32/3),
  (2) Exhaustive bilocal / PR-box enumeration of K_Svet^{NS} (12 vertices, 20 facets
      including the 8 degree-10 inequalities: VALIDITY on all 64 A|BC boxes;
      integer identities behind Vol_4 = 32/3, Vol_4^o = 11/10, M_0 = 176/15),
  (3) Universal unitary-shift 3x3 Gram matrix equality inside the 5x5 S_3-reduced
      NPA_{AB} matrix (algebraic core of K_Q = K_GHZ = T_3 = K_{NPA_AB}),
  (4) Universal degree-3 Fejer-Riesz polynomial norm & 4x4 Hermitian quadratic form
      identities over Z (certifying T_3^o = {max_{|z|=1} |P_w(z)| <= 1}),
  (5) Universal algebraic polynomial identities proving exact quantum ceilings on all
      7 benchmark rays (Mermin 4, Svetlichny 4*sqrt(2), degree-10 F_10 sqrt(100+16/sqrt(3)),
      WWZB W_1 20/3, F_sym 3*sqrt(6), Tilt_2 4*sqrt(5), Asym_A 8/sqrt(3)) and exact
      bi-quantum bounds on Mermin (2*sqrt(2)), W_1 (4*sqrt(2)), and Tilt_2 (2*sqrt(10)),
  (6) Direct 8-amplitude Gaussian-integer 3-qubit Born-rule verification of 4 rational
      Pythagorean GHZ witnesses (Mermin 4, Svetlichny 164/29, F_10 48312/4625, Tilt_2 796/89),
  (7) Exact 4D crossing K_Q || K_Svet^{NS}, integer comparisons of the SUPPLIED volume numbers
      (the volumes themselves are certified by the Python verifier, NOT by Lean), twin opposite
      5-tier chains, the N=4 Gram-identity non-extension witness, and order-8 symmetry invariance
      of the Fejer-Riesz dual ball.

  SCOPE: Lean checks finite integer identities and inequalities only. It does NOT check 4D volumes,
  triangulations, the spectral/unitary extension, the separation argument, or the Fejer-Riesz theorem.

  Zero external dependencies (pure Init only). Constructive kernel proofs only.
-/

namespace TripartiteMomentBodyDuals

-- =====================================================================
-- 1. Exhaustive 64-Strategy Local Cross-Polytope K_L & K_Svet^{NS}
-- =====================================================================
def spinVal (x : Fin 2) : Int := if x.val = 0 then -1 else 1

def detX0 (a0 b0 c0 : Fin 2) : Int := 3 * (spinVal a0 * spinVal b0 * spinVal c0)
def detX1 (a0 a1 b0 b1 c0 c1 : Fin 2) : Int :=
  spinVal a1 * spinVal b0 * spinVal c0 +
  spinVal a0 * spinVal b1 * spinVal c0 +
  spinVal a0 * spinVal b0 * spinVal c1
def detX2 (a0 a1 b0 b1 c0 c1 : Fin 2) : Int :=
  spinVal a1 * spinVal b1 * spinVal c0 +
  spinVal a1 * spinVal b0 * spinVal c1 +
  spinVal a0 * spinVal b1 * spinVal c1
def detX3 (a1 b1 c1 : Fin 2) : Int := 3 * (spinVal a1 * spinVal b1 * spinVal c1)

def det4 (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 : Int) : Int :=
  let det3 (x0 x1 x2 y0 y1 y2 z0 z1 z2 : Int) : Int :=
    x0 * (y1 * z2 - y2 * z1) - x1 * (y0 * z2 - y2 * z0) + x2 * (y0 * z1 - y1 * z0)
  a0 * det3 b1 b2 b3 c1 c2 c3 d1 d2 d3 -
  a1 * det3 b0 b2 b3 c0 c2 c3 d0 d2 d3 +
  a2 * det3 b0 b1 b3 c0 c1 c3 d0 d1 d3 -
  a3 * det3 b0 b1 b2 c0 c1 c2 d0 d1 d2

-- Theorem 1: Exhaustive 64-strategy verification of all 16 facets of K_L, exact
-- local bounds on all 7 benchmark rays, affine 4D cross-polytope determinant 64/9,
-- and the integer identities behind Vol_4(K_L)=128/27, Vol_4(K_L^o)=9/4, M_0(K_L)=32/3=M_0(K_NS).
theorem thm_01_local_64_strategies_16_facets_and_cross_polytope :
    (∀ a0 a1 b0 b1 c0 c1 : Fin 2,
      let x0 := detX0 a0 b0 c0
      let x1 := detX1 a0 a1 b0 b1 c0 c1
      let x2 := detX2 a0 a1 b0 b1 c0 c1
      let x3 := detX3 a1 b1 c1
      -- 4 coordinate facets +-x0 <= 1, +-x3 <= 1 (scaled by 3)
      (-3 ≤ x0 ∧ x0 ≤ 3 ∧ -3 ≤ x3 ∧ x3 ≤ 3) ∧
      -- 4 Mermin facets +-x0 -+ 3x2 <= 2, +-3x1 -+ x3 <= 2 (scaled by 3)
      (-6 ≤ x0 - 3 * x2 ∧ x0 - 3 * x2 ≤ 6 ∧ -6 ≤ 3 * x1 - x3 ∧ 3 * x1 - x3 ≤ 6) ∧
      -- 8 further S_3-symmetric WWZB facets (scaled by 3):
      (-12 ≤ x0 + 3 * x1 + 3 * x2 - 3 * x3 ∧ x0 + 3 * x1 + 3 * x2 - 3 * x3 ≤ 12) ∧
      (-12 ≤ x0 - 3 * x1 + 3 * x2 + 3 * x3 ∧ x0 - 3 * x1 + 3 * x2 + 3 * x3 ≤ 12) ∧
      (-12 ≤ 3 * x0 + 3 * x1 - 3 * x2 + x3 ∧ 3 * x0 + 3 * x1 - 3 * x2 + x3 ≤ 12) ∧
      (-12 ≤ 3 * x0 - 3 * x1 - 3 * x2 - x3 ∧ 3 * x0 - 3 * x1 - 3 * x2 - x3 ≤ 12) ∧
      -- Exact benchmark local ceilings (scaled by 3): Svet <= 4, F10 <= 10, F_sym <= 6, T2 <= 6, Asym_A <= 4
      (x0 + 3 * x1 - 3 * x2 - x3 ≤ 12 ∧ x0 + 3 * x1 + 9 * x2 - 3 * x3 ≤ 30 ∧
       2 * x0 + 3 * x1 - 3 * x2 - 2 * x3 ≤ 18 ∧ x0 + 6 * x1 - 3 * x2 - 2 * x3 ≤ 18 ∧
       x0 + 2 * x1 - 3 * x2 ≤ 12)) ∧
    -- Exact affine 4D cross-polytope determinant of the 4 positive vertices (scaled by 3 -> 3^4 = 81):
    -- (3,3,3,3), (3,1,-1,-3), (3,-1,-1,3), (3,-3,3,-3) -> det4 = 576, 576/81 = 64/9!
    -- Vol_4(K_L) = (16/24)*(64/9) = 128/27; Vol_4(K_L^o) = 9/4; M_0(K_L) = 32/3 = M_0(K_NS)!
    (det4 3 3 3 3 3 1 (-1) (-3) 3 (-1) (-1) 3 3 (-3) 3 (-3) = 576 ∧
     576 * 9 = 81 * 64 ∧
     16 * 64 * 27 = 24 * 9 * 128 ∧
     128 * 9 * 3 = 27 * 4 * 32 ∧
     16 * 2 * 3 = 3 * 32 ∧
     128 * 27 = 27 * 16 * 8) := by
  refine ⟨by decide, by decide⟩

-- Theorem 2: Exhaustive check of all 64 bilocal (deterministic + PR-box) extreme
-- strategies proving all 20 facets of K_Svet^{NS} (8 hypercube, 4 Svetlichny,
-- 8 degree-10 inequalities): validity on all 64 A|BC boxes, plus integer identities 32/3, 11/10, 176/15.
theorem thm_02_svetlichny_bilocal_12v_20f_and_mahler_rise :
    (∀ a0 a1 e00 e01 e10 e11 : Fin 2,
      let sa0 := spinVal a0; let sa1 := spinVal a1
      let s00 := spinVal e00; let s01 := spinVal e01
      let s10 := spinVal e10; let s11 := spinVal e11
      -- Both local (prod = +1) and PR-box (prod = -1) -> all 64 bilocal A|BC extremes!
      let x0 := 3 * (sa0 * s00)
      let x1 := sa1 * s00 + sa0 * s10 + sa0 * s01
      let x2 := sa1 * s10 + sa1 * s01 + sa0 * s11
      let x3 := 3 * (sa1 * s11)
      -- 8 hypercube facets |x_k| <= 1 (scaled by 3)
      (-3 ≤ x0 ∧ x0 ≤ 3 ∧ -3 ≤ x1 ∧ x1 ≤ 3 ∧ -3 ≤ x2 ∧ x2 ≤ 3 ∧ -3 ≤ x3 ∧ x3 ≤ 3) ∧
      -- 4 classic Svetlichny facets (scaled by 3 -> <= 12)
      (-12 ≤ x0 + 3 * x1 - 3 * x2 - x3 ∧ x0 + 3 * x1 - 3 * x2 - x3 ≤ 12 ∧
       -12 ≤ x0 - 3 * x1 - 3 * x2 + x3 ∧ x0 - 3 * x1 - 3 * x2 + x3 ≤ 12) ∧
      -- All 8 degree-10 inequalities (scaled by 3 -> <= 30)
      (-30 ≤ x0 + 3 * x1 + 9 * x2 - 3 * x3 ∧ x0 + 3 * x1 + 9 * x2 - 3 * x3 ≤ 30 ∧
       -30 ≤ x0 - 3 * x1 + 9 * x2 + 3 * x3 ∧ x0 - 3 * x1 + 9 * x2 + 3 * x3 ≤ 30 ∧
       -30 ≤ 3 * x0 + 9 * x1 - 3 * x2 + x3 ∧ 3 * x0 + 9 * x1 - 3 * x2 + x3 ≤ 30 ∧
       -30 ≤ 3 * x0 - 9 * x1 - 3 * x2 - x3 ∧ 3 * x0 - 9 * x1 - 3 * x2 - x3 ≤ 30) ∧
      -- Exact benchmark bilocal ceilings: WWZB_W1 <= 8, Tilt_2 <= 8, Asym_A <= 14/3
      (x0 + 3 * x1 + 3 * x2 - 3 * x3 ≤ 24 ∧
       x0 + 6 * x1 - 3 * x2 - 2 * x3 ≤ 24 ∧
       x0 + 2 * x1 - 3 * x2 ≤ 14)) ∧
    -- Exact volumes, ratios, and integer identity M_0 = 176/15 > 32/3
    (32 * 11 * 15 = 3 * 10 * 176 ∧
     32 * 15 < 3 * 176 ∧
     128 * 3 * 9 = 27 * 32 * 4 ∧
     32 * 3 = 3 * 16 * 2) := by
  refine ⟨by decide, by decide⟩

-- =====================================================================
-- 2. Universal Unitary-Shift Collapse & Degree-3 Fejer-Riesz Identities
-- =====================================================================
-- Theorem 3: Universal 3x3 Gram matrix equality Gram(u1, y0, y1) = Gram(u0, y1, y2)
-- inside the 5x5 S_3-reduced NPA_{AB} matrix (algebraic core of K_{NPA_AB} = K_Q = T_3).
theorem thm_03_unitary_shift_gram_equality_universal (x0 x1 x2 x3 a p : Int) :
    -- Full 5x5 rescaled NPA_{AB} Gram matrix G(i, j) on {u0, u1, y0, y1, y2}
    let G : Fin 5 → Fin 5 → Int := fun i j =>
      match i.val, j.val with
      | 0, 0 => 1  | 0, 1 => a  | 0, 2 => x0 | 0, 3 => x1 | 0, 4 => x2
      | 1, 0 => a  | 1, 1 => 1  | 1, 2 => x1 | 1, 3 => x2 | 1, 4 => x3
      | 2, 0 => x0 | 2, 1 => x1 | 2, 2 => 1  | 2, 3 => a  | 2, 4 => p
      | 3, 0 => x1 | 3, 1 => x2 | 3, 2 => a  | 3, 3 => 1  | 3, 4 => a
      | 4, 0 => x2 | 4, 1 => x3 | 4, 2 => p  | 4, 3 => a  | 4, 4 => 1
      | _, _ => 0
    -- Source triple (u1, y0, y1) = (1, 2, 3) and target triple (u0, y1, y2) = (0, 3, 4)
    let src : Fin 3 → Fin 5 := fun k => match k.val with | 0 => 1 | 1 => 2 | _ => 3
    let dst : Fin 3 → Fin 5 := fun k => match k.val with | 0 => 0 | 1 => 3 | _ => 4
    -- Exact entry-by-entry Gram equality + shift matching all 4 coordinates!
    (∀ i j : Fin 3, G (src i) (src j) = G (dst i) (dst j)) ∧
    (G 0 2 = x0 ∧ G 0 3 = x1 ∧ G 1 2 = x1 ∧ G 0 4 = x2 ∧ G 1 3 = x2 ∧ G 1 4 = x3) := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => rfl | ⟨0, _⟩, ⟨1, _⟩ => rfl | ⟨0, _⟩, ⟨2, _⟩ => rfl
  | ⟨1, _⟩, ⟨0, _⟩ => rfl | ⟨1, _⟩, ⟨1, _⟩ => rfl | ⟨1, _⟩, ⟨2, _⟩ => rfl
  | ⟨2, _⟩, ⟨0, _⟩ => rfl | ⟨2, _⟩, ⟨1, _⟩ => rfl | ⟨2, _⟩, ⟨2, _⟩ => rfl

-- Helper: exact complex inner products for z^k = (t + i*s)^k when t^2 + s^2 = D^2
private theorem trig_power_identities (t s D : Int) (h : t * t + s * s = D * D) :
    let e0r := (1 : Int);                  let e0i := (0 : Int)
    let e1r := t;                          let e1i := s
    let e2r := t * t - s * s;              let e2i := 2 * t * s
    let e3r := t * t * t - 3 * t * s * s;  let e3i := 3 * t * t * s - s * s * s
    (e0r * e0r + e0i * e0i = 1) ∧
    (e1r * e1r + e1i * e1i = D * D) ∧
    (e2r * e2r + e2i * e2i = D * D * (D * D)) ∧
    (e3r * e3r + e3i * e3i = D * D * (D * D) * (D * D)) ∧
    (e0r * e1r + e0i * e1i = t) ∧
    (e1r * e2r + e1i * e2i = D * D * t) ∧
    (e2r * e3r + e2i * e3i = D * D * (D * D) * t) ∧
    (e0r * e2r + e0i * e2i = 2 * (t * t) - D * D) ∧
    (e1r * e3r + e1i * e3i = D * D * (2 * (t * t) - D * D)) ∧
    (e0r * e3r + e0i * e3i = 4 * (t * t * t) - 3 * (D * D * t)) := by
  dsimp only
  have hs2 : s * s = D * D - t * t := by omega
  refine ⟨by omega, h, ?_, ?_, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · -- e2 norm^2
    have h1 : (t * t - s * s) * (t * t - s * s) + (2 * t * s) * (2 * t * s) =
        (t * t + s * s) * (t * t + s * s) := by
      have ha : (t * t - s * s) * (t * t - s * s) =
          t * t * (t * t) - s * s * (t * t) - (t * t * (s * s) - s * s * (s * s)) := by
        simp only [Int.mul_sub, Int.sub_mul]
      have hb : (t * t + s * s) * (t * t + s * s) =
          t * t * (t * t) + s * s * (t * t) + (t * t * (s * s) + s * s * (s * s)) := by
        simp only [Int.mul_add, Int.add_mul]
      have hc : (2 * t * s) * (2 * t * s) = (2 * 2) * (t * t * (s * s)) := by ac_rfl
      have hd : s * s * (t * t) = t * t * (s * s) := by ac_rfl
      omega
    rw [h1, h]
  · -- e3 norm^2: factor as (t^2 + s^2)^3!
    have h1 : (t * t * t - 3 * t * s * s) * (t * t * t - 3 * t * s * s) +
        (3 * t * t * s - s * s * s) * (3 * t * t * s - s * s * s) =
        (t * t + s * s) * (t * t + s * s) * (t * t + s * s) := by
      have ha : (t * t * t - 3 * t * s * s) * (t * t * t - 3 * t * s * s) =
          t * t * t * (t * t * t) - 3 * t * s * s * (t * t * t) -
          (t * t * t * (3 * t * s * s) - 3 * t * s * s * (3 * t * s * s)) := by
        simp only [Int.mul_sub, Int.sub_mul]
      have hb : (3 * t * t * s - s * s * s) * (3 * t * t * s - s * s * s) =
          3 * t * t * s * (3 * t * t * s) - s * s * s * (3 * t * t * s) -
          (3 * t * t * s * (s * s * s) - s * s * s * (s * s * s)) := by
        simp only [Int.mul_sub, Int.sub_mul]
      have hc : (t * t + s * s) * (t * t + s * s) * (t * t + s * s) =
          t * t * (t * t) * (t * t) + s * s * (t * t) * (t * t) +
          (t * t * (s * s) * (t * t) + s * s * (s * s) * (t * t)) +
          (t * t * (t * t) * (s * s) + s * s * (t * t) * (s * s) +
          (t * t * (s * s) * (s * s) + s * s * (s * s) * (s * s))) := by
        simp only [Int.mul_add, Int.add_mul]
      -- Normalize every degree-6 monomial via ac_rfl!
      have m60 : t * t * t * (t * t * t) = t * t * (t * t) * (t * t) := by ac_rfl
      have m42a : 3 * t * s * s * (t * t * t) = 3 * (t * t * (t * t) * (s * s)) := by ac_rfl
      have m42b : t * t * t * (3 * t * s * s) = 3 * (t * t * (t * t) * (s * s)) := by ac_rfl
      have m42c : 3 * t * t * s * (3 * t * t * s) = (3 * 3) * (t * t * (t * t) * (s * s)) := by ac_rfl
      have m42d : s * s * (t * t) * (t * t) = t * t * (t * t) * (s * s) := by ac_rfl
      have m42e : t * t * (s * s) * (t * t) = t * t * (t * t) * (s * s) := by ac_rfl
      have m24a : 3 * t * s * s * (3 * t * s * s) = (3 * 3) * (t * t * (s * s) * (s * s)) := by ac_rfl
      have m24b : s * s * s * (3 * t * t * s) = 3 * (t * t * (s * s) * (s * s)) := by ac_rfl
      have m24c : 3 * t * t * s * (s * s * s) = 3 * (t * t * (s * s) * (s * s)) := by ac_rfl
      have m24d : s * s * (s * s) * (t * t) = t * t * (s * s) * (s * s) := by ac_rfl
      have m24e : s * s * (t * t) * (s * s) = t * t * (s * s) * (s * s) := by ac_rfl
      have m06 : s * s * s * (s * s * s) = s * s * (s * s) * (s * s) := by ac_rfl
      omega
    rw [h1, h]
  · -- e1 . e2
    have h1 : t * (t * t - s * s) + s * (2 * t * s) = (t * t + s * s) * t := by
      have ha : t * (t * t - s * s) = t * (t * t) - t * (s * s) := Int.mul_sub _ _ _
      have hb : (t * t + s * s) * t = t * t * t + s * s * t := Int.add_mul _ _ _
      have m1 : t * (t * t) = t * t * t := by ac_rfl
      have m2 : s * (2 * t * s) = 2 * (s * s * t) := by ac_rfl
      have m3 : t * (s * s) = s * s * t := by ac_rfl
      omega
    rw [h1, h]
  · -- e2 . e3
    have h1 : (t * t - s * s) * (t * t * t - 3 * t * s * s) +
        (2 * t * s) * (3 * t * t * s - s * s * s) =
        (t * t + s * s) * (t * t + s * s) * t := by
      have ha : (t * t - s * s) * (t * t * t - 3 * t * s * s) =
          t * t * (t * t * t) - s * s * (t * t * t) -
          (t * t * (3 * t * s * s) - s * s * (3 * t * s * s)) := by
        simp only [Int.mul_sub, Int.sub_mul]
      have hb : (2 * t * s) * (3 * t * t * s - s * s * s) =
          2 * t * s * (3 * t * t * s) - 2 * t * s * (s * s * s) := Int.mul_sub _ _ _
      have hc : (t * t + s * s) * (t * t + s * s) * t =
          t * t * (t * t) * t + s * s * (t * t) * t +
          (t * t * (s * s) * t + s * s * (s * s) * t) := by
        simp only [Int.mul_add, Int.add_mul]
      have m50 : t * t * (t * t * t) = t * t * (t * t) * t := by ac_rfl
      have m32a : s * s * (t * t * t) = t * t * (s * s) * t := by ac_rfl
      have m32b : t * t * (3 * t * s * s) = 3 * (t * t * (s * s) * t) := by ac_rfl
      have m32c : 2 * t * s * (3 * t * t * s) = (2 * 3) * (t * t * (s * s) * t) := by ac_rfl
      have m32d : s * s * (t * t) * t = t * t * (s * s) * t := by ac_rfl
      have m14a : s * s * (3 * t * s * s) = 3 * (s * s * (s * s) * t) := by ac_rfl
      have m14b : 2 * t * s * (s * s * s) = 2 * (s * s * (s * s) * t) := by ac_rfl
      omega
    rw [h1, h]
  · -- e0 . e2
    omega
  · -- e1 . e3
    have h1 : t * (t * t * t - 3 * t * s * s) + s * (3 * t * t * s - s * s * s) =
        (t * t + s * s) * (2 * (t * t) - (t * t + s * s)) := by
      have ha : t * (t * t * t - 3 * t * s * s) = t * (t * t * t) - t * (3 * t * s * s) := Int.mul_sub _ _ _
      have hb : s * (3 * t * t * s - s * s * s) = s * (3 * t * t * s) - s * (s * s * s) := Int.mul_sub _ _ _
      have hsimp : 2 * (t * t) - (t * t + s * s) = t * t - s * s := by omega
      have hc : (t * t + s * s) * (t * t - s * s) =
          t * t * (t * t) + s * s * (t * t) - (t * t * (s * s) + s * s * (s * s)) := by
        simp only [Int.mul_sub, Int.add_mul]
      have m40 : t * (t * t * t) = t * t * (t * t) := by ac_rfl
      have m22a : t * (3 * t * s * s) = 3 * (t * t * (s * s)) := by ac_rfl
      have m22b : s * (3 * t * t * s) = 3 * (t * t * (s * s)) := by ac_rfl
      have m22c : s * s * (t * t) = t * t * (s * s) := by ac_rfl
      have m04 : s * (s * s * s) = s * s * (s * s) := by ac_rfl
      rw [hsimp]
      omega
    rw [h1, h]
  · -- e0 . e3
    have h1 : 1 * (t * t * t - 3 * t * s * s) + 0 * (3 * t * t * s - s * s * s) =
        t * t * t - 3 * (t * (s * s)) := by
      have m1 : 3 * t * s * s = 3 * (t * (s * s)) := by ac_rfl
      omega
    have h2 : t * (s * s) = D * D * t - t * t * t := by
      rw [hs2, Int.mul_sub]
      have m1 : t * (D * D) = D * D * t := by ac_rfl
      have m2 : t * (t * t) = t * t * t := by ac_rfl
      omega
    omega

-- Helper: universal real-symmetric 4x4 Hermitian quadratic form expansion!
private theorem quad4_hermitian_expand
    (q00 q01 q02 q03 q11 q12 q13 q22 q23 q33 : Int)
    (e0r e0i e1r e1i e2r e2i e3r e3i : Int) :
    let inn (ar ai br bi : Int) : Int := ar * br + ai * bi
    let qSum :=
      (q00 * inn e0r e0i e0r e0i + q01 * inn e0r e0i e1r e1i + q02 * inn e0r e0i e2r e2i + q03 * inn e0r e0i e3r e3i) +
      (q01 * inn e1r e1i e0r e0i + q11 * inn e1r e1i e1r e1i + q12 * inn e1r e1i e2r e2i + q13 * inn e1r e1i e3r e3i) +
      (q02 * inn e2r e2i e0r e0i + q12 * inn e2r e2i e1r e1i + q22 * inn e2r e2i e2r e2i + q23 * inn e2r e2i e3r e3i) +
      (q03 * inn e3r e3i e0r e0i + q13 * inn e3r e3i e1r e1i + q23 * inn e3r e3i e2r e2i + q33 * inn e3r e3i e3r e3i)
    qSum =
      (q00 * inn e0r e0i e0r e0i + q11 * inn e1r e1i e1r e1i + q22 * inn e2r e2i e2r e2i + q33 * inn e3r e3i e3r e3i) +
      2 * (q01 * inn e0r e0i e1r e1i + q12 * inn e1r e1i e2r e2i + q23 * inn e2r e2i e3r e3i) +
      2 * (q02 * inn e0r e0i e2r e2i + q13 * inn e1r e1i e3r e3i) +
      2 * (q03 * inn e0r e0i e3r e3i) := by
  dsimp only
  have s01 : e1r * e0r + e1i * e0i = e0r * e1r + e0i * e1i := by rw [Int.mul_comm e1r e0r, Int.mul_comm e1i e0i]
  have s02 : e2r * e0r + e2i * e0i = e0r * e2r + e0i * e2i := by rw [Int.mul_comm e2r e0r, Int.mul_comm e2i e0i]
  have s03 : e3r * e0r + e3i * e0i = e0r * e3r + e0i * e3i := by rw [Int.mul_comm e3r e0r, Int.mul_comm e3i e0i]
  have s12 : e2r * e1r + e2i * e1i = e1r * e2r + e1i * e2i := by rw [Int.mul_comm e2r e1r, Int.mul_comm e2i e1i]
  have s13 : e3r * e1r + e3i * e1i = e1r * e3r + e1i * e3i := by rw [Int.mul_comm e3r e1r, Int.mul_comm e3i e1i]
  have s23 : e3r * e2r + e3i * e2i = e2r * e3r + e2i * e3i := by rw [Int.mul_comm e3r e2r, Int.mul_comm e3i e2i]
  rw [s01, s02, s03, s12, s13, s23]
  omega

-- Theorem 4: Universal degree-3 polynomial modulus squared identity on the unit circle T.
theorem thm_04_fejer_riesz_gram_polynomial_identity_universal
    (w0 w1 w2 w3 t s D : Int) (h : t * t + s * s = D * D) :
    let e0r := D * D * D;                        let e0i := (0 : Int)
    let e1r := D * D * t;                        let e1i := D * D * s
    let e2r := D * (t * t - s * s);              let e2i := D * (2 * t * s)
    let e3r := t * t * t - 3 * t * s * s;        let e3i := 3 * t * t * s - s * s * s
    let pr := w0 * e0r + w1 * e1r + w2 * e2r + w3 * e3r
    let pi := w0 * e0i + w1 * e1i + w2 * e2i + w3 * e3i
    let D6 := D * D * (D * D) * (D * D)
    let c0 := w0 * w0 + w1 * w1 + w2 * w2 + w3 * w3
    let c1 := w0 * w1 + w1 * w2 + w2 * w3
    let c2 := w0 * w2 + w1 * w3
    let c3 := w0 * w3
    pr * pr + pi * pi =
      D6 * c0 +
      2 * (D * D * (D * D) * D * t) * c1 +
      2 * (D * D * (D * D) * (2 * (t * t) - D * D)) * c2 +
      2 * (D * D * D * (4 * (t * t * t) - 3 * (D * D * t))) * c3 := by
  dsimp only
  have htr := trig_power_identities t s D h
  rcases htr with ⟨n0, n1, n2, n3, i01, i12, i23, i02, i13, i03⟩
  -- Factor |w0 e0 + w1 e1 + w2 e2 + w3 e3|^2 into pairwise inner products!
  have hsq : ∀ (a0 a1 a2 a3 b0 b1 b2 b3 : Int),
      (a0 + a1 + a2 + a3) * (a0 + a1 + a2 + a3) + (b0 + b1 + b2 + b3) * (b0 + b1 + b2 + b3) =
      (a0 * a0 + b0 * b0) + (a1 * a1 + b1 * b1) + (a2 * a2 + b2 * b2) + (a3 * a3 + b3 * b3) +
      2 * ((a0 * a1 + b0 * b1) + (a1 * a2 + b1 * b2) + (a2 * a3 + b2 * b3)) +
      2 * ((a0 * a2 + b0 * b2) + (a1 * a3 + b1 * b3)) +
      2 * (a0 * a3 + b0 * b3) := by
    intro a0 a1 a2 a3 b0 b1 b2 b3
    have ha : (a0 + a1 + a2 + a3) * (a0 + a1 + a2 + a3) =
        a0 * a0 + a1 * a0 + a2 * a0 + a3 * a0 +
        (a0 * a1 + a1 * a1 + a2 * a1 + a3 * a1) +
        (a0 * a2 + a1 * a2 + a2 * a2 + a3 * a2) +
        (a0 * a3 + a1 * a3 + a2 * a3 + a3 * a3) := by simp only [Int.mul_add, Int.add_mul]
    have hb : (b0 + b1 + b2 + b3) * (b0 + b1 + b2 + b3) =
        b0 * b0 + b1 * b0 + b2 * b0 + b3 * b0 +
        (b0 * b1 + b1 * b1 + b2 * b1 + b3 * b1) +
        (b0 * b2 + b1 * b2 + b2 * b2 + b3 * b2) +
        (b0 * b3 + b1 * b3 + b2 * b3 + b3 * b3) := by simp only [Int.mul_add, Int.add_mul]
    have ca01 : a1 * a0 = a0 * a1 := Int.mul_comm _ _
    have ca02 : a2 * a0 = a0 * a2 := Int.mul_comm _ _
    have ca03 : a3 * a0 = a0 * a3 := Int.mul_comm _ _
    have ca12 : a2 * a1 = a1 * a2 := Int.mul_comm _ _
    have ca13 : a3 * a1 = a1 * a3 := Int.mul_comm _ _
    have ca23 : a3 * a2 = a2 * a3 := Int.mul_comm _ _
    have cb01 : b1 * b0 = b0 * b1 := Int.mul_comm _ _
    have cb02 : b2 * b0 = b0 * b2 := Int.mul_comm _ _
    have cb03 : b3 * b0 = b0 * b3 := Int.mul_comm _ _
    have cb12 : b2 * b1 = b1 * b2 := Int.mul_comm _ _
    have cb13 : b3 * b1 = b1 * b3 := Int.mul_comm _ _
    have cb23 : b3 * b2 = b2 * b3 := Int.mul_comm _ _
    omega
  rw [hsq]
  -- Reduce every pairwise inner product to D-powers * trig_power_identities!
  have D6def : D * D * (D * D) * (D * D) = D * D * D * (D * D * D) := by ac_rfl
  have p00 : w0 * (D * D * D) * (w0 * (D * D * D)) + w0 * 0 * (w0 * 0) = D * D * (D * D) * (D * D) * (w0 * w0) := by
    have : w0 * 0 * (w0 * 0) = 0 := by omega
    rw [this]; ac_rfl
  have p11 : w1 * (D * D * t) * (w1 * (D * D * t)) + w1 * (D * D * s) * (w1 * (D * D * s)) =
      D * D * (D * D) * (D * D) * (w1 * w1) := by
    have hf : w1 * (D * D * t) * (w1 * (D * D * t)) + w1 * (D * D * s) * (w1 * (D * D * s)) =
        (D * D * (D * D) * (w1 * w1)) * (t * t + s * s) := by
      rw [Int.mul_add]
      have a1 : w1 * (D * D * t) * (w1 * (D * D * t)) = D * D * (D * D) * (w1 * w1) * (t * t) := by ac_rfl
      have a2 : w1 * (D * D * s) * (w1 * (D * D * s)) = D * D * (D * D) * (w1 * w1) * (s * s) := by ac_rfl
      omega
    rw [hf, n1]; ac_rfl
  have p22 : w2 * (D * (t * t - s * s)) * (w2 * (D * (t * t - s * s))) +
      w2 * (D * (2 * t * s)) * (w2 * (D * (2 * t * s))) = D * D * (D * D) * (D * D) * (w2 * w2) := by
    have hf : w2 * (D * (t * t - s * s)) * (w2 * (D * (t * t - s * s))) +
        w2 * (D * (2 * t * s)) * (w2 * (D * (2 * t * s))) =
        (D * D * (w2 * w2)) * ((t * t - s * s) * (t * t - s * s) + (2 * t * s) * (2 * t * s)) := by
      rw [Int.mul_add]
      have a1 : w2 * (D * (t * t - s * s)) * (w2 * (D * (t * t - s * s))) =
          D * D * (w2 * w2) * ((t * t - s * s) * (t * t - s * s)) := by ac_rfl
      have a2 : w2 * (D * (2 * t * s)) * (w2 * (D * (2 * t * s))) =
          D * D * (w2 * w2) * ((2 * t * s) * (2 * t * s)) := by ac_rfl
      omega
    rw [hf, n2]; ac_rfl
  have p33 : w3 * (t * t * t - 3 * t * s * s) * (w3 * (t * t * t - 3 * t * s * s)) +
      w3 * (3 * t * t * s - s * s * s) * (w3 * (3 * t * t * s - s * s * s)) =
      D * D * (D * D) * (D * D) * (w3 * w3) := by
    have hf : w3 * (t * t * t - 3 * t * s * s) * (w3 * (t * t * t - 3 * t * s * s)) +
        w3 * (3 * t * t * s - s * s * s) * (w3 * (3 * t * t * s - s * s * s)) =
        (w3 * w3) * ((t * t * t - 3 * t * s * s) * (t * t * t - 3 * t * s * s) +
          (3 * t * t * s - s * s * s) * (3 * t * t * s - s * s * s)) := by
      rw [Int.mul_add]
      have a1 : w3 * (t * t * t - 3 * t * s * s) * (w3 * (t * t * t - 3 * t * s * s)) =
          w3 * w3 * ((t * t * t - 3 * t * s * s) * (t * t * t - 3 * t * s * s)) := by ac_rfl
      have a2 : w3 * (3 * t * t * s - s * s * s) * (w3 * (3 * t * t * s - s * s * s)) =
          w3 * w3 * ((3 * t * t * s - s * s * s) * (3 * t * t * s - s * s * s)) := by ac_rfl
      omega
    rw [hf, n3]; ac_rfl
  have p01 : w0 * (D * D * D) * (w1 * (D * D * t)) + w0 * 0 * (w1 * (D * D * s)) =
      (D * D * (D * D) * D * t) * (w0 * w1) := by
    have : w0 * 0 * (w1 * (D * D * s)) = 0 := by omega
    rw [this]; ac_rfl
  have p12 : w1 * (D * D * t) * (w2 * (D * (t * t - s * s))) + w1 * (D * D * s) * (w2 * (D * (2 * t * s))) =
      (D * D * (D * D) * D * t) * (w1 * w2) := by
    have hf : w1 * (D * D * t) * (w2 * (D * (t * t - s * s))) + w1 * (D * D * s) * (w2 * (D * (2 * t * s))) =
        (D * D * D * (w1 * w2)) * (t * (t * t - s * s) + s * (2 * t * s)) := by
      rw [Int.mul_add]
      have a1 : w1 * (D * D * t) * (w2 * (D * (t * t - s * s))) =
          D * D * D * (w1 * w2) * (t * (t * t - s * s)) := by ac_rfl
      have a2 : w1 * (D * D * s) * (w2 * (D * (2 * t * s))) =
          D * D * D * (w1 * w2) * (s * (2 * t * s)) := by ac_rfl
      omega
    rw [hf, i12]; ac_rfl
  have p23 : w2 * (D * (t * t - s * s)) * (w3 * (t * t * t - 3 * t * s * s)) +
      w2 * (D * (2 * t * s)) * (w3 * (3 * t * t * s - s * s * s)) =
      (D * D * (D * D) * D * t) * (w2 * w3) := by
    have hf : w2 * (D * (t * t - s * s)) * (w3 * (t * t * t - 3 * t * s * s)) +
        w2 * (D * (2 * t * s)) * (w3 * (3 * t * t * s - s * s * s)) =
        (D * (w2 * w3)) * ((t * t - s * s) * (t * t * t - 3 * t * s * s) +
          (2 * t * s) * (3 * t * t * s - s * s * s)) := by
      rw [Int.mul_add]
      have a1 : w2 * (D * (t * t - s * s)) * (w3 * (t * t * t - 3 * t * s * s)) =
          D * (w2 * w3) * ((t * t - s * s) * (t * t * t - 3 * t * s * s)) := by ac_rfl
      have a2 : w2 * (D * (2 * t * s)) * (w3 * (3 * t * t * s - s * s * s)) =
          D * (w2 * w3) * ((2 * t * s) * (3 * t * t * s - s * s * s)) := by ac_rfl
      omega
    rw [hf, i23]; ac_rfl
  have p02 : w0 * (D * D * D) * (w2 * (D * (t * t - s * s))) + w0 * 0 * (w2 * (D * (2 * t * s))) =
      (D * D * (D * D) * (2 * (t * t) - D * D)) * (w0 * w2) := by
    have hz : w0 * 0 * (w2 * (D * (2 * t * s))) = 0 := by omega
    have hts : t * t - s * s = 2 * (t * t) - D * D := by omega
    rw [hz, hts, Int.add_zero]; ac_rfl
  have p13 : w1 * (D * D * t) * (w3 * (t * t * t - 3 * t * s * s)) +
      w1 * (D * D * s) * (w3 * (3 * t * t * s - s * s * s)) =
      (D * D * (D * D) * (2 * (t * t) - D * D)) * (w1 * w3) := by
    have hf : w1 * (D * D * t) * (w3 * (t * t * t - 3 * t * s * s)) +
        w1 * (D * D * s) * (w3 * (3 * t * t * s - s * s * s)) =
        (D * D * (w1 * w3)) * (t * (t * t * t - 3 * t * s * s) + s * (3 * t * t * s - s * s * s)) := by
      rw [Int.mul_add]
      have a1 : w1 * (D * D * t) * (w3 * (t * t * t - 3 * t * s * s)) =
          D * D * (w1 * w3) * (t * (t * t * t - 3 * t * s * s)) := by ac_rfl
      have a2 : w1 * (D * D * s) * (w3 * (3 * t * t * s - s * s * s)) =
          D * D * (w1 * w3) * (s * (3 * t * t * s - s * s * s)) := by ac_rfl
      omega
    rw [hf, i13]; ac_rfl
  have p03 : w0 * (D * D * D) * (w3 * (t * t * t - 3 * t * s * s)) +
      w0 * 0 * (w3 * (3 * t * t * s - s * s * s)) =
      (D * D * D * (4 * (t * t * t) - 3 * (D * D * t))) * (w0 * w3) := by
    have hz : w0 * 0 * (w3 * (3 * t * t * s - s * s * s)) = 0 := by omega
    have hts : t * t * t - 3 * t * s * s = 4 * (t * t * t) - 3 * (D * D * t) := by
      have : 1 * (t * t * t - 3 * t * s * s) + 0 * (3 * t * t * s - s * s * s) =
          4 * (t * t * t) - 3 * (D * D * t) := i03
      omega
    rw [hz, hts, Int.add_zero]; ac_rfl
  rw [p00, p11, p22, p33, p01, p12, p23, p02, p13, p03]
  simp only [Int.mul_add]
  have k1 : 2 * (D * D * (D * D) * D * t * (w0 * w1)) = 2 * (D * D * (D * D) * D * t) * (w0 * w1) := by ac_rfl
  have k2 : 2 * (D * D * (D * D) * D * t * (w1 * w2)) = 2 * (D * D * (D * D) * D * t) * (w1 * w2) := by ac_rfl
  have k3 : 2 * (D * D * (D * D) * D * t * (w2 * w3)) = 2 * (D * D * (D * D) * D * t) * (w2 * w3) := by ac_rfl
  have k4 : 2 * (D * D * (D * D) * (2 * (t * t) - D * D) * (w0 * w2)) = 2 * (D * D * (D * D) * (2 * (t * t) - D * D)) * (w0 * w2) := by ac_rfl
  have k5 : 2 * (D * D * (D * D) * (2 * (t * t) - D * D) * (w1 * w3)) = 2 * (D * D * (D * D) * (2 * (t * t) - D * D)) * (w1 * w3) := by ac_rfl
  have k6 : 2 * (D * D * D * (4 * (t * t * t) - 3 * (D * D * t)) * (w0 * w3)) = 2 * (D * D * D * (4 * (t * t * t) - 3 * (D * D * t))) * (w0 * w3) := by ac_rfl
  omega

-- Theorem 5: Universal 4x4 Fejer-Riesz Hermitian quadratic form identity on the unit circle T!
theorem thm_05_fejer_riesz_4x4_quadratic_form_universal
    (q00 q01 q02 q03 q11 q12 q13 q22 q23 q33 t s D : Int) (h : t * t + s * s = D * D) :
    let e0r := D * D * D;                        let e0i := (0 : Int)
    let e1r := D * D * t;                        let e1i := D * D * s
    let e2r := D * (t * t - s * s);              let e2i := D * (2 * t * s)
    let e3r := t * t * t - 3 * t * s * s;        let e3i := 3 * t * t * s - s * s * s
    let inn (ar ai br bi : Int) : Int := ar * br + ai * bi
    let qForm :=
      (q00 * inn e0r e0i e0r e0i + q01 * inn e0r e0i e1r e1i + q02 * inn e0r e0i e2r e2i + q03 * inn e0r e0i e3r e3i) +
      (q01 * inn e1r e1i e0r e0i + q11 * inn e1r e1i e1r e1i + q12 * inn e1r e1i e2r e2i + q13 * inn e1r e1i e3r e3i) +
      (q02 * inn e2r e2i e0r e0i + q12 * inn e2r e2i e1r e1i + q22 * inn e2r e2i e2r e2i + q23 * inn e2r e2i e3r e3i) +
      (q03 * inn e3r e3i e0r e0i + q13 * inn e3r e3i e1r e1i + q23 * inn e3r e3i e2r e2i + q33 * inn e3r e3i e3r e3i)
    let D6 := D * D * (D * D) * (D * D)
    qForm =
      D6 * (q00 + q11 + q22 + q33) +
      2 * (D * D * (D * D) * D * t) * (q01 + q12 + q23) +
      2 * (D * D * (D * D) * (2 * (t * t) - D * D)) * (q02 + q13) +
      2 * (D * D * D * (4 * (t * t * t) - 3 * (D * D * t))) * q03 := by
  dsimp only
  rw [quad4_hermitian_expand q00 q01 q02 q03 q11 q12 q13 q22 q23 q33]
  dsimp only
  have htr := trig_power_identities t s D h
  rcases htr with ⟨n0, n1, n2, n3, i01, i12, i23, i02, i13, i03⟩
  have c00 : D * D * D * (D * D * D) + 0 * 0 = D * D * (D * D) * (D * D) := by ac_rfl
  have c11 : D * D * t * (D * D * t) + D * D * s * (D * D * s) = D * D * (D * D) * (D * D) := by
    have hf : D * D * t * (D * D * t) + D * D * s * (D * D * s) = (D * D * (D * D)) * (t * t + s * s) := by
      rw [Int.mul_add]
      have a1 : D * D * t * (D * D * t) = D * D * (D * D) * (t * t) := by ac_rfl
      have a2 : D * D * s * (D * D * s) = D * D * (D * D) * (s * s) := by ac_rfl
      omega
    rw [hf, n1]
  have c22 : D * (t * t - s * s) * (D * (t * t - s * s)) + D * (2 * t * s) * (D * (2 * t * s)) =
      D * D * (D * D) * (D * D) := by
    have hf : D * (t * t - s * s) * (D * (t * t - s * s)) + D * (2 * t * s) * (D * (2 * t * s)) =
        (D * D) * ((t * t - s * s) * (t * t - s * s) + (2 * t * s) * (2 * t * s)) := by
      rw [Int.mul_add]
      have a1 : D * (t * t - s * s) * (D * (t * t - s * s)) = D * D * ((t * t - s * s) * (t * t - s * s)) := by ac_rfl
      have a2 : D * (2 * t * s) * (D * (2 * t * s)) = D * D * ((2 * t * s) * (2 * t * s)) := by ac_rfl
      omega
    rw [hf, n2]; ac_rfl
  have c01 : D * D * D * (D * D * t) + 0 * (D * D * s) = D * D * (D * D) * D * t := by
    have : 0 * (D * D * s) = 0 := by omega
    rw [this]; ac_rfl
  have c12 : D * D * t * (D * (t * t - s * s)) + D * D * s * (D * (2 * t * s)) = D * D * (D * D) * D * t := by
    have hf : D * D * t * (D * (t * t - s * s)) + D * D * s * (D * (2 * t * s)) =
        (D * D * D) * (t * (t * t - s * s) + s * (2 * t * s)) := by
      rw [Int.mul_add]
      have a1 : D * D * t * (D * (t * t - s * s)) = D * D * D * (t * (t * t - s * s)) := by ac_rfl
      have a2 : D * D * s * (D * (2 * t * s)) = D * D * D * (s * (2 * t * s)) := by ac_rfl
      omega
    rw [hf, i12]; ac_rfl
  have c23 : D * (t * t - s * s) * (t * t * t - 3 * t * s * s) + D * (2 * t * s) * (3 * t * t * s - s * s * s) =
      D * D * (D * D) * D * t := by
    have hf : D * (t * t - s * s) * (t * t * t - 3 * t * s * s) + D * (2 * t * s) * (3 * t * t * s - s * s * s) =
        D * ((t * t - s * s) * (t * t * t - 3 * t * s * s) + (2 * t * s) * (3 * t * t * s - s * s * s)) := by
      rw [Int.mul_add]
      have a1 : D * (t * t - s * s) * (t * t * t - 3 * t * s * s) =
          D * ((t * t - s * s) * (t * t * t - 3 * t * s * s)) := by ac_rfl
      have a2 : D * (2 * t * s) * (3 * t * t * s - s * s * s) =
          D * ((2 * t * s) * (3 * t * t * s - s * s * s)) := by ac_rfl
      omega
    rw [hf, i23]; ac_rfl
  have c02 : D * D * D * (D * (t * t - s * s)) + 0 * (D * (2 * t * s)) =
      D * D * (D * D) * (2 * (t * t) - D * D) := by
    have hz : 0 * (D * (2 * t * s)) = 0 := by omega
    have hts : t * t - s * s = 2 * (t * t) - D * D := by omega
    rw [hz, hts, Int.add_zero]; ac_rfl
  have c13 : D * D * t * (t * t * t - 3 * t * s * s) + D * D * s * (3 * t * t * s - s * s * s) =
      D * D * (D * D) * (2 * (t * t) - D * D) := by
    have hf : D * D * t * (t * t * t - 3 * t * s * s) + D * D * s * (3 * t * t * s - s * s * s) =
        (D * D) * (t * (t * t * t - 3 * t * s * s) + s * (3 * t * t * s - s * s * s)) := by
      rw [Int.mul_add]
      have a1 : D * D * t * (t * t * t - 3 * t * s * s) = D * D * (t * (t * t * t - 3 * t * s * s)) := by ac_rfl
      have a2 : D * D * s * (3 * t * t * s - s * s * s) = D * D * (s * (3 * t * t * s - s * s * s)) := by ac_rfl
      omega
    rw [hf, i13]; ac_rfl
  have c03 : D * D * D * (t * t * t - 3 * t * s * s) + 0 * (3 * t * t * s - s * s * s) =
      D * D * D * (4 * (t * t * t) - 3 * (D * D * t)) := by
    have hz : 0 * (3 * t * t * s - s * s * s) = 0 := by omega
    have hts : t * t * t - 3 * t * s * s = 4 * (t * t * t) - 3 * (D * D * t) := by
      have : 1 * (t * t * t - 3 * t * s * s) + 0 * (3 * t * t * s - s * s * s) =
          4 * (t * t * t) - 3 * (D * D * t) := i03
      omega
    rw [hz, hts, Int.add_zero]
  rw [c00, c11, c22, n3, c01, c12, c23, c02, c13, c03]
  have m0 : q00 * (D * D * (D * D) * (D * D)) + q11 * (D * D * (D * D) * (D * D)) +
      q22 * (D * D * (D * D) * (D * D)) + q33 * (D * D * (D * D) * (D * D)) =
      D * D * (D * D) * (D * D) * (q00 + q11 + q22 + q33) := by
    simp only [Int.mul_add]
    have a0 : q00 * (D * D * (D * D) * (D * D)) = D * D * (D * D) * (D * D) * q00 := Int.mul_comm _ _
    have a1 : q11 * (D * D * (D * D) * (D * D)) = D * D * (D * D) * (D * D) * q11 := Int.mul_comm _ _
    have a2 : q22 * (D * D * (D * D) * (D * D)) = D * D * (D * D) * (D * D) * q22 := Int.mul_comm _ _
    have a3 : q33 * (D * D * (D * D) * (D * D)) = D * D * (D * D) * (D * D) * q33 := Int.mul_comm _ _
    omega
  have m1 : q01 * (D * D * (D * D) * D * t) + q12 * (D * D * (D * D) * D * t) + q23 * (D * D * (D * D) * D * t) =
      (D * D * (D * D) * D * t) * (q01 + q12 + q23) := by
    simp only [Int.mul_add]
    have a1 : q01 * (D * D * (D * D) * D * t) = D * D * (D * D) * D * t * q01 := Int.mul_comm _ _
    have a2 : q12 * (D * D * (D * D) * D * t) = D * D * (D * D) * D * t * q12 := Int.mul_comm _ _
    have a3 : q23 * (D * D * (D * D) * D * t) = D * D * (D * D) * D * t * q23 := Int.mul_comm _ _
    omega
  have m2 : q02 * (D * D * (D * D) * (2 * (t * t) - D * D)) + q13 * (D * D * (D * D) * (2 * (t * t) - D * D)) =
      (D * D * (D * D) * (2 * (t * t) - D * D)) * (q02 + q13) := by
    simp only [Int.mul_add]
    have a1 : q02 * (D * D * (D * D) * (2 * (t * t) - D * D)) = D * D * (D * D) * (2 * (t * t) - D * D) * q02 := Int.mul_comm _ _
    have a2 : q13 * (D * D * (D * D) * (2 * (t * t) - D * D)) = D * D * (D * D) * (2 * (t * t) - D * D) * q13 := Int.mul_comm _ _
    omega
  have m3 : q03 * (D * D * D * (4 * (t * t * t) - 3 * (D * D * t))) =
      (D * D * D * (4 * (t * t * t) - 3 * (D * D * t))) * q03 := Int.mul_comm _ _
  rw [m0, m1, m2, m3]
  have r1 : 2 * (D * D * (D * D) * D * t * (q01 + q12 + q23)) =
      2 * (D * D * (D * D) * D * t) * (q01 + q12 + q23) := (Int.mul_assoc _ _ _).symm
  have r2 : 2 * (D * D * (D * D) * (2 * (t * t) - D * D) * (q02 + q13)) =
      2 * (D * D * (D * D) * (2 * (t * t) - D * D)) * (q02 + q13) := (Int.mul_assoc _ _ _).symm
  have r3 : 2 * (D * D * D * (4 * (t * t * t) - 3 * (D * D * t)) * q03) =
      2 * (D * D * D * (4 * (t * t * t) - 3 * (D * D * t))) * q03 := (Int.mul_assoc _ _ _).symm
  rw [r1, r2, r3]

-- =====================================================================
-- 3. Universal Exact Quantum & Bi-Quantum Ceilings on All 7 Benchmark Rays
-- =====================================================================
-- Helper for universal cubic expansion (a*t + b*D)^2 * (c*t + d*D)
private theorem cubic_sq_expand (a b c d t D : Int) :
    (a * t + b * D) * (a * t + b * D) * (c * t + d * D) =
    (a * a * c) * (t * t * t) +
    (a * a * d + 2 * a * b * c) * (D * t * t) +
    (2 * a * b * d + b * b * c) * (D * D * t) +
    (b * b * d) * (D * D * D) := by
  have hsq : (a * t + b * D) * (a * t + b * D) =
      a * a * (t * t) + 2 * a * b * (D * t) + b * b * (D * D) := by
    have h0 : (a * t + b * D) * (a * t + b * D) =
        a * t * (a * t) + b * D * (a * t) + (a * t * (b * D) + b * D * (b * D)) := by
      simp only [Int.mul_add, Int.add_mul]
    have m1 : a * t * (a * t) = a * a * (t * t) := by ac_rfl
    have m2 : b * D * (a * t) = a * b * (D * t) := by ac_rfl
    have m3 : a * t * (b * D) = a * b * (D * t) := by ac_rfl
    have m4 : b * D * (b * D) = b * b * (D * D) := by ac_rfl
    have m5 : 2 * a * b * (D * t) = 2 * (a * b * (D * t)) := by ac_rfl
    omega
  rw [hsq]
  have h0 : (a * a * (t * t) + 2 * a * b * (D * t) + b * b * (D * D)) * (c * t + d * D) =
      a * a * (t * t) * (c * t) + 2 * a * b * (D * t) * (c * t) + b * b * (D * D) * (c * t) +
      (a * a * (t * t) * (d * D) + 2 * a * b * (D * t) * (d * D) + b * b * (D * D) * (d * D)) := by
    simp only [Int.mul_add, Int.add_mul]
  have hR : (a * a * c) * (t * t * t) +
      (a * a * d + 2 * a * b * c) * (D * t * t) +
      (2 * a * b * d + b * b * c) * (D * D * t) +
      (b * b * d) * (D * D * D) =
      a * a * c * (t * t * t) + (a * a * d * (D * t * t) + 2 * a * b * c * (D * t * t)) +
      (2 * a * b * d * (D * D * t) + b * b * c * (D * D * t)) + b * b * d * (D * D * D) := by
    simp only [Int.add_mul]
  have m1 : a * a * (t * t) * (c * t) = a * a * c * (t * t * t) := by ac_rfl
  have m2 : a * a * (t * t) * (d * D) = a * a * d * (D * t * t) := by ac_rfl
  have m3 : 2 * a * b * (D * t) * (c * t) = 2 * a * b * c * (D * t * t) := by ac_rfl
  have m4 : 2 * a * b * (D * t) * (d * D) = 2 * a * b * d * (D * D * t) := by ac_rfl
  have m5 : b * b * (D * D) * (c * t) = b * b * c * (D * D * t) := by ac_rfl
  have m6 : b * b * (D * D) * (d * D) = b * b * d * (D * D * D) := by ac_rfl
  omega

-- Theorem 6: Universal Svetlichny ceiling |P_Svet(e^{i th})|^2 <= 32 = (4*sqrt(2))^2.
theorem thm_06_svetlichny_universal_4sqrt2_bound (D t : Int) :
    let c2 := 2 * (t * t) - D * D
    let c3 := 4 * (t * t * t) - 3 * (D * D * t)
    32 * (D * D * D) - (20 * (D * D * D) - 6 * (D * D * t) - 12 * (D * c2) - 2 * c3) =
    8 * ((1 * t + 0 * D) * (1 * t + 0 * D) * (1 * t + 3 * D)) := by
  dsimp only
  rw [cubic_sq_expand 1 0 1 3 t D]
  have h1 : D * (2 * (t * t) - D * D) = 2 * (D * t * t) - D * D * D := by
    rw [Int.mul_sub]
    have : D * (2 * (t * t)) = 2 * (D * t * t) := by ac_rfl
    have : D * (D * D) = D * D * D := by ac_rfl
    omega
  omega

-- Theorem 7: Universal WWZB W_1 = (1,3,3,-3) exact rational ceiling 20/3 (400/9).
theorem thm_07_wwzb_w1_universal_20_over_3_bound (D t : Int) :
    let c2 := 2 * (t * t) - D * D
    let c3 := 4 * (t * t * t) - 3 * (D * D * t)
    400 * (D * D * D) - 9 * (28 * (D * D * D) + 6 * (D * D * t) - 12 * (D * c2) - 6 * c3) =
    8 * ((3 * t + (-1) * D) * (3 * t + (-1) * D) * (3 * t + 5 * D)) := by
  dsimp only
  rw [cubic_sq_expand 3 (-1) 3 5 t D]
  have h1 : D * (2 * (t * t) - D * D) = 2 * (D * t * t) - D * D * D := by
    rw [Int.mul_sub]
    have : D * (2 * (t * t)) = 2 * (D * t * t) := by ac_rfl
    have : D * (D * D) = D * D * D := by ac_rfl
    omega
  omega

/-- Exact quadratic ring Z[sqrt(3)] for F_10 = (1, 3, 9, -3). -/
structure Z3 where
  a : Int
  b : Int
deriving DecidableEq, Repr

namespace Z3
def zero : Z3 := ⟨0, 0⟩
def ofInt (n : Int) : Z3 := ⟨n, 0⟩
def s3 : Z3 := ⟨0, 1⟩
def add (x y : Z3) : Z3 := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : Z3) : Z3 := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : Z3) : Z3 := ⟨x.a * y.a + 3 * x.b * y.b, x.a * y.b + x.b * y.a⟩
end Z3

-- Theorem 8: Universal degree-10 bilocal facet F_10 = (1,3,9,-3) exact radical ceiling
-- sqrt(100 + 16/sqrt(3)) in Z[sqrt(3)] (cleared by 3*sqrt(3)) + rational bracket > 10!
theorem thm_08_f10_universal_cubic_radical_bound :
    -- (a) Universal cubic factorization over Z[sqrt(3)] (cleared by 3*sqrt(3)):
    --     (300*sqrt(3) + 48)*D^3 - 3*sqrt(3)*(100*D^3 + 24*D^2*t - 24*t^3)
    --     == 8 * (sqrt(3)*t - D)^2 * (sqrt(3)*t + 2*D) * ... wait:
    --     (3*t - sqrt(3)*D)^2 * (3*t + 2*sqrt(3)*D) = 27*t^3 - 27*D^2*t + 6*sqrt(3)*D^3;
    --     multiplying by 8/9: 3*(100 + 16/sqrt(3)) = 300 + 16*sqrt(3):
    --     (300 + 16*sqrt(3))*D^3 - 3*(100*D^3 + 24*D^2*t - 24*t^3)
    --     = 72*t^3 - 72*D^2*t + 16*sqrt(3)*D^3 = 8*(9*t^3 - 9*D^2*t + 2*sqrt(3)*D^3)
    --     AND in Z[sqrt(3)]: (3*t - sqrt(3)*D)^2 * (3*t + 2*sqrt(3)*D) = 3*(9*t^3 - 9*D^2*t + 2*sqrt(3)*D^3)!!
    (∀ D t : Int,
      let lhs := Z3.sub (Z3.mul ⟨300, 16⟩ (Z3.ofInt (D * D * D)))
                        (Z3.ofInt (3 * (100 * (D * D * D) + 24 * (D * D * t) - 24 * (t * t * t))))
      let f1 := Z3.sub (Z3.ofInt (3 * t)) (Z3.mul Z3.s3 (Z3.ofInt D))
      let f2 := Z3.add (Z3.ofInt (3 * t)) (Z3.mul ⟨0, 2⟩ (Z3.ofInt D))
      Z3.mul (Z3.ofInt 3) lhs = Z3.mul (Z3.ofInt 8) (Z3.mul (Z3.mul f1 f1) f2)) ∧
    -- (b) Exact rational bracket: 10 < 10.45167949 < sqrt(100 + 16/sqrt(3)) < 10.45167950 < 16
    (let s3lo : Int := 1732050807
     let s3hi : Int := 1732050808
     let sc9  : Int := 1000000000
     let flo  : Int := 1045167949
     let fhi  : Int := 1045167950
     let sc8  : Int := 100000000
     s3lo * s3lo < 3 * sc9 * sc9 ∧ 3 * sc9 * sc9 < s3hi * s3hi ∧
     flo * flo * s3hi < (100 * s3hi + 16 * sc9) * sc8 * sc8 ∧
     (100 * s3lo + 16 * sc9) * sc8 * sc8 < fhi * fhi * s3lo ∧
     10 * sc8 < flo ∧ fhi < 16 * sc8) := by
  refine ⟨?_, by decide⟩
  intro D t
  dsimp only [Z3.mul, Z3.add, Z3.sub, Z3.ofInt, Z3.s3]
  refine congr (congrArg Z3.mk ?_) ?_
  · -- Real component: 3*(0 - 3*(24*D^2*t - 24*t^3)) = 8*(27*t^3 - 27*D^2*t)
    have m2 : 3 * t * (3 * t) * (3 * t) = 27 * (t * t * t) := by ac_rfl
    have m3 : 3 * (0 - D) * (0 - D) = 3 * (D * D) := by
      have : (0 - D) * (0 - D) = D * D := by
        have : 0 - D = -D := by omega
        rw [this, Int.neg_mul_neg]
      rw [Int.mul_assoc, this]
    have m4 : (3 * t * (3 * t) + 3 * (0 - D) * (0 - D)) * (3 * t) =
        27 * (t * t * t) + 9 * (D * D * t) := by
      rw [Int.add_mul, m2, m3]
      have : 3 * (D * D) * (3 * t) = (3 * 3) * (D * D * t) := by ac_rfl
      omega
    have m5 : 3 * (3 * t * (0 - D) + (0 - D) * (3 * t)) * (2 * D) = -36 * (D * D * t) := by
      have ha : 3 * t * (0 - D) + (0 - D) * (3 * t) = -(6 * (D * t)) := by
        have hneg : 0 - D = -D := by omega
        rw [hneg, Int.mul_neg, Int.neg_mul]
        have : 3 * t * D = 3 * (D * t) := by ac_rfl
        have : D * (3 * t) = 3 * (D * t) := by ac_rfl
        omega
      rw [ha, Int.mul_neg, Int.neg_mul]
      have : 3 * (6 * (D * t)) * (2 * D) = (3 * 6 * 2) * (D * D * t) := by ac_rfl
      omega
    simp only [Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add, Int.sub_zero, Int.one_mul]
    rw [m4, m5]
    omega
  · -- sqrt(3) component: 3*(16*D^3) = 8*(6*D^3)
    have hneg : 0 - D = -D := by omega
    simp only [Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add, Int.sub_zero, Int.one_mul]
    rw [hneg]
    have m1 : (3 * t * (3 * t) + 3 * (-D) * (-D)) * (2 * D) =
        18 * (D * t * t) + 6 * (D * D * D) := by
      rw [Int.add_mul]
      have a1 : 3 * t * (3 * t) * (2 * D) = (3 * 3 * 2) * (D * t * t) := by ac_rfl
      have a2 : 3 * (-D) * (-D) * (2 * D) = (3 * 2) * (D * D * D) := by
        rw [Int.mul_assoc 3 (-D) (-D), Int.neg_mul_neg]
        ac_rfl
      omega
    have m2 : (3 * t * (-D) + (-D) * (3 * t)) * (3 * t) = -18 * (D * t * t) := by
      rw [Int.mul_neg, Int.neg_mul]
      have a1 : 3 * t * D = 3 * (D * t) := by ac_rfl
      have a2 : D * (3 * t) = 3 * (D * t) := by ac_rfl
      have hs : -(3 * t * D) + -(D * (3 * t)) = -(6 * (D * t)) := by omega
      rw [hs, Int.neg_mul]
      have a3 : 6 * (D * t) * (3 * t) = (6 * 3) * (D * t * t) := by ac_rfl
      omega
    rw [m1, m2]
    omega

-- Theorem 9: Universal Facet_sym = (2,3,-3,-2) exact ceiling 3*sqrt(6) (54).
theorem thm_09_facet_sym_universal_3sqrt6_bound (D t : Int) :
    let c2 := 2 * (t * t) - D * D
    let c3 := 4 * (t * t * t) - 3 * (D * D * t)
    54 * (D * D * D) - (26 * (D * D * D) + 6 * (D * D * t) - 24 * (D * c2) - 8 * c3) =
    2 * ((4 * t + (-1) * D) * (4 * t + (-1) * D) * (1 * t + 2 * D)) := by
  dsimp only
  rw [cubic_sq_expand 4 (-1) 1 2 t D]
  have h1 : D * (2 * (t * t) - D * D) = 2 * (D * t * t) - D * D * D := by
    rw [Int.mul_sub]
    have : D * (2 * (t * t)) = 2 * (D * t * t) := by ac_rfl
    have : D * (D * D) = D * D * D := by ac_rfl
    omega
  omega

-- Theorem 10: Universal Tilt_2 = (1,6,-3,-2) exact ceiling 4*sqrt(5) (80).
theorem thm_10_tilt2_universal_4sqrt5_bound (D t : Int) :
    let c2 := 2 * (t * t) - D * D
    let c3 := 4 * (t * t * t) - 3 * (D * D * t)
    80 * (D * D * D) - (50 * (D * D * D) - 12 * (D * D * t) - 30 * (D * c2) - 4 * c3) =
    4 * ((1 * t + 0 * D) * (1 * t + 0 * D) * (4 * t + 15 * D)) := by
  dsimp only
  rw [cubic_sq_expand 1 0 4 15 t D]
  have h1 : D * (2 * (t * t) - D * D) = 2 * (D * t * t) - D * D * D := by
    rw [Int.mul_sub]
    have : D * (2 * (t * t)) = 2 * (D * t * t) := by ac_rfl
    have : D * (D * D) = D * D * D := by ac_rfl
    omega
  omega

-- Theorem 11: Universal Asym_A = (1,2,-3,0) exact ceiling 8/sqrt(3) (64/3).
theorem thm_11_asyma_universal_8_over_sqrt3_bound (D t : Int) :
    let c2 := 2 * (t * t) - D * D
    64 * (D * D) - 3 * (14 * (D * D) - 8 * (D * t) - 6 * c2) =
    4 * ((3 * t + D) * (3 * t + D)) := by
  dsimp only
  have hsq : (3 * t + D) * (3 * t + D) = 9 * (t * t) + 6 * (D * t) + D * D := by
    have h0 : (3 * t + D) * (3 * t + D) =
        3 * t * (3 * t) + D * (3 * t) + (3 * t * D + D * D) := by
      simp only [Int.mul_add, Int.add_mul]
    have m1 : 3 * t * (3 * t) = (3 * 3) * (t * t) := by ac_rfl
    have m2 : D * (3 * t) = 3 * (D * t) := by ac_rfl
    have m3 : 3 * t * D = 3 * (D * t) := by ac_rfl
    omega
  rw [hsq]
  omega

-- Theorem 12: Universal Mermin quantum ceiling 4 & bi-quantum ceiling 2*sqrt(2).
theorem thm_12_mermin_universal_4_bound_and_biq_2sqrt2 (D t : Int) :
    let c2 := 2 * (t * t) - D * D
    (16 * (D * D) - (10 * (D * D) - 6 * c2) = 12 * (t * t)) ∧
    -- Bi-quantum Mermin: (sqrt(2-2t) + sqrt(2+2t))^2 = 4 + 2*sqrt(4 - 4t^2) <= 8 (since 4t^2 >= 0!)
    (4 * (D * D) - (2 * D - 2 * t) * (2 * D + 2 * t) = 4 * (t * t)) := by
  dsimp only
  have hdiff : (2 * D - 2 * t) * (2 * D + 2 * t) = 4 * (D * D) - 4 * (t * t) := by
    have h0 : (2 * D - 2 * t) * (2 * D + 2 * t) =
        2 * D * (2 * D) - 2 * t * (2 * D) + (2 * D * (2 * t) - 2 * t * (2 * t)) := by
      simp only [Int.mul_add, Int.sub_mul]
    have m1 : 2 * D * (2 * D) = (2 * 2) * (D * D) := by ac_rfl
    have m2 : 2 * t * (2 * D) = 2 * D * (2 * t) := by ac_rfl
    have m3 : 2 * t * (2 * t) = (2 * 2) * (t * t) := by ac_rfl
    omega
  constructor <;> omega

-- Theorem 13: Universal exact bi-quantum ceilings on WWZB W_1 (4*sqrt(2)) and Tilt_2 (2*sqrt(10)).
theorem thm_13_biq_exact_bounds_w1_and_tilt2 (D t : Int) :
    -- W_1 (1,3,3,-3): (p,q,r) = (2,2,-2) -> (sqrt(8+8t)+sqrt(8-8t))^2 <= 32 via 64 - (8+8t)(8-8t) = 64*t^2 >= 0!
    (64 * (D * D) - (8 * D + 8 * t) * (8 * D - 8 * t) = 64 * (t * t)) ∧
    -- Tilt_2 (1,6,-3,-2): (p,q,r) = (3,1,-3) -> (sqrt(10+6t)+sqrt(10-6t))^2 <= 40 via 100 - (10+6t)(10-6t) = 36*t^2 >= 0!
    (100 * (D * D) - (10 * D + 6 * t) * (10 * D - 6 * t) = 36 * (t * t)) := by
  have h1 : (8 * D + 8 * t) * (8 * D - 8 * t) = 64 * (D * D) - 64 * (t * t) := by
    have h0 : (8 * D + 8 * t) * (8 * D - 8 * t) =
        8 * D * (8 * D) + 8 * t * (8 * D) - (8 * D * (8 * t) + 8 * t * (8 * t)) := by
      simp only [Int.mul_sub, Int.add_mul]
    have m1 : 8 * D * (8 * D) = (8 * 8) * (D * D) := by ac_rfl
    have m2 : 8 * t * (8 * D) = 8 * D * (8 * t) := by ac_rfl
    have m3 : 8 * t * (8 * t) = (8 * 8) * (t * t) := by ac_rfl
    omega
  have h2 : (10 * D + 6 * t) * (10 * D - 6 * t) = 100 * (D * D) - 36 * (t * t) := by
    have h0 : (10 * D + 6 * t) * (10 * D - 6 * t) =
        10 * D * (10 * D) + 6 * t * (10 * D) - (10 * D * (6 * t) + 6 * t * (6 * t)) := by
      simp only [Int.mul_sub, Int.add_mul]
    have m1 : 10 * D * (10 * D) = (10 * 10) * (D * D) := by ac_rfl
    have m2 : 6 * t * (10 * D) = 10 * D * (6 * t) := by ac_rfl
    have m3 : 6 * t * (6 * t) = (6 * 6) * (t * t) := by ac_rfl
    omega
  constructor <;> omega

-- =====================================================================
-- 4. Direct 8-Amplitude Gaussian-Integer 3-Qubit GHZ Born-Rule Proofs
-- =====================================================================
def ipowRe (w : Nat) : Int := match w % 4 with | 0 => 1 | 2 => -1 | _ => 0
def ipowIm (w : Nat) : Int := match w % 4 with | 1 => 1 | 3 => -1 | _ => 0
def mipowRe (w : Nat) : Int := ipowRe w
def mipowIm (w : Nat) : Int := -(ipowIm w)

def sum2 (f : Nat → Int) : Int := f 0 + f 1

def op2Entry (ct st d : Int) (sel i j : Nat) : Int :=
  if sel == 0 then
    if i == 0 && j == 0 then d else if i == 1 && j == 1 then -d else 0
  else
    if i == 0 && j == 0 then ct else if i == 1 && j == 1 then -ct else st

/-- Exact 8-amplitude Gaussian-integer 3-qubit Born-rule correlator numerator & common denominator
    for |GHZ_y(g)> = (|+_y+_y+_y> + e^{-ig}|-_y-_y-_y>)/sqrt(2), A0=Z, A1=ct*Z+st*X!
    State amplitudes are scaled by dg = r^2 + s^2, operators by dt = p^2 + q^2. -/
def ghzBorn4 (p q r s : Int) : Int × Int × Int × Int × Int :=
  let dt := p * p + q * q
  let ct := p * p - q * q
  let st := 2 * p * q
  let dg := r * r + s * s
  let cg := r * r - s * s
  let sg := 2 * r * s
  -- Unnormalized amplitudes scaled by dg: psi(a,b,c) = dg * i^w + (cg - i*sg) * (-i)^w
  let psiRe (a b c : Nat) : Int :=
    let w := a + b + c
    dg * ipowRe w + (cg * mipowRe w + sg * mipowIm w)
  let psiIm (a b c : Nat) : Int :=
    let w := a + b + c
    dg * ipowIm w + (cg * mipowIm w - sg * mipowRe w)
  let norm2 : Int :=
    sum2 fun a => sum2 fun b => sum2 fun c =>
      psiRe a b c * psiRe a b c + psiIm a b c * psiIm a b c
  let expNum (s0 s1 s2 : Nat) : Int :=
    sum2 fun a => sum2 fun b => sum2 fun c =>
      let sr := sum2 fun a2 => sum2 fun b2 => sum2 fun c2 =>
        op2Entry ct st dt s0 a a2 * op2Entry ct st dt s1 b b2 * op2Entry ct st dt s2 c c2 * psiRe a2 b2 c2
      let si := sum2 fun a2 => sum2 fun b2 => sum2 fun c2 =>
        op2Entry ct st dt s0 a a2 * op2Entry ct st dt s1 b b2 * op2Entry ct st dt s2 c c2 * psiIm a2 b2 c2
      psiRe a b c * sr + psiIm a b c * si
  let Dtot := norm2 * dt * dt * dt
  (expNum 0 0 0, expNum 1 0 0, expNum 1 1 0, expNum 1 1 1, Dtot)

-- Theorem 14: Direct 8-amplitude 3-qubit Born-rule verification of Mermin (= 4)
-- and rational Svetlichny witness (= 164/29 > 4)!
theorem thm_14_3qubit_ghz_born_rule_mermin_and_svetlichny :
    (let (n0, n1, n2, n3, D) := ghzBorn4 1 1 1 0
     n0 = D ∧ n1 = 0 ∧ n2 = -D ∧ n3 = 0 ∧ n0 - 3 * n2 = 4 * D) ∧
    (let (n0, n1, n2, n3, D) := ghzBorn4 1 1 5 (-2)
     let val := n0 + 3 * n1 - 3 * n2 - n3
     29 * n0 = 21 * D ∧ 29 * n1 = 20 * D ∧ 29 * n2 = -21 * D ∧ 29 * n3 = -20 * D ∧
     29 * val = 164 * D ∧ 4 * D < val) := by
  decide

-- Theorem 15: Direct 8-amplitude 3-qubit Born-rule verification of degree-10
-- bilocal facet F_10 (= 48312/4625 > 10) and Tilt_2 (= 796/89 > 8)!
theorem thm_15_3qubit_ghz_born_rule_f10_and_tilt2 :
    (let (n0, n1, n2, n3, D) := ghzBorn4 2 1 7 (-5)
     let val := n0 + 3 * n1 + 9 * n2 - 3 * n3
     4625 * val = 48312 * D ∧ 10 * D < val) ∧
    (let (n0, n1, n2, n3, D) := ghzBorn4 1 1 8 (-5)
     let val := n0 + 6 * n1 - 3 * n2 - 2 * n3
     89 * val = 796 * D ∧ 8 * D < val) := by
  decide

-- =====================================================================
-- 5. Crossing, 4D Volume Paradox, Twin 5-Tier Chains, N=4 Obstruction & Symmetry
-- =====================================================================
-- Theorem 16: Exact 4D crossing K_Q || K_Svet^{NS}.
theorem thm_16_4d_crossing_K_Q_incomparable_K_Svet :
    -- (a) w_svet = (21/29, 20/29, -21/29, -20/29) in K_Q \ K_Svet^{NS} (Svetlichny = 164/29 > 4)
    (21 + 3 * 20 - 3 * (-21) - (-20) = 164 ∧ 4 * 29 < 164) ∧
    -- (b) p_pr = (1, 1, 1/3, -1) in K_Svet^{NS} \ K_Q (WWZB W_1 = 8 > 20/3)
    (3 * 1 + 3 * 3 + 3 * 1 - 3 * (-3) = 24 ∧ 20 < 3 * 8) := by
  decide

-- Theorem 17: Integer comparisons of the SUPPLIED rational volume numbers (computed and certified
-- by scripts/verify_zero_float.py, not by Lean) against 32/3, 11/10 and 176/15.
theorem thm_17_supplied_volume_numbers_compare_with_svetlichny :
    let vpNum : Int := 8240940326328
    let vpDen : Int := 762939453125
    let vdNum : Int := 479387086890471999607734336752837965748548450625
    let vdDen : Int := 412327385406881540111828675565969948864173699208
    -- (a) Primal volume strictly exceeds Vol_4(K_Svet^{NS}) = 32/3
    (32 * vpDen < 3 * vpNum) ∧
    -- (b) Dual volume strictly exceeds Vol_4(K_Svet^{NS o}) = 11/10
    (11 * vdDen < 10 * vdNum) ∧
    -- (c) Mahler product strictly exceeds 176/15 > 32/3
    (176 * vpDen * vdDen < 15 * vpNum * vdNum) ∧
    (32 * 15 < 3 * 176) := by
  decide

-- Theorem 18: Twin opposite 5-tier strict chains on W_1 (Q < Svet) and Tilt_2 (Svet < Q).
theorem thm_18_twin_opposite_5tier_strict_chains :
    let sc : Int := 1000000000
    let s2lo : Int := 1414213562; let s2hi : Int := 1414213563
    let s5lo : Int := 2236067977; let s5hi : Int := 2236067978
    let s10lo : Int := 3162277660; let s10hi : Int := 3162277661
    (s2lo * s2lo < 2 * sc * sc ∧ 2 * sc * sc < s2hi * s2hi) ∧
    (s5lo * s5lo < 5 * sc * sc ∧ 5 * sc * sc < s5hi * s5hi) ∧
    (s10lo * s10lo < 10 * sc * sc ∧ 10 * sc * sc < s10hi * s10hi) ∧
    -- WWZB W_1: 4 < 4*sqrt(2) < 20/3 < 8 < 10
    (4 * sc < 4 * s2lo ∧ 3 * (4 * s2hi) < 20 * sc ∧ 20 < 3 * 8 ∧ 8 < 10) ∧
    -- Tilt_2: 6 < 2*sqrt(10) < 8 < 4*sqrt(5) < 12
    (6 * sc < 2 * s10lo ∧ 2 * s10hi < 8 * sc ∧ 8 * sc < 4 * s5lo ∧ 4 * s5hi < 12 * sc) := by
  decide

-- Theorem 19: Arithmetic of the N=4 witness where the N=3 Gram identity fails (a = 3/5, q_3 = 27/125, gap 16/125).
-- This concerns one identity of one proof route only; it says nothing about whether the N=4 collapse holds.
theorem thm_19_n4_gram_identity_nonextension_witness :
    -- At a = 3/5 (cos th = 3/5, sin th = 4/5): q_3 = (3/5)^3 = 27/125,
    -- <S_1^(3), S_2^(3)> = (2/3)*(3/5) + (1/3)*(27/125) = 59/125 != 75/125 = 3/5 (gap 16/125)!
    (3 * 3 + 4 * 4 = 5 * 5) ∧
    (3 * 3 * 3 = 27 ∧ 5 * 5 * 5 = 125) ∧
    (2 * 25 + 9 = 59 ∧ 3 * 25 = 75 ∧ 75 - 59 = 16 ∧ 59 ≠ 75) := by
  decide

-- Theorem 20: Universal order-8 symmetry invariance of the degree-3 Fejer-Riesz dual ball T_3^o
-- (under w -> -w, alternating sign (w0,-w1,w2,-w3), and reversal (w3,w2,w1,w0)).
theorem thm_20_order8_symmetry_invariance_of_fejer_riesz_ball (w0 w1 w2 w3 t D : Int) :
    let normSq (a0 a1 a2 a3 u : Int) : Int :=
      let c0 := a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3
      let c1 := a0 * a1 + a1 * a2 + a2 * a3
      let c2 := a0 * a2 + a1 * a3
      let c3 := a0 * a3
      D * D * D * c0 +
      2 * (D * D * u) * c1 +
      2 * (D * (2 * (u * u) - D * D)) * c2 +
      2 * (4 * (u * u * u) - 3 * (D * D * u)) * c3
    -- (1) Negation w -> -w at same angle u = t
    normSq (-w0) (-w1) (-w2) (-w3) t = normSq w0 w1 w2 w3 t ∧
    -- (2) Alternating sign (w0, -w1, w2, -w3) at shifted angle u = -t (th -> th + pi)
    normSq w0 (-w1) w2 (-w3) (-t) = normSq w0 w1 w2 w3 t ∧
    -- (3) Reversal (w3, w2, w1, w0) at same angle u = t (z -> z^{-1})
    normSq w3 w2 w1 w0 t = normSq w0 w1 w2 w3 t := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp only [Int.neg_mul_neg]
  · simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    have h1 : -(2 * (D * D * t) * (-(w0 * w1) + -(w1 * w2) + -(w2 * w3))) =
        2 * (D * D * t) * (w0 * w1 + w1 * w2 + w2 * w3) := by
      have ha : -(w0 * w1) + -(w1 * w2) + -(w2 * w3) = -(w0 * w1 + w1 * w2 + w2 * w3) := by omega
      rw [ha, Int.mul_neg, Int.neg_neg]
    have h2 : -(2 * (-(4 * (t * t * t)) - -(3 * (D * D * t))) * (w0 * w3)) =
        2 * (4 * (t * t * t) - 3 * (D * D * t)) * (w0 * w3) := by
      have ha : -(4 * (t * t * t)) - -(3 * (D * D * t)) = -(4 * (t * t * t) - 3 * (D * D * t)) := by omega
      rw [ha, Int.mul_neg, Int.neg_mul, Int.neg_neg]
    omega
  · have hc0 : w3 * w3 + w2 * w2 + w1 * w1 + w0 * w0 = w0 * w0 + w1 * w1 + w2 * w2 + w3 * w3 := by omega
    have hc1 : w3 * w2 + w2 * w1 + w1 * w0 = w0 * w1 + w1 * w2 + w2 * w3 := by
      rw [Int.mul_comm w3 w2, Int.mul_comm w2 w1, Int.mul_comm w1 w0]; omega
    have hc2 : w3 * w1 + w2 * w0 = w0 * w2 + w1 * w3 := by
      rw [Int.mul_comm w3 w1, Int.mul_comm w2 w0]; omega
    have hc3 : w3 * w0 = w0 * w3 := Int.mul_comm w3 w0
    rw [hc0, hc1, hc2, hc3]

-- =====================================================================
-- 6. v2: Completeness of the K_L facet list and refutation of the v1 typos
-- =====================================================================
-- Positive vertices of K_L scaled by 3 and the 16 facet normals scaled by 4 (n . x <= 1 <-> N . X <= 12).
def klVerts3 : List (List Int) :=
  [[3, 3, 3, 3], [3, 1, -1, -3], [3, -1, -1, 3], [3, -3, 3, -3]]

def klNormals4 : List (List Int) :=
  [[4, 0, 0, 0], [-4, 0, 0, 0], [0, 0, 0, 4], [0, 0, 0, -4],
   [2, 0, -6, 0], [-2, 0, 6, 0], [0, 6, 0, -2], [0, -6, 0, 2],
   [1, 3, 3, -3], [-1, -3, -3, 3], [1, -3, 3, 3], [-1, 3, -3, -3],
   [3, 3, -3, 1], [-3, -3, 3, -1], [3, -3, -3, -1], [-3, 3, 3, 1]]

def dotL : List Int → List Int → Int
  | a :: as, b :: bs => a * b + dotL as bs
  | _, _ => 0

def signPattern (n : List Int) : List Int := klVerts3.map (fun v => dotL n v)

-- Theorem 21: K_L = M(B_1^4) is a cross-polytope, so its facets are exactly the 16 normals n with
-- n . v_k = +-1 on the four positive vertices (the 16 vertices M^{-T} eps of the 4-cube K_L^o).
-- The listed 16 normals all have this form and realize 16 DISTINCT sign patterns, hence the list
-- is complete and irredundant. The two inequalities printed in the v1 appendix are invalid:
-- (1,3,-3,3) and (1,-3,-3,-3) reach the value 8 > 4 at the vertices -v_3 and v_0 respectively.
theorem thm_21_K_L_facet_list_complete_and_v1_typos_invalid :
    klNormals4.length = 16 ∧
    (∀ n ∈ klNormals4, ∀ c ∈ signPattern n, c = 12 ∨ c = -12) ∧
    klNormals4.Pairwise (fun n m => signPattern n ≠ signPattern m) ∧
    -- v1 typo (x0 + 3x1 - 3x2 + 3x3 <= 4) at -v_3 = -(1,-1,1,-1) (scaled by 3): value 24 = 3 * 8 > 3 * 4
    dotL [1, 3, -3, 3] [-3, 3, -3, 3] = 24 ∧
    -- v1 typo (x0 - 3x1 - 3x2 - 3x3 <= 4) at -v_0 = -(1,1,1,1) (scaled by 3): value 24 = 3 * 8 > 3 * 4
    dotL [1, -3, -3, -3] [-3, -3, -3, -3] = 24 := by
  decide

end TripartiteMomentBodyDuals
