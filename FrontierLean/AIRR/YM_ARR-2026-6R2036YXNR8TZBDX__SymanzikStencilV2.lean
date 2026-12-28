namespace GradientFlow

def lap2d (t : Int → Int → Int) (x y : Int) : Int :=
  t (x + 1) y + t (x - 1) y + t x (y + 1) + t x (y - 1) - 4 * t x y

theorem symanzik_2d_stencil_identity (t : Int → Int → Int) (c0 c1 : Int) :
    (c0 + 8 * c1) * lap2d t 0 0 +
    c1 * (lap2d t 1 0 + lap2d t (-1) 0 + lap2d t 0 1 + lap2d t 0 (-1) - 4 * lap2d t 0 0) =
    (-4 * c0 - 12 * c1) * t 0 0 +
    c0 * (t 1 0 + t (-1) 0 + t 0 1 + t 0 (-1)) +
    2 * c1 * (t 1 1 + t 1 (-1) + t (-1) 1 + t (-1) (-1)) +
    c1 * (t 2 0 + t (-2) 0 + t 0 2 + t 0 (-2)) := by
  unfold lap2d
  have n1 : (0 : Int) + 1 = 1 := rfl
  have n2 : (0 : Int) - 1 = -1 := rfl
  have n3 : (1 : Int) + 1 = 2 := rfl
  have n4 : (1 : Int) - 1 = 0 := rfl
  have n5 : (-1 : Int) + 1 = 0 := rfl
  have n6 : (-1 : Int) - 1 = -2 := rfl
  simp only [n1, n2, n3, n4, n5, n6]
  have s4a : ∀ (x y : Int), x * (4 * y) = 4 * (x * y) := by
    intro x y; rw [← Int.mul_assoc, Int.mul_comm x 4, Int.mul_assoc]
  have s8 : ∀ (y : Int), 8 * c1 * y = 8 * (c1 * y) := fun y => Int.mul_assoc 8 c1 y
  have s2 : ∀ (y : Int), 2 * c1 * y = 2 * (c1 * y) := fun y => Int.mul_assoc 2 c1 y
  have s0 : (-4 * c0 - 12 * c1) * t 0 0 = -4 * (c0 * t 0 0) - 12 * (c1 * t 0 0) := by
    rw [Int.sub_mul, Int.mul_assoc (-4) c0 (t 0 0), Int.mul_assoc 12 c1 (t 0 0)]
  simp only [Int.add_mul, Int.mul_add, Int.mul_sub, s4a, s8, s2, s0]
  omega

theorem symanzik_2d_upper_bound (t : Int → Int → Int) (c0 c1 M : Int)
    (hc0 : 0 ≤ c0) (hc1 : c1 ≤ 0) (ht0 : t 0 0 = M)
    (hb : ∀ x y : Int, -M ≤ t x y ∧ t x y ≤ M) :
    (c0 + 8 * c1) * lap2d t 0 0 +
    c1 * (lap2d t 1 0 + lap2d t (-1) 0 + lap2d t 0 1 + lap2d t 0 (-1) - 4 * lap2d t 0 0) ≤
    -24 * c1 * M := by
  rw [symanzik_2d_stencil_identity, ht0]
  have hnn : t 1 0 + t (-1) 0 + t 0 1 + t 0 (-1) ≤ 4 * M := by
    have := (hb 1 0).2; have := (hb (-1) 0).2; have := (hb 0 1).2; have := (hb 0 (-1)).2; omega
  have hdiag : -4 * M ≤ t 1 1 + t 1 (-1) + t (-1) 1 + t (-1) (-1) := by
    have := (hb 1 1).1; have := (hb 1 (-1)).1; have := (hb (-1) 1).1; have := (hb (-1) (-1)).1; omega
  have hnnn : -4 * M ≤ t 2 0 + t (-2) 0 + t 0 2 + t 0 (-2) := by
    have := (hb 2 0).1; have := (hb (-2) 0).1; have := (hb 0 2).1; have := (hb 0 (-2)).1; omega
  have m1 : c0 * (t 1 0 + t (-1) 0 + t 0 1 + t 0 (-1)) ≤ c0 * (4 * M) :=
    Int.mul_le_mul_of_nonneg_left hnn hc0
  have m2 : 2 * c1 * (t 1 1 + t 1 (-1) + t (-1) 1 + t (-1) (-1)) ≤ 2 * c1 * (-4 * M) :=
    Int.mul_le_mul_of_nonpos_left (by omega) hdiag
  have m3 : c1 * (t 2 0 + t (-2) 0 + t 0 2 + t 0 (-2)) ≤ c1 * (-4 * M) :=
    Int.mul_le_mul_of_nonpos_left hc1 hnnn
  have e1 : (-4 * c0 - 12 * c1) * M = -4 * (c0 * M) - 12 * (c1 * M) := by
    rw [Int.sub_mul, Int.mul_assoc (-4) c0 M, Int.mul_assoc 12 c1 M]
  have e2 : c0 * (4 * M) = 4 * (c0 * M) := by
    rw [← Int.mul_assoc, Int.mul_comm c0 4, Int.mul_assoc]
  have e3 : 2 * c1 * (-4 * M) = -8 * (c1 * M) := by
    calc 2 * c1 * (-4 * M) = (2 * (-4)) * (c1 * M) := by
          rw [Int.mul_assoc 2 c1 (-4 * M), ← Int.mul_assoc c1 (-4) M, Int.mul_comm c1 (-4),
              Int.mul_assoc (-4) c1 M, ← Int.mul_assoc 2 (-4) (c1 * M)]
      _ = -8 * (c1 * M) := rfl
  have e4 : c1 * (-4 * M) = -4 * (c1 * M) := by
    rw [← Int.mul_assoc, Int.mul_comm c1 (-4), Int.mul_assoc]
  have e5 : -24 * c1 * M = -24 * (c1 * M) := Int.mul_assoc (-24) c1 M
  omega

theorem symanzik_transverse_upper_bound
    (c0 c1 M t_p1 t_m1 t_p2 t_m2 s16 : Int)
    (hc02 : 0 ≤ c0 + 2 * c1) (hc1 : c1 ≤ 0)
    (hp1 : t_p1 ≤ M) (hm1 : t_m1 ≤ M)
    (hp2 : -M ≤ t_p2) (hm2 : -M ≤ t_m2)
    (hs16 : -16 * M ≤ s16) :
    (-2 * c0 - 6 * c1) * M + (c0 + 2 * c1) * (t_p1 + t_m1) + c1 * (t_p2 + t_m2) + c1 * s16 ≤
    -20 * c1 * M := by
  have m1 : (c0 + 2 * c1) * (t_p1 + t_m1) ≤ (c0 + 2 * c1) * (2 * M) :=
    Int.mul_le_mul_of_nonneg_left (by omega) hc02
  have m2 : c1 * (t_p2 + t_m2) ≤ c1 * (-2 * M) :=
    Int.mul_le_mul_of_nonpos_left hc1 (by omega)
  have m3 : c1 * s16 ≤ c1 * (-16 * M) :=
    Int.mul_le_mul_of_nonpos_left hc1 hs16
  have e1 : (-2 * c0 - 6 * c1) * M = -2 * (c0 * M) - 6 * (c1 * M) := by
    rw [Int.sub_mul, Int.mul_assoc (-2) c0 M, Int.mul_assoc 6 c1 M]
  have e2 : (c0 + 2 * c1) * (2 * M) = 2 * (c0 * M) + 4 * (c1 * M) := by
    rw [Int.add_mul]
    have a1 : c0 * (2 * M) = 2 * (c0 * M) := by rw [← Int.mul_assoc, Int.mul_comm c0 2, Int.mul_assoc]
    have a2 : 2 * c1 * (2 * M) = 4 * (c1 * M) := by
      calc 2 * c1 * (2 * M) = (2 * 2) * (c1 * M) := by
            rw [Int.mul_assoc 2 c1 (2 * M), ← Int.mul_assoc c1 2 M, Int.mul_comm c1 2,
                Int.mul_assoc 2 c1 M, ← Int.mul_assoc 2 2 (c1 * M)]
        _ = 4 * (c1 * M) := rfl
    omega
  have e3 : c1 * (-2 * M) = -2 * (c1 * M) := by rw [← Int.mul_assoc, Int.mul_comm c1 (-2), Int.mul_assoc]
  have e4 : c1 * (-16 * M) = -16 * (c1 * M) := by rw [← Int.mul_assoc, Int.mul_comm c1 (-16), Int.mul_assoc]
  have e5 : -20 * c1 * M = -20 * (c1 * M) := Int.mul_assoc (-20) c1 M
  omega

def wA0 (x0 x1 z : Nat) : Int :=
  match x0, x1, z with
  | 0, 0, 2 => -1
  | 0, 0, 4 => 1
  | 1, 1, 0 => -1
  | 3, 0, 0 => -1
  | 4, 0, 0 => 1
  | _, _, _ => 0

def wA1 (x0 x1 z : Nat) : Int :=
  match x0, x1, z with
  | 0, 0, 3 => 1
  | 0, 1, 0 => -1
  | 0, 2, 0 => 1
  | 1, 0, 0 => 1
  | 1, 0, 1 => 1
  | 1, 3, 0 => -1
  | 1, 4, 0 => 1
  | 2, 0, 0 => 1
  | _, _, _ => 0

def wA2 (x0 x1 z : Nat) : Int :=
  match x0, x1, z with
  | 0, 4, 0 => 1
  | 0, 4, 4 => -1
  | 1, 2, 0 => 1
  | 1, 2, 4 => -1
  | 2, 0, 0 => 1
  | 2, 0, 4 => -1
  | 4, 1, 0 => 1
  | 4, 1, 4 => -1
  | _, _, _ => 0

def p5 (n : Nat) : Nat := (n + 1) % 5

def wP01 (x0 x1 z : Nat) : Int :=
  wA0 x0 x1 z + wA1 (p5 x0) x1 z - wA0 x0 (p5 x1) z - wA1 x0 x1 z

def wP02 (x0 x1 z : Nat) : Int :=
  wA0 x0 x1 z + wA2 (p5 x0) x1 z - wA0 x0 x1 (p5 z) - wA2 x0 x1 z

def wP12 (x0 x1 z : Nat) : Int :=
  wA1 x0 x1 z + wA2 x0 (p5 x1) z - wA1 x0 x1 (p5 z) - wA2 x0 x1 z

def inUnit : Int → Bool
  | Int.ofNat 0 => true
  | Int.ofNat 1 => true
  | Int.negSucc 0 => true
  | _ => false

def isZeroInt : Int → Bool
  | Int.ofNat 0 => true
  | _ => false

def all5 (f : Nat → Bool) : Bool :=
  f 0 && f 1 && f 2 && f 3 && f 4

def checkAll375Plaquettes : Bool :=
  all5 fun x0 =>
    all5 fun x1 =>
      all5 fun z =>
        let p01 := wP01 x0 x1 z
        let p02 := wP02 x0 x1 z
        let p12 := wP12 x0 x1 z
        let d0 := wA0 x0 x1 z - wA0 x0 x1 0
        let d1 := wA1 x0 x1 z - wA1 x0 x1 0
        inUnit p01 && inUnit p02 && inUnit p12 && inUnit d0 && inUnit d1 &&
        isZeroInt (wA2 x0 x1 0 + wA2 x0 x1 4) &&
        isZeroInt (wA2 x0 x1 1) && isZeroInt (wA2 x0 x1 2) && isZeroInt (wA2 x0 x1 3)

theorem witness_all_375_plaqs_and_lift_valid : checkAll375Plaquettes = true := rfl

theorem witness_center_eq_one : wP01 0 0 0 = 1 := by decide

def wSymanzik3D (c0 c1 : Int) : Int :=
  let inPlane :=
    (-4 * c0 - 12 * c1) * wP01 0 0 0 +
    c0 * (wP01 1 0 0 + wP01 4 0 0 + wP01 0 1 0 + wP01 0 4 0) +
    2 * c1 * (wP01 1 1 0 + wP01 1 4 0 + wP01 4 1 0 + wP01 4 4 0) +
    c1 * (wP01 2 0 0 + wP01 3 0 0 + wP01 0 2 0 + wP01 0 3 0)
  let s12_z0 := (wP12 1 1 0 + wP12 1 4 0) - (wP12 0 1 0 + wP12 0 4 0)
  let s12_z4 := (wP12 1 1 4 + wP12 1 4 4) - (wP12 0 1 4 + wP12 0 4 4)
  let s02_z0 := (wP02 1 1 0 + wP02 4 1 0) - (wP02 1 0 0 + wP02 4 0 0)
  let s02_z4 := (wP02 1 1 4 + wP02 4 1 4) - (wP02 1 0 4 + wP02 4 0 4)
  let transv :=
    (-2 * c0 - 6 * c1) * wP01 0 0 0 +
    (c0 + 2 * c1) * (wP01 0 0 1 + wP01 0 0 4) +
    c1 * (wP01 0 0 2 + wP01 0 0 3) -
    c1 * ((s12_z0 - s12_z4) - (s02_z0 - s02_z4))
  inPlane + transv

theorem witness_saturates_44_exact (c0 c1 : Int) :
    wSymanzik3D c0 c1 = -44 * c1 := by
  unfold wSymanzik3D
  simp only [wP01, wP02, wP12, wA0, wA1, wA2, p5]
  omega


/--
  Exact 2D Zeuthen Flow Upper Bound (Theorem 6.3(a), 144-scaled exact stencil):
  For any field t : Int → Int → Int with t(0,0) = M and -M <= t(x,y) <= M everywhere:
    144 * L_Zeuthen^{(2D)}(t)(0,0) <= 96 * M  (i.e. L_Zeuthen^{(2D)}(t)(0,0) <= (2/3) M).
-/
theorem zeuthen_2d_upper_bound (t : Int → Int → Int) (M : Int)
    (ht0 : t 0 0 = M) (hb : ∀ x y : Int, -M ≤ t x y ∧ t x y ≤ M) :
    -672 * t 0 0 +
    164 * (t 1 0 + t (-1) 0 + t 0 1 + t 0 (-1)) +
    16 * (t 1 1 + t 1 (-1) + t (-1) 1 + t (-1) (-1)) -
    8 * (t 2 0 + t (-2) 0 + t 0 2 + t 0 (-2)) -
    2 * (t 2 1 + t 2 (-1) + t (-2) 1 + t (-2) (-1) +
         t 1 2 + t (-1) 2 + t 1 (-2) + t (-1) (-2)) ≤ 96 * M := by
  rw [ht0]
  have := (hb 1 0).2; have := (hb (-1) 0).2; have := (hb 0 1).2; have := (hb 0 (-1)).2
  have := (hb 1 1).2; have := (hb 1 (-1)).2; have := (hb (-1) 1).2; have := (hb (-1) (-1)).2
  have := (hb 2 0).1; have := (hb (-2) 0).1; have := (hb 0 2).1; have := (hb 0 (-2)).1
  have := (hb 2 1).1; have := (hb 2 (-1)).1; have := (hb (-2) 1).1; have := (hb (-2) (-1)).1
  have := (hb 1 2).1; have := (hb (-1) 2).1; have := (hb 1 (-2)).1; have := (hb (-1) (-2)).1
  omega


/-!
  Raw-Link Derivations (Direct from Link Potentials A_0, A_1, A_2):
  Proves that the linearized 2D Symanzik stencil, the 16-plaquette 3D transverse
  Symanzik reduction, and the 144-scaled 2D Zeuthen stencil follow identically
  from the link gradient -dS_Sym/dA_mu(x) without hand-reduced hypotheses.
-/

def F01_2d (A0 A1 : Int → Int → Int) (x y : Int) : Int :=
  A0 x y + A1 (x + 1) y - A0 x (y + 1) - A1 x y

/-- Raw linearized 2D Symanzik force -dS_Sym/dA_0(x,y) from plaquette + 1x2/2x1 rectangles. -/
def symForce2d_A0 (c0 c1 : Int) (A0 A1 : Int → Int → Int) (x y : Int) : Int :=
  let F := F01_2d A0 A1
  c0 * (F x (y - 1) - F x y) +
  c1 * (-(F x y + F (x + 1) y) - (F (x - 1) y + F x y)
        + (F x (y - 1) + F (x + 1) (y - 1)) + (F (x - 1) (y - 1) + F x (y - 1))
        - (F x y + F x (y + 1)) + (F x (y - 2) + F x (y - 1)))

/-- Raw linearized 2D Symanzik force -dS_Sym/dA_1(x,y). -/
def symForce2d_A1 (c0 c1 : Int) (A0 A1 : Int → Int → Int) (x y : Int) : Int :=
  let F := F01_2d A0 A1
  c0 * (F x y - F (x - 1) y) +
  c1 * ((F x y + F x (y + 1)) + (F x (y - 1) + F x y)
        - (F (x - 1) y + F (x - 1) (y + 1)) - (F (x - 1) (y - 1) + F (x - 1) y)
        + (F x y + F (x + 1) y) - (F (x - 2) y + F (x - 1) y))

/-- Theorem: Raw 2D Symanzik link evolution of F_{01}(0,0) equals the 13-plaquette stencil identically. -/
theorem symanzik_2d_from_links (c0 c1 : Int) (A0 A1 : Int → Int → Int) :
    symForce2d_A0 c0 c1 A0 A1 0 0 + symForce2d_A1 c0 c1 A0 A1 1 0 -
    symForce2d_A0 c0 c1 A0 A1 0 1 - symForce2d_A1 c0 c1 A0 A1 0 0 =
    let t := F01_2d A0 A1
    (-4 * c0 - 12 * c1) * t 0 0 +
    c0 * (t 1 0 + t (-1) 0 + t 0 1 + t 0 (-1)) +
    2 * c1 * (t 1 1 + t 1 (-1) + t (-1) 1 + t (-1) (-1)) +
    c1 * (t 2 0 + t (-2) 0 + t 0 2 + t 0 (-2)) := by
  unfold symForce2d_A0 symForce2d_A1
  have h1 : (0 : Int) + 1 = 1 := rfl
  have h2 : (0 : Int) - 1 = -1 := rfl
  have h3 : (0 : Int) - 2 = -2 := rfl
  have h4 : (1 : Int) + 1 = 2 := rfl
  have h5 : (1 : Int) - 1 = 0 := rfl
  have h6 : (1 : Int) - 2 = -1 := rfl
  simp only [h1, h2, h3, h4, h5, h6]
  have s0 : (-4 * c0 - 12 * c1) * F01_2d A0 A1 0 0 =
            -4 * (c0 * F01_2d A0 A1 0 0) - 12 * (c1 * F01_2d A0 A1 0 0) := by
    rw [Int.sub_mul, Int.mul_assoc (-4) c0, Int.mul_assoc 12 c1]
  have s2 : ∀ u : Int, 2 * c1 * u = 2 * (c1 * u) := fun u => Int.mul_assoc 2 c1 u
  simp only [Int.mul_add, Int.mul_sub, Int.mul_neg, s0, s2]
  omega

/-- Theorem: Raw 144-scaled 2D Zeuthen evolution (1 + (1/12) Delta_mu)(-dS_Sym/dA_mu) with
    c0 = 5/3, c1 = -1/12 (scaled by 12: C0 = 20, C1 = -1) equals the exact 21-plaquette stencil. -/
theorem zeuthen_2d_from_links (A0 A1 : Int → Int → Int) :
    let f0 := symForce2d_A0 20 (-1) A0 A1
    let f1 := symForce2d_A1 20 (-1) A0 A1
    let z0 := fun x y => 10 * f0 x y + f0 (x + 1) y + f0 (x - 1) y
    let z1 := fun x y => 10 * f1 x y + f1 x (y + 1) + f1 x (y - 1)
    let t := F01_2d A0 A1
    z0 0 0 + z1 1 0 - z0 0 1 - z1 0 0 =
    -672 * t 0 0 +
    164 * (t 1 0 + t (-1) 0 + t 0 1 + t 0 (-1)) +
    16 * (t 1 1 + t 1 (-1) + t (-1) 1 + t (-1) (-1)) -
    8 * (t 2 0 + t (-2) 0 + t 0 2 + t 0 (-2)) -
    2 * (t 2 1 + t 2 (-1) + t (-2) 1 + t (-2) (-1) +
         t 1 2 + t (-1) 2 + t 1 (-2) + t (-1) (-2)) := by
  dsimp only
  unfold symForce2d_A0 symForce2d_A1
  have h1 : (0 : Int) + 1 = 1 := rfl
  have h2 : (0 : Int) - 1 = -1 := rfl
  have h3 : (0 : Int) - 2 = -2 := rfl
  have h4 : (1 : Int) + 1 = 2 := rfl
  have h5 : (1 : Int) - 1 = 0 := rfl
  have h6 : (1 : Int) - 2 = -1 := rfl
  have h7 : (-1 : Int) + 1 = 0 := rfl
  have h8 : (-1 : Int) - 1 = -2 := rfl
  simp only [h1, h2, h3, h4, h5, h6, h7, h8]
  omega

-- 3D raw plaquettes from arbitrary link potentials A0, A1, A2 : Int → Int → Int → Int
def P01_3d (A0 A1 : Int → Int → Int → Int) (x y z : Int) : Int :=
  A0 x y z + A1 (x + 1) y z - A0 x (y + 1) z - A1 x y z

def P02_3d (A0 A2 : Int → Int → Int → Int) (x y z : Int) : Int :=
  A0 x y z + A2 (x + 1) y z - A0 x y (z + 1) - A2 x y z

def P12_3d (A1 A2 : Int → Int → Int → Int) (x y z : Int) : Int :=
  A1 x y z + A2 x (y + 1) z - A1 x y (z + 1) - A2 x y z

/-- Raw transverse (rho = 2) Symanzik force on link A_0(x,y,z). -/
def symForceT_A0 (c0 c1 : Int) (A0 A2 : Int → Int → Int → Int) (x y z : Int) : Int :=
  let F := P02_3d A0 A2
  c0 * (F x y (z - 1) - F x y z) +
  c1 * (-(F x y z + F (x + 1) y z) - (F (x - 1) y z + F x y z)
        + (F x y (z - 1) + F (x + 1) y (z - 1)) + (F (x - 1) y (z - 1) + F x y (z - 1))
        - (F x y z + F x y (z + 1)) + (F x y (z - 2) + F x y (z - 1)))

/-- Raw transverse (rho = 2) Symanzik force on link A_1(x,y,z). -/
def symForceT_A1 (c0 c1 : Int) (A1 A2 : Int → Int → Int → Int) (x y z : Int) : Int :=
  let F := P12_3d A1 A2
  c0 * (F x y (z - 1) - F x y z) +
  c1 * (-(F x y z + F x (y + 1) z) - (F x (y - 1) z + F x y z)
        + (F x y (z - 1) + F x (y + 1) (z - 1)) + (F x (y - 1) (z - 1) + F x y (z - 1))
        - (F x y z + F x y (z + 1)) + (F x y (z - 2) + F x y (z - 1)))

/-- Theorem: Raw 3D transverse Symanzik evolution of P_{01}(0,0,0) from arbitrary link potentials
    A0, A1, A2 equals the exact 16-plaquette double-Bianchi reduction identically. -/
theorem symanzik_transverse_from_links (c0 c1 : Int)
    (A0 A1 A2 : Int → Int → Int → Int) :
    symForceT_A0 c0 c1 A0 A2 0 0 0 + symForceT_A1 c0 c1 A1 A2 1 0 0 -
    symForceT_A0 c0 c1 A0 A2 0 1 0 - symForceT_A1 c0 c1 A1 A2 0 0 0 =
    let P01 := P01_3d A0 A1
    let P02 := P02_3d A0 A2
    let P12 := P12_3d A1 A2
    let s12_z0  := (P12 1 1 0 + P12 1 (-1) 0) - (P12 0 1 0 + P12 0 (-1) 0)
    let s12_zm1 := (P12 1 1 (-1) + P12 1 (-1) (-1)) - (P12 0 1 (-1) + P12 0 (-1) (-1))
    let s02_z0  := (P02 1 1 0 + P02 (-1) 1 0) - (P02 1 0 0 + P02 (-1) 0 0)
    let s02_zm1 := (P02 1 1 (-1) + P02 (-1) 1 (-1)) - (P02 1 0 (-1) + P02 (-1) 0 (-1))
    (-2 * c0 - 6 * c1) * P01 0 0 0 +
    (c0 + 2 * c1) * (P01 0 0 1 + P01 0 0 (-1)) +
    c1 * (P01 0 0 2 + P01 0 0 (-2)) -
    c1 * ((s12_z0 - s12_zm1) - (s02_z0 - s02_zm1)) := by
  dsimp only
  unfold symForceT_A0 symForceT_A1 P01_3d P02_3d P12_3d
  have h1 : (0 : Int) + 1 = 1 := rfl
  have h2 : (0 : Int) - 1 = -1 := rfl
  have h3 : (0 : Int) - 2 = -2 := rfl
  have h4 : (1 : Int) + 1 = 2 := rfl
  have h6 : (-1 : Int) + 1 = 0 := rfl
  have h9 : (-2 : Int) + 1 = -1 := rfl
  simp only [h1, h2, h3, h4, h6, h9]
  have e0 : ∀ u : Int, (-2 * c0 - 6 * c1) * u = -2 * (c0 * u) - 6 * (c1 * u) := by
    intro u; rw [Int.sub_mul, Int.mul_assoc (-2) c0, Int.mul_assoc 6 c1]
  have e1 : ∀ u : Int, (c0 + 2 * c1) * u = c0 * u + 2 * (c1 * u) := by
    intro u; rw [Int.add_mul, Int.mul_assoc 2 c1]
  simp only [e0, e1, Int.mul_add, Int.mul_sub, Int.mul_neg]
  omega

end GradientFlow
