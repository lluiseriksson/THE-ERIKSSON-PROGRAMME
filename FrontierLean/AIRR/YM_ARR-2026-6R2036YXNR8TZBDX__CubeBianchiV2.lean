/-
  Exact 3-Cube Spanning-Tree Bianchi Identity and Gauge-Covariance Lemmas
  in an Arbitrary Group (Pure Init, Zero Axioms).
-/
universe u

class Grp (G : Type u) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  mul_left_inv : ∀ a : G, mul (inv a) a = one
  mul_right_inv : ∀ a : G, mul a (inv a) = one

namespace GradientFlow

variable {G : Type u} [Grp G]

local infixl:70 " ⋆ " => Grp.mul
local prefix:100 "ι " => Grp.inv
local notation "e" => Grp.one

theorem inv_inv (a : G) : ι (ι a) = a := by
  have h1 : (ι (ι a) ⋆ ι a) ⋆ a = a := by
    rw [Grp.mul_left_inv, Grp.one_mul]
  rw [Grp.mul_assoc, Grp.mul_left_inv, Grp.mul_one] at h1
  exact h1

theorem inv_mul_rev (a b : G) : ι (a ⋆ b) = ι b ⋆ ι a := by
  have h1 : (ι (a ⋆ b) ⋆ (a ⋆ b)) ⋆ (ι b ⋆ ι a) = ι b ⋆ ι a := by
    rw [Grp.mul_left_inv, Grp.one_mul]
  have h2 : (a ⋆ b) ⋆ (ι b ⋆ ι a) = e := by
    rw [Grp.mul_assoc, ← Grp.mul_assoc b (ι b) (ι a), Grp.mul_right_inv, Grp.one_mul, Grp.mul_right_inv]
  rw [Grp.mul_assoc, h2, Grp.mul_one] at h1
  exact h1

theorem inv_one : ι (e : G) = e := by
  have h := Grp.mul_right_inv (e : G)
  rw [Grp.one_mul] at h
  exact h

/-- Elementary plaquette loop u0 ⋆ u1 ⋆ u2⁻¹ ⋆ u3⁻¹. -/
def plaq (u0 u1 u2 u3 : G) : G :=
  ((u0 ⋆ u1) ⋆ ι u2) ⋆ ι u3

/-- Exact gauge covariance of an elementary plaquette under local gauge transformation (g0,g1,g2,g3). -/
theorem plaq_gauge_cov (g0 g1 g2 g3 u0 u1 u2 u3 : G) :
    plaq (g0 ⋆ u0 ⋆ ι g1) (g1 ⋆ u1 ⋆ ι g2) (g3 ⋆ u2 ⋆ ι g2) (g0 ⋆ u3 ⋆ ι g3) =
    g0 ⋆ plaq u0 u1 u2 u3 ⋆ ι g0 := by
  unfold plaq
  rw [inv_mul_rev, inv_mul_rev, inv_inv, inv_mul_rev, inv_mul_rev, inv_inv]
  simp only [Grp.mul_assoc]
  have h1 : ι g1 ⋆ (g1 ⋆ (u1 ⋆ (ι g2 ⋆ (g2 ⋆ (ι u2 ⋆ (ι g3 ⋆ (g3 ⋆ (ι u3 ⋆ ι g0)))))))) =
            u1 ⋆ (ι u2 ⋆ (ι u3 ⋆ ι g0)) := by
    rw [← Grp.mul_assoc (ι g1) g1, Grp.mul_left_inv, Grp.one_mul]
    rw [← Grp.mul_assoc (ι g2) g2, Grp.mul_left_inv, Grp.one_mul]
    rw [← Grp.mul_assoc (ι g3) g3, Grp.mul_left_inv, Grp.one_mul]
  rw [h1]

/--
  Spanning-tree gauge on a single 3-cube:
  7 tree edges set to e; the 5 remaining free links are encoded by (Pbot, F1, F2, F3, F4):
    U0(e1)    = Pbot⁻¹
    U0(e2)    = F1⁻¹
    U1(e0+e2) = F2⁻¹
    U0(e1+e2) = (Pbot ⋆ F3)⁻¹
    U1(e2)    = F4⁻¹
-/
structure TreeCube (G : Type u) where
  Pbot : G
  F1   : G
  F2   : G
  F3   : G
  F4   : G

def TreeCube.u0_0 (_ : TreeCube G) : G := e
def TreeCube.u1_0 (_ : TreeCube G) : G := e
def TreeCube.u2_0 (_ : TreeCube G) : G := e
def TreeCube.u1_e0 (_ : TreeCube G) : G := e
def TreeCube.u2_e0 (_ : TreeCube G) : G := e
def TreeCube.u2_e1 (_ : TreeCube G) : G := e
def TreeCube.u2_e01 (_ : TreeCube G) : G := e

def TreeCube.u0_e1 (c : TreeCube G) : G := ι c.Pbot
def TreeCube.u0_e2 (c : TreeCube G) : G := ι c.F1
def TreeCube.u1_e02 (c : TreeCube G) : G := ι c.F2
def TreeCube.u0_e12 (c : TreeCube G) : G := ι (c.Pbot ⋆ c.F3)
def TreeCube.u1_e2 (c : TreeCube G) : G := ι c.F4

theorem TreeCube.bot_plaq_eq (c : TreeCube G) :
    plaq c.u0_0 c.u1_e0 c.u0_e1 c.u1_0 = c.Pbot := by
  unfold plaq TreeCube.u0_0 TreeCube.u1_e0 TreeCube.u0_e1 TreeCube.u1_0
  rw [Grp.one_mul, inv_inv, Grp.one_mul, inv_one, Grp.mul_one]

theorem TreeCube.side1_plaq_eq (c : TreeCube G) :
    plaq c.u0_0 c.u2_e0 c.u0_e2 c.u2_0 = c.F1 := by
  unfold plaq TreeCube.u0_0 TreeCube.u2_e0 TreeCube.u0_e2 TreeCube.u2_0
  rw [Grp.one_mul, inv_inv, Grp.one_mul, inv_one, Grp.mul_one]

theorem TreeCube.side2_plaq_eq (c : TreeCube G) :
    plaq c.u1_e0 c.u2_e01 c.u1_e02 c.u2_e0 = c.F2 := by
  unfold plaq TreeCube.u1_e0 TreeCube.u2_e01 TreeCube.u1_e02 TreeCube.u2_e0
  rw [Grp.one_mul, inv_inv, Grp.one_mul, inv_one, Grp.mul_one]

theorem TreeCube.side3_plaq_eq (c : TreeCube G) :
    plaq c.u0_e1 c.u2_e01 c.u0_e12 c.u2_e1 = c.F3 := by
  unfold plaq TreeCube.u0_e1 TreeCube.u2_e01 TreeCube.u0_e12 TreeCube.u2_e1
  rw [Grp.mul_one, inv_inv, inv_one, Grp.mul_one, ← Grp.mul_assoc, Grp.mul_left_inv, Grp.one_mul]

theorem TreeCube.side4_plaq_eq (c : TreeCube G) :
    plaq c.u1_0 c.u2_e1 c.u1_e2 c.u2_0 = c.F4 := by
  unfold plaq TreeCube.u1_0 TreeCube.u2_e1 TreeCube.u1_e2 TreeCube.u2_0
  rw [Grp.one_mul, inv_inv, Grp.one_mul, inv_one, Grp.mul_one]

/--
  Exact non-Abelian 3-cube Bianchi identity in spanning-tree gauge:
  Ptop = F1⁻¹ ⋆ F2⁻¹ ⋆ Pbot ⋆ F3 ⋆ F4.
-/
theorem TreeCube.top_plaq_eq (c : TreeCube G) :
    plaq c.u0_e2 c.u1_e02 c.u0_e12 c.u1_e2 =
    (((ι c.F1 ⋆ ι c.F2) ⋆ c.Pbot) ⋆ c.F3) ⋆ c.F4 := by
  unfold plaq TreeCube.u0_e2 TreeCube.u1_e02 TreeCube.u0_e12 TreeCube.u1_e2
  rw [inv_inv, inv_inv, ← Grp.mul_assoc (ι c.F1 ⋆ ι c.F2) c.Pbot c.F3]

/-- Exact cyclic-conjugation identity: (P ⋆ X ⋆ P⁻¹) ⋆ P = P ⋆ X. -/
theorem conj_mul_cancel (P X : G) :
    (P ⋆ X ⋆ ι P) ⋆ P = P ⋆ X := by
  rw [Grp.mul_assoc, Grp.mul_assoc, Grp.mul_left_inv, Grp.mul_one]

end GradientFlow
