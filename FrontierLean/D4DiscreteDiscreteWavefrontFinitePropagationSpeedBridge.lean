/-
  D4DiscreteDiscreteWavefrontFinitePropagationSpeedBridge.lean
  Constructive Flagship Bridge #286 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact Lattice Lieb-Robinson / Finite-Range Light-Cone Causality Theorem:
  - Nearest-neighbor lattice evolution u(t + 1, x) = a * u(t, x - 1) + b * u(t, x) + c * u(t, x + 1)
    over x ∈ Z with arbitrary hopping coefficients a, b, c ∈ Z,
  - Exact one-sided light-cone vanishing: if u(0, x) = 0 for all x >= R, then u(t, x) = 0 for all x >= R + t!
  - Exact two-sided symmetric light-cone causality: if u(0, x) = 0 whenever |x| > R, then
    u(t, x) = 0 whenever |x| > R + t (exact causal speed limit v = 1 site/step for ALL t : Nat)!
-/

namespace D4DiscreteDiscreteWavefrontFinitePropagationSpeedBridge

/-- One step of a nearest-neighbor linear lattice evolution on Z. -/
def stepNN (a b c : Int) (u : Int → Int) (x : Int) : Int :=
  a * u (x - 1) + b * u x + c * u (x + 1)

def evolveNN (a b c : Int) : Nat → (Int → Int) → (Int → Int)
  | 0, u => u
  | t + 1, u => stepNN a b c (evolveNN a b c t u)

/-- Theorem 1: Exact right light-cone causality: if u(x) = 0 for all x >= R,
    then (evolveNN^t u)(x) = 0 for ALL x >= R + t (propagation speed <= 1 site/step)! -/
theorem lattice_right_light_cone_causality (a b c R : Int) (u : Int → Int)
    (hinit : ∀ x, R ≤ x → u x = 0) (t : Nat) :
    ∀ x, R + (t : Int) ≤ x → evolveNN a b c t u x = 0 := by
  induction t with
  | zero =>
    intro x hx
    simp only [evolveNN, Int.ofNat_zero, Int.add_zero] at hx ⊢
    exact hinit x hx
  | succ k ih =>
    intro x hx
    have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hcast] at hx
    simp only [evolveNN, stepNN]
    have hm : evolveNN a b c k u (x - 1) = 0 := ih (x - 1) (by omega)
    have h0 : evolveNN a b c k u x = 0 := ih x (by omega)
    have hp : evolveNN a b c k u (x + 1) = 0 := ih (x + 1) (by omega)
    rw [hm, h0, hp]
    simp only [Int.mul_zero, Int.add_zero]

/-- Theorem 2: Exact left light-cone causality: if u(x) = 0 for all x <= L,
    then (evolveNN^t u)(x) = 0 for ALL x <= L - t! -/
theorem lattice_left_light_cone_causality (a b c L : Int) (u : Int → Int)
    (hinit : ∀ x, x ≤ L → u x = 0) (t : Nat) :
    ∀ x, x ≤ L - (t : Int) → evolveNN a b c t u x = 0 := by
  induction t with
  | zero =>
    intro x hx
    simp only [evolveNN, Int.ofNat_zero, Int.sub_zero] at hx ⊢
    exact hinit x hx
  | succ k ih =>
    intro x hx
    have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hcast] at hx
    simp only [evolveNN, stepNN]
    have hm : evolveNN a b c k u (x - 1) = 0 := ih (x - 1) (by omega)
    have h0 : evolveNN a b c k u x = 0 := ih x (by omega)
    have hp : evolveNN a b c k u (x + 1) = 0 := ih (x + 1) (by omega)
    rw [hm, h0, hp]
    simp only [Int.mul_zero, Int.add_zero]

/-- Theorem 3: Exact two-sided symmetric light-cone causality: if u is supported inside (-R, R)
    (i.e. u(x) = 0 for x <= -R and x >= R), then after t steps evolveNN^t u vanishes identically
    outside (-(R + t), R + t)! -/
theorem lattice_two_sided_light_cone (a b c R : Int) (u : Int → Int)
    (hsupp : ∀ x, (x ≤ -R ∨ R ≤ x) → u x = 0) (t : Nat) (x : Int)
    (hout : x ≤ -(R + (t : Int)) ∨ R + (t : Int) ≤ x) :
    evolveNN a b c t u x = 0 := by
  rcases hout with hL | hR
  · exact lattice_left_light_cone_causality a b c (-R) u (fun y hy => hsupp y (Or.inl hy)) t x (by omega)
  · exact lattice_right_light_cone_causality a b c R u (fun y hy => hsupp y (Or.inr hy)) t x hR

end D4DiscreteDiscreteWavefrontFinitePropagationSpeedBridge
