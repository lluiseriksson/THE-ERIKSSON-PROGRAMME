/-
  D4DiscreteDiscreteAiryBesselThreeTermSturmBridge.lean
  Constructive Flagship Bridge #273 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact Discrete Sturm-Liouville / 1D Tight-Binding Schrödinger Wronskian Conservation (Abel):
  - For ANY potential V : Nat → Int and ANY two solutions u, v of the discrete Schrödinger equation
      y(n + 2) + y(n) = V(n) * y(n + 1),
  - Exact discrete Wronskian W(n) := u(n) * v(n + 1) - u(n + 1) * v(n) satisfies:
      W(n + 1) = W(n)  for ALL n : Nat  ==>  W(n) = W(0) for ALL n : Nat!
  - Direct consequence: discrete eigenfunction uniqueness (W(0) = 0 ==> W(n) = 0 ∀ n)!
-/

namespace D4DiscreteDiscreteAiryBesselThreeTermSturmBridge

def wronskian (u v : Nat → Int) (n : Nat) : Int :=
  u n * v (n + 1) - u (n + 1) * v n

/-- Theorem 1: Exact one-step discrete Abel-Wronskian invariance W(n + 1) = W(n) for ANY
    potential value Vn ∈ Z whenever u, v satisfy y(n+2) + y(n) = Vn * y(n+1)! -/
theorem discrete_sturm_wronskian_one_step (u0 u1 u2 v0 v1 v2 Vn : Int)
    (hu : u2 + u0 = Vn * u1) (hv : v2 + v0 = Vn * v1) :
    u1 * v2 - u2 * v1 = u0 * v1 - u1 * v0 := by
  have hu2 : u2 = Vn * u1 - u0 := by omega
  have hv2 : v2 = Vn * v1 - v0 := by omega
  rw [hu2, hv2, Int.mul_sub, Int.sub_mul]
  have hc : u1 * (Vn * v1) = Vn * u1 * v1 := by
    rw [Int.mul_left_comm u1 Vn v1, ← Int.mul_assoc Vn u1 v1]
  rw [hc, Int.mul_comm u0 v1]
  omega

/-- Theorem 2: Exact all-step discrete Sturm-Liouville Wronskian conservation W(n) = W(0)
    for ALL n : Nat and ANY discrete Schrödinger potential V : Nat → Int! -/
theorem discrete_sturm_wronskian_conserved_all_n (u v V : Nat → Int)
    (hu : ∀ n, u (n + 2) + u n = V n * u (n + 1))
    (hv : ∀ n, v (n + 2) + v n = V n * v (n + 1)) (n : Nat) :
    wronskian u v n = wronskian u v 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hstep := discrete_sturm_wronskian_one_step
      (u k) (u (k + 1)) (u (k + 2)) (v k) (v (k + 1)) (v (k + 2)) (V k) (hu k) (hv k)
    change u (k + 1) * v (k + 2) - u (k + 2) * v (k + 1) = wronskian u v 0
    rw [hstep]
    exact ih

/-- Theorem 3: Exact Sturm-Liouville vanishing criterion: if W(0) = 0, then W(n) = 0 for ALL n : Nat! -/
theorem discrete_sturm_wronskian_zero_persists (u v V : Nat → Int)
    (hu : ∀ n, u (n + 2) + u n = V n * u (n + 1))
    (hv : ∀ n, v (n + 2) + v n = V n * v (n + 1))
    (h0 : wronskian u v 0 = 0) (n : Nat) :
    wronskian u v n = 0 := by
  rw [discrete_sturm_wronskian_conserved_all_n u v V hu hv n, h0]

end D4DiscreteDiscreteAiryBesselThreeTermSturmBridge
