/-
  D4DiscreteDiscreteGreenSecondIdentitySymmetryBridge.lean
  Constructive Flagship Bridge #282 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 1D Discrete Green's Second Identity (Lagrange-Green Reciprocity with Boundary Wronskian):
  - For ANY fields u, v : Nat → Int and ANY interval length N : Nat,
    let (Δf)(i + 1) := f(i + 2) - 2 f(i + 1) + f(i),
    and discrete boundary Wronskian W(u, v, k) := u(k) v(k + 1) - u(k + 1) v(k):
  - Exact Discrete Green's Second Identity:
      ∑_{i=0}^{N-1} (u(i+1) (Δv)(i+1) - v(i+1) (Δu)(i+1)) = W(u, v, N) - W(u, v, 0)!
  - Immediate periodic-ring self-adjointness: if W(u, v, N) = W(u, v, 0), then ⟨u, Δv⟩ = ⟨v, Δu⟩!
  - Immediate discrete harmonic reciprocity: if Δu = 0 and Δv = 0, then W(u, v, N) = W(u, v, 0)!
-/

namespace D4DiscreteDiscreteGreenSecondIdentitySymmetryBridge

def lapAt (f : Nat → Int) (i : Nat) : Int := f (i + 2) - 2 * f (i + 1) + f i

def green2Sum (u v : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => green2Sum u v n + (u (n + 1) * lapAt v n - v (n + 1) * lapAt u n)

def bndWronsk (u v : Nat → Int) (k : Nat) : Int :=
  u k * v (k + 1) - u (k + 1) * v k

/-- Theorem 1: Exact 1D Discrete Green's Second Identity for ALL u, v : Nat → Int and ALL N : Nat:
    ∑_{i=0}^{N-1} (u(i+1) Δv(i+1) - v(i+1) Δu(i+1)) = W(u, v, N) - W(u, v, 0)! -/
theorem discrete_green_second_identity (u v : Nat → Int) (N : Nat) :
    green2Sum u v N = bndWronsk u v N - bndWronsk u v 0 := by
  induction N with
  | zero => simp only [green2Sum]; omega
  | succ k ih =>
    simp only [green2Sum, ih, lapAt, bndWronsk]
    have hstep : u (k + 1) * (v (k + 2) - 2 * v (k + 1) + v k) -
                 v (k + 1) * (u (k + 2) - 2 * u (k + 1) + u k) =
                 (u (k + 1) * v (k + 2) - u (k + 2) * v (k + 1)) -
                 (u k * v (k + 1) - u (k + 1) * v k) := by
      simp only [Int.mul_add, Int.mul_sub]
      rw [Int.mul_left_comm (u (k + 1)) 2 (v (k + 1)),
          Int.mul_left_comm (v (k + 1)) 2 (u (k + 1)),
          Int.mul_comm (v (k + 1)) (u (k + 1)),
          Int.mul_comm (v (k + 1)) (u (k + 2)),
          Int.mul_comm (v (k + 1)) (u k)]
      omega
    have hk2 : k + 1 + 1 = k + 2 := rfl
    rw [hk2]
    omega

/-- Theorem 2: Exact periodic boundary self-adjointness: if u, v have matching boundary
    Wronskian W(u, v, N) = W(u, v, 0), then ∑ (u Δv - v Δu) = 0! -/
theorem discrete_green_second_periodic_vanishing (u v : Nat → Int) (N : Nat)
    (hu0 : u N = u 0) (hu1 : u (N + 1) = u 1)
    (hv0 : v N = v 0) (hv1 : v (N + 1) = v 1) :
    green2Sum u v N = 0 := by
  rw [discrete_green_second_identity]
  simp only [bndWronsk, hu0, hu1, hv0, hv1, Nat.zero_add]
  omega

/-- Theorem 3: Exact discrete harmonic Wronskian conservation directly from Green's 2nd identity:
    if Δu = 0 and Δv = 0 on {0, ..., N-1}, then W(u, v, N) = W(u, v, 0)! -/
theorem discrete_harmonic_wronskian_conservation (u v : Nat → Int) (N : Nat)
    (hu : ∀ i, i < N → lapAt u i = 0)
    (hv : ∀ i, i < N → lapAt v i = 0) :
    bndWronsk u v N = bndWronsk u v 0 := by
  have hg := discrete_green_second_identity u v N
  have hzero : green2Sum u v N = 0 := by
    clear hg
    induction N with
    | zero => rfl
    | succ k ih =>
      simp only [green2Sum, ih (fun i hi => hu i (by omega)) (fun i hi => hv i (by omega)),
                 hu k (by omega), hv k (by omega), Int.mul_zero, Int.sub_self, Int.add_zero]
  omega

end D4DiscreteDiscreteGreenSecondIdentitySymmetryBridge
