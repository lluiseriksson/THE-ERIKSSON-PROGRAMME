/-
  D4DiscreteDiscreteGreenIdentitySummationByPartsBridge.lean
  Constructive Flagship Bridge #252 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 1D Discrete Green's First Identity (Summation by Parts for the Discrete Laplacian):
  - Discrete Dirichlet energy D(u, v, N) = ∑_{i=0}^{N-1} (u(i+1) - u(i)) * (v(i+1) - v(i)),
  - Discrete negative-Laplacian pairing L(u, v, N) = ∑_{i=0}^{N-1} u(i+1) * (2 v(i+1) - v(i) - v(i+2)),
  - Exact Discrete Green's First Identity with explicit boundary terms for ALL N : Nat:
      L(u, v, N) = D(u, v, N) + u(0) * (v(1) - v(0)) - u(N) * (v(N+1) - v(N))!
  - Exact periodic-ring Green's Identity (u(N)=u(0), v(N)=v(0), v(N+1)=v(1)):
      L(u, v, N) = D(u, v, N)  ==>  symmetry L(u, v, N) = L(v, u, N) AND positivity L(u, u, N) >= 0!
-/

namespace D4DiscreteDiscreteGreenIdentitySummationByPartsBridge

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hn : 0 ≤ -x := by omega
    have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul_neg] using h2

def dirichletPair (u v : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => dirichletPair u v n + (u (n + 1) - u n) * (v (n + 1) - v n)

def negLaplacianPair (u v : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => negLaplacianPair u v n + u (n + 1) * (2 * v (n + 1) - v n - v (n + 2))

/-- Theorem 1: Exact 1D Discrete Green's First Identity for ALL u, v : Nat → Int and ALL N : Nat:
    ∑_{i=0}^{N-1} u(i+1) (2 v(i+1) - v(i) - v(i+2))
    = ∑_{i=0}^{N-1} (u(i+1) - u(i)) (v(i+1) - v(i)) + u(0)(v(1) - v(0)) - u(N)(v(N+1) - v(N))! -/
theorem discrete_green_first_identity (u v : Nat → Int) (N : Nat) :
    negLaplacianPair u v N =
    dirichletPair u v N + u 0 * (v 1 - v 0) - u N * (v (N + 1) - v N) := by
  induction N with
  | zero =>
    simp only [negLaplacianPair, dirichletPair, Nat.zero_add]
    omega
  | succ k ih =>
    simp only [negLaplacianPair, dirichletPair, ih]
    have hstep : u (k + 1) * (2 * v (k + 1) - v k - v (k + 2)) =
        (u (k + 1) - u k) * (v (k + 1) - v k) + u k * (v (k + 1) - v k) -
        u (k + 1) * (v (k + 2) - v (k + 1)) := by
      simp only [Int.mul_sub, Int.sub_mul]
      rw [Int.mul_left_comm (u (k + 1)) 2 (v (k + 1))]
      omega
    have h2 : k + 1 + 1 = k + 2 := rfl
    rw [h2, hstep]
    omega

/-- Theorem 2: Exact periodic-ring discrete Green's identity & positive semi-definiteness
    of the negative lattice Laplacian ⟨u, -Δu⟩ = ∑ (u(i+1) - u(i))^2 >= 0! -/
theorem periodic_neg_laplacian_nonneg (u : Nat → Int) (N : Nat)
    (hper0 : u N = u 0) (hper1 : u (N + 1) = u 1) :
    negLaplacianPair u u N = dirichletPair u u N ∧ 0 ≤ negLaplacianPair u u N := by
  have hg := discrete_green_first_identity u u N
  rw [hper0, hper1] at hg
  have heq : negLaplacianPair u u N = dirichletPair u u N := by omega
  have hnn : 0 ≤ dirichletPair u u N := by
    clear hg heq hper0 hper1
    induction N with
    | zero => simp only [dirichletPair]; decide
    | succ k ih =>
      simp only [dirichletPair]
      have hs := sq_nonneg (u (k + 1) - u k)
      omega
  exact ⟨heq, by omega⟩

/-- Theorem 3: Exact self-adjointness (symmetry) of the periodic discrete Laplacian:
    ⟨u, -Δv⟩ = ⟨v, -Δu⟩ for ALL periodic fields u, v on Z/NZ! -/
theorem periodic_neg_laplacian_symmetric (u v : Nat → Int) (N : Nat)
    (hu0 : u N = u 0) (hu1 : u (N + 1) = u 1)
    (hv0 : v N = v 0) (hv1 : v (N + 1) = v 1) :
    negLaplacianPair u v N = negLaplacianPair v u N := by
  have h1 := discrete_green_first_identity u v N
  have h2 := discrete_green_first_identity v u N
  rw [hu0, hv0, hv1] at h1
  rw [hv0, hu0, hu1] at h2
  have hsym : dirichletPair u v N = dirichletPair v u N := by
    clear h1 h2 hu0 hu1 hv0 hv1
    induction N with
    | zero => rfl
    | succ k ih =>
      simp only [dirichletPair, ih]
      rw [Int.mul_comm (u (k + 1) - u k) (v (k + 1) - v k)]
  omega

end D4DiscreteDiscreteGreenIdentitySummationByPartsBridge
