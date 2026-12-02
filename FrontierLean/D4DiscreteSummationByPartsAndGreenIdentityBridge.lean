/-!
# Universal Arbitrary-Length Discrete Summation-by-Parts & 1D Green's First Identity Bridge
(Bridge #91 — Pure Constructive Discrete Calculus & Self-Adjoint Laplacian Core)

Proves **universally for ALL finite fields `u, v : List Int` of arbitrary length** with ZERO
imports, ZERO Mathlib, ZERO `sorry`, and ZERO `Classical.choice`:

1. **Exact Arbitrary-Length Discrete Summation-by-Parts (Abel Integration-by-Parts)**:
   - For any starting boundary `(u0, v0)` and any sequence of pairs `ps : List (Int × Int)`:
     $$\sum_{k} (u_{k+1} - u_k) v_k + \sum_{k} u_{k+1} (v_{k+1} - v_k) = u_n v_n - u_0 v_0$$
2. **Exact Discrete 1D Dirichlet Green's First Identity (`∀ us : List Int`)**:
   - For ANY interior field `us = [u_1, ..., u_n]` padded with zero Dirichlet boundary `u_0 = u_{n+1} = 0`,
     the discrete negative Laplacian quadratic form equals the exact Dirichlet energy:
     $$\sum_{k=1}^{n} u_k (2 u_k - u_{k-1} - u_{k+1}) = \sum_{e=0}^{n} (u_{e+1} - u_e)^2$$
3. **Universal Strict Nonnegativity of the 1D Discrete Dirichlet Laplacian (`∀ us : List Int`)**:
   - `0 ≤ dirichletLaplacianQuad us` for EVERY arbitrary-length field `us : List Int`!
4. **Universal Discrete Telescoping Derivative Identity (`∀ u0, us`)**:
   - `∑ (u_{k+1} - u_k) = last(u0, us) - u0`!

Directly underpins discrete integration by parts, self-adjoint lattice Laplacian coercivity,
and boundary-term cancellation in Balaban's RG block-averaging operators.

Toolchain: `leanprover/lean4:v4.36.0` (`0 sorry`, `0 warnings`, `0 Classical.choice`).
-/

namespace FrontierLean.Bridges.SummationByPartsGreen

/-- Forward-difference product `∑ (u_{k+1} - u_k) * v_k`. -/
def sumDiffU (u0 v0 : Int) : List (Int × Int) → Int
  | [] => 0
  | (u1, v1) :: rest => (u1 - u0) * v0 + sumDiffU u1 v1 rest

/-- Shifted forward-difference product `∑ u_{k+1} * (v_{k+1} - v_k)`. -/
def sumUDiffV (_u0 v0 : Int) : List (Int × Int) → Int
  | [] => 0
  | (u1, v1) :: rest => u1 * (v1 - v0) + sumUDiffV u1 v1 rest

/-- Final pair `(u_n, v_n)`. -/
def lastPair (u0 v0 : Int) : List (Int × Int) → Int × Int
  | [] => (u0, v0)
  | (u1, v1) :: rest => lastPair u1 v1 rest

/-- 1. **EXACT ARBITRARY-LENGTH DISCRETE SUMMATION BY PARTS (ABEL INTEGRATION BY PARTS)**:
    `∑ (u_{k+1} - u_k) v_k + ∑ u_{k+1} (v_{k+1} - v_k) = u_n v_n - u_0 v_0`! -/
theorem discrete_summation_by_parts (u0 v0 : Int) (ps : List (Int × Int)) :
    sumDiffU u0 v0 ps + sumUDiffV u0 v0 ps =
      (lastPair u0 v0 ps).1 * (lastPair u0 v0 ps).2 - u0 * v0 := by
  induction ps generalizing u0 v0 with
  | nil => simp [sumDiffU, sumUDiffV, lastPair]
  | cons p rest ih =>
    rcases p with ⟨u1, v1⟩
    simp only [sumDiffU, sumUDiffV, lastPair]
    have hstep := ih u1 v1
    have h1 : (u1 - u0) * v0 = u1 * v0 - u0 * v0 := Int.sub_mul u1 u0 v0
    have h2 : u1 * (v1 - v0) = u1 * v1 - u1 * v0 := Int.mul_sub u1 v1 v0
    clear ih
    omega

/-- Next interior value (or `0` at right Dirichlet boundary). -/
def headOrZero : List Int → Int
  | [] => 0
  | x :: _ => x

/-- Discrete Dirichlet Laplacian quadratic form `∑_{k} u_k (2 u_k - u_{k-1} - u_{k+1})`
    starting with left neighbor `prev`. -/
def lapQuadAux (prev : Int) : List Int → Int
  | [] => 0
  | u :: us => u * (2 * u - prev - headOrZero us) + lapQuadAux u us

/-- Discrete Dirichlet gradient energy `∑ (u_{e+1} - u_e)^2` with left neighbor `prev`
    and right Dirichlet boundary `0`. -/
def dirEnergyAux (prev : Int) : List Int → Int
  | [] => prev * prev
  | u :: us => (u - prev) * (u - prev) + dirEnergyAux u us

/-- Helper identity with general left boundary `prev`:
    `dirEnergyAux prev us = prev^2 - prev * headOrZero us + lapQuadAux prev us`?
    Actually: `∑ (u_k - u_{k-1})^2 + u_n^2 = prev^2 - prev * headOrZero us`!
    Check `us = [u]`: `dirEnergy = (u - prev)^2 + u^2 = prev^2 - 2 prev u + 2 u^2`,
    while `lapQuad = u * (2 u - prev) = 2 u^2 - prev u`.
    So `dirEnergyAux prev us = prev * (prev - headOrZero us) + lapQuadAux prev us`! -/
theorem dirEnergyAux_eq (prev : Int) (us : List Int) :
    dirEnergyAux prev us = prev * (prev - headOrZero us) + lapQuadAux prev us := by
  induction us generalizing prev with
  | nil =>
    simp [dirEnergyAux, lapQuadAux, headOrZero]
  | cons u us ih =>
    simp only [dirEnergyAux, lapQuadAux]
    change (u - prev) * (u - prev) + dirEnergyAux u us =
           prev * (prev - u) + (u * (2 * u - prev - headOrZero us) + lapQuadAux u us)
    have hstep := ih u
    have h1 : (u - prev) * (u - prev) = u * u - 2 * (u * prev) + prev * prev := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have hc : prev * u = u * prev := Int.mul_comm prev u
      omega
    have h2 : u * (u - headOrZero us) = u * u - u * headOrZero us := Int.mul_sub _ _ _
    have h3 : prev * (prev - u) = prev * prev - prev * u := Int.mul_sub _ _ _
    have h4 : u * (2 * u - prev - headOrZero us) =
        2 * (u * u) - u * prev - u * headOrZero us := by
      rw [Int.mul_sub, Int.mul_sub]
      have h2u : u * (2 * u) = 2 * (u * u) := by
        rw [← Int.mul_assoc, Int.mul_comm u 2, Int.mul_assoc]
      omega
    have hpu : prev * u = u * prev := Int.mul_comm prev u
    clear ih
    omega

/-- 2. **EXACT DISCRETE 1D DIRICHLET GREEN'S FIRST IDENTITY (`∀ us : List Int`)**:
    With zero Dirichlet boundary `u_0 = u_{n+1} = 0`,
    `∑ u_k (2 u_k - u_{k-1} - u_{k+1}) = ∑ (u_{e+1} - u_e)^2`! -/
theorem discrete_green_first_identity_dirichlet (us : List Int) :
    lapQuadAux 0 us = dirEnergyAux 0 us := by
  have h := dirEnergyAux_eq 0 us
  simp only [Int.zero_mul, Int.zero_add] at h
  exact h.symm

private theorem int_sq_nonneg (z : Int) : 0 ≤ z * z :=
  if hz : 0 ≤ z then Int.mul_nonneg hz hz
  else
    have h : 0 ≤ -z := by omega
    have h2 : 0 ≤ (-z) * (-z) := Int.mul_nonneg h h
    by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h2; exact h2

private theorem dirEnergyAux_nonneg (prev : Int) (us : List Int) :
    0 ≤ dirEnergyAux prev us := by
  induction us generalizing prev with
  | nil => exact int_sq_nonneg prev
  | cons u us ih =>
    simp only [dirEnergyAux]
    exact Int.add_nonneg (int_sq_nonneg (u - prev)) (ih u)

/-- 3. **UNIVERSAL DISCRETE DIRICHLET LAPLACIAN POSITIVITY (`∀ us : List Int`)**:
    `0 ≤ ⟨u, (-Δ_D) u⟩` for EVERY finite field `us : List Int`! -/
theorem discrete_dirichlet_laplacian_nonneg (us : List Int) :
    0 ≤ lapQuadAux 0 us := by
  rw [discrete_green_first_identity_dirichlet]
  exact dirEnergyAux_nonneg 0 us

/-- Discrete forward-difference sum `∑ (u_{k+1} - u_k)`. -/
def sumFwdDiff (u0 : Int) : List Int → Int
  | [] => 0
  | u1 :: rest => (u1 - u0) + sumFwdDiff u1 rest

def lastVal (u0 : Int) : List Int → Int
  | [] => u0
  | u1 :: rest => lastVal u1 rest

/-- 4. **UNIVERSAL DISCRETE FUNDAMENTAL THEOREM OF CALCULUS (`∀ u0, us`)**:
    `∑ (u_{k+1} - u_k) = u_n - u_0`! -/
theorem discrete_fundamental_theorem_calculus (u0 : Int) (us : List Int) :
    sumFwdDiff u0 us = lastVal u0 us - u0 := by
  induction us generalizing u0 with
  | nil => simp [sumFwdDiff, lastVal]
  | cons u1 rest ih =>
    simp only [sumFwdDiff, lastVal]
    have h := ih u1
    clear ih
    omega

end FrontierLean.Bridges.SummationByPartsGreen

#print axioms FrontierLean.Bridges.SummationByPartsGreen.discrete_summation_by_parts
#print axioms FrontierLean.Bridges.SummationByPartsGreen.discrete_green_first_identity_dirichlet
#print axioms FrontierLean.Bridges.SummationByPartsGreen.discrete_dirichlet_laplacian_nonneg
#print axioms FrontierLean.Bridges.SummationByPartsGreen.discrete_fundamental_theorem_calculus
