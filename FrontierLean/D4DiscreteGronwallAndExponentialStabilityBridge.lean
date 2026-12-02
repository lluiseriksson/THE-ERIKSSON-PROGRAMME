/-!
# Universal Constructive Discrete Gronwall Lemma & Uniform All-Scale Contractive RG Stability
(Bridge #82 — Pure Constructive Multi-Step Renormalization-Group Recursion Engine)

Proves **universally for ALL `n : Nat`** with ZERO imports, ZERO Mathlib, ZERO `sorry`,
and ZERO `Classical.choice`:

1. **Universal Homogeneous Discrete Gronwall Lemma (`∀ u : Nat → Nat, ∀ D, M, n`)**:
   - If `D * u(k + 1) ≤ M * u(k)` for every step `k` (with `D ≥ 1`), then
     `D^n * u(n) ≤ M^n * u(0)` for **ALL** `n : Nat`!
2. **Universal Inhomogeneous Contractive Discrete Gronwall Lemma (Multi-Step Balaban RG Induction!)**:
   - If `D * u(k + 1) ≤ q * u(k) + eps` at EVERY RG step `k` with strict contraction `q < D`
     and uniform truncation error `eps`, then for **ALL** `n : Nat`:
     `(D - q) * D^n * u(n) ≤ (D - q) * q^n * u(0) + (D^n - q^n) * eps`!
   - **Immediate Uniform All-Scale Fixed-Point Trap Corollary**:
     If `(D - q) * u(0) ≤ eps` (initial error inside the RG invariant ball `eps / (D - q)`),
     then `(D - q) * u(n) ≤ eps` for **EVERY** RG scale `n : Nat` — the trajectory NEVER
     escapes the Balaban small-field invariant ball at ANY scale `n → ∞`!

Toolchain: `leanprover/lean4:v4.36.0` (`0 sorry`, `0 warnings`, `0 Classical.choice`).
-/

namespace FrontierLean.Bridges.DiscreteGronwallRGStability

/-- 1. Universal Homogeneous Discrete Gronwall Lemma (`∀ n : Nat`):
    `∀ k, D * u(k + 1) ≤ M * u(k)` ⇒ `D^n * u(n) ≤ M^n * u(0)`. -/
theorem homogeneous_discrete_gronwall (u : Nat → Nat) (D M : Nat)
    (hstep : ∀ k, D * u (k + 1) ≤ M * u k) :
    ∀ n : Nat, D ^ n * u n ≤ M ^ n * u 0 := by
  intro n
  induction n with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul]
    exact Nat.le_refl _
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    have h1 : D ^ k * (D * u (k + 1)) ≤ D ^ k * (M * u k) :=
      Nat.mul_le_mul_left (D ^ k) (hstep k)
    have h2 : M * (D ^ k * u k) ≤ M * (M ^ k * u 0) :=
      Nat.mul_le_mul_left M ih
    have hL : D ^ k * D * u (k + 1) = D ^ k * (D * u (k + 1)) := Nat.mul_assoc _ _ _
    have hMid : D ^ k * (M * u k) = M * (D ^ k * u k) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (D ^ k) M, Nat.mul_assoc]
    have hR : M ^ k * M * u 0 = M * (M ^ k * u 0) := by
      rw [Nat.mul_comm (M ^ k) M, Nat.mul_assoc]
    omega

/-- 2. **UNIVERSAL INHOMOGENEOUS CONTRACTIVE DISCRETE GRONWALL LEMMA (`∀ n : Nat`)**:
    Under `∀ k, D * u(k + 1) ≤ q * u(k) + eps` with `q < D`,
    `(D - q) * D^n * u(n) + q^n * eps ≤ (D - q) * q^n * u(0) + D^n * eps` for ALL `n : Nat`! -/
theorem inhomogeneous_contractive_gronwall (u : Nat → Nat) (D q eps : Nat)
    (hq : q ≤ D)
    (hstep : ∀ k, D * u (k + 1) ≤ q * u k + eps) :
    ∀ n : Nat, (D - q) * D ^ n * u n + q ^ n * eps ≤ (D - q) * q ^ n * u 0 + D ^ n * eps := by
  intro n
  induction n with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one]
    exact Nat.le_refl _
  | succ k ih =>
    -- Multiply `hstep k : D * u(k+1) <= q * u k + eps` by `(D - q) * D^k`,
    -- then bound `(D - q) * D^k * (q * u k) = q * ((D - q) * D^k * u k)` using `ih`!
    have h1 : ((D - q) * D ^ k) * (D * u (k + 1)) ≤ ((D - q) * D ^ k) * (q * u k + eps) :=
      Nat.mul_le_mul_left _ (hstep k)
    have hL : (D - q) * D ^ (k + 1) * u (k + 1) = ((D - q) * D ^ k) * (D * u (k + 1)) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc (D - q) (D ^ k) D, Nat.mul_assoc]
    have hdist : ((D - q) * D ^ k) * (q * u k + eps) =
        q * ((D - q) * D ^ k * u k) + (D - q) * (D ^ k * eps) := by
      rw [Nat.mul_add]
      have ha : ((D - q) * D ^ k) * (q * u k) = q * ((D - q) * D ^ k * u k) := by
        calc ((D - q) * D ^ k) * (q * u k)
            = (((D - q) * D ^ k) * q) * u k := by rw [← Nat.mul_assoc]
          _ = (q * ((D - q) * D ^ k)) * u k := by rw [Nat.mul_comm ((D - q) * D ^ k) q]
          _ = q * ((D - q) * D ^ k * u k) := by rw [Nat.mul_assoc]
      have hb : ((D - q) * D ^ k) * eps = (D - q) * (D ^ k * eps) := Nat.mul_assoc _ _ _
      rw [ha, hb]
    have hih_mul : q * ((D - q) * D ^ k * u k + q ^ k * eps) ≤
        q * ((D - q) * q ^ k * u 0 + D ^ k * eps) :=
      Nat.mul_le_mul_left q ih
    rw [Nat.mul_add, Nat.mul_add] at hih_mul
    have hq_u0 : q * ((D - q) * q ^ k * u 0) = (D - q) * q ^ (k + 1) * u 0 := by
      rw [Nat.pow_succ]
      calc q * ((D - q) * q ^ k * u 0)
          = (q * ((D - q) * q ^ k)) * u 0 := by rw [← Nat.mul_assoc]
        _ = ((D - q) * (q ^ k * q)) * u 0 := by
              have : q * ((D - q) * q ^ k) = (D - q) * (q ^ k * q) := by
                rw [← Nat.mul_assoc, Nat.mul_comm q (D - q), Nat.mul_assoc, Nat.mul_comm q (q ^ k)]
              rw [this]
    have hq_eps : q * (q ^ k * eps) = q ^ (k + 1) * eps := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm q (q ^ k)]
    have hD_eps : (D - q) * (D ^ k * eps) + q * (D ^ k * eps) = D ^ (k + 1) * eps := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hq, Nat.pow_succ, Nat.mul_comm (D ^ k) D, Nat.mul_assoc]
    omega

/-- 3. **UNIVERSAL ALL-SCALE INVARIANT-BALL TRAP COROLLARY (`∀ n : Nat`)**:
    If `D > 0`, `q ≤ D`, `∀ k, D * u(k + 1) ≤ q * u(k) + eps`, AND initial condition
    `(D - q) * u(0) ≤ eps`, then `(D - q) * u(n) ≤ eps` at **EVERY** RG scale `n : Nat`! -/
theorem contractive_rg_invariant_ball_trap (u : Nat → Nat) (D q eps : Nat)
    (hD : 0 < D) (hq : q ≤ D)
    (hinit : (D - q) * u 0 ≤ eps)
    (hstep : ∀ k, D * u (k + 1) ≤ q * u k + eps) :
    ∀ n : Nat, (D - q) * u n ≤ eps := by
  intro n
  have hgron := inhomogeneous_contractive_gronwall u D q eps hq hstep n
  have hq_bound : (D - q) * q ^ n * u 0 ≤ q ^ n * eps := by
    have h1 : q ^ n * ((D - q) * u 0) ≤ q ^ n * eps := Nat.mul_le_mul_left (q ^ n) hinit
    have hcomm : (D - q) * q ^ n * u 0 = q ^ n * ((D - q) * u 0) := by
      rw [Nat.mul_comm (D - q) (q ^ n), Nat.mul_assoc]
    omega
  have hD_bound : D ^ n * ((D - q) * u n) ≤ D ^ n * eps := by
    have hcomm : (D - q) * D ^ n * u n = D ^ n * ((D - q) * u n) := by
      rw [Nat.mul_comm (D - q) (D ^ n), Nat.mul_assoc]
    omega
  exact Nat.le_of_mul_le_mul_left hD_bound (Nat.pow_pos hD)

end FrontierLean.Bridges.DiscreteGronwallRGStability

#print axioms FrontierLean.Bridges.DiscreteGronwallRGStability.homogeneous_discrete_gronwall
#print axioms FrontierLean.Bridges.DiscreteGronwallRGStability.inhomogeneous_contractive_gronwall
#print axioms FrontierLean.Bridges.DiscreteGronwallRGStability.contractive_rg_invariant_ball_trap
