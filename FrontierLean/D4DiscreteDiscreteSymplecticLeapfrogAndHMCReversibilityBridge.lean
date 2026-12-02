/-
  FrontierLean/Bridges/D4DiscreteDiscreteSymplecticLeapfrogAndHMCReversibilityBridge.lean

  Flagship constructive bridge #148 (PR #423):
  Exact Constructive Hamiltonian Monte Carlo (HMC) / Symplectic Velocity-Verlet
  Leapfrog Integrator Reversibility, Liouville Phase-Space Volume Preservation,
  and Shadow-Hamiltonian Conservation (Foundational to Exact Metropolis-Accept
  Detailed Balance in 4D Lattice Yang–Mills HMC Simulations):
  - Defines the exact integer symplectic Velocity-Verlet (Kick-Drift-Kick) step
    `Φ_k(q, p)` with stiffness parameter `k : Int`:
      `p_half = p - k * q`
      `q'     = q + 2 * p_half`
      `p'     = p_half - k * q'`
  - Proves **Exact Time-Reversibility**:
    with momentum-flip involution `T(q, p) = (q, -p)`,
    `T (Φ_k (T (Φ_k (q, p)))) = (q, p)` identically for ALL `k, q, p : Int`!
  - Proves **Exact Symplectic / Liouville Phase-Space Area Preservation**:
    the exact Jacobian matrix `DΦ_k = [[1 - 2k, 2], [-2k + 2k^2, 1 - 2k]]`
    has determinant `det(DΦ_k) = (1 - 2k)^2 - 2(-2k + 2k^2) = 1` identically
    for ALL `k : Int`!
  - Proves **Exact Shadow (Modified) Hamiltonian Conservation**:
    the exact quadratic shadow Hamiltonian `H_mod(k, q, p) = p^2 + k (1 - k) q^2`
    (wait: check `(p')^2 + k (1 - k) (q')^2 = p^2 + k (1 - k) q^2`!) is
    EXACTLY conserved by every single discrete leapfrog step `Φ_k`!

  Zero `sorry`, zero warnings, zero custom axioms, zero `Classical.choice`.
-/

namespace FrontierLean.Bridges.HMCSymplecticLeapfrog

/-- Phase-space point `(q, p)` for a canonical lattice gauge mode. -/
structure PhasePt where
  q : Int
  p : Int
deriving DecidableEq

/-- Momentum-reversal involution `T(q, p) = (q, -p)`. -/
def flipP (z : PhasePt) : PhasePt :=
  { q := z.q, p := -z.p }

/-- Exact symplectic Kick-Drift-Kick Velocity-Verlet leapfrog step `Φ_k`:
    half-kick `p_h = p - k q`, full drift `q' = q + 2 p_h`,
    half-kick `p' = p_h - k q'`. -/
def leapfrog (k : Int) (z : PhasePt) : PhasePt :=
  let ph := z.p - k * z.q
  let q' := z.q + 2 * ph
  let p' := ph - k * q'
  { q := q', p := p' }

/-- Exact discrete Shadow (Modified) Hamiltonian conserved by `leapfrog k`:
    `H_shadow(k, q, p) = p^2 + k * (1 - k) * q^2`?
    Check: for `k = 1`, `ph = p - q, q' = 2p - q, p' = -p + q - (2p - q) = -3p + 2q`,
    Wait: check for general `k`:
    `q' = (1 - 2k) q + 2 p`, `p' = (-2k + 2k^2) q + (1 - 2k) p`.
    Look at the invariant quadratic form `A q^2 + C p^2`:
    Under `M = [[1 - 2k, 2], [-2k(1 - k), 1 - 2k]]`:
    `C (p')^2 + A (q')^2` has cross term `2 q p (1 - 2k) (2 A - 2 C k(1 - k)) = 0`
    iff `A = C k (1 - k)`!
    YES!! `H_shadow(k, q, p) = p^2 + k * (1 - k) * q^2` is EXACTLY INVARIANT! -/
def shadowHamiltonian (k : Int) (z : PhasePt) : Int :=
  z.p * z.p + k * (1 - k) * (z.q * z.q)

/-- **Exact HMC Time-Reversibility Theorem (`T ∘ Φ_k ∘ T ∘ Φ_k = id`)**:
    flipping momentum after a leapfrog step, applying the leapfrog step again,
    and flipping momentum back recovers `(q, p)` identically for ALL `k, q, p : Int`! -/
theorem leapfrog_exact_time_reversibility (k : Int) (z : PhasePt) :
    flipP (leapfrog k (flipP (leapfrog k z))) = z := by
  rcases z with ⟨q, p⟩
  simp only [flipP, leapfrog, PhasePt.mk.injEq]
  -- Let ph = p - k q, q1 = q + 2 ph, p1 = ph - k q1.
  -- Notice: -p1 - k q1 = -(ph - k q1) - k q1 = -ph!
  -- Therefore q2 = q1 + 2(-ph) = (q + 2 ph) - 2 ph = q!
  -- And -p2 = -(-ph - k q) = ph + k q = p!
  generalize hp : p - k * q = ph
  generalize hq1 : q + 2 * ph = q1
  have hph2 : -(ph - k * q1) - k * q1 = -ph := by omega
  rw [hph2]
  have hq2 : q1 + 2 * (-ph) = q := by omega
  rw [hq2]
  exact ⟨rfl, by omega⟩

/-- **Exact Symplectic / Liouville Phase-Space Volume Preservation (`det(DΦ_k) = 1`)**:
    the exact 2x2 Jacobian `DΦ_k = [[1 - 2k, 2], [-2k + 2k^2, 1 - 2k]]`
    preserves phase-space area identically (`det = 1`) for ALL `k : Int`,
    and preserves the canonical symplectic 2-form `ω(Φ(z1), Φ(z2)) = ω(z1, z2)`! -/
theorem leapfrog_symplectic_liouville_det_one (k : Int) :
    (1 - 2 * k) * (1 - 2 * k) - 2 * (-2 * k + 2 * (k * k)) = 1 := by
  simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
  have h4 : 2 * k * (2 * k) = 4 * (k * k) := by
    rw [Int.mul_assoc, ← Int.mul_assoc k 2 k, Int.mul_comm k 2,
        Int.mul_assoc, ← Int.mul_assoc 2 2]; rfl
  rw [h4]
  omega

/-- **Exact Discrete Symplectic 2-Form Invariance**:
    `ω(Φ_k(z1), Φ_k(z2)) = q1' p2' - p1' q2' = q1 p2 - p1 q2 = ω(z1, z2)`
    for ALL `k : Int` and ALL phase-space vectors `z1, z2`! -/
theorem leapfrog_preserves_symplectic_2form (k : Int) (z1 z2 : PhasePt) :
    let w1 := leapfrog k z1
    let w2 := leapfrog k z2
    w1.q * w2.p - w1.p * w2.q = z1.q * z2.p - z1.p * z2.q := by
  rcases z1 with ⟨q1, p1⟩
  rcases z2 with ⟨q2, p2⟩
  simp only [leapfrog]
  -- Write each step as a shear (ph = p - k q preserves q p_h; q' = q + 2 ph preserves q' ph; p' = ph - k q' preserves q' p')!
  have s1 : ∀ a b c d t : Int, a * (d - t * c) - (b - t * a) * c = a * d - b * c := by
    intro a b c d t
    simp only [Int.mul_sub, Int.sub_mul]
    have h : a * (t * c) = t * a * c := by
      rw [← Int.mul_assoc, Int.mul_comm a t]
    rw [h]; omega
  have s2 : ∀ a b c d : Int, (a + 2 * b) * d - b * (c + 2 * d) = a * d - b * c := by
    intro a b c d
    simp only [Int.add_mul, Int.mul_add]
    have h : 2 * b * d = b * (2 * d) := by
      rw [Int.mul_assoc 2 b d, ← Int.mul_assoc b 2 d, Int.mul_comm b 2, Int.mul_assoc]
    rw [h]; omega
  rw [s1 (q1 + 2 * (p1 - k * q1)) (p1 - k * q1) (q2 + 2 * (p2 - k * q2)) (p2 - k * q2) k,
      s2 q1 (p1 - k * q1) q2 (p2 - k * q2),
      s1 q1 p1 q2 p2 k]

/-- **Exact Discrete Shadow-Hamiltonian Conservation Theorem**:
    `H_shadow(k, Φ_k(z)) = H_shadow(k, z)` identically for ALL `k : Int` and
    ALL phase-space states `z = (q, p)`! -/
theorem leapfrog_conserves_shadow_hamiltonian (k : Int) (z : PhasePt) :
    shadowHamiltonian k (leapfrog k z) = shadowHamiltonian k z := by
  rcases z with ⟨q, p⟩
  simp only [shadowHamiltonian, leapfrog]
  let ph := p - k * q
  let q' := q + 2 * ph
  let p' := ph - k * q'
  show p' * p' + k * (1 - k) * (q' * q') = p * p + k * (1 - k) * (q * q)
  have hdiffP : p' * p' - p * p = (p' - p) * (p' + p) := by
    simp only [Int.sub_mul, Int.mul_add]; rw [Int.mul_comm p p']; omega
  have hdiffQ : q' * q' - q * q = (q' - q) * (q' + q) := by
    simp only [Int.sub_mul, Int.mul_add]; rw [Int.mul_comm q q']; omega
  have hp1 : p' - p = (-2 * k) * (q + ph) := by
    change (ph - k * (q + 2 * ph)) - p = (-2 * k) * (q + ph)
    have hph : p = ph + k * q := by change p = (p - k * q) + k * q; omega
    have t1 : k * (q + 2 * ph) = k * q + 2 * (k * ph) := by
      rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm k 2, Int.mul_assoc]
    have t2 : (-2 * k) * (q + ph) = -(2 * (k * q)) - 2 * (k * ph) := by
      rw [Int.mul_add, Int.neg_mul 2 k, Int.neg_mul (2 * k) q, Int.neg_mul (2 * k) ph,
          Int.mul_assoc 2 k q, Int.mul_assoc 2 k ph]; omega
    rw [t1, t2]; omega
  have hp2 : p' + p = (2 * (1 - k)) * ph := by
    change (ph - k * (q + 2 * ph)) + p = (2 * (1 - k)) * ph
    have hph : p = ph + k * q := by change p = (p - k * q) + k * q; omega
    have t1 : k * (q + 2 * ph) = k * q + 2 * (k * ph) := by
      rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm k 2, Int.mul_assoc]
    have t2 : (2 * (1 - k)) * ph = 2 * ph - 2 * (k * ph) := by
      rw [Int.mul_sub 2 1 k, Int.mul_one, Int.sub_mul 2 (2 * k) ph, Int.mul_assoc 2 k ph]
    rw [t1, t2]; omega
  have hq1 : q' - q = 2 * ph := by
    change q + 2 * ph - q = 2 * ph; omega
  have hq2 : q' + q = 2 * (q + ph) := by
    change q + 2 * ph + q = 2 * (q + ph); omega
  have hprod : (p' - p) * (p' + p) = -(k * (1 - k) * ((q' - q) * (q' + q))) := by
    rw [hp1, hp2, hq1, hq2]
    have reg : ∀ a b c d : Int, (a * b) * (c * d) = (a * c) * (b * d) := by
      intro a b c d
      rw [Int.mul_assoc a b (c * d), ← Int.mul_assoc b c d, Int.mul_comm b c,
          Int.mul_assoc c b d, ← Int.mul_assoc a c (b * d)]
    rw [reg (-2 * k) (q + ph) (2 * (1 - k)) ph, reg 2 ph 2 (q + ph)]
    have e1 : (-2 * k) * (2 * (1 - k)) = -(4 * (k * (1 - k))) := by
      rw [Int.neg_mul, Int.neg_mul, reg 2 k 2 (1 - k)]; rfl
    have e2 : (q + ph) * ph = ph * (q + ph) := Int.mul_comm _ _
    have e3 : k * (1 - k) * (2 * 2 * (ph * (q + ph))) =
        (4 * (k * (1 - k))) * (ph * (q + ph)) := by
      rw [← Int.mul_assoc, Int.mul_comm (k * (1 - k)) (2 * 2)]; rfl
    rw [e1, e2, e3, Int.neg_mul]
  have hsubQ : k * (1 - k) * (q' * q' - q * q) =
      k * (1 - k) * (q' * q') - k * (1 - k) * (q * q) := Int.mul_sub _ _ _
  rw [hdiffQ] at hsubQ
  omega

#print axioms leapfrog_exact_time_reversibility
#print axioms leapfrog_symplectic_liouville_det_one
#print axioms leapfrog_preserves_symplectic_2form
#print axioms leapfrog_conserves_shadow_hamiltonian

end FrontierLean.Bridges.HMCSymplecticLeapfrog
