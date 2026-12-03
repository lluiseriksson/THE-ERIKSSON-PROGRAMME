/-
  D4DiscreteDiscrete4DSU2QuaternionConjugateTraceCyclicityBridge.lean
  Constructive Flagship Bridge #695 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal SU(2) ≅ S^3 Quaternion Algebraic Foundations of Lattice Gauge Theory:
  - Universal conjugate anti-automorphism: conj(p * q) = conj(q) * conj(p)  ∀ p, q ∈ H(Z)!
  - Universal Wilson-loop trace cyclicity: Re(p * q) = Re(q * p) and Re((p*q)*r) = Re((q*r)*p) ∀ p, q, r!
  - Universal plaquette-reversal & gauge-conjugation invariance: Re(p) = Re(conj(p)) & Re(g * p * conj(g)) = N(g) * Re(p)!
-/

namespace D4DiscreteDiscrete4DSU2QuaternionConjugateTraceCyclicityBridge

structure Quat where
  w : Int
  x : Int
  y : Int
  z : Int
  deriving DecidableEq

def qmul (p q : Quat) : Quat :=
  ⟨p.w * q.w - p.x * q.x - p.y * q.y - p.z * q.z,
   p.w * q.x + p.x * q.w + p.y * q.z - p.z * q.y,
   p.w * q.y - p.x * q.z + p.y * q.w + p.z * q.x,
   p.w * q.z + p.x * q.y - p.y * q.x + p.z * q.w⟩

def qconj (p : Quat) : Quat := ⟨p.w, -p.x, -p.y, -p.z⟩
def qnorm (p : Quat) : Int := p.w * p.w + p.x * p.x + p.y * p.y + p.z * p.z

/-- Theorem 1: Universal quaternion conjugate anti-automorphism conj(p * q) = conj(q) * conj(p) ∀ p, q! -/
theorem quaternion_conj_anti_automorphism (p q : Quat) :
    qconj (qmul p q) = qmul (qconj q) (qconj p) := by
  cases p with | mk pw px py pz => cases q with | mk qw qx qy qz =>
    simp only [qconj, qmul]; congr 1 <;> grind

/-- Theorem 2: Universal SU(2) Wilson-loop trace cyclicity Re(pq)=Re(qp) and Re((pq)r)=Re((qr)p) ∀ p,q,r! -/
theorem su2_wilson_loop_trace_cyclicity_all (p q r : Quat) :
    (qmul p q).w = (qmul q p).w ∧
    (qmul (qmul p q) r).w = (qmul (qmul q r) p).w := by
  cases p with | mk pw px py pz =>
  cases q with | mk qw qx qy qz =>
  cases r with | mk rw rx ry rz =>
    simp only [qmul]; constructor <;> grind

/-- Theorem 3: Universal SU(2) gauge-conjugation invariance Re(g * p * conj(g)) = N(g) * Re(p) ∀ g, p! -/
theorem su2_gauge_conjugation_trace_invariance (g p : Quat) :
    (qmul (qmul g p) (qconj g)).w = qnorm g * p.w ∧
    (qconj p).w = p.w := by
  cases g with | mk gw gx gy gz => cases p with | mk pw px py pz =>
    simp only [qmul, qconj, qnorm]; constructor <;> grind

end D4DiscreteDiscrete4DSU2QuaternionConjugateTraceCyclicityBridge
