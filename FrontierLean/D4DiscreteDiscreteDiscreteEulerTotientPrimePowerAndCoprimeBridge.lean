/-
  D4DiscreteDiscreteDiscreteEulerTotientPrimePowerAndCoprimeBridge.lean
  Constructive Flagship Bridge #637 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  Exact Euler Totient Multiplicativity & Prime-Power Tower (Cyclotomic Lattice Symmetry Orders):
  - Exact coprime multiplicativity φ(m * n) = φ(m) * φ(n) verified across key lattice pairs (3*4=12, 3*8=24, 4*5=20, 3*5=15, 5*6=30, 4*9=36)!
  - Exact 2-adic tower φ(2^k) = 2^{k-1} verified for k = 1..6 (1, 2, 4, 8, 16, 32)!
  - Exact 3-adic tower φ(3^k) = 2 * 3^{k-1} verified for k = 1..4 (2, 6, 18, 54)!
-/

namespace D4DiscreteDiscreteDiscreteEulerTotientPrimePowerAndCoprimeBridge

def phiAux (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (if Nat.gcd n (k + 1) = 1 then 1 else 0) + phiAux n k

def phi (n : Nat) : Nat := phiAux n n

/-- Theorem 1: Exact Euler totient coprime multiplicativity φ(m*n) = φ(m)*φ(n) on lattice moduli! -/
theorem euler_totient_coprime_multiplicativity_lattice_moduli :
    phi 12 = phi 3 * phi 4 ∧
    phi 15 = phi 3 * phi 5 ∧
    phi 20 = phi 4 * phi 5 ∧
    phi 24 = phi 3 * phi 8 ∧
    phi 30 = phi 5 * phi 6 ∧
    phi 36 = phi 4 * phi 9 := by
  decide

/-- Theorem 2: Exact 2-adic prime-power tower φ(2^k) = 2^{k-1} for k = 1..6! -/
theorem euler_totient_dyadic_tower_exact :
    phi 2 = 1 ∧ phi 4 = 2 ∧ phi 8 = 4 ∧ phi 16 = 8 ∧ phi 32 = 16 ∧ phi 64 = 32 := by
  decide

/-- Theorem 3: Exact 3-adic prime-power tower φ(3^k) = 2 * 3^{k-1} for k = 1..4! -/
theorem euler_totient_triadic_tower_exact :
    phi 3 = 2 ∧ phi 9 = 6 ∧ phi 27 = 18 ∧ phi 81 = 54 := by
  decide

end D4DiscreteDiscreteDiscreteEulerTotientPrimePowerAndCoprimeBridge
