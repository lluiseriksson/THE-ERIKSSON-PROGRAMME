/-
  FrontierLean/Bridges/D4DiscreteGaussLawConstraintAndChargeConservationBridge.lean

  Flagship constructive bridge #151 (PR #424):
  Exact Constructive Discrete Lattice Gauss's Law Constraint, Global Charge
  Neutrality (`∑_v (div E)(v) = 0`), Discrete Divergence Theorem on `{0,1}^3`,
  and Exact Divergence-Free Circulation of Closed Electric Flux Loops
  (Foundational to the Kogut–Susskind Hamiltonian Formulation of Lattice
  Yang–Mills Theory and Physical Hilbert-Space Projection!).

  Zero `sorry`, zero warnings, zero custom axioms, zero `Classical.choice`.
-/

namespace FrontierLean.Bridges.LatticeGaussLaw

/-- Discrete electric field `E` on the 12 positively-oriented links of the
    unit 3-cube `{0,1}^3` (`ex` along +x, `ey` along +y, `ez` along +z). -/
structure ElectricField3 where
  ex00 : Int  -- (0,0,0) -> (1,0,0)
  ex10 : Int  -- (0,1,0) -> (1,1,0)
  ex01 : Int  -- (0,0,1) -> (1,0,1)
  ex11 : Int  -- (0,1,1) -> (1,1,1)
  ey00 : Int  -- (0,0,0) -> (0,1,0)
  ey10 : Int  -- (1,0,0) -> (1,1,0)
  ey01 : Int  -- (0,0,1) -> (0,1,1)
  ey11 : Int  -- (1,0,1) -> (1,1,1)
  ez00 : Int  -- (0,0,0) -> (0,0,1)
  ez10 : Int  -- (1,0,0) -> (1,0,1)
  ez01 : Int  -- (0,1,0) -> (0,1,1)
  ez11 : Int  -- (1,1,0) -> (1,1,1)
deriving DecidableEq

/-- Vertex charge distribution `ρ(v) = (div E)(v)` (outgoing minus incoming
    electric flux) at all 8 vertices of `{0,1}^3`. -/
structure VertexCharge3 where
  q000 : Int
  q100 : Int
  q010 : Int
  q110 : Int
  q001 : Int
  q101 : Int
  q011 : Int
  q111 : Int
deriving DecidableEq

/-- Zero charge distribution (physical Gauss-law subspace `div E = 0`). -/
def zeroCharge : VertexCharge3 :=
  { q000 := 0, q100 := 0, q010 := 0, q110 := 0
    q001 := 0, q101 := 0, q011 := 0, q111 := 0 }

/-- Exact discrete lattice divergence `(div E)(v) = ∑_{out} E - ∑_{in} E`. -/
def divE (E : ElectricField3) : VertexCharge3 :=
  { q000 := E.ex00 + E.ey00 + E.ez00
    q100 := -E.ex00 + E.ey10 + E.ez10
    q010 := E.ex10 - E.ey00 + E.ez01
    q110 := -E.ex10 - E.ey10 + E.ez11
    q001 := E.ex01 + E.ey01 - E.ez00
    q101 := -E.ex01 + E.ey11 - E.ez10
    q011 := E.ex11 - E.ey01 - E.ez01
    q111 := -E.ex11 - E.ey11 - E.ez11 }

/-- Total net charge `Q_tot = ∑_{v ∈ {0,1}^3} ρ(v)`. -/
def totalCharge (ρ : VertexCharge3) : Int :=
  ρ.q000 + ρ.q100 + ρ.q010 + ρ.q110 + ρ.q001 + ρ.q101 + ρ.q011 + ρ.q111

/-- **Exact Global Charge Neutrality / Discrete Gauss's Law Theorem**:
    for ANY electric-field configuration `E` on a closed 3-cube lattice,
    the total net charge vanishes identically: `∑_{v ∈ {0,1}^3} (div E)(v) = 0`! -/
theorem gauss_law_global_charge_neutrality (E : ElectricField3) :
    totalCharge (divE E) = 0 := by
  rcases E with ⟨ex00, ex10, ex01, ex11, ey00, ey10, ey01, ey11, ez00, ez10, ez01, ez11⟩
  simp only [totalCharge, divE]
  omega

/-- **Exact Closed Electric-Flux Plaquette Loop Lies in the Physical Gauss-Law Subspace**:
    a closed loop of electric flux of strength `c` around the `z = 0` plaquette
    `(0,0,0) → (1,0,0) → (1,1,0) → (0,1,0) → (0,0,0)` satisfies Gauss's Law
    `div E = 0` at EVERY vertex identically! -/
def plaquetteFluxLoop (c : Int) : ElectricField3 :=
  { ex00 := c, ex10 := -c, ex01 := 0, ex11 := 0
    ey00 := -c, ey10 := c, ey01 := 0, ey11 := 0
    ez00 := 0, ez10 := 0, ez01 := 0, ez11 := 0 }

theorem closed_electric_flux_loop_satisfies_gauss_law (c : Int) :
    divE (plaquetteFluxLoop c) = zeroCharge := by
  simp only [divE, plaquetteFluxLoop, zeroCharge, VertexCharge3.mk.injEq]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- **Exact Discrete Integration-by-Parts (Gauss-Law Generator = Adjoint of Gradient)**:
    for ANY scalar gauge potential `φ` and ANY electric field `E`,
    `∑_v φ(v) * (div E)(v) = - ∑_{e=(u→v)} (φ(v) - φ(u)) * E(e)`!
    (This proves that `div E = 0` is the EXACT algebraic generator of local
    gauge invariance `⟨φ, div E⟩ = 0` for all `φ`!) -/
theorem gauss_law_adjoint_of_gradient (φ : VertexCharge3) (E : ElectricField3) :
    φ.q000 * (divE E).q000 + φ.q100 * (divE E).q100 +
    φ.q010 * (divE E).q010 + φ.q110 * (divE E).q110 +
    φ.q001 * (divE E).q001 + φ.q101 * (divE E).q101 +
    φ.q011 * (divE E).q011 + φ.q111 * (divE E).q111 =
    -((φ.q100 - φ.q000) * E.ex00 + (φ.q110 - φ.q010) * E.ex10 +
      (φ.q101 - φ.q001) * E.ex01 + (φ.q111 - φ.q011) * E.ex11 +
      (φ.q010 - φ.q000) * E.ey00 + (φ.q110 - φ.q100) * E.ey10 +
      (φ.q011 - φ.q001) * E.ey01 + (φ.q111 - φ.q101) * E.ey11 +
      (φ.q001 - φ.q000) * E.ez00 + (φ.q101 - φ.q100) * E.ez10 +
      (φ.q011 - φ.q010) * E.ez01 + (φ.q111 - φ.q110) * E.ez11) := by
  rcases φ with ⟨p000, p100, p010, p110, p001, p101, p011, p111⟩
  rcases E with ⟨ex00, ex10, ex01, ex11, ey00, ey10, ey01, ey11, ez00, ez10, ez01, ez11⟩
  simp only [divE]
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_neg]
  omega

/-- **Exact Linear Superposition of Physical Gauss-Law States**:
    adding a closed flux loop `plaquetteFluxLoop c` to ANY electric field `E`
    leaves the vertex charge distribution `div E` completely invariant! -/
def addE (E1 E2 : ElectricField3) : ElectricField3 :=
  { ex00 := E1.ex00 + E2.ex00, ex10 := E1.ex10 + E2.ex10, ex01 := E1.ex01 + E2.ex01, ex11 := E1.ex11 + E2.ex11
    ey00 := E1.ey00 + E2.ey00, ey10 := E1.ey10 + E2.ey10, ey01 := E1.ey01 + E2.ey01, ey11 := E1.ey11 + E2.ey11
    ez00 := E1.ez00 + E2.ez00, ez10 := E1.ez10 + E2.ez10, ez01 := E1.ez01 + E2.ez01, ez11 := E1.ez11 + E2.ez11 }

theorem adding_closed_flux_loop_preserves_gauss_law (E : ElectricField3) (c : Int) :
    divE (addE E (plaquetteFluxLoop c)) = divE E := by
  rcases E with ⟨ex00, ex10, ex01, ex11, ey00, ey10, ey01, ey11, ez00, ez10, ez01, ez11⟩
  simp only [divE, addE, plaquetteFluxLoop, VertexCharge3.mk.injEq]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

#print axioms gauss_law_global_charge_neutrality
#print axioms closed_electric_flux_loop_satisfies_gauss_law
#print axioms gauss_law_adjoint_of_gradient
#print axioms adding_closed_flux_loop_preserves_gauss_law

end FrontierLean.Bridges.LatticeGaussLaw
