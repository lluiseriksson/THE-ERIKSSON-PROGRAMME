/-
  D4DiscreteDiscrete4DD4TetrahedronBianchiFluxZeroGaugeBridge.lean
  Constructive Flagship Bridge #622 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal 4D D_4 Simplicial 3-Cell (Tetrahedron Δ^3) Lattice Bianchi Identity & Gauge Invariance:
  On a 3-simplex with 4 sites {0,1,2,3}, 6 oriented link variables (a01, a02, a03, a12, a13, a23) ∈ Z^6,
  and 4 triangular plaquette curvatures F_{ijk} = a_{ij} + a_{jk} - a_{ik}:
  - Exact simplicial Bianchi identity (d^2 A = 0, ZERO net magnetic monopole flux):
      F_{123} - F_{023} + F_{013} - F_{012} = 0   ∀ a ∈ Z^6!
  - Exact gauge invariance of ALL FOUR triangular plaquettes under arbitrary site shifts
      a_{ij}' = a_{ij} + φ_j - φ_i   ∀ φ ∈ Z^4!
  - Exact pure-gauge flatness: if a_{ij} = φ_j - φ_i, then ALL FOUR plaquettes vanish identically!
-/

namespace D4DiscreteDiscrete4DD4TetrahedronBianchiFluxZeroGaugeBridge

def F012 (a01 a02 a12 : Int) : Int := a01 + a12 - a02
def F013 (a01 a03 a13 : Int) : Int := a01 + a13 - a03
def F023 (a02 a03 a23 : Int) : Int := a02 + a23 - a03
def F123 (a12 a13 a23 : Int) : Int := a12 + a23 - a13

/-- Theorem 1: Universal simplicial Bianchi identity F_{123} - F_{023} + F_{013} - F_{012} = 0 ∀ a ∈ Z^6! -/
theorem d4_tetrahedron_bianchi_zero_monopole_flux (a01 a02 a03 a12 a13 a23 : Int) :
    F123 a12 a13 a23 - F023 a02 a03 a23 + F013 a01 a03 a13 - F012 a01 a02 a12 = 0 := by
  simp only [F123, F023, F013, F012]; grind

/-- Theorem 2: Universal gauge invariance of ALL FOUR triangular plaquettes under arbitrary φ ∈ Z^4! -/
theorem d4_tetrahedron_all_four_plaquettes_gauge_invariant
    (a01 a02 a03 a12 a13 a23 p0 p1 p2 p3 : Int) :
    F012 (a01 + p1 - p0) (a02 + p2 - p0) (a12 + p2 - p1) = F012 a01 a02 a12 ∧
    F013 (a01 + p1 - p0) (a03 + p3 - p0) (a13 + p3 - p1) = F013 a01 a03 a13 ∧
    F023 (a02 + p2 - p0) (a03 + p3 - p0) (a23 + p3 - p2) = F023 a02 a03 a23 ∧
    F123 (a12 + p2 - p1) (a13 + p3 - p1) (a23 + p3 - p2) = F123 a12 a13 a23 := by
  simp only [F012, F013, F023, F123]
  refine ⟨by grind, by grind, by grind, by grind⟩

/-- Theorem 3: Universal pure-gauge flatness: a_{ij} = φ_j - φ_i ==> ALL 4 plaquettes = 0! -/
theorem d4_tetrahedron_pure_gauge_flatness (p0 p1 p2 p3 : Int) :
    F012 (p1 - p0) (p2 - p0) (p2 - p1) = 0 ∧
    F013 (p1 - p0) (p3 - p0) (p3 - p1) = 0 ∧
    F023 (p2 - p0) (p3 - p0) (p3 - p2) = 0 ∧
    F123 (p2 - p1) (p3 - p1) (p3 - p2) = 0 := by
  simp only [F012, F013, F023, F123]
  refine ⟨by grind, by grind, by grind, by grind⟩

end D4DiscreteDiscrete4DD4TetrahedronBianchiFluxZeroGaugeBridge
