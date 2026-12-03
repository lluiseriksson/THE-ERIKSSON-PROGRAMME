/-
  D4DiscreteDiscreteDivergenceTheorem2DPlaquetteBridge.lean
  Constructive Flagship Bridge #267 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 2D Discrete Stokes / Plaquette-to-Wilson-Loop Circulation Theorem:
  - On a 2x2 grid of 4 elementary plaquettes, summing the 4 oriented plaquette curls cancels ALL
    4 interior shared links identically, leaving the exact outer 8-link perimeter Wilson loop!
  - Exact U(1) lattice gauge invariance of the 2x2 outer Wilson loop under arbitrary vertex gauge
    shifts φ_{ij} at all 9 lattice vertices!
  - Exact 1x2 rectangle additivity F_left + F_right = W_{1x2}!
-/

namespace D4DiscreteDiscreteDivergenceTheorem2DPlaquetteBridge

/-- Oriented plaquette curl F(h_bot, v_right, h_top, v_left) = h_bot + v_right - h_top - v_left. -/
def plaqCurl (hb vr ht vl : Int) : Int := hb + vr - ht - vl

/-- Theorem 1: Exact 1x2 discrete Stokes cancellation of the shared interior vertical link vm! -/
theorem stokes_1x2_rectangle_exact (hb1 hb2 vr ht1 ht2 vl vm : Int) :
    plaqCurl hb1 vm ht1 vl + plaqCurl hb2 vr ht2 vm =
    hb1 + hb2 + vr - ht2 - ht1 - vl := by
  simp only [plaqCurl]
  omega

/-- Theorem 2: Exact 2x2 Discrete Stokes Theorem (4 elementary plaquettes -> 8-link perimeter):
    ALL 4 interior links (vm0, vm1, hm0, hm1) cancel identically! -/
theorem stokes_2x2_four_plaquettes_exact
    (hb0 hb1 ht0 ht1 vl0 vl1 vr0 vr1 hm0 hm1 vm0 vm1 : Int) :
    plaqCurl hb0 vm0 hm0 vl0 +
    plaqCurl hb1 vr0 hm1 vm0 +
    plaqCurl hm0 vm1 ht0 vl1 +
    plaqCurl hm1 vr1 ht1 vm1 =
    hb0 + hb1 + vr0 + vr1 - ht1 - ht0 - vl1 - vl0 := by
  simp only [plaqCurl]
  omega

/-- Theorem 3: Exact 2x2 outer-loop U(1) lattice gauge invariance under arbitrary vertex
    gauge potentials φ00..φ22 at all 8 perimeter vertices! -/
theorem stokes_2x2_perimeter_gauge_invariant
    (hb0 hb1 ht0 ht1 vl0 vl1 vr0 vr1 p00 p10 p20 p21 p22 p12 p02 p01 : Int) :
    (hb0 + p10 - p00) + (hb1 + p20 - p10) +
    (vr0 + p21 - p20) + (vr1 + p22 - p21) -
    (ht1 + p22 - p12) - (ht0 + p12 - p02) -
    (vl1 + p02 - p01) - (vl0 + p01 - p00) =
    hb0 + hb1 + vr0 + vr1 - ht1 - ht0 - vl1 - vl0 := by
  omega

end D4DiscreteDiscreteDivergenceTheorem2DPlaquetteBridge
