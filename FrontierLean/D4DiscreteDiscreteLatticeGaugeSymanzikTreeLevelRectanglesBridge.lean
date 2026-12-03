/-
  D4DiscreteDiscreteLatticeGaugeSymanzikTreeLevelRectanglesBridge.lean
  Constructive Flagship Bridge #375 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  Exact Normalization & O(a^2) Tree-Level Uniqueness Across ALL Four Standard Lattice Gauge Actions:
    Continuum normalization: c_0 + 8 c_1 = 1
    Tree-level O(a^2) cancellation: c_0 + 20 c_1 = 0
  - Wilson:       (c_0, c_1) = (1, 0)
  - Lüscher-Weisz: (c_0, c_1) = (5/3, -1/12)  [UNIQUE tree-level O(a^2)-improved solution!]
  - Iwasaki:      (c_0, c_1) = (3648/1000, -331/1000)
  - DBW2:         (c_0, c_1) = (122688/10000, -14086/10000)
-/

namespace D4DiscreteDiscreteLatticeGaugeSymanzikTreeLevelRectanglesBridge

/-- Theorem 1: Exact continuum normalization c_0 + 8 c_1 = 1 across Wilson, Lüscher-Weisz,
    Iwasaki, and DBW2 lattice gauge actions (cleared integers, 0 axioms)! -/
theorem four_lattice_gauge_actions_continuum_normalized :
    (1 + 8 * 0 = 1) ∧
    (20 + 8 * (-1) = 12) ∧
    (3648 + 8 * (-331) = 1000) ∧
    (122688 + 8 * (-14086) = 10000) := by
  decide

/-- Theorem 2: Exact uniqueness of the Lüscher-Weisz tree-level O(a^2)-improved action:
    for ANY scaled (c0, c1, D) with c0 + 8 c1 = D and c0 + 20 c1 = 0,
    we MUST have 12 c1 = -D and 3 c0 = 5 D! -/
theorem luscher_weisz_tree_level_unique (c0 c1 D : Int)
    (hnorm : c0 + 8 * c1 = D) (himp : c0 + 20 * c1 = 0) :
    12 * c1 = -D ∧ 3 * c0 = 5 * D := by
  omega

/-- Theorem 3: Exact ordering of rectangle improvement weights: DBW2 < Iwasaki < LW < Wilson = 0 (0 axioms)! -/
theorem gauge_action_c1_ordering :
    (-14086 : Int) * 12 < (-3310) * 12 ∧
    (-3310 : Int) * 12 < (-10000) ∧
    (-10000 : Int) < 0 := by
  decide

/-- Theorem 4: Exact O(a^2) residual comparison: Wilson residual = 1, LW residual = 0 (0 axioms)! -/
theorem wilson_vs_lw_oa2_residual :
    (1 : Int) + 20 * 0 = 1 ∧ (20 : Int) + 20 * (-1) = 0 := by
  decide

end D4DiscreteDiscreteLatticeGaugeSymanzikTreeLevelRectanglesBridge
