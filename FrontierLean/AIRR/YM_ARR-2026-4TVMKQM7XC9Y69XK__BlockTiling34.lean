/-!
  M4Paper34.BlockTiling
  Pure-Init formalization of the combinatorics and constant arithmetic of Theorem 2:
  - exact remainder-block tiling of any L >= 2*m into blocks in [m, 2*m - 1]
  - exact axial spanning-tree edge counts |I_B| = k1*k2 - 1 and |S_B| = (k1+1)*(k2+1)
  - sharp upper caps on perimeter, plaquettes, and remaining edges
  - perturbation threshold constant 48 and combined LSI coupling constant 1024
  - small-torus (L < 2*m) subsumption check
-/

namespace M4Paper34.BlockTiling

/-- Every integer L >= 2*m decomposes as q*m + r with q >= 1 and m <= r <= 2*m - 1. -/
theorem remainder_decomposition (m L : Nat) (hm : 0 < m) (hL : 2 * m ≤ L) :
    ∃ q r : Nat, 1 ≤ q ∧ m ≤ r ∧ r ≤ 2 * m - 1 ∧ q * m + r = L := by
  let q := L / m - 1
  let r := L - q * m
  have hdiv : 2 ≤ L / m := by
    have : 2 * m / m ≤ L / m := Nat.div_le_div_right hL
    have heq : 2 * m / m = 2 := Nat.mul_div_left 2 hm
    omega
  have hq1 : 1 ≤ q := by omega
  have hmod : L = m * (L / m) + L % m := (Nat.div_add_mod L m).symm
  have hlt : L % m < m := Nat.mod_lt L hm
  have hqm : q * m + m = m * (L / m) := by
    have : q + 1 = L / m := by omega
    calc q * m + m = (q + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
      _ = (L / m) * m := by rw [this]
      _ = m * (L / m) := Nat.mul_comm _ _
  have hr_eq : r = m + L % m := by omega
  refine ⟨q, r, hq1, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega

/-- Exact total edge count of a k1 x k2 rectangular grid block. -/
def totalEdges (k1 k2 : Nat) : Nat := (k1 + 1) * k2 + k1 * (k2 + 1)

/-- Exact interior edge count cut by the dual axial spanning tree. -/
def interiorEdges (k1 k2 : Nat) : Nat := k1 * k2 - 1

/-- Exact remaining edge count |S_B| = (k1 + 1) * (k2 + 1). -/
def remainingEdges (k1 k2 : Nat) : Nat := (k1 + 1) * (k2 + 1)

/-- Partition identity: totalEdges = interiorEdges + remainingEdges for all k1, k2 >= 1. -/
theorem axial_tree_edge_partition (k1 k2 : Nat) (h1 : 1 ≤ k1) (h2 : 1 ≤ k2) :
    totalEdges k1 k2 = interiorEdges k1 k2 + remainingEdges k1 k2 := by
  unfold totalEdges interiorEdges remainingEdges
  have hpos : 1 ≤ k1 * k2 := Nat.mul_le_mul h1 h2
  have hL : (k1 + 1) * k2 + k1 * (k2 + 1) = 2 * (k1 * k2) + k1 + k2 := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    omega
  have hR : (k1 + 1) * (k2 + 1) = k1 * k2 + k1 + k2 + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.one_mul]
    omega
  omega

/-- Perimeter upper cap on any remainder block with k1, k2 <= 2*m - 1. -/
theorem block_perimeter_cap (m k1 k2 : Nat) (hm : 1 ≤ m)
    (h1 : k1 ≤ 2 * m - 1) (h2 : k2 ≤ 2 * m - 1) :
    2 * (k1 + k2) ≤ 8 * m - 4 := by omega

/-- Sharp interaction neighbor count cap: 2 * (P_B - 1) <= 16 * m. -/
theorem neighbor_degree_cap (m k1 k2 : Nat) (hm : 1 ≤ m)
    (h1 : k1 ≤ 2 * m - 1) (h2 : k2 ≤ 2 * m - 1) :
    2 * (2 * (k1 + k2) - 1) ≤ 16 * m := by omega

/-- Upper cap on remaining edges |S_B| <= 4*m^2 on any remainder block. -/
theorem remaining_edges_cap (m k1 k2 : Nat) (hm : 1 ≤ m)
    (h1 : k1 ≤ 2 * m - 1) (h2 : k2 ≤ 2 * m - 1) :
    remainingEdges k1 k2 ≤ 4 * m * m := by
  unfold remainingEdges
  have hk1 : k1 + 1 ≤ 2 * m := by omega
  have hk2 : k2 + 1 ≤ 2 * m := by omega
  calc (k1 + 1) * (k2 + 1)
      ≤ (2 * m) * (2 * m) := Nat.mul_le_mul hk1 hk2
    _ = 4 * m * m := by
          rw [Nat.mul_assoc 2 m (2 * m), ← Nat.mul_assoc m 2 m, Nat.mul_comm m 2,
              Nat.mul_assoc 2 m m, ← Nat.mul_assoc 2 2 (m * m), ← Nat.mul_assoc]

/-- Plaquette count bounds on any remainder block with sides in [m, 2*m - 1]. -/
theorem block_plaquette_bounds (m k1 k2 : Nat)
    (hl1 : m ≤ k1) (hl2 : m ≤ k2)
    (hu1 : k1 ≤ 2 * m - 1) (hu2 : k2 ≤ 2 * m - 1) :
    m * m ≤ k1 * k2 ∧ k1 * k2 ≤ (2 * m - 1) * (2 * m - 1) :=
  ⟨Nat.mul_le_mul hl1 hl2, Nat.mul_le_mul hu1 hu2⟩

/-- Small-torus (L < 2*m) Holley-Stroock exponent is subsumed by (2*m - 1)^2. -/
theorem small_torus_subsumed (m L : Nat) (hL : L < 2 * m) :
    L * L ≤ (2 * m - 1) * (2 * m - 1) := by
  have h : L ≤ 2 * m - 1 := by omega
  exact Nat.mul_le_mul h h

/-- Cleared-denominator Hessian perturbation inequality:
    for 0 <= e/d <= 1/3 (i.e. 3*e <= d), (3*e)/(2*d) + (9*e^2)/(4*d^2) <= (9*e)/(4*d). -/
theorem hessian_log_linear_bound (e d : Nat) (he : 3 * e ≤ d) :
    2 * (3 * e * d) + 9 * e * e ≤ 9 * e * d := by
  have hmul : e * (3 * e) ≤ e * d := Nat.mul_le_mul_left e he
  have h3 : 3 * (e * e) ≤ e * d := by
    calc 3 * (e * e) = (3 * e) * e := (Nat.mul_assoc 3 e e).symm
      _ = e * (3 * e) := Nat.mul_comm (3 * e) e
      _ ≤ e * d := hmul
  have h9 : 9 * e * e ≤ 3 * (e * d) := by
    calc 9 * e * e = 3 * (3 * (e * e)) := by
          rw [Nat.mul_assoc 9 e e, ← Nat.mul_assoc 3 3 (e * e)]
      _ ≤ 3 * (e * d) := Nat.mul_le_mul_left 3 h3
  have h6 : 2 * (3 * e * d) = 6 * (e * d) := by
    rw [Nat.mul_assoc 3 e d, ← Nat.mul_assoc 2 3 (e * d)]
  have h9r : 9 * e * d = 6 * (e * d) + 3 * (e * d) := by
    rw [Nat.mul_assoc 9 e d, ← Nat.add_mul]
  rw [h6, h9r]
  exact Nat.add_le_add_left h9 (6 * (e * d))

/-- Threshold coefficient arithmetic: 4 * 16 * (3/4) = 48. -/
theorem threshold_constant_48 : 4 * 16 * 3 = 48 * 4 := by decide

/-- Marginal LSI constant factor when alpha <= 1/4: 1/(4*C_G) * (1 - 2/4) = 1/(8*C_G). -/
theorem marginal_rho_factor (a d : Nat) (ha : 4 * a ≤ d) :
    d ≤ 2 * (d - 2 * a) := by omega

/-- Combined entropy chain-rule constants: 16*2 = 32 and (16*32*4)/2 = 1024. -/
theorem combined_chain_rule_constants :
    16 * 2 = 32 ∧ (16 * 32 * 4) / 2 = 1024 := by decide

/-- Oscillation cap for eps <= 1/3: (1 + eps)/(1 - eps) <= 2. -/
theorem osc_cap_two (e d : Nat) (he : 3 * e ≤ d) :
    d + e ≤ 2 * (d - e) := by omega

end M4Paper34.BlockTiling
