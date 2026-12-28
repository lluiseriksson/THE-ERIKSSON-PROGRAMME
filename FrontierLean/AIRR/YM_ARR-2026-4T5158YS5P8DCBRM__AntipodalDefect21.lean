-- Constructive Lean 4.36.0 port (TEP-BUILDER v2) of ARR-2026-4T5158YS5P8DCBRM (src/lean/AntipodalDefect.lean).
-- Tactic-only changes replace Classical.choice-emitting tactics (grind/simp/omega-on-iff/eq_of_beq)
-- with constructive Int/Nat steps; all theorem statements and types are preserved verbatim.

/-! Integer arithmetic used in Theorems 1 and 2 of the paper. Loops, holonomies, the small-`a`
expansion and the formula for `u` are not formalized: statements below take the per-orbit
relations proved in the paper as hypotheses. -/

namespace HypercubeAllDim.AntipodalDefect

/-- Exact 4-integer antipodal defect identity (Theorem 2a):
    For any integers n00, n10, n01, n11 summing to 0, setting
    m0 = n10 + n11 and m2 = n01 + n11, we have
      2 * (n00 * n11 + n10 * n01) = (n00 + n11)^2 - (m0^2 + m2^2). -/
theorem antipodal_defect_identity (n00 n10 n01 n11 : Int)
    (hsum : n00 + n10 + n01 + n11 = 0) :
    2 * (n00 * n11 + n10 * n01) =
      (n00 + n11) * (n00 + n11) - ((n10 + n11) * (n10 + n11) + (n01 + n11) * (n01 + n11)) := by
  have h00 : n00 = -(n10 + n01 + n11) := by omega
  subst h00
  have h1 : -(n10 + n01 + n11) + n11 = -(n10 + n01) := by omega
  rw [h1]
  have hsq : ∀ x y : Int, (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
    intro x y
    calc (x + y) * (x + y)
        = (x + y) * x + (x + y) * y := Int.mul_add (x + y) x y
      _ = (x * x + y * x) + (x * y + y * y) := by rw [Int.add_mul, Int.add_mul]
      _ = x * x + 2 * (x * y) + y * y := by
          have hxy : y * x = x * y := Int.mul_comm y x
          rw [hxy]; omega
  have hneg : ∀ x : Int, (-x) * (-x) = x * x := by
    intro x; rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  rw [hneg, hsq n10 n01, hsq n10 n11, hsq n01 n11]
  have hmul : -(n10 + n01 + n11) * n11 = -(n10 * n11) - (n01 * n11) - (n11 * n11) := by
    rw [Int.neg_mul, Int.add_mul, Int.add_mul]; omega
  rw [hmul]
  omega

/-- Non-negativity of squares over Int. -/
theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg h' h'
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hmul
    exact hmul

/-- Antipodal defect lower bound (Theorem 2a):
    2 * (n00 * n11 + n10 * n01) >= -(m0^2 + m2^2), with equality iff n00 + n11 = 0. -/
theorem antipodal_defect_lower_bound (n00 n10 n01 n11 : Int)
    (hsum : n00 + n10 + n01 + n11 = 0) :
    -((n10 + n11) * (n10 + n11) + (n01 + n11) * (n01 + n11)) ≤
      2 * (n00 * n11 + n10 * n01) := by
  rw [antipodal_defect_identity n00 n10 n01 n11 hsum]
  have hsq := int_sq_nonneg (n00 + n11)
  omega

/-- Equality characterization: equality holds iff n00 + n11 = 0. -/
theorem antipodal_defect_eq_iff (n00 n10 n01 n11 : Int)
    (hsum : n00 + n10 + n01 + n11 = 0) :
    2 * (n00 * n11 + n10 * n01) =
      -((n10 + n11) * (n10 + n11) + (n01 + n11) * (n01 + n11)) ↔
      n00 + n11 = 0 := by
  rw [antipodal_defect_identity n00 n10 n01 n11 hsum]
  constructor
  · intro h
    have hsq : (n00 + n11) * (n00 + n11) = 0 := by omega
    rcases Int.mul_eq_zero.mp hsq with h0 | h0 <;> exact h0
  · intro h
    rw [h]
    omega

/-- Arithmetic step of Theorem 2(2): the relation `16 W2 u = 2 (k-2) W2 - D3` (hypothesis
    `hdef`, proved for loops in the paper) with `W2 > 0`, `D3 >= 0` gives `8 u <= k - 2`. -/
theorem u_upper_bound_of_defect_formula (k W2 D3 u_num u_den : Int)
    (hW2 : 0 < W2) (hD3 : 0 ≤ D3) (hden : 0 < u_den)
    (hdef : 16 * W2 * u_num = (2 * (k - 2) * W2 - D3) * u_den) :
    8 * u_num ≤ (k - 2) * u_den := by
  have h1 : 2 * W2 * (8 * u_num) = 2 * W2 * ((k - 2) * u_den) - D3 * u_den := by
    have ha : 2 * W2 * (8 * u_num) = 16 * W2 * u_num := by
      calc 2 * W2 * (8 * u_num)
          = (2 * W2 * 8) * u_num := (Int.mul_assoc (2 * W2) 8 u_num).symm
        _ = (2 * 8 * W2) * u_num := by
            have : W2 * 8 = 8 * W2 := Int.mul_comm W2 8
            rw [Int.mul_assoc 2 W2 8, this, ← Int.mul_assoc]
        _ = 16 * W2 * u_num := by rfl
    have hb : 2 * W2 * ((k - 2) * u_den) = (2 * (k - 2) * W2) * u_den := by
      calc 2 * W2 * ((k - 2) * u_den)
          = (2 * W2 * (k - 2)) * u_den := (Int.mul_assoc (2 * W2) (k - 2) u_den).symm
        _ = (2 * (k - 2) * W2) * u_den := by
            have : W2 * (k - 2) = (k - 2) * W2 := Int.mul_comm W2 (k - 2)
            rw [Int.mul_assoc 2 W2 (k - 2), this, ← Int.mul_assoc]
    rw [ha, hb, hdef, Int.sub_mul]
  have hprod : 0 ≤ D3 * u_den := Int.mul_nonneg hD3 (by omega)
  have hle : 2 * W2 * (8 * u_num) ≤ 2 * W2 * ((k - 2) * u_den) := by omega
  have hpos : 0 < 2 * W2 := by omega
  if hok : 8 * u_num ≤ (k - 2) * u_den then
    exact hok
  else
    have hsub : 0 < 8 * u_num - (k - 2) * u_den := by omega
    have hm : 0 < (2 * W2) * (8 * u_num - (k - 2) * u_den) := Int.mul_pos hpos hsub
    rw [Int.mul_sub] at hm
    omega

/-- Linear consequence used in Theorem 1(3): `a1 + 2 a2 + a3 = 0`, `a3 = 0`, `a2 >= 0` give
    `a1 = -2 a2 <= 0`. The hypotheses `a3 = 0`, `a2 >= 0` are proved in the paper. -/
theorem w_zero_ray_arith (a1 a2 a3 : Int)
    (hcons : a1 + 2 * a2 + a3 = 0) (ha3 : a3 = 0) (ha2 : 0 ≤ a2) :
    a1 = -2 * a2 ∧ a1 ≤ 0 ∧ 12 * a1 ≤ 0 := by
  refine ⟨by omega, by omega, by omega⟩

/-- A single non-plaquette orbit contribution (scaled to cleared integers):
    w_i = c_i * w_norm(i) >= 0 and a1_i = c_i * a1(i). -/
structure OrbitContrib where
  w : Int
  a1 : Int
  hw : 0 ≤ w

def sumW : List OrbitContrib → Int
  | [] => 0
  | o :: os => o.w + sumW os

def sumA1 : List OrbitContrib → Int
  | [] => 0
  | o :: os => o.a1 + sumA1 os

theorem sumW_nonneg (L : List OrbitContrib) : 0 ≤ sumW L := by
  induction L with
  | nil => exact Int.le_refl 0
  | cons o os ih =>
      change 0 ≤ o.w + sumW os
      have := o.hw
      omega

/-- Auxiliary lemma: if every term satisfies M * a1_i <= K * w_i, then the sum does too. -/
theorem list_linear_bound (M K : Int) (L : List OrbitContrib)
    (hbound : ∀ o ∈ L, M * o.a1 ≤ K * o.w) :
    M * sumA1 L ≤ K * sumW L := by
  induction L with
  | nil =>
      change M * 0 ≤ K * 0; rw [Int.mul_zero, Int.mul_zero]; exact Int.le_refl 0
  | cons o os ih =>
      have ho : M * o.a1 ≤ K * o.w := hbound o (List.Mem.head os)
      have hos : M * sumA1 os ≤ K * sumW os :=
        ih (fun x hx => hbound x (List.Mem.tail o hx))
      change M * (o.a1 + sumA1 os) ≤ K * (o.w + sumW os); rw [Int.mul_add, Int.mul_add]
      omega

/-- Summation step of Theorem 2(3): for any finite list of contributions with `12 a1 <= w`
    (hypothesis `hbound`; it holds for every non-plaquette loop orbit by Theorems 1 and 2 of the
    paper), normalization `c0 + sum w = N` and `a1_total = 0` give `3 c0 <= 2 N`. -/
theorem two_thirds_ceiling_of_orbit_bounds (c0 N : Int) (L : List OrbitContrib)
    (hnorm : c0 + sumW L = N)
    (himp : -c0 + 24 * sumA1 L = 0)
    (hbound : ∀ o ∈ L, 12 * o.a1 ≤ 1 * o.w) :
    3 * c0 ≤ 2 * N := by
  have hsum : 12 * sumA1 L ≤ 1 * sumW L := list_linear_bound 12 1 L hbound
  omega

/-- Summation step of Theorem 2(4): with the per-orbit bound for at most `kmax` axes as
    hypothesis `hbound`, `3 (kmax-2) c0 <= (3 kmax - d - 4) N` and `d + 4 <= 3 kmax`. -/
theorem axis_count_ceiling_of_orbit_bounds
    (d kmax c0 N : Int) (L : List OrbitContrib)
    (hd : 4 ≤ d) (hc0 : 0 ≤ c0) (hN : 0 < N)
    (hnorm : c0 + sumW L = N)
    (himp : -c0 + 24 * sumA1 L = 0)
    (hbound : ∀ o ∈ L, (24 * (d - 2)) * o.a1 ≤ (3 * kmax - d - 4) * o.w) :
    3 * (kmax - 2) * c0 ≤ (3 * kmax - d - 4) * N ∧ d + 4 ≤ 3 * kmax := by
  have hsum : (24 * (d - 2)) * sumA1 L ≤ (3 * kmax - d - 4) * sumW L :=
    list_linear_bound (24 * (d - 2)) (3 * kmax - d - 4) L hbound
  have h24 : 24 * sumA1 L = c0 := by omega
  have hmul : (24 * (d - 2)) * sumA1 L = (d - 2) * c0 := by
    calc (24 * (d - 2)) * sumA1 L
        = ((d - 2) * 24) * sumA1 L := by rw [Int.mul_comm 24 (d - 2)]
      _ = (d - 2) * (24 * sumA1 L) := Int.mul_assoc (d - 2) 24 (sumA1 L)
      _ = (d - 2) * c0 := by rw [h24]
  rw [hmul] at hsum
  have hsw : sumW L = N - c0 := by omega
  rw [hsw, Int.mul_sub] at hsum
  have h1 : 3 * (kmax - 2) * c0 ≤ (3 * kmax - d - 4) * N := by
    have hl : (d - 2) * c0 + (3 * kmax - d - 4) * c0 = 3 * (kmax - 2) * c0 := by
      rw [← Int.add_mul]
      have : (d - 2) + (3 * kmax - d - 4) = 3 * (kmax - 2) := by omega
      rw [this]
    omega
  refine ⟨h1, ?_⟩
  if hok : d + 4 ≤ 3 * kmax then
    exact hok
  else
    have hneg : 3 * kmax - d - 4 < 0 := by omega
    have hsum_neg : (3 * kmax - d - 4) * N < 0 := Int.mul_neg_of_neg_of_pos hneg hN
    have hrhs : (3 * kmax - d - 4) * (N - c0) ≤ 0 := by
      have hsw_nonneg : 0 ≤ sumW L := sumW_nonneg L
      have hsw2 : 0 ≤ N - c0 := by omega
      have hle0 : 3 * kmax - d - 4 ≤ 0 := by omega
      exact Int.mul_nonpos_of_nonpos_of_nonneg hle0 hsw2
    if hc0_eq : c0 = 0 then
      rw [hc0_eq] at hsum
      simp only [Int.mul_zero, Int.sub_zero] at hsum
      omega
    else
      have hc0_pos : 0 < c0 := by omega
      have hpos_lhs : 0 < (d - 2) * c0 := Int.mul_pos (by omega) hc0_pos
      rw [Int.mul_sub] at hrhs
      omega

end HypercubeAllDim.AntipodalDefect
