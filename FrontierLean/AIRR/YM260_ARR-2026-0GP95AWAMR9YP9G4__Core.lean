/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-0GP95AWAMR9YP9G4/
  Paper: The Square-Root-Logarithmic Universality Class of Entropic Ricci Curvature: Weighted Stars, Complete Bipartite Graphs, and the Exact Aspect-Ratio Negativity Collapse
  Source: papers/2026/12/0G/ARR-2026-0GP95AWAMR9YP9G4/src/lean/Core.lean (2026-12-10)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

-- Core.lean -- Standalone Init-only Lean 4.36.0 Formal Kernel
-- Paper: The Square-Root-Logarithmic Universality Class of Entropic Ricci Curvature:
--        Weighted Stars, Complete Bipartite Graphs, and the Aspect-Ratio Negativity Collapse
-- Zero external dependencies (Init-only), zero sorry, zero Classical.choice.

namespace EntropicRicciStarBipartite

/-! ### Section 1: Exact Integer & Rational Helpers (Init-only, zero Classical.choice) -/

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
    exact Int.mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := rfl
    rw [h]
    exact Int.natCast_nonneg _

structure Q where
  num : Int
  den : Nat
  den_pos : den > 0

namespace Q

def ofInt (z : Int) : Q := ⟨z, 1, by decide⟩
def ofNat (n : Nat) : Q := ⟨(n : Int), 1, by decide⟩
def mkQ (a : Int) (b : Nat) (hb : b > 0 := by decide) : Q := ⟨a, b, hb⟩

def add (x y : Q) : Q :=
  ⟨x.num * (y.den : Int) + y.num * (x.den : Int),
   x.den * y.den,
   Nat.mul_pos x.den_pos y.den_pos⟩

def sub (x y : Q) : Q :=
  ⟨x.num * (y.den : Int) - y.num * (x.den : Int),
   x.den * y.den,
   Nat.mul_pos x.den_pos y.den_pos⟩

def mul (x y : Q) : Q :=
  ⟨x.num * y.num,
   x.den * y.den,
   Nat.mul_pos x.den_pos y.den_pos⟩

def neg (x : Q) : Q := ⟨-x.num, x.den, x.den_pos⟩
def sq (x : Q) : Q := mul x x

def le (x y : Q) : Prop := x.num * (y.den : Int) ≤ y.num * (x.den : Int)
def lt (x y : Q) : Prop := x.num * (y.den : Int) < y.num * (x.den : Int)
def eqv (x y : Q) : Prop := x.num * (y.den : Int) = y.num * (x.den : Int)

instance : Add Q := ⟨add⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Neg Q := ⟨neg⟩

theorem eqv_refl (x : Q) : eqv x x := rfl
theorem eqv_symm {x y : Q} (h : eqv x y) : eqv y x := h.symm
theorem le_refl (x : Q) : le x x := Int.le_refl _

theorem sq_nonneg (x : Q) : le (ofNat 0) (sq x) := by
  show (0 : Int) * ((x.den * x.den : Nat) : Int) ≤ (x.num * x.num) * 1
  rw [Int.zero_mul, Int.mul_one]
  exact int_sq_nonneg x.num

theorem add_le_add {a b c d : Q} (h1 : le a b) (h2 : le c d) : le (a + c) (b + d) := by
  change (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) ≤
         (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int)
  have hb : (0 : Int) ≤ (b.den : Int) := Int.natCast_nonneg b.den
  have hd : (0 : Int) ≤ (d.den : Int) := Int.natCast_nonneg d.den
  have ha : (0 : Int) ≤ (a.den : Int) := Int.natCast_nonneg a.den
  have hc : (0 : Int) ≤ (c.den : Int) := Int.natCast_nonneg c.den
  have h1' : a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) ≤
             b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg hc hd)
  have h2' : c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) ≤
             d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.mul_nonneg ha hb)
  have hsum := Int.add_le_add h1' h2'
  rw [Int.natCast_mul b.den d.den, Int.natCast_mul a.den c.den]
  have e1 : (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den : Int) * (d.den : Int)) =
            a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) +
            c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.add_mul]
    congr 1
    · ac_rfl
    · ac_rfl
  have e2 : (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den : Int) * (c.den : Int)) =
            b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) +
            d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.add_mul]
    congr 1
    · ac_rfl
    · ac_rfl
  rw [e1, e2]
  exact hsum

end Q

/-! ### Section 2: Algebraic Core of Theorem 1.1 (Completion of the Square & Flow Duality) -/

theorem flow_dual_complete_square (W d th f : Int) :
    4 * W * (W * d * d + (th - f) * d) + (th - f) * (th - f) =
    (2 * W * d + (th - f)) * (2 * W * d + (th - f)) := by
  have h1 : (2 * W * d) * (2 * W * d) = 4 * W * (W * d * d) := by
    have : (2 * 2 : Int) = 4 := rfl
    calc (2 * W * d) * (2 * W * d)
        = (2 * 2) * (W * W * d * d) := by ac_rfl
      _ = 4 * (W * W * d * d) := by rw [this]
      _ = 4 * W * (W * d * d) := by ac_rfl
  have h2 : (2 * W * d) * (th - f) + (th - f) * (2 * W * d) = 4 * W * ((th - f) * d) := by
    have e : (th - f) * (2 * W * d) = (2 * W * d) * (th - f) := Int.mul_comm _ _
    rw [e]
    have e2 : (2 * W * d) * (th - f) + (2 * W * d) * (th - f) = (2 + 2) * (W * ((th - f) * d)) := by
      rw [Int.add_mul]
      have : (2 * W * d) * (th - f) = 2 * (W * ((th - f) * d)) := by ac_rfl
      rw [this]
    rw [e2]
    have : (2 + 2 : Int) = 4 := rfl
    rw [this]
    ac_rfl
  calc 4 * W * (W * d * d + (th - f) * d) + (th - f) * (th - f)
      = 4 * W * (W * d * d) + 4 * W * ((th - f) * d) + (th - f) * (th - f) := by rw [Int.mul_add]
    _ = (2 * W * d) * (2 * W * d) + ((2 * W * d) * (th - f) + (th - f) * (2 * W * d)) + (th - f) * (th - f) := by
        rw [← h1, ← h2]
    _ = ((2 * W * d) * (2 * W * d) + (2 * W * d) * (th - f)) + ((th - f) * (2 * W * d) + (th - f) * (th - f)) := by
        omega
    _ = (2 * W * d) * (2 * W * d + (th - f)) + (th - f) * (2 * W * d + (th - f)) := by
        rw [Int.mul_add, Int.mul_add]
    _ = (2 * W * d + (th - f)) * (2 * W * d + (th - f)) := by
        rw [← Int.add_mul]

theorem flow_dual_pointwise_lower (W d th f : Int) :
    0 ≤ 4 * W * (W * d * d + (th - f) * d) + (th - f) * (th - f) := by
  rw [flow_dual_complete_square]
  exact int_sq_nonneg _

theorem supporting_line_reduction (th t2 L W margin : Int)
    (h1 : (th - t2) * (th - t2) + L * margin ≤ L * W) :
    (th - t2) * (th - t2) ≤ L * (W - margin) := by
  rw [Int.mul_sub L W margin]
  omega

theorem bipartite_laplacian_cross_identity (psi_u psi_v barL barR : Int) :
    (psi_u - psi_v) * ((barR - psi_u) - (barL - psi_v)) =
    -((psi_v - psi_u) * (psi_v - psi_u)) - (barR - barL) * (psi_v - psi_u) := by
  have h1 : (barR - psi_u) - (barL - psi_v) = (barR - barL) + (psi_v - psi_u) := by omega
  have h2 : psi_u - psi_v = -(psi_v - psi_u) := by omega
  rw [h1, h2, Int.neg_mul, Int.mul_add]
  have hc : (psi_v - psi_u) * (barR - barL) = (barR - barL) * (psi_v - psi_u) := Int.mul_comm _ _
  rw [hc]
  omega

theorem euler_unit_weight_reduction (r th t1 t2 : Int) (heuler : th = t1 + r * t2) :
    (1 - r) * t2 = t2 + t1 - th := by
  rw [heuler, Int.sub_mul, Int.one_mul]
  omega

/-! ### Section 3: Exact Integer Induction & AM-GM Core of Lemma I1 (Theorem 1.2) -/

def coeffA (n : Nat) : Int :=
  if n == 0 then 0
  else if n == 1 then 0
  else
    ((3 ^ n : Nat) : Int)
    - ((2 ^ (n - 2) : Nat) : Int) * (3 * ((n * n : Nat) : Int) - 13 * (n : Int) + 16)
    + 6 - 6 * (n : Int)

theorem coeffA_values :
    coeffA 0 = 0 ∧ coeffA 1 = 0 ∧ coeffA 2 = 1 ∧ coeffA 3 = 7 ∧
    coeffA 4 = 15 ∧ coeffA 5 = 11 ∧ coeffA 6 = -37 ∧ coeffA 7 = -153 ∧
    coeffA 8 = -137 ∧ coeffA 9 = 1459 ∧ coeffA 10 = 11379 ∧ coeffA 11 = 56255 := by
  decide

theorem coeffA_pos_all_ge_9_nat :
    ∀ k : Nat,
      3 ^ (k + 9) + 13 * (k + 9) * 2 ^ (k + 7) + 6 >
      (3 * ((k + 9) * (k + 9)) + 16) * 2 ^ (k + 7) + 6 * (k + 9) := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    have hn : k + 9 ≥ 9 := Nat.le_add_left 9 k
    have hpow3 : 3 ^ (k + 1 + 9) = 3 * 3 ^ (k + 9) := by
      have : k + 1 + 9 = (k + 9) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    have hpow2 : 2 ^ (k + 1 + 7) = 2 * 2 ^ (k + 7) := by
      have : k + 1 + 7 = (k + 7) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    have hstep : k + 1 + 9 = (k + 9) + 1 := by omega
    rw [hpow3, hpow2, hstep]
    generalize k + 9 = n at hn ih ⊢
    generalize 2 ^ (k + 7) = P at ih ⊢
    have hsq : n * n ≥ 9 * n := Nat.mul_le_mul_right n hn
    have hexp : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    have hquad : (9 * (n * n) + 48) + 26 * (n + 1) ≥ (6 * ((n + 1) * (n + 1)) + 32) + 39 * n := by
      rw [hexp]
      omega
    have hquadP : ((9 * (n * n) + 48) + 26 * (n + 1)) * P ≥ ((6 * ((n + 1) * (n + 1)) + 32) + 39 * n) * P :=
      Nat.mul_le_mul_right P hquad
    rw [Nat.add_mul (9 * (n * n) + 48) (26 * (n + 1)) P,
        Nat.add_mul (6 * ((n + 1) * (n + 1)) + 32) (39 * n) P] at hquadP
    have hih3 : 3 * (3 ^ n + 13 * n * P + 6) ≥ 3 * ((3 * (n * n) + 16) * P + 6 * n) + 3 := by omega
    have hlhs : 3 * (3 ^ n + 13 * n * P + 6) = 3 * 3 ^ n + (39 * n) * P + 18 := by
      rw [Nat.mul_add, Nat.mul_add]
      have : 3 * (13 * n * P) = (39 * n) * P := by
        calc 3 * (13 * n * P) = (3 * 13) * n * P := by ac_rfl
          _ = 39 * n * P := rfl
      rw [this]
    have hrhs : 3 * ((3 * (n * n) + 16) * P + 6 * n) = (9 * (n * n) + 48) * P + 18 * n := by
      rw [Nat.mul_add, Nat.add_mul (3 * (n * n)) 16 P, Nat.mul_add 3 (3 * (n * n) * P) (16 * P),
          Nat.add_mul (9 * (n * n)) 48 P]
      have h1 : 3 * (3 * (n * n) * P) = 9 * (n * n) * P := by
        calc 3 * (3 * (n * n) * P) = (3 * 3) * (n * n) * P := by ac_rfl
          _ = 9 * (n * n) * P := rfl
      have h2 : 3 * (16 * P) = 48 * P := by
        calc 3 * (16 * P) = (3 * 16) * P := by ac_rfl
          _ = 48 * P := rfl
      have h3 : 3 * (6 * n) = 18 * n := by
        calc 3 * (6 * n) = (3 * 6) * n := by ac_rfl
          _ = 18 * n := rfl
      rw [h1, h2, h3]
    have hgrhs : (3 * ((n + 1) * (n + 1)) + 16) * (2 * P) = (6 * ((n + 1) * (n + 1)) + 32) * P := by
      rw [Nat.add_mul (3 * ((n + 1) * (n + 1))) 16 (2 * P),
          Nat.add_mul (6 * ((n + 1) * (n + 1))) 32 P]
      have h1 : 3 * ((n + 1) * (n + 1)) * (2 * P) = 6 * ((n + 1) * (n + 1)) * P := by
        calc 3 * ((n + 1) * (n + 1)) * (2 * P) = (3 * 2) * ((n + 1) * (n + 1)) * P := by ac_rfl
          _ = 6 * ((n + 1) * (n + 1)) * P := rfl
      have h2 : 16 * (2 * P) = 32 * P := by
        calc 16 * (2 * P) = (16 * 2) * P := by ac_rfl
          _ = 32 * P := rfl
      rw [h1, h2]
    have hglhs : 13 * (n + 1) * (2 * P) = (26 * (n + 1)) * P := by
      calc 13 * (n + 1) * (2 * P) = (13 * 2) * (n + 1) * P := by ac_rfl
        _ = (26 * (n + 1)) * P := rfl
    rw [hlhs, hrhs] at hih3
    rw [hgrhs, hglhs]
    omega

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem lemma_I1_amgm_pair_6 :
    4 * 7 * 1459 * (fact 6 * fact 6) > 37 * 37 * (fact 3 * fact 9) := by decide

theorem lemma_I1_amgm_pair_7 :
    4 * 15 * 11379 * (fact 7 * fact 7) > 153 * 153 * (fact 4 * fact 10) := by decide

theorem lemma_I1_amgm_pair_8 :
    4 * 11 * 56255 * (fact 8 * fact 8) > 137 * 137 * (fact 5 * fact 11) := by decide

theorem amgm_quadratic_nonneg (A B C x y : Int) (hdisc : 4 * A * B ≥ C * C) :
    4 * A * (A * x * x - C * x * y + B * y * y) ≥ 0 := by
  have h1 : (2 * A * x) * (2 * A * x) = 4 * A * (A * x * x) := by
    have : (2 * 2 : Int) = 4 := rfl
    calc (2 * A * x) * (2 * A * x) = (2 * 2) * (A * A * x * x) := by ac_rfl
      _ = 4 * (A * A * x * x) := by rw [this]
      _ = 4 * A * (A * x * x) := by ac_rfl
  have h2 : (2 * A * x) * (C * y) + (C * y) * (2 * A * x) = 4 * A * (C * x * y) := by
    have e : (C * y) * (2 * A * x) = (2 * A * x) * (C * y) := Int.mul_comm _ _
    rw [e]
    have e1 : (2 * A * x) * (C * y) = 2 * (A * (C * x * y)) := by ac_rfl
    rw [e1, ← Int.add_mul]
    have : (2 + 2 : Int) = 4 := rfl
    rw [this]
    ac_rfl
  have h3 : (4 * A * B) * (y * y) = 4 * A * (B * y * y) := by ac_rfl
  have h4 : (C * y) * (C * y) = (C * C) * (y * y) := by ac_rfl
  have hid : 4 * A * (A * x * x - C * x * y + B * y * y) =
             (2 * A * x - C * y) * (2 * A * x - C * y) + (4 * A * B - C * C) * (y * y) := by
    rw [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul]
    rw [h1, h3, h4]
    omega
  rw [hid]
  have hs1 : (2 * A * x - C * y) * (2 * A * x - C * y) ≥ 0 := int_sq_nonneg _
  have hs2 : (4 * A * B - C * C) * (y * y) ≥ 0 := Int.mul_nonneg (by omega) (int_sq_nonneg y)
  omega

/-! ### Section 4: Exact Integer Induction Core of Lemma I4 (Global Uniqueness of gamma_c < 4) -/

def coeffB (n : Nat) : Int :=
  if n == 0 then 0
  else if n == 1 then 0
  else ((3 ^ n : Nat) : Int) - ((n * (n + 1) * 2 ^ (n - 2) : Nat) : Int) - 3

theorem coeffB_values :
    coeffB 0 = 0 ∧ coeffB 1 = 0 ∧ coeffB 2 = 0 ∧ coeffB 3 = 0 ∧
    coeffB 4 = -2 ∧ coeffB 5 = 0 ∧ coeffB 6 = 54 ∧ coeffB 7 = 392 ∧
    coeffB 8 = 1950 ∧ coeffB 9 = 8160 := by
  decide

theorem coeffB_pos_all_ge_6 :
    ∀ k : Nat,
      3 ^ (k + 6) > (k + 6) * (k + 7) * 2 ^ (k + 4) + 3 := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    have hn : k + 6 ≥ 6 := Nat.le_add_left 6 k
    have hpow3 : 3 ^ (k + 1 + 6) = 3 * 3 ^ (k + 6) := by
      have : k + 1 + 6 = (k + 6) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    have hpow2 : 2 ^ (k + 1 + 4) = 2 * 2 ^ (k + 4) := by
      have : k + 1 + 4 = (k + 4) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    have hs1 : k + 1 + 6 = (k + 6) + 1 := by omega
    have hs2 : k + 1 + 7 = (k + 6) + 2 := by omega
    have hs0 : k + 7 = (k + 6) + 1 := by omega
    rw [hpow3, hpow2, hs1, hs2]
    rw [hs0] at ih
    generalize k + 6 = n at hn ih ⊢
    generalize 2 ^ (k + 4) = P at ih ⊢
    have hpoly : 3 * (n * (n + 1)) ≥ 2 * ((n + 1) * (n + 2)) := by
      have h1 : 3 * n ≥ 2 * (n + 2) := by omega
      have h2 := Nat.mul_le_mul_right (n + 1) h1
      have e1 : 3 * n * (n + 1) = 3 * (n * (n + 1)) := by ac_rfl
      have e2 : 2 * (n + 2) * (n + 1) = 2 * ((n + 1) * (n + 2)) := by ac_rfl
      rw [e1, e2] at h2
      exact h2
    have hpolyP := Nat.mul_le_mul_right P hpoly
    have e3 : 3 * (n * (n + 1) * P) = 3 * (n * (n + 1)) * P := by ac_rfl
    have e4 : (n + 1) * (n + 2) * (2 * P) = 2 * ((n + 1) * (n + 2)) * P := by ac_rfl
    have hih3 : 3 * 3 ^ n > 3 * (n * (n + 1) * P) + 9 := by omega
    rw [e3] at hih3
    rw [e4]
    omega

theorem coeff_G_below_1_pos :
    ∀ j : Nat, 2 ^ (j + 3) + 2 > 3 * (j + 3) := by
  intro j
  induction j with
  | zero => decide
  | succ j ih =>
    have hpow : 2 ^ (j + 1 + 3) = 2 * 2 ^ (j + 3) := by
      have : j + 1 + 3 = (j + 3) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    omega

/-! ### Section 5: Exact Rational Certificates for Unit-Weight K_{m,n} Negativity (Theorem 1.4) -/

theorem unit_weight_r1_negative (m n : Nat) (h : n ≥ 4 * m + 6) :
    (4 * (m : Int) + 5 - (n : Int)) < 0 := by
  omega

theorem gamma_2_strictly_below_4 :
    (500000 + 693148 : Int) * 10000 < 38884 * (1000000 - 693148) := by
  decide

theorem unit_weight_K_m_4m_negative_all_m_ge_59 (m : Nat) (hm : m ≥ 59) :
    (5 * (693148 : Int) - 3500000) * (m : Int) + 2 * 1000000 < 0 := by
  omega

theorem unit_weight_K_m_5m_negative_all_m_ge_6 (m : Nat) (hm : m ≥ 6) :
    (6 * (693148 : Int) - 4500000) * (m : Int) + 2 * 1000000 < 0 := by
  omega

/-! ### Section 6: Exact Bakry-Emery Collapse Identity on K_{1,n} (Theorem 1.3(iii)) -/

theorem bakry_emery_star_collapse_identity (n y : Int) :
    3 * n + 1 + (n - 1) * (y * y - 4 * y + 1) =
    (n - 1) * ((y - 2) * (y - 2)) + 4 := by
  have h1 : (y - 2) * (y - 2) = (y * y - 4 * y + 1) + 3 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : 2 * y = y * 2 := Int.mul_comm 2 y
    omega
  rw [h1, Int.mul_add (n - 1) (y * y - 4 * y + 1) 3]
  omega

theorem bakry_emery_star_minimum_at_2 (n y : Int) (hn : n ≥ 1) :
    3 * n + 1 + (n - 1) * (y * y - 4 * y + 1) ≥ 4 := by
  rw [bakry_emery_star_collapse_identity]
  have hsq : (y - 2) * (y - 2) ≥ 0 := int_sq_nonneg _
  have hprod : (n - 1) * ((y - 2) * (y - 2)) ≥ 0 := Int.mul_nonneg (by omega) hsq
  omega

/-! ### Section 7: Exact Universal Concavity Non-Negativity Algebra (Theorem 1.1(iv)) -/

theorem concavity_case1_bound (th c L : Int) (hc : 0 ≤ c) (hth : c ≤ th) (hL : 2 * th ≤ L) :
    2 * ((th - c) * (th - c)) ≤ th * L := by
  have h1 : th - c ≤ th := by omega
  have h2 : 0 ≤ th - c := by omega
  have hsq : (th - c) * (th - c) ≤ th * th := by
    have a := Int.mul_le_mul_of_nonneg_left h1 h2
    have b := Int.mul_le_mul_of_nonneg_right h1 (by omega : 0 ≤ th)
    exact Int.le_trans a b
  have h3 : 2 * (th * th) ≤ th * L := by
    have hmul := Int.mul_le_mul_of_nonneg_left hL (by omega : 0 ≤ th)
    have heq : th * (2 * th) = 2 * (th * th) := by ac_rfl
    rw [heq] at hmul
    exact hmul
  omega

theorem concavity_case2_bound (th c L : Int) (hth : 0 ≤ th) (hc : th ≤ c) (hL : 2 * c ≤ L) :
    2 * ((c - th) * (c - th)) ≤ c * L := by
  have h1 : c - th ≤ c := by omega
  have h2 : 0 ≤ c - th := by omega
  have hsq : (c - th) * (c - th) ≤ c * c := by
    have a := Int.mul_le_mul_of_nonneg_left h1 h2
    have b := Int.mul_le_mul_of_nonneg_right h1 (by omega : 0 ≤ c)
    exact Int.le_trans a b
  have h3 : 2 * (c * c) ≤ c * L := by
    have hmul := Int.mul_le_mul_of_nonneg_left hL (by omega : 0 ≤ c)
    have heq : c * (2 * c) = 2 * (c * c) := by ac_rfl
    rw [heq] at hmul
    exact hmul
  omega


/-! ### Section 8: Exact All-n Induction for Degree-Ratio Stars (gamma <= 2, Theorem 1.5) -/

def coeffD (n : Nat) : Int :=
  if n == 0 then 0
  else if n == 1 then 0
  else ((3 ^ n : Nat) : Int) - ((2 ^ (n - 1) : Nat) : Int) * (((n * n : Nat) : Int) - 3 * (n : Int) + 4) + 3 - 4 * (n : Int)

theorem coeffD_values :
    coeffD 0 = 0 ∧ coeffD 1 = 0 ∧ coeffD 2 = 0 ∧ coeffD 3 = 2 ∧
    coeffD 4 = 4 ∧ coeffD 5 = 2 ∧ coeffD 6 = 4 ∧ coeffD 7 = 114 ∧ coeffD 8 = 900 := by
  decide

theorem coeffD_pos_all_ge_7_nat :
    ∀ k : Nat,
      3 ^ (k + 7) + 3 * (k + 7) * 2 ^ (k + 6) + 3 >
      ((k + 7) * (k + 7) + 4) * 2 ^ (k + 6) + 4 * (k + 7) := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    have hn : k + 7 ≥ 7 := Nat.le_add_left 7 k
    have hpow3 : 3 ^ (k + 1 + 7) = 3 * 3 ^ (k + 7) := by
      have : k + 1 + 7 = (k + 7) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    have hpow2 : 2 ^ (k + 1 + 6) = 2 * 2 ^ (k + 6) := by
      have : k + 1 + 6 = (k + 6) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    have hstep : k + 1 + 7 = (k + 7) + 1 := by omega
    rw [hpow3, hpow2, hstep]
    generalize k + 7 = n at hn ih ⊢
    generalize 2 ^ (k + 6) = P at ih ⊢
    have hsq : n * n ≥ 7 * n := Nat.mul_le_mul_right n hn
    have hexp : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    have hquad : (3 * (n * n) + 12) + 6 * (n + 1) ≥ (2 * ((n + 1) * (n + 1)) + 8) + 9 * n := by
      rw [hexp]
      omega
    have hquadP := Nat.mul_le_mul_right P hquad
    rw [Nat.add_mul (3 * (n * n) + 12) (6 * (n + 1)) P,
        Nat.add_mul (2 * ((n + 1) * (n + 1)) + 8) (9 * n) P] at hquadP
    have hih3 : 3 * (3 ^ n + 3 * n * P + 3) ≥ 3 * ((n * n + 4) * P + 4 * n) + 3 := by omega
    have hlhs : 3 * (3 ^ n + 3 * n * P + 3) = 3 * 3 ^ n + (9 * n) * P + 9 := by
      rw [Nat.mul_add, Nat.mul_add]
      have : 3 * (3 * n * P) = (9 * n) * P := by
        calc 3 * (3 * n * P) = (3 * 3) * n * P := by ac_rfl
          _ = 9 * n * P := rfl
      rw [this]
    have hrhs : 3 * ((n * n + 4) * P + 4 * n) = (3 * (n * n) + 12) * P + 12 * n := by
      rw [Nat.mul_add, Nat.add_mul (n * n) 4 P, Nat.mul_add 3 (n * n * P) (4 * P),
          Nat.add_mul (3 * (n * n)) 12 P]
      have h1 : 3 * (n * n * P) = 3 * (n * n) * P := by ac_rfl
      have h2 : 3 * (4 * P) = 12 * P := by
        calc 3 * (4 * P) = (3 * 4) * P := by ac_rfl
          _ = 12 * P := rfl
      have h3 : 3 * (4 * n) = 12 * n := by
        calc 3 * (4 * n) = (3 * 4) * n := by ac_rfl
          _ = 12 * n := rfl
      rw [h1, h2, h3]
    have hgrhs : ((n + 1) * (n + 1) + 4) * (2 * P) = (2 * ((n + 1) * (n + 1)) + 8) * P := by
      rw [Nat.add_mul ((n + 1) * (n + 1)) 4 (2 * P),
          Nat.add_mul (2 * ((n + 1) * (n + 1))) 8 P]
      have h1 : (n + 1) * (n + 1) * (2 * P) = 2 * ((n + 1) * (n + 1)) * P := by ac_rfl
      have h2 : 4 * (2 * P) = 8 * P := by
        calc 4 * (2 * P) = (4 * 2) * P := by ac_rfl
          _ = 8 * P := rfl
      rw [h1, h2]
    have hglhs : 3 * (n + 1) * (2 * P) = (6 * (n + 1)) * P := by
      calc 3 * (n + 1) * (2 * P) = (3 * 2) * (n + 1) * P := by ac_rfl
        _ = (6 * (n + 1)) * P := rfl
    rw [hlhs, hrhs] at hih3
    rw [hgrhs, hglhs]
    omega


/-! ### Section 9: Exact Pure-log(2) Rational Negativity Certificates (Theorem 1.4(iii)) -/

theorem unit_negativity_log2_K_1_6 :
    (-18432 : Int) * (693147 * 693147) + (-3200 : Int) * (693147 * 1000000) + (7875 : Int) * (1000000 * 1000000) < 0 := by
  decide

theorem unit_negativity_log2_K_1_7 :
    (-29696 : Int) * (693147 * 693147) + (-1440 : Int) * (693147 * 1000000) + (7425 : Int) * (1000000 * 1000000) < 0 := by
  decide

theorem unit_negativity_log2_K_1_8 :
    (-182272 : Int) * (693147 * 693147) + (0 : Int) * (693148 * 1000000) + (36225 : Int) * (1000000 * 1000000) < 0 := by
  decide

theorem unit_negativity_log2_K_1_9 :
    (-1280 : Int) * (693147 * 693147) + (40 : Int) * (693148 * 1000000) + (225 : Int) * (1000000 * 1000000) < 0 := by
  decide

theorem unit_negativity_log2_K_2_10 :
    (-35160 : Int) * (693147 * 693147) + (-2592 : Int) * (693147 * 1000000) + (16605 : Int) * (1000000 * 1000000) < 0 := by
  decide

theorem unit_negativity_log2_K_49_196 :
    (0 : Int) * (693148 * 693148) + (1550523272704 : Int) * (693148 * 1000000) + (-1074766866507 : Int) * (1000000 * 1000000) < 0 := by
  decide

end EntropicRicciStarBipartite
