/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-2WJ945W8EQ96X8F8/
  Paper: Two-Channel Osterwalder-Seiler Positivity, Solvable Boundary Limits, Center-Symmetry Area Laws, and Constructive Strong-Coupling Fredenhagen-Marcu Screening in d-Dimensional SU(N) Lattice Gauge-Higgs Theory
  Source: papers/2026/12/2W/ARR-2026-2WJ945W8EQ96X8F8/lean/FMGaugeHiggs/Basic.lean (2026-12-16)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

namespace FMGaugeHiggs

theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  by_cases h : 0 <= x
  · exact Int.mul_nonneg h h
  · have hneg : 0 <= -x := by omega
    have hmul : 0 <= (-x) * (-x) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

def finSum : {n : Nat} -> (Fin n -> Int) -> Int
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem finSum_nonneg {n : Nat} (f : Fin n -> Int) (h : ∀ i, 0 <= f i) : 0 <= finSum f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    unfold finSum
    exact Int.add_nonneg (ih (fun i => f i.castSucc) (fun i => h i.castSucc)) (h ⟨k, Nat.lt_succ_self k⟩)

theorem finSum_add {n : Nat} (f g : Fin n -> Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold finSum
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    dsimp only; omega

theorem finSum_mul_left {n : Nat} (c : Int) (f : Fin n -> Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    unfold finSum
    rw [ih (fun i => f i.castSucc), Int.mul_add]

theorem finSum_const {n : Nat} (c : Int) :
    finSum (fun _ : Fin n => c) = (n : Int) * c := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    unfold finSum
    rw [ih]
    have hsucc : ((k + 1 : Nat) : Int) = (k : Int) + 1 := Int.natCast_succ k
    rw [hsucc, Int.add_mul, Int.one_mul]

theorem finSum_le {n : Nat} (f g : Fin n -> Int) (h : ∀ i, f i <= g i) :
    finSum f <= finSum g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    unfold finSum
    exact Int.add_le_add (ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc))
      (h ⟨k, Nat.lt_succ_self k⟩)

theorem quadratic_form_discriminant (a b c : Int)
    (hpos : ∀ u v : Int, 0 <= a * u * u + 2 * b * u * v + c * v * v) :
    b * b <= a * c := by
  have h1 := hpos b (-a)
  have h2 : a * b * b + 2 * b * b * (-a) + c * (-a) * (-a) = a * (a * c - b * b) := by
    have hmul1 : c * (-a) * (-a) = a * (a * c) := by
      rw [Int.mul_assoc, Int.neg_mul_neg, Int.mul_comm c (a * a), Int.mul_assoc a a c]
    have hmul2 : 2 * b * b * (-a) = -(a * (b * b) + a * (b * b)) := by
      have hcomm : 2 * b * b * a = a * (b * b) + a * (b * b) := by
        rw [Int.mul_assoc 2 b b, Int.mul_comm (2 * (b * b)) a, ← Int.mul_assoc a 2 (b * b),
            Int.mul_comm a 2, Int.mul_assoc 2 a (b * b), Int.two_mul]
      rw [Int.mul_neg, hcomm]
    have hmul3 : a * b * b = a * (b * b) := Int.mul_assoc a b b
    rw [hmul1, hmul2, hmul3, Int.mul_sub]
    let x := a * (b * b)
    let y := a * (a * c)
    change x + -(x + x) + y = y - x
    rw [Int.neg_add, ← Int.add_assoc, Int.add_right_neg, Int.zero_add, Int.add_comm (-x) y, Int.sub_eq_add_neg]
  rw [h2] at h1
  have ha : 0 <= a := by
    have h0 := hpos 1 0
    have : a * 1 * 1 + 2 * b * 1 * 0 + c * 0 * 0 = a := by rw [Int.mul_one, Int.mul_one, Int.mul_zero, Int.mul_zero, Int.add_zero, Int.add_zero]
    rw [this] at h0
    exact h0
  cases Decidable.em (0 < a) with
  | inl hlt =>
    cases Decidable.em (0 <= a * c - b * b) with
    | inl hok => exact Int.le_of_sub_nonneg hok
    | inr hnot =>
      have hneg : a * c - b * b < 0 := Int.lt_of_not_ge hnot
      have hnegprod : a * (a * c - b * b) < 0 := Int.mul_neg_of_pos_of_neg hlt hneg
      exact False.elim (Int.not_le_of_gt hnegprod h1)
  | inr hnlt =>
    have ha0 : a = 0 := Int.le_antisymm (Int.le_of_not_gt hnlt) ha
    subst ha0
    have hb0 : b = 0 := by
      have hp1 := hpos (c + 1) 1
      have hp2 := hpos (-(c + 1)) 1
      have hs1 : 0 * (c + 1) * (c + 1) + 2 * b * (c + 1) * 1 + c * 1 * 1 = 2 * b * (c + 1) + c := by rw [Int.zero_mul, Int.zero_mul, Int.zero_add, Int.mul_one, Int.mul_one, Int.mul_one]
      have hs2 : 0 * (-(c + 1)) * (-(c + 1)) + 2 * b * (-(c + 1)) * 1 + c * 1 * 1 = -(2 * b * (c + 1)) + c := by
        rw [Int.zero_mul, Int.zero_mul, Int.zero_add, Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_neg]
      rw [hs1] at hp1
      rw [hs2] at hp2
      have hc : 0 <= c := by
        have h00 := hpos 0 1
        rw [Int.mul_zero, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.mul_one, Int.mul_one] at h00
        exact h00
      have hc1 : 0 <= c + 1 := Int.add_nonneg hc (by decide)
      cases Decidable.em (b < 0) with
      | inl hblt =>
        have hble : b <= -1 := Int.le_sub_one_of_lt hblt
        have h2b : 2 * b <= -2 := Int.mul_le_mul_of_nonneg_left hble (by decide)
        have hmul : 2 * b * (c + 1) <= (-2) * (c + 1) := Int.mul_le_mul_of_nonneg_right h2b hc1
        have hadd : 2 * b * (c + 1) + c <= (-2) * (c + 1) + c := Int.add_le_add_right hmul c
        have hcalc : (-2) * (c + 1) + c = -(c + 2) := by
          rw [Int.mul_add, Int.neg_mul, Int.two_mul, Int.neg_add, Int.mul_one]
          rw [Int.add_assoc (-c) (-c) (-2), Int.add_assoc (-c) ((-c) + (-2)) c,
              Int.add_comm ((-c) + (-2)) c, ← Int.add_assoc (-c) c ((-c) + (-2)),
              Int.add_left_neg, Int.zero_add, Int.neg_add]
        have hc2 : 0 < c + 2 := Int.add_pos_of_nonneg_of_pos hc (by decide)
        have hneg2 : -(c + 2) < 0 := by rw [← Int.neg_zero]; exact Int.neg_lt_neg hc2
        rw [hcalc] at hadd
        exact False.elim (Int.not_le_of_gt (Int.lt_of_le_of_lt hadd hneg2) hp1)
      | inr hnltb =>
        cases Decidable.em (0 < b) with
        | inl hbgt =>
          have hbge : 1 <= b := Int.add_one_le_of_lt hbgt
          have h2b : 2 <= 2 * b := Int.mul_le_mul_of_nonneg_left hbge (by decide)
          have hmul : 2 * (c + 1) <= 2 * b * (c + 1) := Int.mul_le_mul_of_nonneg_right h2b hc1
          have hnegm : -(2 * b * (c + 1)) <= -(2 * (c + 1)) := Int.neg_le_neg hmul
          have hadd : -(2 * b * (c + 1)) + c <= -(2 * (c + 1)) + c := Int.add_le_add_right hnegm c
          have hcalc : -(2 * (c + 1)) + c = -(c + 2) := by
            rw [Int.mul_add, Int.two_mul, Int.neg_add, Int.neg_add, Int.mul_one]
            rw [Int.add_assoc (-c) (-c) (-2), Int.add_assoc (-c) ((-c) + (-2)) c,
                Int.add_comm ((-c) + (-2)) c, ← Int.add_assoc (-c) c ((-c) + (-2)),
                Int.add_left_neg, Int.zero_add, Int.neg_add]
          have hc2 : 0 < c + 2 := Int.add_pos_of_nonneg_of_pos hc (by decide)
          have hneg2 : -(c + 2) < 0 := by rw [← Int.neg_zero]; exact Int.neg_lt_neg hc2
          rw [hcalc] at hadd
          exact False.elim (Int.not_le_of_gt (Int.lt_of_le_of_lt hadd hneg2) hp2)
        | inr hngtb =>
          exact Int.le_antisymm (Int.le_of_not_gt hngtb) (Int.le_of_not_gt hnltb)
    rw [hb0, Int.mul_zero, Int.zero_mul]; exact Int.le_refl 0

end FMGaugeHiggs
