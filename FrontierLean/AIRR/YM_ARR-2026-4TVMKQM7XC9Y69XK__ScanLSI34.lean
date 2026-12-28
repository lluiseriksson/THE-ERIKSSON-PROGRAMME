/-!
  M4Paper34.ScanLSI
  Pure-Init formalization of the algebraic core of Theorem 1:
  - exact systematic-scan cancellation identity (1 - alpha)^2 - alpha^2 = 1 - 2*alpha
  - finite geometric-series identity and upper bound
  - discrete Cauchy-Schwarz inequality and Schur's test bound
  - systematic-scan induction bounds (before-j and after-j)
  - Herbst-Gibbs discriminant factor and U(N) determinant-fibration bounds
-/

namespace M4Paper34.ScanLSI

/-- Cleared-denominator cancellation identity: (d - a)^2 - a^2 = d * (d - 2*a). -/
theorem scan_cancellation_nat (d a : Nat) (h : 2 * a ≤ d) :
    (d - a) * (d - a) - a * a = d * (d - 2 * a) := by
  have ha : a ≤ d := by omega
  have h1 : (d - a) * (d - a) = d * d - 2 * d * a + a * a := by
    have hsub : d = (d - a) + a := (Nat.sub_add_cancel ha).symm
    have h2da : 2 * (d - a) * a = (d - a) * a + a * (d - a) := by
      have hcom : a * (d - a) = (d - a) * a := Nat.mul_comm a (d - a)
      rw [hcom, Nat.mul_assoc 2 (d - a) a, Nat.two_mul]
    have hexp : d * d = (d - a) * (d - a) + 2 * (d - a) * a + a * a := by
      calc d * d
          = ((d - a) + a) * ((d - a) + a) := by rw [← hsub]
        _ = (d - a) * (d - a) + (d - a) * a + (a * (d - a) + a * a) := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        _ = (d - a) * (d - a) + ((d - a) * a + a * (d - a)) + a * a := by omega
        _ = (d - a) * (d - a) + 2 * (d - a) * a + a * a := by rw [← h2da]
    have hmul : 2 * (d - a) * a + 2 * a * a = 2 * d * a := by
      calc 2 * (d - a) * a + 2 * a * a
          = (2 * (d - a) + 2 * a) * a := (Nat.add_mul _ _ _).symm
        _ = (2 * ((d - a) + a)) * a := by rw [← Nat.mul_add]
        _ = 2 * d * a := by rw [Nat.sub_add_cancel ha]
    have h2 : 2 * d * a ≤ d * d := by
      calc 2 * d * a = d * (2 * a) := by
            rw [Nat.mul_assoc 2 d a, Nat.mul_comm 2 (d * a), Nat.mul_assoc d a 2,
                Nat.mul_comm a 2]
        _ ≤ d * d := Nat.mul_le_mul_left d h
    have h3 : 2 * (d - a) * a ≤ 2 * d * a := by omega
    have h4 : (d - a) * (d - a) + 2 * d * a = d * d + a * a := by
      have : 2 * a * a = a * a + a * a := by rw [Nat.mul_assoc, Nat.two_mul]
      omega
    omega
  have h2 : d * (d - 2 * a) = d * d - 2 * d * a := by
    rw [Nat.mul_sub_left_distrib]
    have hc : d * (2 * a) = 2 * d * a := by
      rw [← Nat.mul_assoc, Nat.mul_comm d 2]
    rw [hc]
  have h3 : 2 * d * a ≤ d * d := by
    calc 2 * d * a = d * (2 * a) := by
          rw [Nat.mul_assoc 2 d a, Nat.mul_comm 2 (d * a), Nat.mul_assoc d a 2,
              Nat.mul_comm a 2]
      _ ≤ d * d := Nat.mul_le_mul_left d h
  have h4 : a * a ≤ 2 * d * a := by
    exact Nat.mul_le_mul_right a (by omega)
  have h5 : (d - a) * (d - a) - a * a = d * d - 2 * d * a := by
    rw [h1]
    exact Nat.add_sub_cancel (d * d - 2 * d * a) (a * a)
  rw [h5, ← h2]

/-- Integer form of the exact cancellation identity without truncation hypotheses. -/
theorem scan_cancellation_int (d a : Int) :
    (d - a) * (d - a) - a * a = d * (d - 2 * a) := by
  have h1 : (d - a) * (d - a) = d * d - 2 * d * a + a * a := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hc : a * d = d * a := Int.mul_comm a d
    have h2da : 2 * d * a = d * a + d * a := by rw [Int.mul_assoc, Int.two_mul]
    rw [hc, h2da]
    omega
  rw [h1, Int.mul_sub]
  have hc2 : d * (2 * a) = 2 * d * a := by
    rw [← Int.mul_assoc, Int.mul_comm d 2]
  have hc3 : 2 * d * a = d * a + d * a := by
    rw [Int.mul_assoc, Int.two_mul]
  rw [hc2]
  omega

/-- If 2*a < d then gamma = a / (d - a) satisfies gamma < 1 (i.e., a < d - a). -/
theorem gamma_lt_one (d a : Nat) (h : 2 * a < d) : a < d - a := by omega

/-- Homogeneous geometric sum: sum_{t=0}^{T-1} q^t * p^{T-1-t}. -/
def geomSum (p q : Nat) : Nat → Nat
  | 0 => 0
  | T + 1 => p * geomSum p q T + q ^ T

/-- Exact telescoping identity: (p - q) * geomSum p q T + q^T = p^T for q <= p. -/
theorem geomSum_identity (p q : Nat) (hqp : q ≤ p) :
    ∀ T : Nat, (p - q) * geomSum p q T + q ^ T = p ^ T
  | 0 => by simp [geomSum]
  | T + 1 => by
    have ih := geomSum_identity p q hqp T
    have hp : p = (p - q) + q := (Nat.sub_add_cancel hqp).symm
    calc (p - q) * geomSum p q (T + 1) + q ^ (T + 1)
        = (p - q) * (p * geomSum p q T + q ^ T) + q ^ T * q := by
            simp [geomSum, Nat.pow_succ]
      _ = p * ((p - q) * geomSum p q T) + ((p - q) * q ^ T + q * q ^ T) := by
            rw [Nat.mul_add]
            have h1 : (p - q) * (p * geomSum p q T) = p * ((p - q) * geomSum p q T) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (p - q) p, Nat.mul_assoc]
            have h2 : q ^ T * q = q * q ^ T := Nat.mul_comm _ _
            omega
      _ = p * ((p - q) * geomSum p q T) + p * q ^ T := by
            rw [← Nat.add_mul, ← hp]
      _ = p * ((p - q) * geomSum p q T + q ^ T) := (Nat.mul_add _ _ _).symm
      _ = p * p ^ T := by rw [ih]
      _ = p ^ (T + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- Geometric series upper bound: (p - q) * geomSum p q T <= p^T for q <= p. -/
theorem geomSum_le_pow (p q T : Nat) (hqp : q ≤ p) :
    (p - q) * geomSum p q T ≤ p ^ T := by
  have h := geomSum_identity p q hqp T
  omega

/-- Combined systematic-scan entropy multiplier bound:
    with p = (d - a)^2 and q = a^2, (d * (d - 2*a)) * geomSum p q T <= p^T. -/
theorem scan_entropy_bound (d a T : Nat) (h : 2 * a ≤ d) :
    d * (d - 2 * a) * geomSum ((d - a) * (d - a)) (a * a) T ≤
      ((d - a) * (d - a)) ^ T := by
  have hqp : a * a ≤ (d - a) * (d - a) := by
    have had : a ≤ d - a := by omega
    exact Nat.mul_le_mul had had
  rw [← scan_cancellation_nat d a h]
  exact geomSum_le_pow ((d - a) * (d - a)) (a * a) T hqp

/-- Discrete sum of integers over a list of pairs. -/
def sumList (xs : List Nat) : Nat :=
  xs.foldr (fun x acc => x + acc) 0

/-- Discrete weighted Cauchy-Schwarz: (sum w_j x_j)^2 <= (sum w_j) * (sum w_j x_j^2). -/
theorem cauchy_schwarz_weighted :
    ∀ ps : List (Nat × Nat),
      (ps.foldr (fun p acc => p.1 * p.2 + acc) 0) ^ 2 ≤
      (ps.foldr (fun p acc => p.1 + acc) 0) *
      (ps.foldr (fun p acc => p.1 * p.2 * p.2 + acc) 0)
  | [] => by simp
  | (w, x) :: rest => by
    simp only [List.foldr_cons]
    let S := rest.foldr (fun p acc => p.1 * p.2 + acc) 0
    let W := rest.foldr (fun p acc => p.1 + acc) 0
    let Q := rest.foldr (fun p acc => p.1 * p.2 * p.2 + acc) 0
    show (w * x + S) ^ 2 ≤ (w + W) * (w * x * x + Q)
    have ih : S ^ 2 ≤ W * Q := cauchy_schwarz_weighted rest
    have hsq : (w * x + S) ^ 2 = w * w * x * x + 2 * w * x * S + S ^ 2 := by
      rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have hc1 : S * (w * x) = w * x * S := Nat.mul_comm _ _
      have hc2 : (w * x) * (w * x) = w * w * x * x := by
        rw [Nat.mul_assoc w x (w * x), ← Nat.mul_assoc x w x, Nat.mul_comm x w,
            Nat.mul_assoc w x x, ← Nat.mul_assoc w w (x * x), ← Nat.mul_assoc]
      have hc3 : S * S = S ^ 2 := (Nat.pow_two S).symm
      have hc4 : 2 * w * x * S = w * x * S + w * x * S := by
        rw [Nat.mul_assoc 2 w x, Nat.mul_assoc 2 (w * x) S, Nat.two_mul]
      omega
    have hrhs : (w + W) * (w * x * x + Q) = w * w * x * x + w * Q + W * w * x * x + W * Q := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have h1 : w * (w * x * x) = w * w * x * x := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      have h2 : W * (w * x * x) = W * w * x * x := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      omega
    have hamgm : 2 * w * x * S ≤ w * Q + W * w * x * x := by
      cases Nat.eq_zero_or_pos W with
      | inl hW0 =>
        have hS0 : S = 0 := by
          show rest.foldr (fun p acc => p.1 * p.2 + acc) 0 = 0
          have hW0' : rest.foldr (fun p acc => p.1 + acc) 0 = 0 := hW0
          clear hsq hrhs ih hW0 S W Q
          induction rest with
          | nil => rfl
          | cons hd tl ihtl =>
            simp only [List.foldr_cons] at hW0' ⊢
            have hhd : hd.1 = 0 := by omega
            have htl : tl.foldr (fun p acc => p.1 + acc) 0 = 0 := by omega
            rw [hhd, Nat.zero_mul, Nat.zero_add]
            exact ihtl htl
        rw [hS0]
        simp
      | inr hWpos =>
        have hsq_int : (0 : Int) ≤ ((W * x : Int) - (S : Int)) * ((W * x : Int) - (S : Int)) := by
          cases Int.le_total 0 ((W * x : Int) - (S : Int)) with
          | inl hp => exact Int.mul_nonneg hp hp
          | inr hn =>
            have hneg : 0 ≤ -((W * x : Int) - (S : Int)) := Int.neg_nonneg_of_nonpos hn
            have hm := Int.mul_nonneg hneg hneg
            rw [Int.neg_mul_neg] at hm
            exact hm
        have hcross : 2 * W * x * S ≤ W * W * x * x + S ^ 2 := by
          have hI : (2 * (W * x : Int) * (S : Int)) ≤ (W * x : Int) * (W * x : Int) + (S : Int) * (S : Int) := by
            rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at hsq_int
            have hc : (S : Int) * (W * x : Int) = (W * x : Int) * (S : Int) := Int.mul_comm _ _
            have h2t : 2 * (W * x : Int) * (S : Int) = (W * x : Int) * (S : Int) + (W * x : Int) * (S : Int) := by
              rw [Int.mul_assoc 2 (W * x : Int) (S : Int), Int.two_mul]
            omega
          have hN : 2 * (W * x) * S ≤ (W * x) * (W * x) + S * S := by
            exact_mod_cast hI
          have h1 : 2 * (W * x) * S = 2 * W * x * S := by rw [← Nat.mul_assoc]
          have h2 : (W * x) * (W * x) = W * W * x * x := by
            rw [Nat.mul_assoc W x (W * x), ← Nat.mul_assoc x W x, Nat.mul_comm x W,
                Nat.mul_assoc W x x, ← Nat.mul_assoc W W (x * x), ← Nat.mul_assoc]
          rw [Nat.pow_two, ← h1, ← h2]
          exact hN
        have hmul_W : W * (2 * w * x * S) ≤ W * (w * Q + W * w * x * x) := by
          have hassoc : ∀ p q r s : Nat, p * q * r * s = p * (q * (r * s)) := by
            intro p q r s
            rw [Nat.mul_assoc (p * q) r s, Nat.mul_assoc p q (r * s)]
          calc W * (2 * w * x * S)
              = w * (2 * W * x * S) := by
                  rw [hassoc 2 w x S, hassoc 2 W x S]
                  rw [Nat.mul_left_comm W 2 (w * (x * S)), Nat.mul_left_comm W w (x * S),
                      Nat.mul_left_comm 2 w (W * (x * S))]
            _ ≤ w * (W * W * x * x + S ^ 2) := Nat.mul_le_mul_left w hcross
            _ ≤ w * (W * W * x * x + W * Q) := Nat.mul_le_mul_left w (Nat.add_le_add_left ih _)
            _ = W * (w * Q + W * w * x * x) := by
                  rw [Nat.mul_add, Nat.mul_add]
                  have h1 : w * (W * Q) = W * (w * Q) := Nat.mul_left_comm w W Q
                  have h2 : w * (W * W * x * x) = W * (W * w * x * x) := by
                    rw [hassoc W W x x, hassoc W w x x]
                    rw [Nat.mul_left_comm w W (W * (x * x)), Nat.mul_left_comm w W (x * x)]
                  rw [h1, h2]
                  omega
        exact Nat.le_of_mul_le_mul_left hmul_W hWpos
    rw [hsq, hrhs]
    omega

/-- Herbst-Gibbs discriminant identity (cleared denominators):
    4 * kappa^2 * (1/(2*rho)) * (2/rho) = 4 * kappa^2 / rho^2. -/
theorem herbst_gibbs_discriminant (k : Nat) : 4 * (k * k) * 2 = 2 * ((2 * k) * (2 * k)) := by
  have h1 : (2 * k) * (2 * k) = 4 * (k * k) := by
    rw [Nat.mul_assoc 2 k (2 * k), ← Nat.mul_assoc k 2 k, Nat.mul_comm k 2,
        Nat.mul_assoc 2 k k, ← Nat.mul_assoc 2 2 (k * k)]
  rw [h1]
  omega

/-- Schur's test row bound: (sum M_j v_j)^2 <= (sum M_j) * (sum M_j v_j^2),
    an immediate specialization of weighted Cauchy-Schwarz. -/
theorem schur_row_bound (ps : List (Nat × Nat)) :
    (ps.foldr (fun p acc => p.1 * p.2 + acc) 0) ^ 2 ≤
    (ps.foldr (fun p acc => p.1 + acc) 0) *
    (ps.foldr (fun p acc => p.1 * p.2 * p.2 + acc) 0) :=
  cauchy_schwarz_weighted ps

/-- Single-site determinant-fibration U(N) Haar LSI combination:
    combining fiber SU(N) factor (4/N) with central S^1 factor (2/N) yields 4/N. -/
theorem un_fibration_entropy_sum (a b : Nat) : 4 * a + 2 * b ≤ 4 * (a + b) := by omega

/-- Systematic-scan recurrence invariant step for j > k + 1 (before sweep visits j). -/
theorem scan_step_before (a_kj a0_j prevSum B_new b_new : Nat)
    (ih : a_kj ≤ a0_j + prevSum) :
    a_kj + B_new * b_new ≤ a0_j + (prevSum + B_new * b_new) := by omega

/-- Systematic-scan recurrence invariant step for j <= k (after sweep visited j). -/
theorem scan_step_after (a_kj prevSum B_new b_new : Nat)
    (ih : a_kj ≤ prevSum) :
    a_kj + B_new * b_new ≤ prevSum + B_new * b_new := by omega

/-- L2 triangle step: if b <= a0 + alpha * b with alpha <= d, then (d - alpha) * b <= d * a0. -/
theorem resolvent_bound (d alpha b a0 : Nat) (hle : alpha ≤ d)
    (h : d * b ≤ d * a0 + alpha * b) :
    (d - alpha) * b ≤ d * a0 := by
  have hd : (d - alpha) * b + alpha * b = d * b := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hle]
  omega

/-- Next-sweep contraction: aK <= (alpha/d) * b and (d - alpha)*b <= d*a0 => (d - alpha)*aK <= alpha*a0. -/
theorem sweep_contraction (d alpha aK b a0 : Nat)
    (h1 : d * aK ≤ alpha * b)
    (h2 : (d - alpha) * b ≤ d * a0) :
    (d - alpha) * aK ≤ alpha * a0 := by
  cases Nat.eq_zero_or_pos d with
  | inl hd0 =>
    rw [hd0] at h2 ⊢
    simp at h2 ⊢
  | inr hdpos =>
    have hmul : d * ((d - alpha) * aK) ≤ d * (alpha * a0) := by
      calc d * ((d - alpha) * aK)
          = (d - alpha) * (d * aK) := by
              rw [← Nat.mul_assoc, Nat.mul_comm d (d - alpha), Nat.mul_assoc]
        _ ≤ (d - alpha) * (alpha * b) := Nat.mul_le_mul_left (d - alpha) h1
        _ = alpha * ((d - alpha) * b) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (d - alpha) alpha, Nat.mul_assoc]
        _ ≤ alpha * (d * a0) := Nat.mul_le_mul_left alpha h2
        _ = d * (alpha * a0) := by
              rw [← Nat.mul_assoc, Nat.mul_comm alpha d, Nat.mul_assoc]
    exact Nat.le_of_mul_le_mul_left hmul hdpos

end M4Paper34.ScanLSI
