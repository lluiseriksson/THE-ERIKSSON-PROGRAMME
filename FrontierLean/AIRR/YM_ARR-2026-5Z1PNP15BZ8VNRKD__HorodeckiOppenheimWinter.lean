/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-5Z1PNP15BZ8VNRKD/
  Paper: Resolution of the Horodecki-Oppenheim-Winter No-Locking Conjecture for Logarithmic Negativity
  Source: papers/2026/12/5Z/ARR-2026-5Z1PNP15BZ8VNRKD/src/lean/HorodeckiOppenheimWinter.lean (2026-12-17)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  Pure-Init Lean 4.36.0 formalization of the algebraic, combinatorial,
  number-theoretic, and spectral-certificate core of:
    "Resolution of the Horodecki-Oppenheim-Winter No-Locking Conjecture
     for Logarithmic Negativity"

  Author: Lluis Eriksson
  License: MIT
  Dependencies: Lean 4.36.0 Init only (no Mathlib, strictly constructive, Pure-Init only).
-/

namespace HorodeckiOppenheimWinter

/-- Finite sum over `0, 1, ..., n - 1` in `Int`. -/
def sumInt : Nat -> (Nat -> Int) -> Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

theorem sumInt_zero (f : Nat -> Int) : sumInt 0 f = 0 := rfl

theorem sumInt_succ (n : Nat) (f : Nat -> Int) :
    sumInt (n + 1) f = sumInt n f + f n := rfl

theorem sumInt_const_zero (n : Nat) : sumInt n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumInt_succ, ih]
    omega

theorem sumInt_add (n : Nat) (f g : Nat -> Int) :
    sumInt n (fun k => f k + g k) = sumInt n f + sumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumInt_succ, ih]
    omega

theorem sumInt_nonneg (n : Nat) (f : Nat -> Int)
    (hf : forall k, k < n -> 0 <= f k) : 0 <= sumInt n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    rw [sumInt_succ]
    have h1 : 0 <= sumInt k f := ih (fun j hj => hf j (Nat.lt_succ_of_lt hj))
    have h2 : 0 <= f k := hf k (Nat.lt_succ_self k)
    omega

theorem sq_nonneg_int (x : Int) : 0 <= x * x := by
  cases x with
  | ofNat n =>
    change Int.ofNat 0 <= Int.ofNat (n * n)
    exact Int.ofNat_le.mpr (Nat.zero_le _)
  | negSucc n =>
    change Int.ofNat 0 <= Int.ofNat ((n + 1) * (n + 1))
    exact Int.ofNat_le.mpr (Nat.zero_le _)

theorem sq_diff_expand (x a : Int) :
    (x - a) * (x - a) = x * x - 2 * a * x + a * a := by
  have h1 : (x - a) * (x - a) = x * x - x * a - (a * x - a * a) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have h2 : x * a = a * x := Int.mul_comm x a
  have h3 : 2 * a * x = a * x + a * x := by
    rw [Int.mul_assoc, Int.two_mul]
  omega

theorem sumInt_sq_shift (n : Nat) (f : Nat -> Int) (a : Int) :
    sumInt n (fun j => (f j - a) * (f j - a)) =
    sumInt n (fun j => f j * f j) - 2 * a * sumInt n f + (n : Int) * (a * a) := by
  induction n with
  | zero =>
    simp [sumInt]
  | succ m ihm =>
    rw [sumInt_succ, sumInt_succ, sumInt_succ, ihm, sq_diff_expand (f m) a]
    have hmul : 2 * a * (sumInt m f + f m) = 2 * a * sumInt m f + 2 * a * f m :=
      Int.mul_add (2 * a) (sumInt m f) (f m)
    have hnat : ((m + 1 : Nat) : Int) * (a * a) = (m : Int) * (a * a) + a * a := by
      have hcast : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
      rw [hcast, Int.add_mul, Int.one_mul]
    omega

/-- Part 1 (Lemma 2, Block-PSD factor): Universal Cauchy-Schwarz inequality over `Int`:
    `(sum_{k=0}^{n-1} f k)^2 <= n * sum_{k=0}^{n-1} (f k)^2` for every `n : Nat`. -/
theorem cauchy_schwarz_fin (n : Nat) (f : Nat -> Int) :
    (sumInt n f) * (sumInt n f) <= (n : Int) * sumInt n (fun k => f k * f k) := by
  induction n with
  | zero =>
    exact Int.le_refl 0
  | succ k ih =>
    rw [sumInt_succ, sumInt_succ]
    have hnn : 0 <= sumInt k (fun j => (f j - f k) * (f j - f k)) :=
      sumInt_nonneg k (fun j => (f j - f k) * (f j - f k)) (fun j _ => sq_nonneg_int (f j - f k))
    have hsh : sumInt k (fun j => (f j - f k) * (f j - f k)) =
        sumInt k (fun j => f j * f j) - 2 * f k * sumInt k f + (k : Int) * (f k * f k) :=
      sumInt_sq_shift k f (f k)
    have hsq_add : (sumInt k f + f k) * (sumInt k f + f k) =
        sumInt k f * sumInt k f + 2 * f k * sumInt k f + f k * f k := by
      have h1 : (sumInt k f + f k) * (sumInt k f + f k) =
          sumInt k f * sumInt k f + sumInt k f * f k + (f k * sumInt k f + f k * f k) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have h2 : sumInt k f * f k = f k * sumInt k f := Int.mul_comm _ _
      have h3 : 2 * f k * sumInt k f = f k * sumInt k f + f k * sumInt k f := by
        rw [Int.mul_assoc, Int.two_mul]
      omega
    have hnat_mul : ((k + 1 : Nat) : Int) * (sumInt k (fun j => f j * f j) + f k * f k) =
        (k : Int) * sumInt k (fun j => f j * f j) + sumInt k (fun j => f j * f j) +
        (k : Int) * (f k * f k) + f k * f k := by
      have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := Int.natCast_succ k
      rw [hcast, Int.add_mul, Int.one_mul, Int.mul_add]
      omega
    rw [hsq_add, hnat_mul]
    rw [hsh] at hnn
    have hstep : sumInt k f * sumInt k f + 2 * f k * sumInt k f + f k * f k <=
        (k : Int) * sumInt k (fun j => f j * f j) + sumInt k (fun j => f j * f j) +
        (k : Int) * (f k * f k) + f k * f k := by
      have hadd := Int.add_le_add ih hnn
      omega
    exact hstep

/-- Swap of finite double sums over `Int`. -/
theorem sumInt_swap (m n : Nat) (f : Nat -> Nat -> Int) :
    sumInt m (fun i => sumInt n (fun j => f i j)) =
    sumInt n (fun j => sumInt m (fun i => f i j)) := by
  induction m with
  | zero =>
    rw [sumInt_zero]
    exact (sumInt_const_zero n).symm
  | succ m' ihm =>
    simp only [sumInt_succ, ihm]
    rw [<- sumInt_add]

/-- Part 2 (Lemma 3, Weighted Hilbert-Schmidt Partial-Transpose Invariance):
    For every dimension `dB` and any weight `wB : Nat -> Int`, swapping the B-indices `(j, j')`
    leaves the product-weighted double sum identically invariant. -/
theorem weighted_hs_pt_invariance_B (dB : Nat) (wB : Nat -> Int) (g : Nat -> Nat -> Int) :
    sumInt dB (fun j => sumInt dB (fun jp => wB j * wB jp * g jp j)) =
    sumInt dB (fun j => sumInt dB (fun jp => wB j * wB jp * g j jp)) := by
  rw [sumInt_swap dB dB (fun j jp => wB j * wB jp * g jp j)]
  congr 1
  funext j
  congr 1
  funext jp
  rw [Int.mul_comm (wB jp) (wB j)]

/-- Full 6-index weighted Hilbert-Schmidt invariance under partial transposition on `B`,
    holding universally for all dimensions `dX, dA, dB : Nat` and arbitrary weights `wA, wB`. -/
theorem weighted_hs_pt_invariance_full (dX dA dB : Nat)
    (wA wB : Nat -> Int)
    (entrySq : Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Int) :
    sumInt dX (fun x => sumInt dX (fun xp =>
      sumInt dA (fun i => sumInt dA (fun ip =>
        sumInt dB (fun j => sumInt dB (fun jp =>
          wA i * wA ip * (wB j * wB jp * entrySq x i jp xp ip j))))))) =
    sumInt dX (fun x => sumInt dX (fun xp =>
      sumInt dA (fun i => sumInt dA (fun ip =>
        sumInt dB (fun j => sumInt dB (fun jp =>
          wA i * wA ip * (wB j * wB jp * entrySq x i j xp ip jp))))))) := by
  have hinner : forall x xp i ip,
      sumInt dB (fun j => sumInt dB (fun jp =>
        wA i * wA ip * (wB j * wB jp * entrySq x i jp xp ip j))) =
      sumInt dB (fun j => sumInt dB (fun jp =>
        wA i * wA ip * (wB j * wB jp * entrySq x i j xp ip jp))) := by
    intro x xp i ip
    rw [sumInt_swap dB dB (fun j jp => wA i * wA ip * (wB j * wB jp * entrySq x i jp xp ip j))]
    congr 1
    funext j
    congr 1
    funext jp
    rw [Int.mul_comm (wB jp) (wB j)]
  congr 1; funext x
  congr 1; funext xp
  congr 1; funext i
  congr 1; funext ip
  exact hinner x xp i ip

/-- Part 3 (Theorem 1, Master Holder Algebraic Combinator):
    Combines the Holder fourth-norm factor `A <= dC * dQ` and weighted HS bound `B <= lam * dQ`
    into `L^2 <= lam * dC * dQ^2` for all nonnegative naturals. -/
theorem master_holder_combinator (L A B dC dQ lam : Nat)
    (hHolder : L * L <= A * B)
    (hA : A <= dC * dQ)
    (hB : B <= lam * dQ) :
    L * L <= lam * dC * (dQ * dQ) := by
  have h1 : A * B <= (dC * dQ) * (lam * dQ) := Nat.mul_le_mul hA hB
  have h2 : (dC * dQ) * (lam * dQ) = lam * dC * (dQ * dQ) := by
    calc (dC * dQ) * (lam * dQ)
        = dC * (dQ * (lam * dQ)) := Nat.mul_assoc _ _ _
      _ = dC * (lam * (dQ * dQ)) := by rw [Nat.mul_left_comm dQ lam dQ]
      _ = (dC * lam) * (dQ * dQ) := (Nat.mul_assoc _ _ _).symm
      _ = (lam * dC) * (dQ * dQ) := by rw [Nat.mul_comm dC lam]
  exact Nat.le_trans hHolder (h2 ▸ h1)

/-- Part 4 (Theorem 3, Equality Rigidity Algebra):
    For positive integers `p, p', q, q' > 0`, simultaneous product equations
    `p * q' = p' * q` and `p * q = p' * q'` force `p = p'` and `q = q'`.
    This is the exact algebraic step separating commutation with `I_X otimes rho_A otimes I_B`
    and `I_X otimes I_A otimes rho_B` in the equality characterization. -/
theorem eigenspace_separation (p p' q q' : Nat)
    (hp : 0 < p) (hp' : 0 < p') (hq : 0 < q) (hq' : 0 < q')
    (h1 : p * q' = p' * q)
    (h2 : p * q = p' * q') :
    p = p' /\ q = q' := by
  have hmul : (p * q') * (p * q) = (p' * q) * (p' * q') := by rw [h1, h2]
  have hsq : (p * p) * (q * q') = (p' * p') * (q * q') := by
    have hl : (p * q') * (p * q) = (p * p) * (q * q') := by
      calc (p * q') * (p * q)
          = p * (q' * (p * q)) := Nat.mul_assoc _ _ _
        _ = p * (p * (q' * q)) := by rw [Nat.mul_left_comm q' p q]
        _ = (p * p) * (q' * q) := (Nat.mul_assoc _ _ _).symm
        _ = (p * p) * (q * q') := by rw [Nat.mul_comm q' q]
    have hr : (p' * q) * (p' * q') = (p' * p') * (q * q') := by
      calc (p' * q) * (p' * q')
          = p' * (q * (p' * q')) := Nat.mul_assoc _ _ _
        _ = p' * (p' * (q * q')) := by rw [Nat.mul_left_comm q p' q']
        _ = (p' * p') * (q * q') := (Nat.mul_assoc _ _ _).symm
    rw [<- hl, <- hr, hmul]
  have hqq' : 0 < q * q' := Nat.mul_pos hq hq'
  have hpp : p * p = p' * p' := Nat.eq_of_mul_eq_mul_right hqq' hsq
  have heq_p : p = p' := by
    rcases Nat.lt_trichotomy p p' with hlt | heq | hgt
    · have : p * p < p' * p' :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right p (Nat.le_of_lt hlt))
          (Nat.mul_lt_mul_of_pos_left hlt hp')
      omega
    · exact heq
    · have : p' * p' < p * p :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right p' (Nat.le_of_lt hgt))
          (Nat.mul_lt_mul_of_pos_left hgt hp)
      omega
  have hq_eq : q = q' := by
    rw [heq_p] at h2
    exact Nat.eq_of_mul_eq_mul_left hp' h2
  exact ⟨heq_p, hq_eq⟩

/-- Part 5 (Theorem 3(2), Perfect-Square Obstruction for Classical Registers):
    If `dC * r^2 = k^2` with `r > 0`, then `dC` is a perfect square (`exists m, dC = m * m`).
    Constructive proof via `Nat.gcd` with zero classical axioms. -/
theorem classical_equality_perfect_square (dC r k : Nat) (hr : 0 < r)
    (heq : dC * (r * r) = k * k) :
    exists m : Nat, dC = m * m := by
  let g := Nat.gcd k r
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right k hr
  have hgk : g ∣ k := Nat.gcd_dvd_left k r
  have hgr : g ∣ r := Nat.gcd_dvd_right k r
  rcases hgk with ⟨k0, hk0⟩
  rcases hgr with ⟨r0, hr0⟩
  have hcop : Nat.gcd k0 r0 = 1 := by
    have hmul : g * Nat.gcd k0 r0 = g * 1 := by
      calc g * Nat.gcd k0 r0
          = Nat.gcd (g * k0) (g * r0) := (Nat.gcd_mul_left g k0 r0).symm
        _ = Nat.gcd k r := by rw [<- hk0, <- hr0]
        _ = g := rfl
        _ = g * 1 := (Nat.mul_one g).symm
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
  have hred : dC * (r0 * r0) = k0 * k0 := by
    have hgg : 0 < g * g := Nat.mul_pos hg_pos hg_pos
    have h1 : (g * g) * (dC * (r0 * r0)) = (g * g) * (k0 * k0) := by
      have hl : (g * g) * (dC * (r0 * r0)) = dC * ((g * r0) * (g * r0)) := by
        calc (g * g) * (dC * (r0 * r0))
            = dC * ((g * g) * (r0 * r0)) := Nat.mul_left_comm _ _ _
          _ = dC * ((g * r0) * (g * r0)) := by
            congr 1
            calc (g * g) * (r0 * r0)
                = g * (g * (r0 * r0)) := Nat.mul_assoc _ _ _
              _ = g * (r0 * (g * r0)) := by rw [Nat.mul_left_comm g r0 r0]
              _ = (g * r0) * (g * r0) := (Nat.mul_assoc _ _ _).symm
      have hr2 : (g * g) * (k0 * k0) = (g * k0) * (g * k0) := by
        calc (g * g) * (k0 * k0)
            = g * (g * (k0 * k0)) := Nat.mul_assoc _ _ _
          _ = g * (k0 * (g * k0)) := by rw [Nat.mul_left_comm g k0 k0]
          _ = (g * k0) * (g * k0) := (Nat.mul_assoc _ _ _).symm
      rw [hl, hr2, <- hr0, <- hk0, heq]
    exact Nat.eq_of_mul_eq_mul_left hgg h1
  have hr0_dvd_k0sq : r0 ∣ k0 * k0 := by
    refine ⟨dC * r0, ?_⟩
    calc k0 * k0 = dC * (r0 * r0) := hred.symm
      _ = r0 * (dC * r0) := by
        rw [Nat.mul_left_comm dC r0 r0]
  have hcop_sym : Nat.Coprime r0 k0 := by
    unfold Nat.Coprime
    rw [Nat.gcd_comm]
    exact hcop
  have hr0_dvd_k0 : r0 ∣ k0 := hcop_sym.dvd_of_dvd_mul_left hr0_dvd_k0sq
  have hr0_dvd_gcd : r0 ∣ Nat.gcd k0 r0 := Nat.dvd_gcd hr0_dvd_k0 (Nat.dvd_refl r0)
  rw [hcop] at hr0_dvd_gcd
  have hr0_eq_1 : r0 = 1 := Nat.eq_one_of_dvd_one hr0_dvd_gcd
  rw [hr0_eq_1, Nat.mul_one] at hred
  exact ⟨k0, hred⟩

/-- Corollaries: `dC = 2` and `dC = 3` cannot saturate `||rho_{CAB}^{T_B}||_1 = sqrt(dC)`. -/
theorem classical_non_square_2 : Not (exists m : Nat, 2 = m * m) := by
  intro ⟨m, hm⟩
  match m with
  | 0 => simp at hm
  | 1 => simp at hm
  | n + 2 =>
    have : 4 <= (n + 2) * (n + 2) := by
      have h1 : 2 <= n + 2 := by omega
      exact Nat.mul_le_mul h1 h1
    omega

theorem classical_non_square_3 : Not (exists m : Nat, 3 = m * m) := by
  intro ⟨m, hm⟩
  match m with
  | 0 => simp at hm
  | 1 => simp at hm
  | n + 2 =>
    have : 4 <= (n + 2) * (n + 2) := by
      have h1 : 2 <= n + 2 := by omega
      exact Nat.mul_le_mul h1 h1
    omega

/-- Part 6 (Theorem 2(2), Universal Classical-Qubit Sym/Asym Trace-Norm Bounds):
    For all `d >= 2`, `1 + (d - 1) / d^2 <= 5/4` and `(1 + (d - 1)/d^2)^2 < 2`. -/
theorem sym_asym_trace_norm_le_five_quarters (d : Nat) (hd : 2 <= d) :
    4 * (d * d + d - 1) <= 5 * (d * d) := by
  have h1 : 4 * d <= d * d + 4 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
    have hsq : (2 + k) * (2 + k) = 4 + 4 * k + k * k := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    omega
  have hpos : 1 <= d * d + d := by
    have : 4 <= d * d := Nat.mul_le_mul hd hd
    omega
  omega

theorem sym_asym_trace_norm_lt_sqrt2 (d : Nat) (hd : 2 <= d) :
    (d * d + d - 1) * (d * d + d - 1) < 2 * (d * d * (d * d)) := by
  have h5 : 4 * (d * d + d - 1) <= 5 * (d * d) :=
    sym_asym_trace_norm_le_five_quarters d hd
  have hsq : (4 * (d * d + d - 1)) * (4 * (d * d + d - 1)) <=
      (5 * (d * d)) * (5 * (d * d)) := Nat.mul_le_mul h5 h5
  have hpos : 0 < d * d * (d * d) := by
    have hd2 : 0 < d * d := Nat.mul_pos (by omega) (by omega)
    exact Nat.mul_pos hd2 hd2
  have hl : (4 * (d * d + d - 1)) * (4 * (d * d + d - 1)) =
      16 * ((d * d + d - 1) * (d * d + d - 1)) := by
    calc (4 * (d * d + d - 1)) * (4 * (d * d + d - 1))
        = 4 * ((d * d + d - 1) * (4 * (d * d + d - 1))) := Nat.mul_assoc _ _ _
      _ = 4 * (4 * ((d * d + d - 1) * (d * d + d - 1))) := by rw [Nat.mul_left_comm _ 4 _]
      _ = 16 * ((d * d + d - 1) * (d * d + d - 1)) := (Nat.mul_assoc 4 4 _).symm
  have hr : (5 * (d * d)) * (5 * (d * d)) = 25 * (d * d * (d * d)) := by
    calc (5 * (d * d)) * (5 * (d * d))
        = 5 * ((d * d) * (5 * (d * d))) := Nat.mul_assoc _ _ _
      _ = 5 * (5 * ((d * d) * (d * d))) := by rw [Nat.mul_left_comm _ 5 _]
      _ = 25 * (d * d * (d * d)) := (Nat.mul_assoc 5 5 _).symm
  omega

/-- Part 7 (Theorem 2(2), Exact Schatten-p Phase-Transition Violation Certificates for `p > 2`):
    Verifies exact integer strict violations of `||rho^{T_B}||_p^p <= 2 * ||rho_A||_p^p * ||rho_B||_p^p`
    for `(d, p) in {(2, 6), (4, 4), (8, 3)}`. -/
theorem schatten_p_violation_d2_p6 :
    (2 * 2 * 2 - 2) + (2 - 1) ^ 6 + (2 + 1) ^ 6 > 2 * (2 * 2) * 2 ^ 6 := by decide

theorem schatten_p_violation_d4_p4 :
    (2 * 4 * 4 - 2) + (4 - 1) ^ 4 + (4 + 1) ^ 4 > 2 * (4 * 4) * 2 ^ 4 := by decide

theorem schatten_p_violation_d8_p3 :
    (2 * 8 * 8 - 2) + (8 - 1) ^ 3 + (8 + 1) ^ 3 > 2 * (8 * 8) * 2 ^ 3 := by decide

/-- Part 8 (Theorem 5, Separable-Marginal Locking Certificate at `d = 4`):
    Verifies (a) 4x4 Sylvester-Hadamard orthogonality `H_2 * H_2^T = 4 I_4` over `Int`,
    (b) exact trace norm `8 * (1/8) + 32 * (1/16) = 3 > 2 = dX`,
    (c) master bound `3 <= 2 * sqrt(4) = 4`. -/
def had4 (i j : Fin 4) : Int :=
  match i.val, j.val with
  | 0, 0 => 1  | 0, 1 => 1  | 0, 2 => 1  | 0, 3 => 1
  | 1, 0 => 1  | 1, 1 => -1 | 1, 2 => 1  | 1, 3 => -1
  | 2, 0 => 1  | 2, 1 => 1  | 2, 2 => -1 | 2, 3 => -1
  | 3, 0 => 1  | 3, 1 => -1 | 3, 2 => -1 | 3, 3 => 1
  | _, _ => 0

theorem had4_orthogonal :
    forall i j : Fin 4,
      had4 i 0 * had4 j 0 + had4 i 1 * had4 j 1 +
      had4 i 2 * had4 j 2 + had4 i 3 * had4 j 3 =
      (if i = j then (4 : Int) else 0) := by decide

theorem locking_d4_beats_product_bound :
    8 * 2 + 32 * 1 = 3 * 16 /\ 3 > 2 /\ 3 <= 2 * 2 := by decide

/-- Part 9 (Theorem 5, Universal Exponent Tightness of Master Bound on Locking Family):
    For all `s >= 1`, `1 + s <= 2 * s` (corresponding to `1 + sqrt(d) <= 2 sqrt(d)`),
    and for all `d >= 2`, `1 < d` (so `1 + sqrt(d) > 2 = dX`). -/
theorem locking_master_bound_universal (s : Nat) (hs : 1 <= s) :
    1 + s <= 2 * s := by omega

theorem locking_beats_product_universal (d : Nat) (hd : 2 <= d) :
    (2 - 1) * (2 - 1) < d := by omega

end HorodeckiOppenheimWinter
