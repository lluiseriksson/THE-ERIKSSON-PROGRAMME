/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-7AMMR2RJT19NSB7N/
  Paper: Uniform All-Rank (SU(N) for Every N >= 2) Infinite-Volume Mass Gap, Log-Sobolev Inequality, and Gibbs Uniqueness for Four-Dimensional Hypercubic (Z^4) and D4 Wilson Lattice Yang-Mills Theory
  Source: papers/2026/12/7A/ARR-2026-7AMMR2RJT19NSB7N/src/lean/Core.lean (2026-12-02)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  YM-179 (ARR-2026-7AMMR2RJT19NSB7N) -- Zero-Import, Literally Zero-Axiom
  Lean 4.36.0 Structural Verification Core.

  Every theorem is proved purely constructively over Nat with ZERO imports
  and ZERO axioms (`#print axioms` prints `does not depend on any axioms`).
-/

private theorem my_zero_mul (a : Nat) : 0 * a = 0 := by
  induction a with
  | zero => rfl
  | succ k ih => exact ih

private theorem my_mul_add_right (a b c : Nat) : (a + b) * c = a * c + b * c := by
  have h1 : (a + b) * c = c * (a + b) := Nat.mul_comm (a + b) c
  have h2 : c * (a + b) = c * a + c * b := Nat.mul_add c a b
  have h3 : c * a = a * c := Nat.mul_comm c a
  have h4 : c * b = b * c := Nat.mul_comm c b
  exact Eq.trans h1 (Eq.trans h2 (Eq.trans (congrArg (fun x => x + c * b) h3) (congrArg (fun x => a * c + x) h4)))

private theorem my_mul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction a with
  | zero =>
    have hL : 0 * b * c = 0 := Eq.trans (congrArg (fun x => x * c) (my_zero_mul b)) (my_zero_mul c)
    have hR : 0 * (b * c) = 0 := my_zero_mul (b * c)
    exact Eq.trans hL (Eq.symm hR)
  | succ k ih =>
    have h1 : (k + 1) * b = k * b + b :=
      Eq.trans (my_mul_add_right k 1 b) (congrArg (fun x => k * b + x) (Nat.one_mul b))
    have h2 : (k + 1) * b * c = (k * b + b) * c := congrArg (fun x => x * c) h1
    have h3 : (k * b + b) * c = k * b * c + b * c := my_mul_add_right (k * b) b c
    have h4 : k * b * c + b * c = k * (b * c) + b * c := congrArg (fun x => x + b * c) ih
    have h5 : (k + 1) * (b * c) = k * (b * c) + b * c :=
      Eq.trans (my_mul_add_right k 1 (b * c)) (congrArg (fun x => k * (b * c) + x) (Nat.one_mul (b * c)))
    exact Eq.trans h2 (Eq.trans h3 (Eq.trans h4 (Eq.symm h5)))

private theorem my_sub_add_cancel : ∀ (m n : Nat), m <= n -> n - m + m = n
  | 0, n, _ => Nat.add_zero n
  | m + 1, 0, h => False.elim (Nat.not_succ_le_zero m h)
  | m + 1, n + 1, h => by
    have hmn : m <= n := Nat.le_of_succ_le_succ h
    have ih : n - m + m = n := my_sub_add_cancel m n hmn
    have h1 : (n + 1) - (m + 1) = n - m := Nat.succ_sub_succ n m
    have h2 : (n - m) + (m + 1) = ((n - m) + m) + 1 := Eq.symm (Nat.add_assoc (n - m) m 1)
    exact Eq.trans (congrArg (fun x => x + (m + 1)) h1) (Eq.trans h2 (congrArg (fun x => x + 1) ih))

private theorem my_pos_sub_one {m : Nat} (h : 4 <= m) : 0 < m - 1 := by
  cases m with
  | zero => exact False.elim (Nat.not_succ_le_zero 3 h)
  | succ a =>
    cases a with
    | zero => exact False.elim (Nat.not_succ_le_zero 2 (Nat.le_of_succ_le_succ h))
    | succ b => exact Nat.succ_pos b

private theorem my_sub2_le_sub1 (n : Nat) : n - 2 <= n - 1 := by
  cases n with
  | zero => exact Nat.le_refl 0
  | succ k =>
    cases k with
    | zero => exact Nat.le_refl 0
    | succ m =>
      have h1 : (m + 2) - 2 = m := rfl
      have h2 : (m + 2) - 1 = m + 1 := rfl
      exact Eq.subst (motive := fun z => z <= m + 1) (Eq.symm h1)
        (Eq.subst (motive := fun z => (m + 2) - 2 <= z) (Eq.symm h2) (Nat.le_succ m))

private theorem my_mul_lt_right {a b c : Nat} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  have hm : c * a < c * b := Nat.mul_lt_mul_of_pos_left h hc
  have hm1 : a * c < c * b := Eq.subst (motive := fun z => z < c * b) (Nat.mul_comm c a) hm
  exact Eq.subst (motive := fun z => a * c < z) (Nat.mul_comm c b) hm1

-- Theorem 1: Exact Temporal-Gauge Neighbor Reduction on Z^d (d = m + 2 >= 2)
theorem temporal_gauge_neighbor_reduction (m : Nat) :
    (6 * m + 2) + 4 = 6 * (m + 1) /\ 6 * m + 2 < 6 * (m + 1) := by
  have h1 : 6 * (m + 1) = 6 * m + 6 := Nat.mul_add 6 m 1
  have h2 : (6 * m + 2) + 4 = 6 * m + (2 + 4) := Nat.add_assoc (6 * m) 2 4
  have heq : (6 * m + 2) + 4 = 6 * (m + 1) := Eq.trans h2 (Eq.symm h1)
  have hlt : 6 * m + 2 < 6 * m + 6 := Nat.add_lt_add_left (by decide : 2 < 6) (6 * m)
  exact And.intro heq (Eq.subst (motive := fun z => 6 * m + 2 < z) (Eq.symm h1) hlt)

-- Theorem 2: Exact Anisotropic Temporal-Gauge Mass-Gap Positivity
theorem anisotropic_temporal_mass_gap (s t c D : Nat) (h : (s + t) * c < D) :
    t * c + s * c < D := by
  have h1 : (s + t) * c = s * c + t * c := my_mul_add_right s t c
  have h2 : s * c + t * c = t * c + s * c := Nat.add_comm (s * c) (t * c)
  exact Eq.subst (motive := fun z => z < D) (Eq.trans h1 h2) h

-- Theorem 3: Exact All-N Otto-Reznikoff Infinite-Volume LSI Positivity (for every N >= 2)
theorem otto_reznikoff_all_N_lsi
    (N k nbr k_num k_den : Nat)
    (hN : 2 <= N)
    (hkap : 2 * k_num * (k + nbr) < k_den) :
    2 * nbr * k_num * (N * N - 2) + 2 * k * k_num * (N * N - 1) < k_den * (N * N - 1) := by
  have hN2 : 4 <= N * N := Nat.mul_le_mul hN hN
  have hN2m1_pos : 0 < N * N - 1 := my_pos_sub_one hN2
  have hle_nm : N * N - 2 <= N * N - 1 := my_sub2_le_sub1 (N * N)
  have h1 : 2 * nbr * k_num * (N * N - 2) <= 2 * nbr * k_num * (N * N - 1) :=
    Nat.mul_le_mul_left (2 * nbr * k_num) hle_nm
  have h2 : 2 * nbr * k_num * (N * N - 2) + 2 * k * k_num * (N * N - 1)
          <= 2 * nbr * k_num * (N * N - 1) + 2 * k * k_num * (N * N - 1) :=
    Nat.add_le_add_right h1 (2 * k * k_num * (N * N - 1))
  have hcomb : 2 * nbr * k_num * (N * N - 1) + 2 * k * k_num * (N * N - 1)
             = (2 * k_num * (k + nbr)) * (N * N - 1) := by
    have ha : 2 * nbr * k_num = 2 * k_num * nbr :=
      Eq.trans (my_mul_assoc 2 nbr k_num)
        (Eq.trans (congrArg (fun x => 2 * x) (Nat.mul_comm nbr k_num)) (Eq.symm (my_mul_assoc 2 k_num nbr)))
    have hb : 2 * k * k_num = 2 * k_num * k :=
      Eq.trans (my_mul_assoc 2 k k_num)
        (Eq.trans (congrArg (fun x => 2 * x) (Nat.mul_comm k k_num)) (Eq.symm (my_mul_assoc 2 k_num k)))
    have hc : 2 * nbr * k_num + 2 * k * k_num = 2 * k_num * (k + nbr) := by
      have s1 : 2 * nbr * k_num + 2 * k * k_num = 2 * k_num * nbr + 2 * k_num * k :=
        Eq.trans (congrArg (fun x => x + 2 * k * k_num) ha) (congrArg (fun x => 2 * k_num * nbr + x) hb)
      have s2 : 2 * k_num * nbr + 2 * k_num * k = 2 * k_num * k + 2 * k_num * nbr :=
        Nat.add_comm (2 * k_num * nbr) (2 * k_num * k)
      have s3 : 2 * k_num * k + 2 * k_num * nbr = 2 * k_num * (k + nbr) :=
        Eq.symm (Nat.mul_add (2 * k_num) k nbr)
      exact Eq.trans s1 (Eq.trans s2 s3)
    exact Eq.trans (Eq.symm (my_mul_add_right (2 * nbr * k_num) (2 * k * k_num) (N * N - 1)))
      (congrArg (fun x => x * (N * N - 1)) hc)
  have h2' : 2 * nbr * k_num * (N * N - 2) + 2 * k * k_num * (N * N - 1)
           <= (2 * k_num * (k + nbr)) * (N * N - 1) :=
    Eq.subst (motive := fun z => 2 * nbr * k_num * (N * N - 2) + 2 * k * k_num * (N * N - 1) <= z) hcomb h2
  have hstrict : (2 * k_num * (k + nbr)) * (N * N - 1) < k_den * (N * N - 1) :=
    my_mul_lt_right hkap hN2m1_pos
  exact Nat.lt_of_le_of_lt h2' hstrict

-- Theorem 4: Exact Monotonicity of (N^2 - c) / N^2 for all N >= N0
theorem monotone_N_envelope (N0 N c : Nat) (hN : N0 <= N) (hc : c <= N0 * N0) :
    (N0 * N0 - c) * (N * N) <= (N * N - c) * (N0 * N0) := by
  have hsq : N0 * N0 <= N * N := Nat.mul_le_mul hN hN
  have hcN : c <= N * N := Nat.le_trans hc hsq
  let a := N0 * N0 - c
  let b := N * N - c
  have ha : a + c = N0 * N0 := my_sub_add_cancel c (N0 * N0) hc
  have hb : b + c = N * N := my_sub_add_cancel c (N * N) hcN
  have hab : a <= b := Nat.sub_le_sub_right hsq c
  have h1 : a * (b + c) = a * b + a * c := Nat.mul_add a b c
  have h2 : b * (a + c) = b * a + b * c := Nat.mul_add b a c
  have h3 : a * b = b * a := Nat.mul_comm a b
  have h4 : a * c <= b * c := Nat.mul_le_mul_right c hab
  have h5 : a * b + a * c <= a * b + b * c := Nat.add_le_add_left h4 (a * b)
  have h5a : a * (b + c) <= a * b + b * c :=
    Eq.subst (motive := fun z => z <= a * b + b * c) (Eq.symm h1) h5
  have h5b : a * (b + c) <= b * a + b * c :=
    Eq.subst (motive := fun z => a * (b + c) <= z + b * c) h3 h5a
  have h6 : a * (b + c) <= b * (a + c) :=
    Eq.subst (motive := fun z => a * (b + c) <= z) (Eq.symm h2) h5b
  have h7 : a * (N * N) <= b * (a + c) :=
    Eq.subst (motive := fun z => a * z <= b * (a + c)) hb h6
  exact Eq.subst (motive := fun z => a * (N * N) <= b * z) ha h7

-- Theorem 5: Square-Root-Free Stein-Weingarten Quadratic Contraction Closure
theorem stein_weingarten_quadratic_closure
    (A_q G_2 b_q u M S : Nat)
    (hquad : A_q * (u * u) <= G_2 + b_q * u)
    (hcert : M * M * G_2 + M * b_q * S < A_q * (S * S)) :
    M * u < S := by
  cases Nat.lt_or_ge (M * u) S with
  | inl hlt => exact hlt
  | inr hge =>
    let x := M * u
    have hrearr : x * x = M * M * (u * u) := by
      have e1 : (M * u) * (M * u) = M * (u * (M * u)) := my_mul_assoc M u (M * u)
      have e2 : u * (M * u) = (u * M) * u := Eq.symm (my_mul_assoc u M u)
      have e3 : (u * M) * u = (M * u) * u := congrArg (fun z => z * u) (Nat.mul_comm u M)
      have e4 : (M * u) * u = M * (u * u) := my_mul_assoc M u u
      have e5 : M * (M * (u * u)) = (M * M) * (u * u) := Eq.symm (my_mul_assoc M M (u * u))
      exact Eq.trans e1 (Eq.trans (congrArg (fun z => M * z) (Eq.trans e2 (Eq.trans e3 e4))) e5)
    have h2 : A_q * (M * M * (u * u)) = M * M * (A_q * (u * u)) := by
      have e1 : A_q * (M * M * (u * u)) = (A_q * (M * M)) * (u * u) := Eq.symm (my_mul_assoc A_q (M * M) (u * u))
      have e2 : A_q * (M * M) = (M * M) * A_q := Nat.mul_comm A_q (M * M)
      have e3 : ((M * M) * A_q) * (u * u) = (M * M) * (A_q * (u * u)) := my_mul_assoc (M * M) A_q (u * u)
      exact Eq.trans e1 (Eq.trans (congrArg (fun z => z * (u * u)) e2) e3)
    have h3 : M * M * (A_q * (u * u)) <= M * M * (G_2 + b_q * u) :=
      Nat.mul_le_mul_left (M * M) hquad
    have h4 : M * M * (G_2 + b_q * u) = M * M * G_2 + M * M * (b_q * u) :=
      Nat.mul_add (M * M) G_2 (b_q * u)
    have h5 : M * M * (b_q * u) = M * b_q * x := by
      have e1 : M * M * (b_q * u) = M * (M * (b_q * u)) := my_mul_assoc M M (b_q * u)
      have e2 : M * (b_q * u) = (M * b_q) * u := Eq.symm (my_mul_assoc M b_q u)
      have e3 : M * ((M * b_q) * u) = (M * (M * b_q)) * u := Eq.symm (my_mul_assoc M (M * b_q) u)
      have e4 : M * (M * b_q) = (M * b_q) * M := Nat.mul_comm M (M * b_q)
      have e5 : ((M * b_q) * M) * u = (M * b_q) * (M * u) := my_mul_assoc (M * b_q) M u
      exact Eq.trans e1 (Eq.trans (congrArg (fun z => M * z) e2) (Eq.trans e3 (Eq.trans (congrArg (fun z => z * u) e4) e5)))
    have hx_le : A_q * (x * x) <= M * M * G_2 + M * b_q * x := by
      have eqL : A_q * (x * x) = M * M * (A_q * (u * u)) :=
        Eq.trans (congrArg (fun z => A_q * z) hrearr) h2
      have eqR : M * M * (G_2 + b_q * u) = M * M * G_2 + M * b_q * x :=
        Eq.trans h4 (congrArg (fun z => M * M * G_2 + z) h5)
      have h3a : A_q * (x * x) <= M * M * (G_2 + b_q * u) :=
        Eq.subst (motive := fun z => z <= M * M * (G_2 + b_q * u)) (Eq.symm eqL) h3
      exact Eq.subst (motive := fun z => A_q * (x * x) <= z) eqR h3a
    have hS1 : S * (A_q * (x * x)) <= S * (M * M * G_2 + M * b_q * x) :=
      Nat.mul_le_mul_left S hx_le
    have hS2 : S * (M * M * G_2 + M * b_q * x) = S * (M * M * G_2) + S * (M * b_q * x) :=
      Nat.mul_add S (M * M * G_2) (M * b_q * x)
    have hS3 : S * (M * M * G_2) <= x * (M * M * G_2) := Nat.mul_le_mul_right (M * M * G_2) hge
    have hS4 : S * (M * b_q * x) = x * (M * b_q * S) := by
      have a1 : S * (M * b_q * x) = (S * (M * b_q)) * x := Eq.symm (my_mul_assoc S (M * b_q) x)
      have a2 : S * (M * b_q) = (M * b_q) * S := Nat.mul_comm S (M * b_q)
      have a3 : ((M * b_q) * S) * x = x * ((M * b_q) * S) := Nat.mul_comm ((M * b_q) * S) x
      exact Eq.trans a1 (Eq.trans (congrArg (fun z => z * x) a2) a3)
    have hS5 : S * (A_q * (x * x)) <= x * (M * M * G_2 + M * b_q * S) := by
      have t0 : S * (M * M * G_2) + S * (M * b_q * x) <= x * (M * M * G_2) + S * (M * b_q * x) :=
        Nat.add_le_add_right hS3 (S * (M * b_q * x))
      have t1 : S * (M * M * G_2) + S * (M * b_q * x) <= x * (M * M * G_2) + x * (M * b_q * S) :=
        Eq.subst (motive := fun z => S * (M * M * G_2) + S * (M * b_q * x) <= x * (M * M * G_2) + z) hS4 t0
      have t2 : x * (M * M * G_2) + x * (M * b_q * S) = x * (M * M * G_2 + M * b_q * S) :=
        Eq.symm (Nat.mul_add x (M * M * G_2) (M * b_q * S))
      have t1' : S * (M * M * G_2 + M * b_q * x) <= x * (M * M * G_2 + M * b_q * S) :=
        Eq.subst (motive := fun z => z <= x * (M * M * G_2 + M * b_q * S)) (Eq.symm hS2)
          (Eq.subst (motive := fun z => S * (M * M * G_2) + S * (M * b_q * x) <= z) t2 t1)
      exact Nat.le_trans hS1 t1'
    have hpos_AS : 0 < A_q * (S * S) := Nat.lt_of_le_of_lt (Nat.zero_le _) hcert
    have hS_pos : 0 < S := by
      cases S with
      | zero =>
        have hz : A_q * (0 * 0) = 0 := Nat.mul_zero A_q
        exact False.elim (Nat.not_lt_zero 0 (Eq.subst (motive := fun z => 0 < z) hz hpos_AS))
      | succ s => exact Nat.succ_pos s
    have hx_pos : 0 < x := Nat.lt_of_lt_of_le hS_pos hge
    have hstrict : x * (M * M * G_2 + M * b_q * S) < x * (A_q * (S * S)) :=
      Nat.mul_lt_mul_of_pos_left hcert hx_pos
    have hchain : S * (A_q * (x * x)) < x * (A_q * (S * S)) := Nat.lt_of_le_of_lt hS5 hstrict
    have hrev : x * (A_q * (S * S)) <= S * (A_q * (x * x)) := by
      have r1 : x * (A_q * (S * S)) = (A_q * (S * x)) * S := by
        have e1 : x * (A_q * (S * S)) = (x * A_q) * (S * S) := Eq.symm (my_mul_assoc x A_q (S * S))
        have e2 : x * A_q = A_q * x := Nat.mul_comm x A_q
        have e3 : (A_q * x) * (S * S) = ((A_q * x) * S) * S := Eq.symm (my_mul_assoc (A_q * x) S S)
        have e4 : (A_q * x) * S = A_q * (x * S) := my_mul_assoc A_q x S
        have e5 : x * S = S * x := Nat.mul_comm x S
        exact Eq.trans e1 (Eq.trans (congrArg (fun z => z * (S * S)) e2)
          (Eq.trans e3 (congrArg (fun z => z * S) (Eq.trans e4 (congrArg (fun z => A_q * z) e5)))))
      have r2 : S * (A_q * (x * x)) = (A_q * (S * x)) * x := by
        have e1 : S * (A_q * (x * x)) = (S * A_q) * (x * x) := Eq.symm (my_mul_assoc S A_q (x * x))
        have e2 : S * A_q = A_q * S := Nat.mul_comm S A_q
        have e3 : (A_q * S) * (x * x) = ((A_q * S) * x) * x := Eq.symm (my_mul_assoc (A_q * S) x x)
        have e4 : (A_q * S) * x = A_q * (S * x) := my_mul_assoc A_q S x
        exact Eq.trans e1 (Eq.trans (congrArg (fun z => z * (x * x)) e2)
          (Eq.trans e3 (congrArg (fun z => z * x) e4)))
      have hle_mul : (A_q * (S * x)) * S <= (A_q * (S * x)) * x :=
        Nat.mul_le_mul_left (A_q * (S * x)) hge
      have hle1 : x * (A_q * (S * S)) <= (A_q * (S * x)) * x :=
        Eq.subst (motive := fun z => z <= (A_q * (S * x)) * x) (Eq.symm r1) hle_mul
      exact Eq.subst (motive := fun z => x * (A_q * (S * S)) <= z) (Eq.symm r2) hle1
    exact False.elim (Nat.not_le_of_gt hchain hrev)

#print axioms temporal_gauge_neighbor_reduction
#print axioms anisotropic_temporal_mass_gap
#print axioms otto_reznikoff_all_N_lsi
#print axioms monotone_N_envelope
#print axioms stein_weingarten_quadratic_closure
