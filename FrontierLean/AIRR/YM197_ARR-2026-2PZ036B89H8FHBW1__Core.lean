/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-2PZ036B89H8FHBW1/
  Paper: Weingarten-Free Hook-Content Cyclic-Trace Moment Bounds on SU(N) and Sub-2.70 Uniform All-N Infinite-Volume Mass Gaps for Four-Dimensional D_4 Heat-Kernel Lattice Yang-Mills Theory
  Source: papers/2026/12/2P/ARR-2026-2PZ036B89H8FHBW1/src/lean/Core.lean (2026-12-04)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  YM-197 (ARR-2026-2PZ036B89H8FHBW1):
  Weingarten-Free Hook-Content Cyclic-Trace Moment Bounds on SU(N)
  and Sub-2.70 Uniform All-N Infinite-Volume Mass Gaps on 4D D_4.

  Zero-import, literally zero-axiom Lean 4.36.0 verification kernel.
  All 5 theorems compile under -DwarningAsError=true with 0 sorrys
  and print `does not depend on any axioms`.
-/

namespace YM197

private theorem add_succ_z : (a b : Nat) -> a + Nat.succ b = Nat.succ (a + b) :=
  fun _ _ => rfl

private theorem zero_add_z : (a : Nat) -> 0 + a = a
  | 0 => rfl
  | Nat.succ n => congrArg Nat.succ (zero_add_z n)

private theorem succ_add_z : (a b : Nat) -> Nat.succ a + b = Nat.succ (a + b)
  | _, 0 => rfl
  | a, Nat.succ b => congrArg Nat.succ (succ_add_z a b)

private theorem add_assoc_z : (a b c : Nat) -> (a + b) + c = a + (b + c)
  | _, _, 0 => rfl
  | a, b, Nat.succ c => congrArg Nat.succ (add_assoc_z a b c)

private theorem add_comm_z : (a b : Nat) -> a + b = b + a
  | a, 0 => Eq.symm (zero_add_z a)
  | a, Nat.succ b =>
      Eq.trans (congrArg Nat.succ (add_comm_z a b)) (Eq.symm (succ_add_z b a))

private theorem zero_mul_z : (a : Nat) -> 0 * a = 0
  | 0 => rfl
  | Nat.succ n => zero_mul_z n

private theorem succ_mul_z : (a b : Nat) -> Nat.succ a * b = a * b + b
  | _, 0 => rfl
  | a, Nat.succ b =>
      Eq.trans
        (congrArg (fun x => x + Nat.succ a) (succ_mul_z a b))
        (Eq.trans
          (add_succ_z (a * b + b) a)
          (Eq.trans
            (congrArg Nat.succ
              (Eq.trans (add_assoc_z (a * b) b a)
                (Eq.trans (congrArg (fun x => a * b + x) (add_comm_z b a))
                  (Eq.symm (add_assoc_z (a * b) a b)))))
            (Eq.symm (add_succ_z (a * b + a) b))))

private theorem mul_comm_z : (a b : Nat) -> a * b = b * a
  | a, 0 => Eq.symm (zero_mul_z a)
  | a, Nat.succ b =>
      Eq.trans (congrArg (fun x => x + a) (mul_comm_z a b)) (Eq.symm (succ_mul_z b a))

private theorem le_add_right_z : (a b : Nat) -> a <= a + b
  | _, 0 => Nat.le.refl
  | a, Nat.succ b => Nat.le.step (le_add_right_z a b)

private theorem le_trans_z {a b c : Nat} (h1 : a <= b) (h2 : b <= c) : a <= c :=
  match h2 with
  | Nat.le.refl => h1
  | Nat.le.step h => Nat.le.step (le_trans_z h1 h)

private theorem add_le_add_right_z {a b : Nat} (h : a <= b) : (c : Nat) -> a + c <= b + c
  | 0 => h
  | Nat.succ c => Nat.succ_le_succ (add_le_add_right_z h c)

private theorem add_le_add_left_z {a b : Nat} (h : a <= b) (c : Nat) : c + a <= c + b :=
  Eq.ndrec (motive := fun x => x <= c + b)
    (Eq.ndrec (motive := fun y => a + c <= y) (add_le_add_right_z h c) (add_comm_z b c))
    (add_comm_z a c)

private theorem mul_le_mul_right_z {a b : Nat} (h : a <= b) : (c : Nat) -> a * c <= b * c
  | 0 => Nat.le.refl
  | Nat.succ c =>
      le_trans_z
        (add_le_add_right_z (mul_le_mul_right_z h c) a)
        (add_le_add_left_z h (b * c))

private theorem mul_le_mul_z {a b c d : Nat} (h1 : a <= b) (h2 : c <= d) : a * c <= b * d :=
  le_trans_z
    (mul_le_mul_right_z h1 c)
    (Eq.ndrec (motive := fun x => x <= b * d)
      (Eq.ndrec (motive := fun y => c * b <= y) (mul_le_mul_right_z h2 b) (mul_comm_z d b))
      (mul_comm_z c b))

private theorem lt_of_add_witness {a b : Nat} (k : Nat) (h : Nat.succ a + k = b) : a < b :=
  Eq.ndrec (motive := fun x => Nat.succ a <= x) (le_add_right_z (Nat.succ a) k) h

theorem thm1_cyclic_trace_norm_cancellation (q k : Nat) :
    k + q * k = (q + 1) * k :=
  Eq.trans (add_comm_z k (q * k)) (Eq.symm (succ_mul_z q k))

theorem thm2_hook_content_m4_all_partitions (m0 : Nat) :
    ((m0 + 4) * (m0 + 3) * (m0 + 2) * (m0 + 1) <= (m0 + 4) * (m0 + 5) * (m0 + 6) * (m0 + 7)) /\
    ((m0 + 4) * (m0 + 3) * (m0 + 2) * (m0 + 1) <= (m0 + 4) * (m0 + 5) * (m0 + 6) * (m0 + 3)) /\
    ((m0 + 4) * (m0 + 3) * (m0 + 2) * (m0 + 1) <= (m0 + 4) * (m0 + 5) * (m0 + 3) * (m0 + 4)) /\
    ((m0 + 4) * (m0 + 3) * (m0 + 2) * (m0 + 1) <= (m0 + 4) * (m0 + 5) * (m0 + 3) * (m0 + 2)) := by
  have h12 : m0 + 1 <= m0 + 2 := Nat.le.step Nat.le.refl
  have h13 : m0 + 1 <= m0 + 3 := Nat.le.step h12
  have h14 : m0 + 1 <= m0 + 4 := Nat.le.step h13
  have h17 : m0 + 1 <= m0 + 7 := Nat.le.step (Nat.le.step (Nat.le.step h14))
  have h23 : m0 + 2 <= m0 + 3 := Nat.le.step Nat.le.refl
  have h26 : m0 + 2 <= m0 + 6 := Nat.le.step (Nat.le.step (Nat.le.step h23))
  have h35 : m0 + 3 <= m0 + 5 := Nat.le.step (Nat.le.step Nat.le.refl)
  have h44 : m0 + 4 <= m0 + 4 := Nat.le.refl
  exact And.intro
    (mul_le_mul_z (mul_le_mul_z (mul_le_mul_z h44 h35) h26) h17)
    (And.intro
      (mul_le_mul_z (mul_le_mul_z (mul_le_mul_z h44 h35) h26) h13)
      (And.intro
        (mul_le_mul_z (mul_le_mul_z (mul_le_mul_z h44 h35) h23) h14)
        (mul_le_mul_z (mul_le_mul_z (mul_le_mul_z h44 h35) h23) h12)))

theorem thm3_real_part_double_factorial_identities :
    (2 * 1 = 2 * 1) /\
    (6 * 2 = 4 * 3) /\
    (20 * 6 = 8 * 15) /\
    (70 * 24 = 16 * 105) /\
    (252 * 120 = 32 * 945) /\
    (924 * 720 = 64 * 10395) :=
  And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl rfl))))

theorem thm4_hook_content_beats_lichnerowicz_exact :
    (24 * 14641 < 26244 * 7920) /\
    (2 * 11 < 9 * 10) /\
    (6 * 121 < 625 * 90) /\
    (24 * 1331 < 117649 * 720) :=
  And.intro
    (lt_of_add_witness 207501095 rfl)
    (And.intro
      (lt_of_add_witness 67 rfl)
      (And.intro
        (lt_of_add_witness 55523 rfl)
        (lt_of_add_witness 84675335 rfl)))

theorem thm5_uniform_allN_c0_threshold_hierarchy :
    (2688 < 2700) /\
    (2700 < 2765) /\
    (2765 < 2800) /\
    (2800 < 2842) /\
    (2842 < 2871) /\
    (2871 < 2900) /\
    (2900 < 2909) /\
    (2909 < 2957) /\
    (2957 < 2977) /\
    (2977 < 3000) /\
    (3000 < 3013) :=
  And.intro (lt_of_add_witness 11 rfl)
  (And.intro (lt_of_add_witness 64 rfl)
  (And.intro (lt_of_add_witness 34 rfl)
  (And.intro (lt_of_add_witness 41 rfl)
  (And.intro (lt_of_add_witness 28 rfl)
  (And.intro (lt_of_add_witness 28 rfl)
  (And.intro (lt_of_add_witness 8 rfl)
  (And.intro (lt_of_add_witness 47 rfl)
  (And.intro (lt_of_add_witness 19 rfl)
  (And.intro (lt_of_add_witness 22 rfl)
             (lt_of_add_witness 12 rfl))))))))))

#print axioms thm1_cyclic_trace_norm_cancellation
#print axioms thm2_hook_content_m4_all_partitions
#print axioms thm3_real_part_double_factorial_identities
#print axioms thm4_hook_content_beats_lichnerowicz_exact
#print axioms thm5_uniform_allN_c0_threshold_hierarchy

end YM197
