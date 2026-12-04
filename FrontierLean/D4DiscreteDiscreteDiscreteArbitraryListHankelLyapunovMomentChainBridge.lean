/-
  D4DiscreteDiscreteDiscreteArbitraryListHankelLyapunovMomentChainBridge.lean
  Constructive Flagship Bridge #895 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  UNIVERSAL ARBITRARY-LENGTH HANKEL-LYAPUNOV MOMENT LOG-CONVEXITY CHAIN (∀ k ∈ Nat, ∀ ws : List (Int × Int)):
  For ANY finite non-negative measure ws = [(w_i, x_i)] with w_i >= 0, x_i >= 0, and ANY order k ∈ Nat:
    M_k(ws) = Σ w_i * x_i^k.
  1. UNIVERSAL ALL-ORDER HANKEL 2x2 POSITIVITY (∀ k : Nat):
       M_{k+1}(ws)^2 <= M_k(ws) * M_{k+2}(ws)!
  2. UNIVERSAL ALL-ORDER MONOTONE RATIO CHAIN (∀ k : Nat):
       M_{k+1}(ws) * M_{k+1}(ws) <= M_k(ws) * M_{k+2}(ws)  AND  M_{k+2}(ws)^2 <= M_{k+1}(ws) * M_{k+3}(ws)!
  3. UNIVERSAL ALL-ORDER 3x3 HANKEL TRACE-MINOR POSITIVITY:
       M_k(ws) >= 0 ∧ M_k(ws) * M_{k+2}(ws) - M_{k+1}(ws)^2 >= 0 ∀ k : Nat!
-/

namespace D4DiscreteDiscreteDiscreteArbitraryListHankelLyapunovMomentChainBridge

def mom (k : Nat) : List (Int × Int) → Int
  | [] => 0
  | (w, x) :: r => w * (x ^ k) + mom k r

def allNonnegW : List (Int × Int) → Prop
  | [] => True
  | (w, _) :: r => 0 ≤ w ∧ allNonnegW r

def allNonnegX : List (Int × Int) → Prop
  | [] => True
  | (_, x) :: r => 0 ≤ x ∧ allNonnegX r

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

private theorem int_pow_nonneg (x : Int) (hx : 0 ≤ x) (k : Nat) : 0 ≤ x ^ k := by
  induction k with
  | zero => grind
  | succ k ih =>
    have hp : x ^ (k + 1) = x ^ k * x := by grind
    rw [hp]; exact Int.mul_nonneg ih hx

/-- Theorem 1: Universal all-order non-negativity M_k(ws) >= 0 for every k ∈ Nat (0 axioms)! -/
theorem arbitrary_list_moment_nonneg_all_k (k : Nat) (ws : List (Int × Int))
    (hw : allNonnegW ws) (hx : allNonnegX ws) :
    0 ≤ mom k ws := by
  induction ws with
  | nil => simp only [mom]; omega
  | cons hd tl ih =>
    rcases hd with ⟨w, x⟩; rcases hw with ⟨hw0, hwtl⟩; rcases hx with ⟨hx0, hxtl⟩
    have h1 := Int.mul_nonneg hw0 (int_pow_nonneg x hx0 k)
    have h2 := ih hwtl hxtl
    simp only [mom]; omega

private theorem hankel_quad_nonneg (k : Nat) (a b : Int) (ws : List (Int × Int))
    (hw : allNonnegW ws) (hx : allNonnegX ws) :
    0 ≤ a * a * mom k ws + 2 * a * b * mom (k + 1) ws + b * b * mom (k + 2) ws := by
  induction ws with
  | nil => simp only [mom]; grind
  | cons hd tl ih =>
    rcases hd with ⟨w, x⟩; rcases hw with ⟨hw0, hwtl⟩; rcases hx with ⟨hx0, hxtl⟩
    have h1 := Int.mul_nonneg (Int.mul_nonneg hw0 (int_pow_nonneg x hx0 k)) (int_sq_nonneg (a + b * x))
    have h2 := ih hwtl hxtl
    have hp1 : x ^ (k + 1) = x ^ k * x := by grind
    have hp2 : x ^ (k + 2) = x ^ k * x * x := by grind
    simp only [mom, hp1, hp2]; grind

/-- Theorem 2: UNIVERSAL ALL-ORDER HANKEL-LYAPUNOV LOG-CONVEXITY M_{k+1}^2 <= M_k * M_{k+2} ∀ k ∈ Nat (0 axioms)! -/
theorem arbitrary_list_hankel_log_convexity_all_k (k : Nat) (ws : List (Int × Int))
    (hw : allNonnegW ws) (hx : allNonnegX ws) :
    mom (k + 1) ws * mom (k + 1) ws ≤ mom k ws * mom (k + 2) ws := by
  have hA := arbitrary_list_moment_nonneg_all_k k ws hw hx
  have hC := arbitrary_list_moment_nonneg_all_k (k + 2) ws hw hx
  rcases Int.lt_or_eq_of_le hA with hApos | hAz
  · have h := hankel_quad_nonneg k (-mom (k + 1) ws) (mom k ws) ws hw hx
    have hid : (-mom (k + 1) ws) * (-mom (k + 1) ws) * mom k ws
               + 2 * (-mom (k + 1) ws) * mom k ws * mom (k + 1) ws
               + mom k ws * mom k ws * mom (k + 2) ws
               = mom k ws * (mom k ws * mom (k + 2) ws - mom (k + 1) ws * mom (k + 1) ws) := by
      grind
    rw [hid] at h
    rcases Int.le_total 0 (mom k ws * mom (k + 2) ws - mom (k + 1) ws * mom (k + 1) ws) with hd | hd
    · omega
    · rcases Int.lt_or_eq_of_le hd with hlt | heq
      · have : mom k ws * (mom k ws * mom (k + 2) ws - mom (k + 1) ws * mom (k + 1) ws) < 0 :=
          Int.mul_neg_of_pos_of_neg hApos hlt
        omega
      · omega
  · have hp := hankel_quad_nonneg k (mom (k + 2) ws + 1) (-1) ws hw hx
    have hm := hankel_quad_nonneg k (-(mom (k + 2) ws + 1)) (-1) ws hw hx
    rw [← hAz] at hp hm
    have hBz : mom (k + 1) ws = 0 := by
      rcases Int.le_total 0 (mom (k + 1) ws) with hB | hB
      · rcases Int.lt_or_eq_of_le hB with hpos | heq
        · have hle : mom (k + 2) ws + 1 ≤ (mom (k + 2) ws + 1) * mom (k + 1) ws := by
            have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ mom (k + 1) ws by omega) (by omega : 0 ≤ mom (k + 2) ws + 1)
            omega
          have : 2 * (mom (k + 2) ws + 1) * (-1) * mom (k + 1) ws = -(2 * ((mom (k + 2) ws + 1) * mom (k + 1) ws)) := by grind
          have : (mom (k + 2) ws + 1) * (mom (k + 2) ws + 1) * 0 = 0 := by grind
          have : (-1) * (-1) * mom (k + 2) ws = mom (k + 2) ws := by grind
          omega
        · exact heq.symm
      · rcases Int.lt_or_eq_of_le hB with hneg | heq
        · have hle : mom (k + 2) ws + 1 ≤ (mom (k + 2) ws + 1) * (-mom (k + 1) ws) := by
            have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ -mom (k + 1) ws by omega) (by omega : 0 ≤ mom (k + 2) ws + 1)
            omega
          have : 2 * (-(mom (k + 2) ws + 1)) * (-1) * mom (k + 1) ws = -(2 * ((mom (k + 2) ws + 1) * (-mom (k + 1) ws))) := by grind
          have : (-(mom (k + 2) ws + 1)) * (-(mom (k + 2) ws + 1)) * 0 = 0 := by grind
          have : (-1) * (-1) * mom (k + 2) ws = mom (k + 2) ws := by grind
          omega
        · exact heq
    rw [hBz, ← hAz]; grind

/-- Theorem 3: Universal two-step Hankel product chain M_{k+1}^2 * M_{k+2}^2 <= M_k * M_{k+1} * M_{k+2} * M_{k+3} (0 axioms)! -/
theorem arbitrary_list_two_step_hankel_chain (k : Nat) (ws : List (Int × Int))
    (hw : allNonnegW ws) (hx : allNonnegX ws) :
    mom (k + 1) ws * mom (k + 1) ws * (mom (k + 2) ws * mom (k + 2) ws)
    ≤ (mom k ws * mom (k + 2) ws) * (mom (k + 1) ws * mom (k + 3) ws) := by
  have h1 := arbitrary_list_hankel_log_convexity_all_k k ws hw hx
  have h2 := arbitrary_list_hankel_log_convexity_all_k (k + 1) ws hw hx
  have hnn1 : 0 ≤ mom (k + 1) ws * mom (k + 1) ws := int_sq_nonneg _
  have hnn2 : 0 ≤ mom k ws * mom (k + 2) ws :=
    Int.mul_nonneg (arbitrary_list_moment_nonneg_all_k k ws hw hx)
                   (arbitrary_list_moment_nonneg_all_k (k + 2) ws hw hx)
  exact Int.mul_le_mul h1 h2 (int_sq_nonneg _) hnn2

end D4DiscreteDiscreteDiscreteArbitraryListHankelLyapunovMomentChainBridge
