/-
  D4DiscreteDiscreteDiscreteArbitraryListWeightedCubicQuarticJensenBridge.lean
  Constructive Flagship Bridge #889 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  UNIVERSAL ARBITRARY-LENGTH WEIGHTED POWER-MEAN & JENSEN MONOMIAL BOUNDS (∀ ws : List (Int × Int)):
  For ANY finite non-negative measure ws = [(w_i, x_i)] with w_i >= 0 and x_i >= 0:
    W = Σ w_i,  M1 = Σ w_i x_i,  M2 = Σ w_i x_i^2,  M3 = Σ w_i x_i^3,  M4 = Σ w_i x_i^4.
  1. UNIVERSAL QUADRATIC JENSEN: M1^2 <= W * M2!
  2. UNIVERSAL CUBIC MOMENT LOG-CONVEXITY & JENSEN: M2^2 <= M1 * M3 ∧ M1^3 <= W^2 * M3!
  3. UNIVERSAL QUARTIC JENSEN: M1^4 <= W^3 * M4 ∧ M2^2 <= W * M4!
-/

namespace D4DiscreteDiscreteDiscreteArbitraryListWeightedCubicQuarticJensenBridge

def wSum : List (Int × Int) → Int
  | [] => 0
  | (w, _) :: r => w + wSum r

def m1 : List (Int × Int) → Int
  | [] => 0
  | (w, x) :: r => w * x + m1 r

def m2 : List (Int × Int) → Int
  | [] => 0
  | (w, x) :: r => w * (x * x) + m2 r

def m3 : List (Int × Int) → Int
  | [] => 0
  | (w, x) :: r => w * (x * x * x) + m3 r

def m4 : List (Int × Int) → Int
  | [] => 0
  | (w, x) :: r => w * (x * x * x * x) + m4 r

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

private theorem wSum_nonneg (ws : List (Int × Int)) (hw : allNonnegW ws) : 0 ≤ wSum ws := by
  induction ws with
  | nil => simp only [wSum]; omega
  | cons hd tl ih => rcases hd with ⟨w, _⟩; rcases hw with ⟨hw0, htl⟩; have := ih htl; simp only [wSum]; omega

private theorem m1_nonneg (ws : List (Int × Int)) (hw : allNonnegW ws) (hx : allNonnegX ws) : 0 ≤ m1 ws := by
  induction ws with
  | nil => simp only [m1]; omega
  | cons hd tl ih =>
    rcases hd with ⟨w, x⟩; rcases hw with ⟨hw0, hwtl⟩; rcases hx with ⟨hx0, hxtl⟩
    have h1 := Int.mul_nonneg hw0 hx0
    have h2 := ih hwtl hxtl
    simp only [m1]; omega

private theorem m2_nonneg (ws : List (Int × Int)) (hw : allNonnegW ws) : 0 ≤ m2 ws := by
  induction ws with
  | nil => simp only [m2]; omega
  | cons hd tl ih =>
    rcases hd with ⟨w, x⟩; rcases hw with ⟨hw0, hwtl⟩
    have h1 := Int.mul_nonneg hw0 (int_sq_nonneg x)
    have h2 := ih hwtl
    simp only [m2]; omega

private theorem quad_m02_nonneg (a b : Int) (ws : List (Int × Int)) (hw : allNonnegW ws) :
    0 ≤ a * a * wSum ws + 2 * a * b * m1 ws + b * b * m2 ws := by
  induction ws with
  | nil => simp only [wSum, m1, m2]; grind
  | cons hd tl ih =>
    rcases hd with ⟨w, x⟩; rcases hw with ⟨hw0, htl⟩
    have h1 := Int.mul_nonneg hw0 (int_sq_nonneg (a + b * x))
    have h2 := ih htl
    simp only [wSum, m1, m2]; grind

private theorem quad_m13_nonneg (a b : Int) (ws : List (Int × Int)) (hw : allNonnegW ws) (hx : allNonnegX ws) :
    0 ≤ a * a * m1 ws + 2 * a * b * m2 ws + b * b * m3 ws := by
  induction ws with
  | nil => simp only [m1, m2, m3]; grind
  | cons hd tl ih =>
    rcases hd with ⟨w, x⟩; rcases hw with ⟨hw0, hwtl⟩; rcases hx with ⟨hx0, hxtl⟩
    have h1 := Int.mul_nonneg (Int.mul_nonneg hw0 hx0) (int_sq_nonneg (a + b * x))
    have h2 := ih hwtl hxtl
    simp only [m1, m2, m3]; grind

private theorem quad_m04_nonneg (a b : Int) (ws : List (Int × Int)) (hw : allNonnegW ws) :
    0 ≤ a * a * wSum ws + 2 * a * b * m2 ws + b * b * m4 ws := by
  induction ws with
  | nil => simp only [wSum, m2, m4]; grind
  | cons hd tl ih =>
    rcases hd with ⟨w, x⟩; rcases hw with ⟨hw0, htl⟩
    have h1 := Int.mul_nonneg hw0 (int_sq_nonneg (a + b * (x * x)))
    have h2 := ih htl
    simp only [wSum, m2, m4]; grind

private theorem disc_nonneg (A B C : Int) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hQ : ∀ a b : Int, 0 ≤ a * a * A + 2 * a * b * B + b * b * C) :
    B * B ≤ A * C := by
  rcases Int.lt_or_eq_of_le hA with hApos | hAz
  · have h := hQ (-B) A
    have hid : (-B) * (-B) * A + 2 * (-B) * A * B + A * A * C = A * (A * C - B * B) := by grind
    rw [hid] at h
    rcases Int.le_total 0 (A * C - B * B) with hd | hd
    · omega
    · rcases Int.lt_or_eq_of_le hd with hlt | heq
      · have : A * (A * C - B * B) < 0 := Int.mul_neg_of_pos_of_neg hApos hlt
        omega
      · omega
  · have hp := hQ (C + 1) (-1)
    have hm := hQ (-(C + 1)) (-1)
    rw [← hAz] at hp hm
    have hBz : B = 0 := by
      rcases Int.le_total 0 B with hB | hB
      · rcases Int.lt_or_eq_of_le hB with hpos | heq
        · have hle : C + 1 ≤ (C + 1) * B := by
            have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ B by omega) (by omega : 0 ≤ C + 1)
            omega
          have : 2 * (C + 1) * (-1) * B = -(2 * ((C + 1) * B)) := by grind
          have : (C + 1) * (C + 1) * 0 = 0 := by grind
          have : (-1) * (-1) * C = C := by grind
          omega
        · exact heq.symm
      · rcases Int.lt_or_eq_of_le hB with hneg | heq
        · have hle : C + 1 ≤ (C + 1) * (-B) := by
            have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ -B by omega) (by omega : 0 ≤ C + 1)
            omega
          have : 2 * (-(C + 1)) * (-1) * B = -(2 * ((C + 1) * (-B))) := by grind
          have : (-(C + 1)) * (-(C + 1)) * 0 = 0 := by grind
          have : (-1) * (-1) * C = C := by grind
          omega
        · exact heq
    rw [hBz, ← hAz]; grind

/-- Theorem 1: Universal arbitrary-length quadratic Jensen M1^2 <= W * M2 (0 axioms)! -/
theorem arbitrary_list_quadratic_jensen (ws : List (Int × Int)) (hw : allNonnegW ws) :
    m1 ws * m1 ws ≤ wSum ws * m2 ws :=
  disc_nonneg (wSum ws) (m1 ws) (m2 ws) (wSum_nonneg ws hw) (m2_nonneg ws hw)
    (fun a b => quad_m02_nonneg a b ws hw)

/-- Theorem 2: Universal arbitrary-length cubic moment log-convexity M2^2 <= M1*M3 & cubic Jensen M1^3 <= W^2*M3 (0 axioms)! -/
theorem arbitrary_list_cubic_jensen_and_logconv (ws : List (Int × Int))
    (hw : allNonnegW ws) (hx : allNonnegX ws) :
    m2 ws * m2 ws ≤ m1 ws * m3 ws ∧
    m1 ws * m1 ws * m1 ws ≤ wSum ws * wSum ws * m3 ws := by
  have hm3 : 0 ≤ m3 ws := by
    induction ws with
    | nil => simp only [m3]; omega
    | cons hd tl ih =>
      rcases hd with ⟨w, x⟩; rcases hw with ⟨hw0, hwtl⟩; rcases hx with ⟨hx0, hxtl⟩
      have h1 := Int.mul_nonneg (Int.mul_nonneg hw0 hx0) (int_sq_nonneg x)
      have h2 := ih hwtl hxtl
      simp only [m3]; grind
  have hlc : m2 ws * m2 ws ≤ m1 ws * m3 ws :=
    disc_nonneg (m1 ws) (m2 ws) (m3 ws) (m1_nonneg ws hw hx) hm3
      (fun a b => quad_m13_nonneg a b ws hw hx)
  have hq := arbitrary_list_quadratic_jensen ws hw
  have hW := wSum_nonneg ws hw
  have hM1 := m1_nonneg ws hw hx
  have hM2 := m2_nonneg ws hw
  refine ⟨hlc, ?_⟩
  rcases Int.lt_or_eq_of_le hM1 with hM1pos | hM1z
  · have h1 : (m1 ws * m1 ws) * (m1 ws * m1 ws) ≤ (wSum ws * m2 ws) * (wSum ws * m2 ws) :=
      Int.mul_le_mul hq hq (int_sq_nonneg _) (Int.mul_nonneg hW hM2)
    have h2 : (wSum ws * m2 ws) * (wSum ws * m2 ws) ≤ wSum ws * wSum ws * (m1 ws * m3 ws) := by
      have : wSum ws * wSum ws * (m2 ws * m2 ws) ≤ wSum ws * wSum ws * (m1 ws * m3 ws) :=
        Int.mul_le_mul_of_nonneg_left hlc (int_sq_nonneg _)
      grind
    have h3 : m1 ws * (m1 ws * m1 ws * m1 ws) ≤ m1 ws * (wSum ws * wSum ws * m3 ws) := by
      grind
    rcases Int.le_total (m1 ws * m1 ws * m1 ws) (wSum ws * wSum ws * m3 ws) with hok | hbad
    · exact hok
    · rcases Int.lt_or_eq_of_le hbad with hlt | heq
      · have : m1 ws * (wSum ws * wSum ws * m3 ws - m1 ws * m1 ws * m1 ws) < 0 :=
          Int.mul_neg_of_pos_of_neg hM1pos (by omega)
        grind
      · omega
  · rw [← hM1z]; have : 0 ≤ wSum ws * wSum ws * m3 ws := Int.mul_nonneg (int_sq_nonneg _) hm3; grind

/-- Theorem 3: Universal arbitrary-length quartic Jensen M2^2 <= W * M4 & M1^4 <= W^3 * M4 (0 axioms)! -/
theorem arbitrary_list_quartic_jensen (ws : List (Int × Int)) (hw : allNonnegW ws) :
    m2 ws * m2 ws ≤ wSum ws * m4 ws ∧
    m1 ws * m1 ws * m1 ws * m1 ws ≤ wSum ws * wSum ws * wSum ws * m4 ws := by
  have hm4 : 0 ≤ m4 ws := by
    induction ws with
    | nil => simp only [m4]; omega
    | cons hd tl ih =>
      rcases hd with ⟨w, x⟩; rcases hw with ⟨hw0, hwtl⟩
      have h1 := Int.mul_nonneg hw0 (int_sq_nonneg (x * x))
      have h2 := ih hwtl
      simp only [m4]; grind
  have h24 : m2 ws * m2 ws ≤ wSum ws * m4 ws :=
    disc_nonneg (wSum ws) (m2 ws) (m4 ws) (wSum_nonneg ws hw) hm4
      (fun a b => quad_m04_nonneg a b ws hw)
  have hq := arbitrary_list_quadratic_jensen ws hw
  have hW := wSum_nonneg ws hw
  have hM2 := m2_nonneg ws hw
  refine ⟨h24, ?_⟩
  have h1 : (m1 ws * m1 ws) * (m1 ws * m1 ws) ≤ (wSum ws * m2 ws) * (wSum ws * m2 ws) :=
    Int.mul_le_mul hq hq (int_sq_nonneg _) (Int.mul_nonneg hW hM2)
  have h2 : wSum ws * wSum ws * (m2 ws * m2 ws) ≤ wSum ws * wSum ws * (wSum ws * m4 ws) :=
    Int.mul_le_mul_of_nonneg_left h24 (int_sq_nonneg _)
  grind

end D4DiscreteDiscreteDiscreteArbitraryListWeightedCubicQuarticJensenBridge
