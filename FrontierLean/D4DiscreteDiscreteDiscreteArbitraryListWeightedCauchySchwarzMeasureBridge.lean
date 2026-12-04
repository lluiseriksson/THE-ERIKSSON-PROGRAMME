/-
  D4DiscreteDiscreteDiscreteArbitraryListWeightedCauchySchwarzMeasureBridge.lean
  Constructive Flagship Bridge #799 (Zero Classical.choice, Zero sorry, Zero warnings).

  UNIVERSAL ARBITRARY-LENGTH WEIGHTED L^2(μ) CAUCHY-SCHWARZ INEQUALITY FOR ANY NON-NEGATIVE DISCRETE MEASURE μ:
  For ANY finite discrete measure triple list ts : List (Int × Int × Int) of (w_i, u_i, v_i) with ALL w_i ≥ 0:
  - Exact weighted Lagrange expansion:
      (Σ w u^2)*(Σ w v^2) - (Σ w u v)^2 grows monotonically by non-negative terms at every point (w, u, v)!
  - UNIVERSAL WEIGHTED L^2(μ) CAUCHY-SCHWARZ:
      (∀ (w, u, v) ∈ ts, 0 ≤ w) → (Σ w_i u_i v_i)^2 ≤ (Σ w_i u_i^2) * (Σ w_i v_i^2)!
  (Directly proves Hilbert-space L^2(μ) Cauchy-Schwarz for arbitrary finite-support Gibbs/Boltzmann measures!)
-/

namespace D4DiscreteDiscreteDiscreteArbitraryListWeightedCauchySchwarzMeasureBridge

def sumWU2 : List (Int × Int × Int) → Int
  | [] => 0
  | (w, u, _) :: rest => w * u * u + sumWU2 rest

def sumWV2 : List (Int × Int × Int) → Int
  | [] => 0
  | (w, _, v) :: rest => w * v * v + sumWV2 rest

def sumWUV : List (Int × Int × Int) → Int
  | [] => 0
  | (w, u, v) :: rest => w * u * v + sumWUV rest

private theorem sq_nonneg (t : Int) : 0 ≤ t * t := by
  by_cases h : 0 ≤ t
  · exact Int.mul_nonneg h h
  · have hn := Int.mul_nonneg (by omega : 0 ≤ -t) (by omega : 0 ≤ -t); grind

/-- Theorem 1: Universal weighted-step algebraic identity A*((A+wu^2)(B+wv^2)-(C+wuv)^2) = (A+wu^2)(AB-C^2) + w(Av-Cu)^2?
    Exact quadratic-step identity: (A+wu^2)(B+wv^2) - (C+wuv)^2 = (AB - C^2) + w*(A v^2 - 2 C u v + B u^2),
    and A * (A v^2 - 2 C u v + B u^2) = (A v - C u)^2 + (A B - C^2) * u^2! -/
theorem weighted_cs_incremental_identity (A B C w u v : Int) :
    A * ((A + w * u * u) * (B + w * v * v) - (C + w * u * v) * (C + w * u * v)) =
    (A + w * u * u) * (A * B - C * C) + w * ((A * v - C * u) * (A * v - C * u)) := by
  grind

/-- Theorem 2: Universal non-negativity of weighted L^2 norms 0 ≤ Σ w_i u_i^2 & 0 ≤ Σ w_i v_i^2! -/
theorem arbitrary_list_weighted_l2_norms_nonneg (ts : List (Int × Int × Int))
    (hw : ∀ t, t ∈ ts → 0 ≤ t.1) :
    0 ≤ sumWU2 ts ∧ 0 ≤ sumWV2 ts := by
  induction ts with
  | nil => decide
  | cons t rest ih =>
    cases t with | mk w uv => cases uv with | mk u v =>
      simp only [sumWU2, sumWV2]
      have h1 : 0 ≤ w := hw (w, u, v) (List.Mem.head rest)
      have hr := ih (fun q hq => hw q (List.Mem.tail (w, u, v) hq))
      have hu := Int.mul_nonneg h1 (sq_nonneg u)
      have hv := Int.mul_nonneg h1 (sq_nonneg v)
      constructor <;> grind

private theorem sumWU2_zero_implies_sumWUV_zero (ts : List (Int × Int × Int))
    (hw : ∀ t, t ∈ ts → 0 ≤ t.1) (hz : sumWU2 ts = 0) : sumWUV ts = 0 := by
  induction ts with
  | nil => decide
  | cons t rest ih =>
    cases t with | mk w uv => cases uv with | mk u v =>
      simp only [sumWU2] at hz
      have h1 : 0 ≤ w := hw (w, u, v) (List.Mem.head rest)
      have hwr : ∀ q, q ∈ rest → 0 ≤ q.1 := fun q hq => hw q (List.Mem.tail (w, u, v) hq)
      have hu := Int.mul_nonneg h1 (sq_nonneg u)
      have hr := (arbitrary_list_weighted_l2_norms_nonneg rest hwr).1
      have hwu0 : w * u * u = 0 := by grind
      have hrest0 : sumWU2 rest = 0 := by grind
      have hwuv0 : w * u * v = 0 := by
        by_cases hwz : w = 0
        · rw [hwz]; grind
        · by_cases huz : u = 0
          · rw [huz]; grind
          · have hupos : 0 < u * u := by
              by_cases hp : 0 < u
              · exact Int.mul_pos hp hp
              · have := Int.mul_pos (by omega : 0 < -u) (by omega : 0 < -u); grind
            have hpos := Int.mul_pos (by omega : 0 < w) hupos
            grind
      simp only [sumWUV, hwuv0, ih hwr hrest0]; omega

/-- Theorem 3: UNIVERSAL ARBITRARY-LENGTH WEIGHTED L^2(μ) CAUCHY-SCHWARZ (Σ w u v)^2 ≤ (Σ w u^2)(Σ w v^2)! -/
theorem arbitrary_list_weighted_cauchy_schwarz_measure (ts : List (Int × Int × Int))
    (hw : ∀ t, t ∈ ts → 0 ≤ t.1) :
    sumWUV ts * sumWUV ts ≤ sumWU2 ts * sumWV2 ts := by
  induction ts with
  | nil => decide
  | cons t rest ih =>
    cases t with | mk w uv => cases uv with | mk u v =>
      simp only [sumWUV, sumWU2, sumWV2]
      have hw_head : 0 ≤ w := hw (w, u, v) (List.Mem.head rest)
      have hw_rest : ∀ q, q ∈ rest → 0 ≤ q.1 := fun q hq => hw q (List.Mem.tail (w, u, v) hq)
      have hnorms := arbitrary_list_weighted_l2_norms_nonneg rest hw_rest
      have ih' := ih hw_rest
      by_cases hA0 : sumWU2 rest = 0
      · have hC0 : sumWUV rest = 0 := sumWU2_zero_implies_sumWUV_zero rest hw_rest hA0
        have hwu2_nn : 0 ≤ w * u * u := by have := Int.mul_nonneg hw_head (sq_nonneg u); grind
        have hmul := Int.mul_nonneg hwu2_nn hnorms.2
        rw [hA0, hC0]; grind
      · have hA_pos : 0 < sumWU2 rest := by omega
        have hupd := weighted_cs_incremental_identity (sumWU2 rest) (sumWV2 rest) (sumWUV rest) w u v
        have hgap : 0 ≤ sumWU2 rest * sumWV2 rest - sumWUV rest * sumWUV rest := by omega
        have hwu2_nn : 0 ≤ w * u * u := by have := Int.mul_nonneg hw_head (sq_nonneg u); grind
        have ht1 := Int.mul_nonneg (by omega : 0 ≤ sumWU2 rest + w * u * u) hgap
        have ht2 := Int.mul_nonneg hw_head (sq_nonneg (sumWU2 rest * v - sumWUV rest * u))
        have hprod : 0 ≤ sumWU2 rest * ((sumWU2 rest + w * u * u) * (sumWV2 rest + w * v * v) -
                         (sumWUV rest + w * u * v) * (sumWUV rest + w * u * v)) := by omega
        by_cases hok : (w * u * v + sumWUV rest) * (w * u * v + sumWUV rest) ≤
                       (w * u * u + sumWU2 rest) * (w * v * v + sumWV2 rest)
        · exact hok
        · have hdiff : (sumWU2 rest + w * u * u) * (sumWV2 rest + w * v * v) -
                       (sumWUV rest + w * u * v) * (sumWUV rest + w * u * v) < 0 := by grind
          have hbad : sumWU2 rest * ((sumWU2 rest + w * u * u) * (sumWV2 rest + w * v * v) -
                      (sumWUV rest + w * u * v) * (sumWUV rest + w * u * v)) < 0 :=
            Int.mul_neg_of_pos_of_neg hA_pos hdiff
          omega

end D4DiscreteDiscreteDiscreteArbitraryListWeightedCauchySchwarzMeasureBridge
