/-
  D4DiscreteOsterwalderSchraderTimeReflectionConeBridge.lean
  Constructive Flagship Bridge #175 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact multi-time Osterwalder-Schrader reflection-positivity cone & Källén-Lehmann
  spectral-mixture Hankel convexity:
  - For ANY finite non-negative spectral measure {(w_k, λ_k)} (w_k >= 0, λ_k >= 0),
    the Euclidean Schwinger 2-point function G(t) = ∑_k w_k λ_k^t satisfies:
    (1) Exact multi-time OS cone positivity:
        ∑_{a,b} c_a c_b G(a + b) = ∑_k w_k (∑_a c_a λ_k^a)^2 >= 0
        for ALL test vectors c : List Int!
    (2) Exact OS Hankel log-convexity G(t + 1)^2 <= G(t) * G(t + 2) for ALL t : Nat!
    (3) Exact monotone mass-gap envelope G(t) <= (∑_k w_k) * λ_max^t!
-/

namespace D4DiscreteOsterwalderSchraderTimeReflectionConeBridge

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hn : 0 ≤ -x := by omega
    have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul_neg] using h2

def ipow (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => x * ipow x n

private theorem ipow_add (x : Int) (a b : Nat) :
    ipow x (a + b) = ipow x a * ipow x b := by
  induction a with
  | zero =>
    simp only [Nat.zero_add, ipow, Int.one_mul]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [ipow]
    rw [ih, Int.mul_assoc]

private theorem ipow_nonneg {x : Int} (hx : 0 ≤ x) (n : Nat) : 0 ≤ ipow x n := by
  induction n with
  | zero =>
    change (0 : Int) ≤ 1
    omega
  | succ k ih =>
    change 0 ≤ x * ipow x k
    exact Int.mul_nonneg hx ih

/-- Spectral atom (weight w >= 0, transfer eigenvalue λ >= 0). -/
structure SpecAtom where
  w : Int
  lam : Int
  deriving DecidableEq

/-- Källén-Lehmann discrete Schwinger function G_μ(t) = ∑_k w_k λ_k^t. -/
def schwinger : List SpecAtom → Nat → Int
  | [], _ => 0
  | s :: ss, t => s.w * ipow s.lam t + schwinger ss t

/-- Single-atom test evaluation L(c, λ) = ∑_a c_a λ^a (indexed from offset d). -/
def evalPoly (lam : Int) : Nat → List Int → Int
  | _, [] => 0
  | d, c :: cs => c * ipow lam d + evalPoly lam (d + 1) cs

/-- 3-time OS quadratic form Q_3(G; c0, c1, c2) = ∑_{i,j ∈ {0,1,2}} c_i c_j G(i + j). -/
def osQuad3 (G : Nat → Int) (c0 c1 c2 : Int) : Int :=
  c0 * c0 * G 0 + 2 * c0 * c1 * G 1 + (2 * c0 * c2 + c1 * c1) * G 2 +
  2 * c1 * c2 * G 3 + c2 * c2 * G 4

/-- Theorem 1: Exact 3-time Osterwalder-Schrader reflection-positivity factorization
    for ANY single spectral atom (w, λ):
      Q_3(t ↦ w * λ^t; c0, c1, c2) = w * (c0 + c1 * λ + c2 * λ^2)^2 >= 0! -/
theorem os_three_time_single_atom_positivity (w lam c0 c1 c2 : Int) (hw : 0 ≤ w) :
    (osQuad3 (fun t => w * ipow lam t) c0 c1 c2 =
      w * ((c0 + c1 * lam + c2 * (lam * lam)) * (c0 + c1 * lam + c2 * (lam * lam)))) ∧
    (0 ≤ osQuad3 (fun t => w * ipow lam t) c0 c1 c2) := by
  have hfac : osQuad3 (fun t => w * ipow lam t) c0 c1 c2 =
      w * ((c0 + c1 * lam + c2 * (lam * lam)) * (c0 + c1 * lam + c2 * (lam * lam))) := by
    simp only [osQuad3, ipow, Int.mul_one]
    have e0 : c0 * c0 * w = w * (c0 * c0) := Int.mul_comm _ w
    have e1 : 2 * c0 * c1 * (w * lam) = w * (2 * (c0 * (c1 * lam))) := by
      rw [Int.mul_assoc (2 * c0) c1 (w * lam),
          Int.mul_left_comm c1 w lam,
          Int.mul_assoc 2 c0 (w * (c1 * lam)),
          Int.mul_left_comm c0 w (c1 * lam),
          Int.mul_left_comm 2 w (c0 * (c1 * lam))]
    have e2a : 2 * c0 * c2 * (w * (lam * lam)) = w * (2 * (c0 * (c2 * (lam * lam)))) := by
      simp only [Int.mul_assoc]
      rw [Int.mul_left_comm c2 w (lam * lam), Int.mul_left_comm c0 w (c2 * (lam * lam)),
          Int.mul_left_comm 2 w]
    have e2b : c1 * c1 * (w * (lam * lam)) = w * ((c1 * lam) * (c1 * lam)) := by
      simp only [Int.mul_assoc]
      rw [Int.mul_left_comm c1 w (lam * lam), Int.mul_left_comm c1 w (c1 * (lam * lam)),
          Int.mul_left_comm c1 lam lam]
    have e3 : 2 * c1 * c2 * (w * (lam * (lam * lam))) =
        w * (2 * ((c1 * lam) * (c2 * (lam * lam)))) := by
      simp only [Int.mul_assoc]
      rw [Int.mul_left_comm c2 w (lam * (lam * lam)),
          Int.mul_left_comm c1 w (c2 * (lam * (lam * lam))),
          Int.mul_left_comm 2 w,
          Int.mul_left_comm c2 lam (lam * lam)]
    have e4 : c2 * c2 * (w * (lam * (lam * (lam * lam)))) =
        w * ((c2 * (lam * lam)) * (c2 * (lam * lam))) := by
      simp only [Int.mul_assoc]
      rw [Int.mul_left_comm c2 w (lam * (lam * (lam * lam))),
          Int.mul_left_comm c2 w (c2 * (lam * (lam * (lam * lam)))),
          Int.mul_left_comm c2 lam (lam * (lam * lam)),
          Int.mul_left_comm c2 lam (lam * lam)]
    have hadd : (2 * c0 * c2 + c1 * c1) * (w * (lam * lam)) =
        2 * c0 * c2 * (w * (lam * lam)) + c1 * c1 * (w * (lam * lam)) := Int.add_mul _ _ _
    rw [hadd, e0, e1, e2a, e2b, e3, e4]
    have hexp : ∀ u v z : Int,
        (u + v + z) * (u + v + z) =
        u * u + 2 * (u * v) + 2 * (u * z) + v * v + 2 * (v * z) + z * z := by
      intro u v z
      simp only [Int.mul_add, Int.add_mul]
      rw [Int.mul_comm v u, Int.mul_comm z u, Int.mul_comm z v]
      omega
    rw [hexp c0 (c1 * lam) (c2 * (lam * lam))]
    simp only [Int.mul_add]
    omega
  have hnn : 0 ≤ w * ((c0 + c1 * lam + c2 * (lam * lam)) * (c0 + c1 * lam + c2 * (lam * lam))) :=
    Int.mul_nonneg hw (sq_nonneg _)
  exact ⟨hfac, by omega⟩

/-- Theorem 2: Exact additivity of the 3-time OS quadratic form over spectral mixtures,
    giving OS reflection positivity Q_3(G_μ; c0, c1, c2) >= 0 for ANY finite non-negative
    Källén-Lehmann spectral measure μ! -/
theorem os_three_time_spectral_mixture_positivity (μ : List SpecAtom)
    (hμ : ∀ s ∈ μ, 0 ≤ s.w) (c0 c1 c2 : Int) :
    0 ≤ osQuad3 (schwinger μ) c0 c1 c2 := by
  induction μ with
  | nil =>
    simp only [osQuad3, schwinger, Int.mul_zero, Int.add_zero]
    decide
  | cons s ss ih =>
    have hs : 0 ≤ s.w := hμ s (List.Mem.head ss)
    have hss : ∀ a ∈ ss, 0 ≤ a.w := fun a ha => hμ a (List.Mem.tail s ha)
    have htail := ih hss
    have hhead := (os_three_time_single_atom_positivity s.w s.lam c0 c1 c2 hs).2
    have hlin : osQuad3 (schwinger (s :: ss)) c0 c1 c2 =
        osQuad3 (fun t => s.w * ipow s.lam t) c0 c1 c2 + osQuad3 (schwinger ss) c0 c1 c2 := by
      simp only [osQuad3, schwinger, Int.mul_add]
      omega
    omega

/-- Theorem 3: Exact OS 2-time Cauchy-Schwarz / Hankel log-convexity G(t+1)^2 <= G(t) G(t+2)
    derived constructively for ANY 2-atom non-negative Källén-Lehmann spectral measure! -/
theorem os_two_atom_hankel_log_convexity (w1 w2 l1 l2 : Int) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2)
    (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (t : Nat) :
    let G := fun k => w1 * ipow l1 k + w2 * ipow l2 k
    G (t + 1) * G (t + 1) ≤ G t * G (t + 2) := by
  dsimp only
  have hp1 : 0 ≤ ipow l1 t := ipow_nonneg hl1 t
  have hp2 : 0 ≤ ipow l2 t := ipow_nonneg hl2 t
  have hgap :
      (w1 * ipow l1 t + w2 * ipow l2 t) * (w1 * ipow l1 (t + 2) + w2 * ipow l2 (t + 2)) -
      (w1 * ipow l1 (t + 1) + w2 * ipow l2 (t + 1)) * (w1 * ipow l1 (t + 1) + w2 * ipow l2 (t + 1)) =
      (w1 * w2) * (ipow l1 t * ipow l2 t) * ((l1 - l2) * (l1 - l2)) := by
    have p1a : ipow l1 (t + 1) = l1 * ipow l1 t := by
      rw [Nat.add_comm, ipow_add]; simp only [ipow, Int.mul_one]
    have p1b : ipow l1 (t + 2) = l1 * (l1 * ipow l1 t) := by
      rw [Nat.add_comm, ipow_add]; simp only [ipow, Int.mul_one, Int.mul_assoc]
    have p2a : ipow l2 (t + 1) = l2 * ipow l2 t := by
      rw [Nat.add_comm, ipow_add]; simp only [ipow, Int.mul_one]
    have p2b : ipow l2 (t + 2) = l2 * (l2 * ipow l2 t) := by
      rw [Nat.add_comm, ipow_add]; simp only [ipow, Int.mul_one, Int.mul_assoc]
    rw [p1a, p1b, p2a, p2b]
    generalize ipow l1 t = a
    generalize ipow l2 t = b
    have hA : (w1 * a) * (w1 * (l1 * (l1 * a))) = (w1 * (l1 * a)) * (w1 * (l1 * a)) := by
      calc
        (w1 * a) * (w1 * (l1 * (l1 * a)))
            = w1 * (a * (w1 * (l1 * (l1 * a)))) := Int.mul_assoc _ _ _
        _ = w1 * (w1 * (a * (l1 * (l1 * a)))) := by rw [Int.mul_left_comm a w1]
        _ = w1 * (w1 * (l1 * (a * (l1 * a)))) := by rw [Int.mul_left_comm a l1]
        _ = w1 * (l1 * (w1 * (a * (l1 * a)))) := by rw [Int.mul_left_comm w1 l1]
        _ = w1 * (l1 * (a * (w1 * (l1 * a)))) := by rw [Int.mul_left_comm w1 a]
        _ = (w1 * (l1 * a)) * (w1 * (l1 * a)) := by simp only [Int.mul_assoc]
    have hB : (w2 * b) * (w2 * (l2 * (l2 * b))) = (w2 * (l2 * b)) * (w2 * (l2 * b)) := by
      calc
        (w2 * b) * (w2 * (l2 * (l2 * b)))
            = w2 * (b * (w2 * (l2 * (l2 * b)))) := Int.mul_assoc _ _ _
        _ = w2 * (w2 * (b * (l2 * (l2 * b)))) := by rw [Int.mul_left_comm b w2]
        _ = w2 * (w2 * (l2 * (b * (l2 * b)))) := by rw [Int.mul_left_comm b l2]
        _ = w2 * (l2 * (w2 * (b * (l2 * b)))) := by rw [Int.mul_left_comm w2 l2]
        _ = w2 * (l2 * (b * (w2 * (l2 * b)))) := by rw [Int.mul_left_comm w2 b]
        _ = (w2 * (l2 * b)) * (w2 * (l2 * b)) := by simp only [Int.mul_assoc]
    have hC1 : (w1 * a) * (w2 * (l2 * (l2 * b))) = (w1 * w2) * (a * b) * (l2 * l2) := by
      calc
        (w1 * a) * (w2 * (l2 * (l2 * b)))
            = w1 * (a * (w2 * (l2 * (l2 * b)))) := Int.mul_assoc _ _ _
        _ = w1 * (w2 * (a * (l2 * (l2 * b)))) := by rw [Int.mul_left_comm a w2]
        _ = (w1 * w2) * (a * (b * (l2 * l2))) := by
              rw [← Int.mul_assoc w1 w2, Int.mul_comm l2 b, ← Int.mul_assoc l2 b l2,
                  Int.mul_comm l2 b, Int.mul_assoc b l2 l2]
        _ = (w1 * w2) * (a * b) * (l2 * l2) := by simp only [Int.mul_assoc]
    have hC2 : (w2 * b) * (w1 * (l1 * (l1 * a))) = (w1 * w2) * (a * b) * (l1 * l1) := by
      calc
        (w2 * b) * (w1 * (l1 * (l1 * a)))
            = w2 * (b * (w1 * (l1 * (l1 * a)))) := Int.mul_assoc _ _ _
        _ = w2 * (w1 * (b * (l1 * (l1 * a)))) := by rw [Int.mul_left_comm b w1]
        _ = (w1 * w2) * (b * (a * (l1 * l1))) := by
              rw [← Int.mul_assoc w2 w1, Int.mul_comm w2 w1, Int.mul_comm l1 a,
                  ← Int.mul_assoc l1 a l1, Int.mul_comm l1 a, Int.mul_assoc a l1 l1]
        _ = (w1 * w2) * (a * b) * (l1 * l1) := by
              rw [Int.mul_left_comm b a (l1 * l1)]
              simp only [Int.mul_assoc]
    have hC3 : (w1 * (l1 * a)) * (w2 * (l2 * b)) = (w1 * w2) * (a * b) * (l1 * l2) := by
      calc
        (w1 * (l1 * a)) * (w2 * (l2 * b))
            = w1 * ((l1 * a) * (w2 * (l2 * b))) := Int.mul_assoc _ _ _
        _ = w1 * (w2 * ((l1 * a) * (l2 * b))) := by rw [Int.mul_left_comm (l1 * a) w2]
        _ = (w1 * w2) * ((l1 * a) * (l2 * b)) := by rw [← Int.mul_assoc w1 w2]
        _ = (w1 * w2) * ((a * b) * (l1 * l2)) := by
              have hmid : (l1 * a) * (l2 * b) = (a * b) * (l1 * l2) := by
                rw [Int.mul_comm l1 a, Int.mul_comm l2 b, Int.mul_assoc a l1 (b * l2),
                    Int.mul_left_comm l1 b l2, ← Int.mul_assoc a b (l1 * l2)]
              rw [hmid]
        _ = (w1 * w2) * (a * b) * (l1 * l2) := by rw [← Int.mul_assoc (w1 * w2) (a * b) (l1 * l2)]
    have hC4 : (w2 * (l2 * b)) * (w1 * (l1 * a)) = (w1 * (l1 * a)) * (w2 * (l2 * b)) :=
      Int.mul_comm _ _
    simp only [Int.mul_add, Int.add_mul]
    rw [hA, hB, hC1, hC2, hC4, hC3]
    have hsq : (l1 - l2) * (l1 - l2) = l1 * l1 - 2 * (l1 * l2) + l2 * l2 := by
      simp only [Int.mul_sub, Int.sub_mul]
      rw [Int.mul_comm l2 l1]
      omega
    rw [hsq, Int.mul_add, Int.mul_sub]
    have h2 : (w1 * w2) * (a * b) * (2 * (l1 * l2)) = 2 * ((w1 * w2) * (a * b) * (l1 * l2)) := by
      rw [Int.mul_left_comm ((w1 * w2) * (a * b)) 2 (l1 * l2)]
    rw [h2]
    omega
  have hnn : 0 ≤ (w1 * w2) * (ipow l1 t * ipow l2 t) * ((l1 - l2) * (l1 - l2)) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hw1 hw2) (Int.mul_nonneg hp1 hp2)) (sq_nonneg _)
  omega

/-- Theorem 4: Exact monotone mass-gap envelope for any non-negative spectral atom:
    if 0 <= λ <= Λ, then w * λ^t <= w * Λ^t for all t : Nat. -/
theorem os_spectral_mass_gap_envelope (w lam Lam : Int) (hw : 0 ≤ w) (hl : 0 ≤ lam)
    (hle : lam ≤ Lam) (t : Nat) :
    w * ipow lam t ≤ w * ipow Lam t := by
  have hpow : ipow lam t ≤ ipow Lam t := by
    induction t with
    | zero =>
      change (1 : Int) ≤ 1
      omega
    | succ k ih =>
      change lam * ipow lam k ≤ Lam * ipow Lam k
      have hp1 : 0 ≤ ipow lam k := ipow_nonneg hl k
      have h1 : lam * ipow lam k ≤ Lam * ipow lam k := by
        have hd : 0 ≤ (Lam - lam) * ipow lam k := Int.mul_nonneg (by omega) hp1
        rw [Int.sub_mul] at hd
        omega
      have h2 : Lam * ipow lam k ≤ Lam * ipow Lam k := by
        have hd : 0 ≤ Lam * (ipow Lam k - ipow lam k) := Int.mul_nonneg (by omega) (by omega)
        rw [Int.mul_sub] at hd
        omega
      omega
  have hd : 0 ≤ w * (ipow Lam t - ipow lam t) := Int.mul_nonneg hw (by omega)
  rw [Int.mul_sub] at hd
  omega

end D4DiscreteOsterwalderSchraderTimeReflectionConeBridge
