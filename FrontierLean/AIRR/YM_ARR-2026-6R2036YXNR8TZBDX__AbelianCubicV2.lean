namespace GradientFlow

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hm : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    rwa [Int.neg_mul_neg] at hm

private theorem cube_mono {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) :
    a * a * a ≤ b * b * b := by
  have hb : 0 ≤ b := by omega
  have h2 : a * a ≤ b * b := Int.mul_le_mul hab hab ha hb
  exact Int.mul_le_mul h2 hab ha (Int.mul_nonneg hb hb)

private theorem pair_cube_sos (a b : Int) (hab : 0 ≤ a + b) :
    0 ≤ (a + b) * ((a - b) * (a - b)) :=
  Int.mul_nonneg hab (sq_nonneg (a - b))

private theorem sq_sub_id (x y : Int) :
    (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x, Int.two_mul]
  omega

private theorem mul_sub_sq_id (x y : Int) :
    (x + y) * ((x - y) * (x - y)) =
    x * x * x - x * x * y - x * y * y + y * y * y := by
  rw [sq_sub_id x y, Int.add_mul, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub]
  have h1 : x * (2 * (x * y)) = 2 * (x * x * y) := by
    calc x * (2 * (x * y)) = (2 * x) * (x * y) := by rw [← Int.mul_assoc, Int.mul_comm x 2]
      _ = 2 * (x * x * y) := by rw [Int.mul_assoc 2 x (x * y), ← Int.mul_assoc x x y]
  have h2 : y * (2 * (x * y)) = 2 * (x * y * y) := by
    calc y * (2 * (x * y)) = (2 * y) * (x * y) := by rw [← Int.mul_assoc, Int.mul_comm y 2]
      _ = 2 * (y * (x * y)) := Int.mul_assoc 2 y (x * y)
      _ = 2 * (x * y * y) := by rw [← Int.mul_assoc y x y, Int.mul_comm y x]
  have h3 : x * (y * y) = x * y * y := (Int.mul_assoc x y y).symm
  have h4 : y * (x * x) = x * x * y := Int.mul_comm y (x * x)
  have h5 : x * (x * x) = x * x * x := (Int.mul_assoc x x x).symm
  have h6 : y * (y * y) = y * y * y := (Int.mul_assoc y y y).symm
  omega

private theorem jensen_cube3_identity (a b c : Int) :
    9 * (a * a * a + b * b * b + c * c * c) - (a + b + c) * (a + b + c) * (a + b + c) =
    3 * ((a + b) * ((a - b) * (a - b)) + (b + c) * ((b - c) * (b - c)) + (c + a) * ((c - a) * (c - a))) +
    (a + b + c) * ((a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a)) := by
  have p1 := mul_sub_sq_id a b
  have p2 := mul_sub_sq_id b c
  have p3 := mul_sub_sq_id c a
  have e_ab := sq_sub_id a b
  have e_bc := sq_sub_id b c
  have e_ca := sq_sub_id c a
  have s2 : (a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a) =
            2 * (a * a + b * b + c * c) - 2 * (a * b + b * c + c * a) := by omega
  have hm : ∀ s t : Int, s * (2 * t) = 2 * (s * t) := by
    intro s t
    calc s * (2 * t) = (2 * s) * t := by rw [← Int.mul_assoc, Int.mul_comm s 2]
      _ = 2 * (s * t) := Int.mul_assoc 2 s t
  have expand_s3 : (a + b + c) * ((a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a)) =
      2 * (a * a * a + b * b * b + c * c * c) - 6 * (a * b * c) := by
    rw [s2, Int.mul_sub, hm, hm]
    have hdist1 : (a + b + c) * (a * a + b * b + c * c) =
        a * a * a + b * b * b + c * c * c +
        a * a * b + a * b * b + b * b * c + b * c * c + c * c * a + c * a * a := by
      rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
      have c1 : a * (a * a) = a * a * a := (Int.mul_assoc a a a).symm
      have c2 : b * (b * b) = b * b * b := (Int.mul_assoc b b b).symm
      have c3 : c * (c * c) = c * c * c := (Int.mul_assoc c c c).symm
      have c4 : a * (b * b) = a * b * b := (Int.mul_assoc a b b).symm
      have c5 : b * (a * a) = a * a * b := Int.mul_comm b (a * a)
      have c6 : b * (c * c) = b * c * c := (Int.mul_assoc b c c).symm
      have c7 : c * (b * b) = b * b * c := Int.mul_comm c (b * b)
      have c8 : c * (a * a) = c * a * a := (Int.mul_assoc c a a).symm
      have c9 : a * (c * c) = c * c * a := Int.mul_comm a (c * c)
      omega
    have hdist2 : (a + b + c) * (a * b + b * c + c * a) =
        a * a * b + a * b * b + b * b * c + b * c * c + c * c * a + c * a * a + 3 * (a * b * c) := by
      rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
      have d1 : a * (a * b) = a * a * b := (Int.mul_assoc a a b).symm
      have d2 : a * (b * c) = a * b * c := (Int.mul_assoc a b c).symm
      have d3 : a * (c * a) = c * a * a := Int.mul_comm a (c * a)
      have d4 : b * (a * b) = a * b * b := Int.mul_comm b (a * b)
      have d5 : b * (b * c) = b * b * c := (Int.mul_assoc b b c).symm
      have d6 : b * (c * a) = a * b * c := by
        calc b * (c * a) = b * (a * c) := by rw [Int.mul_comm c a]
          _ = a * b * c := by rw [← Int.mul_assoc b a c, Int.mul_comm b a]
      have d7 : c * (a * b) = a * b * c := Int.mul_comm c (a * b)
      have d8 : c * (b * c) = b * c * c := Int.mul_comm c (b * c)
      have d9 : c * (c * a) = c * c * a := (Int.mul_assoc c c a).symm
      omega
    omega
  have expand_cube : (a + b + c) * (a + b + c) * (a + b + c) =
      a * a * a + b * b * b + c * c * c +
      3 * (a * a * b + a * b * b + b * b * c + b * c * c + c * c * a + c * a * a) +
      6 * (a * b * c) := by
    have hsq : (a + b + c) * (a + b + c) =
        a * a + b * b + c * c + 2 * (a * b + b * c + c * a) := by
      rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
      have c1 := Int.mul_comm b a; have c2 := Int.mul_comm c b; have c3 := Int.mul_comm a c
      omega
    rw [hsq, Int.add_mul]
    have h1 : (a * a + b * b + c * c) * (a + b + c) =
        a * a * a + b * b * b + c * c * c +
        a * a * b + a * b * b + b * b * c + b * c * c + c * c * a + c * a * a := by
      rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
      have k1 : b * b * a = a * b * b := by rw [Int.mul_comm (b * b) a, ← Int.mul_assoc]
      have k2 : c * c * b = b * c * c := by rw [Int.mul_comm (c * c) b, ← Int.mul_assoc]
      have k3 : a * a * c = c * a * a := by rw [Int.mul_comm (a * a) c, ← Int.mul_assoc]
      omega
    have h2 : 2 * (a * b + b * c + c * a) * (a + b + c) =
        2 * (a * a * b + a * b * b + b * b * c + b * c * c + c * c * a + c * a * a + 3 * (a * b * c)) := by
      rw [Int.mul_assoc]
      have hd : (a * b + b * c + c * a) * (a + b + c) =
          a * a * b + a * b * b + b * b * c + b * c * c + c * c * a + c * a * a + 3 * (a * b * c) := by
        rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
        have m1 : a * b * a = a * a * b := by rw [Int.mul_comm (a * b) a, ← Int.mul_assoc]
        have m2 : b * c * a = a * b * c := by rw [Int.mul_comm (b * c) a, ← Int.mul_assoc]
        have m3 : b * c * b = b * b * c := by rw [Int.mul_comm (b * c) b, ← Int.mul_assoc]
        have m4 : c * a * b = a * b * c := by
          calc c * a * b = (a * c) * b := by rw [Int.mul_comm c a]
            _ = a * (b * c) := by rw [Int.mul_assoc, Int.mul_comm c b]
            _ = a * b * c := (Int.mul_assoc a b c).symm
        have m5 : c * a * c = c * c * a := by rw [Int.mul_comm (c * a) c, ← Int.mul_assoc]
        omega
      rw [hd]
    omega
  omega

theorem jensen_cube3_nonneg (a b c : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b + c) * (a + b + c) * (a + b + c) ≤ 9 * (a * a * a + b * b * b + c * c * c) := by
  have hid := jensen_cube3_identity a b c
  have h1 := pair_cube_sos a b (by omega)
  have h2 := pair_cube_sos b c (by omega)
  have h3 := pair_cube_sos c a (by omega)
  have h4 : 0 ≤ (a + b + c) * ((a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a)) :=
    Int.mul_nonneg (by omega) (by have := sq_nonneg (a - b); have := sq_nonneg (b - c); have := sq_nonneg (c - a); omega)
  omega

private theorem cube2_gap_identity (c d : Int) :
    4 * (c * c * c + d * d * d) - (c + d) * (c + d) * (c + d) =
    3 * ((c + d) * ((c - d) * (c - d))) := by
  have h1 := mul_sub_sq_id c d
  have h2 : (c + d) * (c + d) * (c + d) =
      c * c * c + 3 * (c * c * d) + 3 * (c * d * d) + d * d * d := by
    have hp : (c + d) * (c + d) = c * c + 2 * (c * d) + d * d := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm d c, Int.two_mul]; omega
    rw [hp, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
    have b1 : 2 * (c * d) * c = 2 * (c * c * d) := by
      rw [Int.mul_assoc, Int.mul_comm (c * d) c, ← Int.mul_assoc c c d]
    have b2 : 2 * (c * d) * d = 2 * (c * d * d) := Int.mul_assoc 2 (c * d) d
    have b3 : d * d * c = c * d * d := by rw [Int.mul_comm (d * d) c, ← Int.mul_assoc]
    omega
  omega

private theorem peak_cubic_bound (M t : Int) (_hM : 0 ≤ M) (ht0 : 0 ≤ t) (htM : t ≤ M) :
    (M + t) * ((M - t) * (M - t)) ≤ M * M * M := by
  have hid : (M + t) * ((M - t) * (M - t)) + t * (M * M + t * (M - t)) = M * M * M := by
    have h1 := mul_sub_sq_id M t
    rw [Int.mul_add t (M * M) (t * (M - t)), Int.mul_sub t M t, Int.mul_sub t (t * M) (t * t)]
    have c5 : t * (M * M) = M * M * t := Int.mul_comm t (M * M)
    have c6 : t * (t * M) = M * t * t := by rw [Int.mul_comm t (t * M), Int.mul_comm t M]
    have c7 : t * (t * t) = t * t * t := (Int.mul_assoc t t t).symm
    omega
  have hrem : 0 ≤ t * (M * M + t * (M - t)) :=
    Int.mul_nonneg ht0 (by have := sq_nonneg M; have := Int.mul_nonneg ht0 (by omega : 0 ≤ M - t); omega)
  omega

theorem two_pos_two_neg_cube_bound (a b c d M : Int)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hd0 : 0 ≤ d)
    (hcM : c ≤ M) (hdM : d ≤ M) (hsum : a + b = c + d) :
    4 * (c * c * c + d * d * d - a * a * a - b * b * b) ≤ 3 * (M * M * M) := by
  have hM : 0 ≤ M := by omega
  have hab : (a + b) * (a + b) * (a + b) ≤ 4 * (a * a * a + b * b * b) := by
    have hg := cube2_gap_identity a b; have hp := pair_cube_sos a b (by omega); omega
  have hcd := cube2_gap_identity c d
  rw [hsum] at hab
  have hgap : 4 * (c * c * c + d * d * d - a * a * a - b * b * b) ≤
      3 * ((c + d) * ((c - d) * (c - d))) := by omega
  have hmain : (c + d) * ((c - d) * (c - d)) ≤ M * M * M := by
    by_cases hs : c + d ≤ M
    · have hdiff : (c - d) * (c - d) ≤ M * M := by
        by_cases hcd_le : d ≤ c
        · exact Int.mul_le_mul (by omega) (by omega) (by omega) hM
        · have hsq : (c - d) * (c - d) = (d - c) * (d - c) := by
            have hn : c - d = -(d - c) := by omega
            rw [hn, Int.neg_mul_neg]
          rw [hsq]; exact Int.mul_le_mul (by omega) (by omega) (by omega) hM
      have := Int.mul_le_mul hs hdiff (sq_nonneg (c - d)) hM; rw [← Int.mul_assoc M M M] at this; exact this
    · have hdiff : (c - d) * (c - d) ≤ (2 * M - (c + d)) * (2 * M - (c + d)) := by
        by_cases hcd_le : d ≤ c
        · exact Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
        · have hsq : (c - d) * (c - d) = (d - c) * (d - c) := by
            have hn : c - d = -(d - c) := by omega
            rw [hn, Int.neg_mul_neg]
          rw [hsq]; exact Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      have hmul := Int.mul_le_mul_of_nonneg_left hdiff (by omega : 0 ≤ c + d)
      have hpk := peak_cubic_bound M (c + d - M) hM (by omega) (by omega)
      have heq1 : M + (c + d - M) = c + d := by omega
      have heq2 : M - (c + d - M) = 2 * M - (c + d) := by omega
      rw [heq1, heq2] at hpk
      omega
  omega

private theorem sum_cubes_le_cube_sum2 (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * x * x + y * y * y ≤ (x + y) * (x + y) * (x + y) := by
  have hcube : (x + y) * (x + y) * (x + y) =
      x * x * x + 3 * (x * x * y) + 3 * (x * y * y) + y * y * y := by
    have hsq : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x, Int.two_mul]; omega
    rw [hsq, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
    have b1 : 2 * (x * y) * x = 2 * (x * x * y) := by
      rw [Int.mul_assoc, Int.mul_comm (x * y) x, ← Int.mul_assoc x x y]
    have b2 : 2 * (x * y) * y = 2 * (x * y * y) := Int.mul_assoc 2 (x * y) y
    have b3 : y * y * x = x * y * y := by rw [Int.mul_comm (y * y) x, ← Int.mul_assoc]
    omega
  have q1 := Int.mul_nonneg (Int.mul_nonneg hx hx) hy
  have q2 := Int.mul_nonneg (Int.mul_nonneg hx hy) hy
  omega

theorem abelian_cubic_extremal_ordered (u1 u2 u3 u4 M : Int)
    (hM : 0 ≤ M)
    (hord1 : u2 ≤ u1) (hord2 : u3 ≤ u2) (hord3 : u4 ≤ u3)
    (_hu1 : u1 ≤ M) (hu4 : -M ≤ u4)
    (hsum : u1 + u2 + u3 + u4 = 0) :
    -9 * (u1 * u1 * u1 + u2 * u2 * u2 + u3 * u3 * u3 + u4 * u4 * u4) ≤ 8 * (M * M * M) := by
  have hM3 : 0 ≤ M * M * M := Int.mul_nonneg (Int.mul_nonneg hM hM) hM
  by_cases h3 : 0 ≤ u3
  · have hj := jensen_cube3_nonneg u1 u2 u3 (by omega) (by omega) h3
    have hu4eq : -u4 = u1 + u2 + u3 := by omega
    have hneg : u4 * u4 * u4 = -((-u4) * (-u4) * (-u4)) := by
      have h1 : (-u4) * (-u4) = u4 * u4 := Int.neg_mul_neg u4 u4
      have h2 : (-u4) * (-u4) * (-u4) = (u4 * u4) * (-u4) := by rw [h1]
      rw [h2, Int.mul_neg]; omega
    have hcube := cube_mono (by omega : 0 ≤ -u4) (by omega : -u4 ≤ M)
    rw [hu4eq] at hneg hcube
    omega
  · by_cases h2 : 0 ≤ u2
    · have h22 := two_pos_two_neg_cube_bound u1 u2 (-u3) (-u4) M
        (by omega) h2 (by omega) (by omega) (by omega) (by omega) (by omega)
      have hn3 : (-u3) * (-u3) * (-u3) = -(u3 * u3 * u3) := by rw [Int.neg_mul_neg, Int.mul_neg]
      have hn4 : (-u4) * (-u4) * (-u4) = -(u4 * u4 * u4) := by rw [Int.neg_mul_neg, Int.mul_neg]
      rw [hn3, hn4] at h22
      omega
    · have h12 := sum_cubes_le_cube_sum2 (-u2) (-u3) (by omega) (by omega)
      have h123 := sum_cubes_le_cube_sum2 ((-u2) + (-u3)) (-u4) (by omega) (by omega)
      have h1eq : u1 = (-u2) + (-u3) + (-u4) := by omega
      have hn2 : (-u2) * (-u2) * (-u2) = -(u2 * u2 * u2) := by rw [Int.neg_mul_neg, Int.mul_neg]
      have hn3 : (-u3) * (-u3) * (-u3) = -(u3 * u3 * u3) := by rw [Int.neg_mul_neg, Int.mul_neg]
      have hn4 : (-u4) * (-u4) * (-u4) = -(u4 * u4 * u4) := by rw [Int.neg_mul_neg, Int.mul_neg]
      rw [hn2, hn3] at h12; rw [hn4] at h123
      rw [← h1eq] at h123
      omega

theorem suN_largeN_universal_bound (N r : Int) (hN : 0 ≤ N) :
    4 * (r + 1) * ((N - 1 - r) * (N - 1 - r) - (r + 1) * (r + 1)) ≤
    N * ((N - 1 - r) * (N - 1 - r)) := by
  have hid : ∀ a b : Int,
      (a + b) * (b * b) - 4 * a * (b * b - a * a) =
      ((b - 2 * a) * (b - 2 * a)) * (a + b) := by
    intro a b
    have hsq : (b - 2 * a) * (b - 2 * a) = b * b - 4 * (a * b) + 4 * (a * a) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have c1 : b * (2 * a) = 2 * (a * b) := by rw [Int.mul_comm b (2 * a), Int.mul_assoc]
      have c2 : (2 * a) * b = 2 * (a * b) := Int.mul_assoc 2 a b
      have c3 : (2 * a) * (2 * a) = 4 * (a * a) := by
        calc (2 * a) * (2 * a) = 2 * (a * (2 * a)) := Int.mul_assoc 2 a (2 * a)
          _ = 2 * ((2 * a) * a) := by rw [Int.mul_comm a (2 * a)]
          _ = 2 * (2 * (a * a)) := by rw [Int.mul_assoc 2 a a]
          _ = 4 * (a * a) := by rw [← Int.mul_assoc 2 2 (a * a)]; rfl
      omega
    rw [hsq, Int.add_mul a b (b * b), Int.mul_sub (4 * a) (b * b) (a * a),
        Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add]
    have d1 : (b * b) * a = a * (b * b) := Int.mul_comm (b * b) a
    have d2 : 4 * (a * b) * a = 4 * (a * a * b) := by
      rw [Int.mul_assoc, Int.mul_comm (a * b) a, ← Int.mul_assoc a a b]
    have d3 : 4 * (a * b) * b = 4 * (a * (b * b)) := by rw [Int.mul_assoc 4 (a * b) b, Int.mul_assoc a b b]
    have d4 : 4 * (a * a) * a = 4 * a * (a * a) := by
      rw [Int.mul_assoc 4 (a * a) a, Int.mul_assoc a a a, ← Int.mul_assoc 4 a (a * a)]
    have d5 : 4 * (a * a) * b = 4 * (a * a * b) := Int.mul_assoc 4 (a * a) b
    have d6 : 4 * a * (b * b) = 4 * (a * (b * b)) := Int.mul_assoc 4 a (b * b)
    have d7 : b * (b * b) = b * b * b := (Int.mul_assoc b b b).symm
    omega
  have hspec := hid (r + 1) (N - 1 - r)
  have hsum : (r + 1) + (N - 1 - r) = N := by omega
  rw [hsum] at hspec
  have hnn : 0 ≤ ((N - 1 - r - 2 * (r + 1)) * (N - 1 - r - 2 * (r + 1))) * N :=
    Int.mul_nonneg (sq_nonneg _) (by omega)
  omega

end GradientFlow
