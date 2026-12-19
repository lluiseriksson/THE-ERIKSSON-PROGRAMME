import Init

/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-0E15ZQS6KF9HK9BJ/
  Paper: The perimeter transition for balanced grid partitions
  Source: papers/2026/12/0E/ARR-2026-0E15ZQS6KF9HK9BJ/src/lean/Perimeter.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/- Algebraic and combinatorial steps for the square grid perimeter problem. -/
namespace Perimeter

structure Step where
  dx : Int
  dy : Int

abbrev Path := List Step

def x : Path → Int
  | [] => 0
  | s :: w => s.dx + x w

def y : Path → Int
  | [] => 0
  | s :: w => s.dy + y w

/-- Line integral of horizontal position against vertical displacement,
starting at the origin. On axis parallel paths this is the exact area term. -/
def area : Path → Int
  | [] => 0
  | s :: w => area w + s.dx * y w

def mirror (w : Path) : Path := w.map fun s => ⟨-s.dx,s.dy⟩

theorem x_join (u v : Path) : x (u ++ v) = x u + x v := by
  induction u with
  | nil => simp [x]
  | cons s u ih => simp only [List.cons_append,x,ih,Int.add_assoc]

theorem y_join (u v : Path) : y (u ++ v) = y u + y v := by
  induction u with
  | nil => simp [y]
  | cons s u ih => simp only [List.cons_append,y,ih,Int.add_assoc]

theorem area_join (u v : Path) :
    area (u ++ v) = area u + area v + x u * y v := by
  induction u with
  | nil => simp [x,area]
  | cons s u ih =>
    simp only [List.cons_append,area,x,ih,y_join]
    rw [Int.mul_add,Int.add_mul]
    omega

theorem x_mirror (u : Path) : x (mirror u) = -x u := by
  induction u with
  | nil => simp [mirror,x]
  | cons s u ih =>
    change -s.dx + x (mirror u) = -(s.dx + x u)
    omega

theorem y_mirror (u : Path) : y (mirror u) = y u := by
  induction u with
  | nil => rfl
  | cons s u ih =>
    change s.dy + y (mirror u) = s.dy + y u
    rw [ih]

theorem area_mirror (u : Path) : area (mirror u) = -area u := by
  induction u with
  | nil => simp [mirror,area]
  | cons s u ih =>
    change area (mirror u) + -s.dx * y (mirror u) = -(area u + s.dx * y u)
    rw [ih,y_mirror,Int.neg_mul]
    omega

structure Data where
  d : Int
  h : Int
  a : Int

def data (w : Path) : Data := ⟨x w, y w, area w⟩

theorem pair_formula {u v : Path} {d h a : Int}
    (hu : data u = ⟨d,h,a⟩) (hv : data v = ⟨d,h,a⟩) :
    data (u ++ mirror v) = ⟨0,h+h,d*h⟩ := by
  simp only [data, Data.mk.injEq] at hu hv
  simp only [data, x_join, y_join, area_join, x_mirror, y_mirror, area_mirror,
    hu.1,hv.1,hu.2.1,hv.2.1,hu.2.2,hv.2.2]
  simp only [Data.mk.injEq]
  refine ⟨?_,True.intro,?_⟩ <;> omega

theorem paired_crossings {u v : Path} {h a : Int}
    (hu : data u = ⟨0,h,a⟩) (hv : data v = ⟨0,h,a⟩) :
    data (u ++ mirror v) = ⟨0,h+h,0⟩ := by
  simpa using pair_formula hu hv

def four (u v w z : Path) := (u ++ mirror v) ++ mirror (w ++ mirror z)

theorem balanced_bridges {u v w z : Path} {d h a : Int}
    (hu : data u = ⟨d,h,a⟩) (hv : data v = ⟨d,h,a⟩)
    (hw : data w = ⟨d,h,a⟩) (hz : data z = ⟨d,h,a⟩) :
    data (four u v w z) = ⟨0,h+h+(h+h),0⟩ := by
  exact paired_crossings (pair_formula hu hv) (pair_formula hw hz)

theorem four_length (u v w z : Path) :
    (four u v w z).length = u.length + v.length + (w.length + z.length) := by
  simp [four,mirror,Nat.add_assoc]

theorem stack_balanced (ws : List Path)
    (h : ∀ w ∈ ws, x w = 0 ∧ area w = 0) :
    x ws.flatten = 0 ∧ area ws.flatten = 0 := by
  induction ws with
  | nil => simp [area,x]
  | cons w ws ih =>
    have hw := h w (by simp)
    have hr := ih fun v hv => h v (by simp [hv])
    simp [x_join,area_join,hw,hr]

/- Weighted pairing after clearing denominators. -/
def squares : List Int → Int
  | [] => 0
  | a :: xs => a*a + squares xs

theorem square_nonnegative (a : Int) : 0 ≤ a*a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem deviations (xs : List Int) (a : Int) :
    0 ≤ (xs.length : Int)*a*a + squares xs - 2*a*xs.sum := by
  induction xs with
  | nil =>
    simp only [squares,List.length_nil,List.sum_nil,Int.natCast_zero,Int.zero_mul,Int.mul_zero]
    exact Int.le_refl 0
  | cons b ys ih =>
    have hb := square_nonnegative (a-b)
    simp only [List.length_cons, Int.natCast_add, Int.cast_ofNat_Int, squares, List.sum_cons]
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.add_mul, Int.one_mul,
      Int.mul_assoc] at hb ih ⊢
    rw [Int.mul_comm b a] at hb
    omega

theorem pairing_mass (xs : List Int) :
    xs.sum * xs.sum ≤ (xs.length : Int) * squares xs := by
  induction xs with
  | nil =>
    simp only [squares,List.length_nil,List.sum_nil,Int.natCast_zero,Int.mul_zero]
    exact Int.le_refl 0
  | cons a ys ih =>
    have hd := deviations ys a
    simp only [List.length_cons, Int.natCast_add, Int.cast_ofNat_Int, squares, List.sum_cons]
    simp only [Int.mul_add,Int.add_mul,Int.one_mul,Int.mul_assoc] at hd ih ⊢
    rw [Int.mul_comm ys.sum a]
    omega

/- Column and row projections. Each support index has at least two
boundary hits. At most two hits per incident strand need be retained. -/
theorem clipped_hits (external : Nat) (hits : List Nat)
    (h : 2 ≤ external + hits.sum) :
    2 ≤ external + (hits.map (fun x => min 2 x)).sum := by
  induction hits generalizing external with
  | nil => exact h
  | cons a xs ih =>
    simp only [List.sum_cons] at h
    simp only [List.map_cons,List.sum_cons]
    have := ih (external+a) (by omega)
    omega

structure District where
  width : Nat
  height : Nat
  outside : Nat
  incident : Nat

def Fits (r : Nat) (d : District) : Prop :=
  r*r ≤ d.width*d.height ∧
  2*(d.width + d.height) ≤ d.outside + 2*d.incident

theorem box_bound (w h r : Nat) (hw : r*r ≤ w*h) : 2*r ≤ w+h := by
  have hh : (r : Int)*r ≤ (w : Int)*h := by
    rw [← Int.natCast_mul,← Int.natCast_mul]
    omega
  have hs := square_nonnegative ((w : Int)-h)
  have he : (2*(r : Int))*(2*r) ≤ ((w : Int)+h)*(w+h) := by
    simp only [Int.sub_mul,Int.mul_sub,Int.add_mul,Int.mul_add,Int.mul_assoc] at hs ⊢
    rw [Int.mul_comm (h : Int) (w : Int)] at hs ⊢
    rw [Int.mul_left_comm (r : Int) 2 (r : Int)]
    omega
  apply Decidable.byContradiction
  intro ht
  have hg := Nat.mul_self_lt_mul_self (Nat.lt_of_not_ge ht)
  have hg' : (((w+h)*(w+h) : Nat) : Int) < (((2*r)*(2*r) : Nat) : Int) := by omega
  simp only [Int.natCast_mul,Int.natCast_add,Int.cast_ofNat_Int] at hg'
  omega

theorem projection_sum (r : Nat) (ds : List District)
    (fit : ∀ d ∈ ds, Fits r d) :
    4*(ds.length*r) ≤ (ds.map District.outside).sum + 2*(ds.map District.incident).sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hd := fit d (by simp)
    have hw := box_bound d.width d.height r hd.1
    have hc := hd.2
    have hp := ih (fun q hq => fit q (by simp [hq]))
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul,List.map_cons,List.sum_cons]
    omega

structure Strand where
  steps : Nat
  span : Nat

def fast (m : Nat) (s : Strand) := if s.steps ≤ 8*m*s.span then s.steps else 0

def lengthSum (ss : List Strand) := (ss.map Strand.steps).sum
def spanSum (ss : List Strand) := (ss.map Strand.span).sum
def fastSum (m : Nat) (ss : List Strand) := (ss.map (fast m)).sum

theorem span_charge (m : Nat) (ss : List Strand)
    (valid : ∀ s ∈ ss, s.span ≤ s.steps) :
    8*m*spanSum ss ≤ lengthSum ss + 8*m*fastSum m ss := by
  induction ss with
  | nil => simp [spanSum,lengthSum,fastSum]
  | cons s ss ih =>
    have h := ih (fun q hq => valid q (by simp [hq]))
    have hq := Nat.mul_le_mul_left (8*m) (valid s (by simp))
    unfold spanSum lengthSum fastSum at *
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    unfold fast at h ⊢
    split <;> omega

/-- A compact plan must pay a macroscopic fast length. The two incidence
assumptions encode the translation from a planar cut to the lists. -/
theorem fast_length (n r m : Nat) (ds : List District) (ss : List Strand)
    (fit : ∀ d ∈ ds, Fits r d)
    (outer : (ds.map District.outside).sum = 4*n)
    (sides : (ds.map District.incident).sum = 2*spanSum ss)
    (valid : ∀ s ∈ ss, s.span ≤ s.steps)
    (size : 4*n ≤ 3*(ds.length*r))
    (hm : 0 < m)
    (compact : lengthSum ss ≤ m*(ds.length*r)) :
    ds.length*r ≤ 8*fastSum m ss := by
  have hp := projection_sum r ds fit
  have hs : ds.length*r ≤ 4*spanSum ss := by omega
  have hc := span_charge m ss valid
  have h := Nat.mul_le_mul_left m hs
  rw [Nat.mul_left_comm m 4] at h
  rw [Nat.mul_assoc 8 m, Nat.mul_assoc 8 m] at hc
  apply Nat.le_of_mul_le_mul_left _ hm
  rw [Nat.mul_left_comm m 8]
  omega

/-- Degree accounting after splitting closed chains. b counts vertices
of degree at least three, l the boundary ends, c isolated cycles. -/
theorem strand_budget (b l c ends raw k : Nat)
    (excess : b+l+2*c ≤ 2*k)
    (sumdeg : 2*raw ≤ 4*b+l)
    (splitCount : ends ≤ 2*raw + 2*c) : ends ≤ 8*k := by omega

/-- Three adjoining rectangles. The two independent deficits determine
all three splits, with a free offset in the first rectangle. -/
def shares (u v w a b c : Int) := (a+w-c, u-a+b, v-b+c)

theorem triple_balance (u v w p q r a : Int) (total : p+q+r = u+v+w) :
    shares u v w a (q-u+a) (r-v+(q-u+a)) = (p,q,r) := by
  simp only [shares, Prod.mk.injEq]
  exact ⟨by omega,by omega,by omega⟩

theorem correction_bound (u v q r a t d : Int)
    (hq : -d ≤ q-u ∧ q-u ≤ d) (hr : -d ≤ r-v ∧ r-v ≤ d)
    (ha : -d ≤ a-t ∧ a-t ≤ d) :
    let b := q-u+a;
    let c := r-v+b;
    -2*d ≤ b-t ∧ b-t ≤ 2*d ∧ -3*d ≤ c-t ∧ c-t ≤ 3*d := by
  dsimp
  exact ⟨by omega,by omega,by omega,by omega⟩

/-- Every residual from zero through b times the capacity is a sum
of exactly b bounded nonnegative increments. -/
theorem fill_rows (b cap z : Nat) (hz : z ≤ b*cap) :
    ∃ xs : List Nat, xs.length = b ∧ xs.sum = z ∧ ∀ x ∈ xs, x ≤ cap := by
  induction b generalizing z with
  | zero =>
    simp at hz
    exact ⟨[],by simp [hz]⟩
  | succ b ih =>
    rw [Nat.succ_mul] at hz
    obtain ⟨xs,hl,hs,hb⟩ := ih (z-cap) (by omega)
    refine ⟨min z cap :: xs, by simp [hl], ?_, ?_⟩
    · rw [List.sum_cons,hs]
      omega
    · intro x hx
      rcases List.mem_cons.mp hx with he|he
      · omega
      · exact hb x he

/-- Visited vertices after the first step, in absolute coordinates. -/
abbrev Point := Int × Int

def move (a : Point) (s : Step) : Point := (a.1+s.dx,a.2+s.dy)

def visits (a : Point) : Path → List Point
  | [] => []
  | s :: w => move a s :: visits (move a s) w

def finish (a : Point) (w : Path) : Point := (a.1+x w,a.2+y w)

theorem visits_join (a : Point) (u v : Path) :
    visits a (u ++ v) = visits a u ++ visits (finish a u) v := by
  induction u generalizing a with
  | nil => simp [visits,finish,x,y]
  | cons s u ih =>
    simp only [List.cons_append,visits,ih,finish,move,x,y,Int.add_assoc]

/-- Every new vertex lies above the start and at most at the final
height. These conditions also exclude any return to the start. -/
def Bridge (w : Path) : Prop :=
  0 < y w ∧ ∀ a : Point, (visits a w).Nodup ∧
    ∀ p ∈ visits a w, a.2 < p.2 ∧ p.2 ≤ a.2 + y w

theorem bridge_join {u v : Path} (hu : Bridge u) (hv : Bridge v) :
    Bridge (u ++ v) := by
  rw [Bridge,y_join]
  refine ⟨Int.add_pos hu.1 hv.1, ?_⟩
  intro a
  rw [visits_join]
  obtain ⟨nu,bu⟩ := hu.2 a
  obtain ⟨nv,bv⟩ := hv.2 (finish a u)
  constructor
  · apply List.nodup_append.mpr
    refine ⟨nu,nv,?_⟩
    intro p hp q hq he
    subst q
    have := (bu p hp).2
    have hb := (bv p hq).1
    unfold finish at hb
    omega
  · intro p hp
    rcases List.mem_append.mp hp with h|h
    · have := bu p h
      have := hv.1
      constructor <;> omega
    · have hb := bv p h
      have := hu.1
      unfold finish at hb
      constructor <;> omega

def flip (p : Point) : Point := (-p.1,p.2)

theorem visits_mirror (a : Point) (u : Path) :
    visits (flip a) (mirror u) = (visits a u).map flip := by
  induction u generalizing a with
  | nil => rfl
  | cons s u ih =>
    have e : move (flip a) ⟨-s.dx,s.dy⟩ = flip (move a s) := by
      simp only [move,flip,Prod.mk.injEq]
      rw [Int.neg_add]
      exact ⟨rfl,True.intro⟩
    change move (flip a) ⟨-s.dx,s.dy⟩ ::
        visits (move (flip a) ⟨-s.dx,s.dy⟩) (mirror u) =
      flip (move a s) :: (visits (move a s) u).map flip
    rw [e,ih]

theorem flip_injective (a b : Point) (h : flip a = flip b) : a = b := by
  simp only [flip,Prod.mk.injEq] at h
  exact Prod.ext (by omega) h.2

theorem bridge_mirror {u : Path} (hu : Bridge u) : Bridge (mirror u) := by
  rw [Bridge,y_mirror]
  refine ⟨hu.1, ?_⟩
  intro a
  have he : visits a (mirror u) = (visits (flip a) u).map flip := by
    simpa [flip] using visits_mirror (flip a) u
  rw [he]
  obtain ⟨hn,hb⟩ := hu.2 (flip a)
  constructor
  · unfold List.Nodup at *
    rw [List.pairwise_map]
    exact hn.imp (fun {a b} h heq => h (flip_injective a b heq))
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact hb q hq

theorem four_bridge {u v w z : Path} (hu : Bridge u) (hv : Bridge v)
    (hw : Bridge w) (hz : Bridge z) : Bridge (four u v w z) :=
  bridge_join (bridge_join hu (bridge_mirror hv))
    (bridge_mirror (bridge_join hw (bridge_mirror hz)))

theorem no_repeated_vertex {u : Path} (hu : Bridge u) (a : Point) :
    (a :: visits a u).Nodup := by
  obtain ⟨hn,hb⟩ := hu.2 a
  refine List.nodup_cons.mpr ⟨?_,hn⟩
  intro ha
  have := (hb a ha).1
  omega

/-- If neither direction consists entirely of mixed lines, the opposite
colour lies in the product of the mixed rows and mixed columns. -/
theorem mixed_lines (r n u v : Nat) (size : r ≤ n)
    (casesGeom : u = n ∨ v = n ∨ r*r ≤ u*v) : r ≤ u+v := by
  rcases casesGeom with h|h|h
  · omega
  · omega
  · have := box_bound u v r h
    omega

/-- Two incident sides per strand. The list records only the districts
under study. The strand list is their union, without multiplicities. -/
theorem selected_span (r : Nat) (lines : List (Nat × Nat)) (ss : List Strand)
    (mixed : ∀ p ∈ lines, r ≤ p.1 + p.2)
    (coverage : (lines.map (fun p => p.1+p.2)).sum ≤ 2*spanSum ss) :
    lines.length*r ≤ 2*spanSum ss := by
  apply Nat.le_trans _ coverage
  clear coverage
  induction lines with
  | nil => simp
  | cons p tail ih =>
    have := mixed p (by simp)
    have ht := ih (fun q hq => mixed q (by simp [hq]))
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul,List.map_cons,List.sum_cons]
    omega

theorem selected_fast (r m : Nat) (lines : List (Nat × Nat)) (ss : List Strand)
    (mixed : ∀ p ∈ lines, r ≤ p.1 + p.2)
    (coverage : (lines.map (fun p => p.1+p.2)).sum ≤ 2*spanSum ss)
    (valid : ∀ s ∈ ss, s.span ≤ s.steps)
    (hm : 0 < m)
    (short : lengthSum ss ≤ m*(lines.length*r)) :
    3*(lines.length*r) ≤ 8*fastSum m ss := by
  have hs := selected_span r lines ss mixed coverage
  have hc := span_charge m ss valid
  have h := Nat.mul_le_mul_left m hs
  rw [Nat.mul_left_comm m 2] at h
  rw [Nat.mul_assoc 8 m, Nat.mul_assoc 8 m] at hc
  apply Nat.le_of_mul_le_mul_left _ hm
  rw [Nat.mul_left_comm m 8,Nat.mul_left_comm m 3]
  omega

end Perimeter
