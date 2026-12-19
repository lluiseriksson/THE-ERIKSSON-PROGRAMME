import Init

/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-5G3B5WVYQD9FX9WB/
  Paper: Crowding and holes in Riesz polarization
  Source: papers/2026/12/5G/ARR-2026-5G3B5WVYQD9FX9WB/src/lean/Crowding.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

namespace Crowding

set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

/- A kernel checked integer enclosure for the finite example. -/
def scale : Nat := 100000000000000000000000000000000
def unit : Nat := 10000000000000000000000000000000000000000
def weight (up : Bool) (x y : Nat) : Nat :=
  let q := ((x-y)+(y-x))^2
  if q = 0 then unit else
    min unit ((unit * scale^2 + (if up then q-1 else 0)) / q)

def sites : List Nat := [
  10000000100000000000000029900469800000908,
  10000000200000000000000029900469800000908,
  0,
  100000000000000029900469800000908,
  200000000000000059800939600001816,
  10000009999985291847470446871478198484828,
  10000010100000000000000029900469800000908,
  10000010200014708152529612929461401516988,
  10000999999999997990199924119000254991357,
  10001000100000000000000029900469800000908,
  10001000200000002009800135681939345010459,
  10099999999999999999749000298048415719931,
  10100000100000000000000029900469800000908,
  10100000200000000000251059502891184281885]

structure Counts where
  z : Nat
  h : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  g : Nat
  i : Nat
  j : Nat
  k : Nat
  l : Nat
  m : Nat

def total (w : Counts) : Nat :=
  w.z + w.h + w.a + w.b + w.c + w.d + w.e + w.f + w.g + w.i + w.j + w.k + w.l + w.m

def value (up : Bool) (y : Nat) (w : Counts) : Nat :=
  weight up 10000000100000000000000029900469800000908 y * w.z +
  weight up 10000000200000000000000029900469800000908 y * w.h +
  weight up 0 y * w.a +
  weight up 100000000000000029900469800000908 y * w.b +
  weight up 200000000000000059800939600001816 y * w.c +
  weight up 10000009999985291847470446871478198484828 y * w.d +
  weight up 10000010100000000000000029900469800000908 y * w.e +
  weight up 10000010200014708152529612929461401516988 y * w.f +
  weight up 10000999999999997990199924119000254991357 y * w.g +
  weight up 10001000100000000000000029900469800000908 y * w.i +
  weight up 10001000200000002009800135681939345010459 y * w.j +
  weight up 10099999999999999999749000298048415719931 y * w.k +
  weight up 10100000100000000000000029900469800000908 y * w.l +
  weight up 10100000200000000000251059502891184281885 y * w.m

def passes (up : Bool) (w : Counts) : Prop :=
  ∀ y, y ∈ sites → unit ≤ value up y w

def reference : Counts := ⟨3, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0⟩

theorem reference_size : total reference = 7 := by decide

theorem reference_feasible : passes false reference := by
  intro y hy
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem row2 (w : Counts) (h : passes true w) :
    10000000000000000000000000000000000000000 ≤ 999999980000000299999991 * w.z +
      999999960000001199999963 * w.h +
      10000000000000000000000000000000000000000 * w.a +
      9999999999999994019906039999821082114283 * w.b +
      2499999999999998504976509999955270528571 * w.c +
      999998000005941617681049 * w.d +
      999997980003060295878796 * w.e +
      999997960000179574250629 * w.f +
      999800029996000901779459 * w.g +
      999800010001999600019998 * w.i +
      999799990007998898020596 * w.j +
      980296049406920890157537 * w.k +
      980296029995118219850018 * w.l +
      980296010583316126130683 * w.m := by
  exact h 0 (by simp [sites])

theorem row4 (w : Counts) (h : passes true w) :
    10000000000000000000000000000000000000000 ≤ 1000000020000000300000010 * w.z +
      1000000000000000000000006 * w.h +
      2499999999999998504976509999955270528571 * w.a +
      9999999999999994019906039999821082114283 * w.b +
      10000000000000000000000000000000000000000 * w.c +
      999998040005822818092789 * w.d +
      999998020002940296118815 * w.e +
      999998000000058374318975 * w.f +
      999800069984004500899707 * w.g +
      999800049990001999620077 * w.i +
      999800029996000098100556 * w.j +
      980296088230527960439770 * w.k +
      980296068818724136955815 * w.l +
      980296049406920890060090 * w.m := by
  exact h 200000000000000059800939600001816 (by simp [sites])

theorem row5 (w : Counts) (h : passes true w) :
    10000000000000000000000000000000000000000 ≤ 1020307082288100241870222329998535066 * w.z +
      1041235945096354696139657148005454403 * w.h +
      999998000005941617681049 * w.a +
      999998020005881917888107 * w.b +
      999998040005822818092789 * w.c +
      10000000000000000000000000000000000000000 * w.d +
      9997059018356086850914156982936960067108 * w.e +
      2499264754589021712728539245734240016777 * w.f +
      102030402029448159424161984085829 * w.g +
      102009792949550337525757096379559 * w.i +
      101989190113251587312518459449352 * w.j +
      10002000297097491879874672319 * w.k +
      10001980291126312421009022846 * w.l +
      10001960285215156727990222302 * w.m := by
  exact h 10000009999985291847470446871478198484828 (by simp [sites])

theorem row7 (w : Counts) (h : passes true w) :
    10000000000000000000000000000000000000000 ≤ 980293194295569651083642712706824367 * w.z +
      999997058375983963191985580789470514 * w.h +
      999997960000179574250629 * w.a +
      999997980000118674286014 * w.b +
      999998000000058374318975 * w.c +
      2499264754589021712728539245734240016777 * w.d +
      9997059018356086850914156982936960067108 * w.e +
      10000000000000000000000000000000000000000 * w.f +
      102071644996330225086807324783723 * w.g +
      102051023419825598349561996427655 * w.i +
      102030408091968157683360030141518 * w.j +
      10002040315104984612204848660 * w.k +
      10002020309013739244335629372 * w.l +
      10002000302982518122623965479 * w.m := by
  exact h 10000010200014708152529612929461401516988 (by simp [sites])

theorem row8 (w : Counts) (h : passes true w) :
    10000000000000000000000000000000000000000 ≤ 100020003000802130639286174623574 * w.z +
      100040012003603001485717582215453 * w.h +
      999800029996000901779459 * w.a +
      999800049990002401459541 * w.b +
      999800069984004500899707 * w.c +
      102030402029448159424161984085829 * w.d +
      102051020387646782395801258305908 * w.e +
      102071644996330225086807324783723 * w.f +
      10000000000000000000000000000000000000000 * w.g +
      9999999598039990961595161868577954873618 * w.i +
      2499999899509997740398790467144488718405 * w.j +
      10203040506070394888776309368 * w.k +
      10203019893898582839606988915 * w.l +
      10202999281789231759411262418 * w.m := by
  exact h 10000999999999997990199924119000254991357 (by simp [sites])

theorem row10 (w : Counts) (h : passes true w) :
    10000000000000000000000000000000000000000 ≤ 99980002999198210536738381931504 * w.z +
      99999999999598039978844917879938 * w.h +
      999799990007998898020596 * w.a +
      999800010001999198180558 * w.b +
      999800029996000098100556 * w.c +
      101989190113251587312518459449352 * w.d +
      102009795979891891022621370703359 * w.e +
      102030408091968157683360030141518 * w.f +
      2499999899509997740398790467144488718405 * w.g +
      9999999598039990961595161868577954873618 * w.i +
      10000000000000000000000000000000000000000 * w.j +
      10203081730602231333201161859 * w.k +
      10203061118305496586469184546 * w.l +
      10203040506071223313447953489 * w.m := by
  exact h 10001000200000002009800135681939345010459 (by simp [sites])

theorem row11 (w : Counts) (h : passes true w) :
    10000000000000000000000000000000000000000 ≤ 10000020000030000090206121103 * w.z +
      10000040000120000370207021723 * w.h +
      980296049406920890157537 * w.a +
      980296068818724137004539 * w.b +
      980296088230527960439770 * w.c +
      10002000297097491879874672319 * w.d +
      10002020306071217293871866297 * w.e +
      10002040315104984612204848660 * w.f +
      10203040506070394888776309368 * w.g +
      10203061118305082372878171040 * w.i +
      10203081730602231333201161859 * w.j +
      10000000000000000000000000000000000000000 * w.k +
      9999999999949794079515912191388474882029 * w.l +
      2499999999987448519878978047847118720508 * w.m := by
  exact h 10099999999999999999749000298048415719931 (by simp [sites])

theorem row13 (w : Counts) (h : passes true w) :
    10000000000000000000000000000000000000000 ≤ 9999980000029999909794280134 * w.z +
      9999999999999999949794079516 * w.h +
      980296010583316126130683 * w.a +
      980296029995118219801295 * w.b +
      980296049406920890060090 * w.c +
      10001960285215156727990222302 * w.d +
      10001980294068816713329875346 * w.e +
      10002000302982518122623965479 * w.f +
      10202999281789231759411262418 * w.g +
      10203019893898997050687624603 * w.i +
      10203040506071223313447953489 * w.j +
      2499999999987448519878978047847118720508 * w.k +
      9999999999949794079515912191388474882029 * w.l +
      10000000000000000000000000000000000000000 * w.m := by
  exact h 10100000200000000000251059502891184281885 (by simp [sites])

theorem pin0 (w : Counts) (n : total w = 7) (h : passes true w) :
    1 ≤ w.a + w.b + w.c ∧ (w.a + w.b + w.c = 1 → w.b = 1) := by
  have x := row2 w h
  have y := row4 w h
  unfold total at n
  constructor
  · omega
  · intro hs
    omega

theorem pin1 (w : Counts) (n : total w = 7) (h : passes true w) :
    1 ≤ w.d + w.e + w.f ∧ (w.d + w.e + w.f = 1 → w.e = 1) := by
  have x := row5 w h
  have y := row7 w h
  unfold total at n
  constructor
  · omega
  · intro hs
    omega

theorem pin2 (w : Counts) (n : total w = 7) (h : passes true w) :
    1 ≤ w.g + w.i + w.j ∧ (w.g + w.i + w.j = 1 → w.i = 1) := by
  have x := row8 w h
  have y := row10 w h
  unfold total at n
  constructor
  · omega
  · intro hs
    omega

theorem pin3 (w : Counts) (n : total w = 7) (h : passes true w) :
    1 ≤ w.k + w.l + w.m ∧ (w.k + w.l + w.m = 1 → w.l = 1) := by
  have x := row11 w h
  have y := row13 w h
  unfold total at n
  constructor
  · omega
  · intro hs
    omega

theorem unique_counts (w : Counts) (n : total w = 7) (h : passes true w) :
    w = reference := by
  have na := (pin0 w n h).1
  have nd := (pin1 w n h).1
  have ng := (pin2 w n h).1
  have nk := (pin3 w n h).1
  have hb := n
  unfold total at n
  have ne : w.a + w.b + w.c = 1 := by
    rcases Nat.eq_or_lt_of_le na with v | v
    · exact v.symm
    have t1 : 2 ≤ w.d + w.e + w.f := by
      rcases Nat.eq_or_lt_of_le nd with e | e
      · have d := (pin1 w hb h).2 e.symm
        have := row7 w h
        omega
      · exact e
    have t2 : 2 ≤ w.g + w.i + w.j := by
      rcases Nat.eq_or_lt_of_le ng with e | e
      · have g := (pin2 w hb h).2 e.symm
        have := row10 w h
        omega
      · exact e
    have t3 : 2 ≤ w.k + w.l + w.m := by
      rcases Nat.eq_or_lt_of_le nk with e | e
      · have k := (pin3 w hb h).2 e.symm
        have := row13 w h
        omega
      · exact e
    omega
  have hn := (pin0 w hb h).2 ne
  have ht := row2 w h
  have sd : w.d + w.e + w.f = 1 := by omega
  have sg : w.g + w.i + w.j = 1 := by omega
  have sk : w.k + w.l + w.m = 1 := by omega
  have hd := (pin1 w hb h).2 sd
  have hg := (pin2 w hb h).2 sg
  have hk := (pin3 w hb h).2 sk
  clear h hb
  cases w
  simp only [Counts.mk.injEq, reference]
  simp only at *
  repeat' apply And.intro
  all_goals omega

/- The least lower row sum of the reference is unit + 86883243,
   attained at the outer tip of the triple centered at 100. -/
theorem reference_slack : ∀ y, y ∈ sites → unit + 86883243 ≤ value false y reference := by
  intro y hy
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem reference_tight :
    value false 10000010200014708152529612929461401516988 reference = unit + 86883243 ∧
    value true 10000010200014708152529612929461401516988 reference = unit + 86883250 := by
  decide

/- Integer enclosure of the normalized, capped inverse square.
   The denominator q is the squared spacing in grid units. -/
theorem round_down (m q : Nat) :
    min unit (m / q) * q ≤ min (unit*q) m := by
  apply Nat.le_min.mpr
  constructor
  · exact Nat.mul_le_mul_right q (Nat.min_le_left _ _)
  · exact Nat.le_trans (Nat.mul_le_mul_right q (Nat.min_le_right _ _))
        (Nat.div_mul_le_self m q)

theorem round_up (m q : Nat) (hq : 0 < q) :
    min (unit*q) m ≤ min unit ((m + (q-1)) / q) * q := by
  have he := Nat.div_add_mod (m + (q-1)) q
  have hr := Nat.mod_lt (m + (q-1)) hq
  rw [Nat.mul_comm q] at he
  rcases Nat.le_total unit ((m + (q-1))/q) with h | h
  · rw [Nat.min_eq_left h]
    exact Nat.min_le_left _ _
  · rw [Nat.min_eq_right h]
    exact Nat.le_trans (Nat.min_le_right _ _) (by omega)

theorem off_diagonal (x y : Nat) (hne : x ≠ y) :
    let q := ((x-y)+(y-x))^2
    weight false x y * q ≤ min (unit*q) (unit*scale^2) ∧
      min (unit*q) (unit*scale^2) ≤ weight true x y * q := by
  have h := Nat.pow_pos (a := (x-y)+(y-x)) (n := 2) (by omega)
  simp only [weight, ite_eq_right (Nat.ne_of_gt h), Bool.false_eq_true, ite_false, ite_true,
    Nat.add_zero]
  exact ⟨round_down .., round_up _ _ h⟩

theorem on_diagonal (x : Nat) (up : Bool) : weight up x x = unit := by
  simp [weight]

/- A trajectory is read from the innermost positive scale outwards.
   q/D is the current budget and v/D its drop. -/
inductive Payments (D K : Nat) : Nat → Nat → Prop
  | stop (q : Nat) : Payments D K 0 q
  | pay {n q v : Nat} (tail : Payments D K n q) (pos : 0 < v)
      (cost : (q + v)*D ≤ K*v*v) : Payments D K (n+1) (q+v)

theorem scale_bound (q n v D K : Nat) (pos : 0 < v)
    (ih : n*n*D ≤ 9*K*q) (cost : (q+v)*D ≤ K*v*v) :
    (n+1)*(n+1)*D ≤ 9*K*(q+v) := by
  have hD : D ≤ K*v := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [Nat.mul_comm D]
    exact Nat.le_trans (Nat.mul_le_mul_right D (Nat.le_add_left v q)) cost
  have hn : n*D ≤ 3*K*v := by
    apply Nat.mul_self_le_mul_self_iff.mp
    calc
      _ = n*n*D*D := by ac_rfl
      _ ≤ 9*K*q*D := Nat.mul_le_mul_right D ih
      _ ≤ 9*K*((q+v)*D) := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right D (Nat.mul_le_mul_left _ (Nat.le_add_right q v))
      _ ≤ 9*K*(K*v*v) := Nat.mul_le_mul_left _ cost
      _ = 3*K*v*(3*K*v) := by
        rw [show (9:Nat) = 3*3 by decide]
        ac_rfl
  rw [Nat.mul_add (9*K), Nat.add_mul, Nat.mul_add n, Nat.one_mul, Nat.mul_one,
      Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  rw [Nat.mul_assoc 3] at hn
  rw [Nat.mul_assoc 9 K v]
  omega

theorem payment_length {D K L q : Nat} (p : Payments D K L q) :
    L*L*D ≤ 9*K*q := by
  induction p with
  | stop => simp
  | pay _ hv hc ih => exact scale_bound _ _ _ _ _ hv ih hc

theorem quadratic_obstruction {D K L q M : Nat}
    (p : Payments D K L q) (start : q ≤ 2*M*D) (hd : 0 < D) :
    L*L ≤ 18*K*M := by
  apply Nat.le_of_mul_le_mul_right _ hd
  calc
    _ ≤ 9*K*q := payment_length p
    _ ≤ 9*K*(2*M*D) := Nat.mul_le_mul_left _ start
    _ = 18*K*M*D := by
      rw [show (18:Nat) = 9*2 by decide]
      ac_rfl

theorem recurrence (b x a e f r : Nat)
    (old : x = a+e+f) (new : b*r = b*a+(e+f)) :
    b*x = b*r + (b-1)*(e+f) ∨ b = 0 := by
  cases b with
  | zero => exact Or.inr rfl
  | succ b =>
    left
    rw [old, Nat.add_assoc, Nat.mul_add, new, Nat.succ_sub_one, Nat.succ_mul b (e+f)]
    omega

theorem record_margin (old now loss step allowance outside : Nat)
    (hl : 1 ≤ loss) (gap : old + loss * (4*step) ≤ now)
    (cap : (allowance+1)*outside ≤ step) (hs : 0 < step) :
    old + (allowance+loss)*outside + 2*step < now := by
  have g : allowance + loss ≤ loss * (allowance+1) := by
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hl) _
  have j := Nat.le_trans (Nat.mul_le_mul_right outside g)
    (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left loss cap :
      loss * (allowance+1) * outside ≤ loss * step)
  rw [Nat.mul_left_comm loss] at gap
  have := Nat.le_mul_of_pos_left step hl
  omega

end Crowding
