/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-7FGQDZ6MHR9EYVZA/
  Paper: The Hollenbeck and Verbitsky conjecture on analytic and co-analytic projections fails for every 4/3 < p < 2
  Source: papers/2026/12/7F/ARR-2026-7FGQDZ6MHR9EYVZA/src/lean/YM290.lean (2026-12-13)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  YM-290 Lean layer (Lean 4.36.0, Init only, no Mathlib, no imports).

  The Hollenbeck-Verbitsky conjecture fails for every 4/3 < p < 2.

  What is kernel checked here (exact integer arithmetic, `decide`):
  (1) the exact value Q(3/2) = -3/32 of the quartic coefficient of Lemma 4.1, computed
      from its defining formula Q = b - a^2/(4A) with k = 3/4, C^2 = 1/4, S^2 = 3/4;
  (2) exact arithmetic in Q(sqrt 2) at p = 4/3 (u = 1/3, c = -sqrt2/2, v = 3 sqrt2/2):
      F = 3(1+c)u^2 - c(1-c)u - c^2 = 0, g = F/u^2 = 0 and D/u = sqrt2 - 1, whose
      positivity reduces to the integer inequality 2 * 1^2 > 1^2;
  (3) the polynomial identities behind Lemma 4.1 (proof by reflection on integer
      coefficient lists): 96 X^3 b / k = (2X - 1)(X - 1), assembled from the four
      Taylor contributions, and c D + 3(1+c) u^2 = F;
  (4) for each of the 14 certified witnesses (p, s, r, t): 4/3 < p < 2,
      s > p/(p-1), and the outward rounded Arb enclosures (denominator 10^40) of the
      three terms K, L, E of Phi satisfy K_hi - L_lo - E_lo < 0.
  Transcendental values (cos, tan, real powers) are produced by Arb in layer (a);
  Lean re-checks the rational arithmetic that combines them.
-/

namespace YM290

/-! ## Exact rationals: integer numerator, positive natural denominator -/

structure QQ where
  num : Int
  den : Nat
  deriving Repr

def QQ.add (a b : QQ) : QQ := ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩
def QQ.mul (a b : QQ) : QQ := ⟨a.num * b.num, a.den * b.den⟩
def QQ.neg (a : QQ) : QQ := ⟨-a.num, a.den⟩
def QQ.sub (a b : QQ) : QQ := a.add b.neg
/-- Inverse of a rational with nonzero numerator. -/
def QQ.inv (a : QQ) : QQ :=
  if a.num < 0 then ⟨-(a.den : Int), a.num.natAbs⟩ else ⟨(a.den : Int), a.num.natAbs⟩
def QQ.div (a b : QQ) : QQ := a.mul b.inv
def QQ.eqv (a b : QQ) : Prop := a.num * b.den = b.num * a.den
def QQ.lt (a b : QQ) : Prop := a.num * b.den < b.num * a.den
instance (a b : QQ) : Decidable (QQ.eqv a b) :=
  inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))
instance (a b : QQ) : Decidable (QQ.lt a b) :=
  inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))
def qq (n : Int) (d : Nat) : QQ := ⟨n, d⟩
def QQ.ofInt (n : Int) : QQ := ⟨n, 1⟩

/-! ## (1) Q(3/2) = -3/32 from the defining formulas -/

section ThreeHalves
def k32 : QQ := qq 3 4
def X32 : QQ := qq 1 4                       -- C^2 = cos^2(pi/3)
def S2_32 : QQ := (QQ.ofInt 1).sub X32       -- S^2 = 1 - C^2
def c1_32 : QQ := ((QQ.ofInt 2).mul X32).sub (QQ.ofInt 1)   -- cos(pi/p) = 2C^2 - 1
def D32 : QQ := (((QQ.ofInt 2).mul (k32.sub (QQ.ofInt 1))).mul S2_32).sub c1_32
def A32 : QQ := (k32.div ((QQ.ofInt 4).mul X32)).mul D32
def X3 : QQ := (X32.mul X32).mul X32
def a2_32 : QQ :=
  ((((k32.mul k32).mul (k32.sub (QQ.ofInt 1))).mul (k32.sub (QQ.ofInt 1))).mul S2_32).div
    ((QQ.ofInt 16).mul X3)
def b32 : QQ := (((k32.mul c1_32).mul S2_32).neg).div ((QQ.ofInt 96).mul X3)
def Q32 : QQ := b32.sub (a2_32.div ((QQ.ofInt 4).mul A32))
/-- The factored closed form of Lemma 4.1. -/
def Qfac32 : QQ :=
  ((((k32.mul S2_32).neg).div ((QQ.ofInt 16).mul (X32.mul X32)))).mul
    ((c1_32.div ((QQ.ofInt 6).mul X32)).add
      (((k32.sub (QQ.ofInt 1)).mul (k32.sub (QQ.ofInt 1))).div D32))

theorem D_three_halves : QQ.eqv D32 (qq 1 8) := by decide
theorem A_three_halves : QQ.eqv A32 (qq 3 32) := by decide
theorem b_three_halves : QQ.eqv b32 (qq 3 16) := by decide
theorem a2_three_halves : QQ.eqv a2_32 (qq 27 256) := by decide
theorem Q_three_halves : QQ.eqv Q32 (qq (-3) 32) := by decide
theorem Q_three_halves_factored : QQ.eqv Qfac32 (qq (-3) 32) := by decide
theorem Q_three_halves_neg : QQ.lt Q32 (QQ.ofInt 0) := by decide
end ThreeHalves

/-! ## (2) Exact arithmetic in Q(sqrt 2) at p = 4/3 -/

/-- a + b sqrt 2 with rational a, b. -/
structure R2 where
  a : QQ
  b : QQ

def R2.add (x y : R2) : R2 := ⟨x.a.add y.a, x.b.add y.b⟩
def R2.neg (x : R2) : R2 := ⟨x.a.neg, x.b.neg⟩
def R2.sub (x y : R2) : R2 := x.add y.neg
def R2.mul (x y : R2) : R2 :=
  ⟨(x.a.mul y.a).add ((QQ.ofInt 2).mul (x.b.mul y.b)), (x.a.mul y.b).add (x.b.mul y.a)⟩
def R2.ofQ (q : QQ) : R2 := ⟨q, QQ.ofInt 0⟩
def R2.isZero (x : R2) : Prop := QQ.eqv x.a (QQ.ofInt 0) ∧ QQ.eqv x.b (QQ.ofInt 0)
instance (x : R2) : Decidable (R2.isZero x) := by unfold R2.isZero; exact instDecidableAnd

section FourThirds
def u43 : R2 := R2.ofQ (qq 1 3)
def c43 : R2 := ⟨QQ.ofInt 0, qq (-1) 2⟩     -- cos(3 pi/4) = -sqrt2/2
def v43 : R2 := ⟨QQ.ofInt 0, qq 3 2⟩        -- v = -c/u = 3 sqrt2/2
def one : R2 := R2.ofQ (QQ.ofInt 1)
def three : R2 := R2.ofQ (QQ.ofInt 3)

theorem v_def_43 : R2.isZero ((u43.mul v43).add c43) := by decide
def F43 : R2 :=
  (((three.mul (one.add c43)).mul (u43.mul u43)).sub ((c43.mul (one.sub c43)).mul u43)).sub
    (c43.mul c43)
theorem F_four_thirds_zero : R2.isZero F43 := by decide
def g43 : R2 :=
  ((three.mul (one.sub (u43.mul v43))).add (v43.mul (one.add (u43.mul v43)))).sub (v43.mul v43)
theorem g_four_thirds_zero : R2.isZero g43 := by decide
def Dov43 : R2 := (v43.sub one).sub (u43.mul v43)
/-- D/u = -1 + 1 * sqrt 2 at p = 4/3. -/
theorem D_over_u_four_thirds : R2.isZero (Dov43.sub ⟨QQ.ofInt (-1), QQ.ofInt 1⟩) := by decide
/-- Positivity of -1 + sqrt 2: since sqrt2 > 0 this is 2 * 1^2 > (-1)^2. -/
theorem sqrt2_gt_one_int : (2 : Int) * 1 * 1 > (-1) * (-1) := by decide
end FourThirds

/-! ## (3) Polynomial identities by reflection on coefficient lists -/

/-- Univariate integer polynomials, coefficient of X^i at position i. -/
def padd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: padd p q
def pscale (c : Int) : List Int → List Int := List.map (fun a => c * a)
def pmul : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => padd (pscale a q) (0 :: pmul p q)
def dropZeros : List Int → List Int
  | [] => []
  | a :: p => if a = 0 then dropZeros p else a :: p
def rev : List Int → List Int → List Int
  | [], acc => acc
  | a :: p, acc => rev p (a :: acc)
def trim (p : List Int) : List Int := rev (dropZeros (rev p [])) []

/-- Bivariate polynomials in (k, X): list over powers of k of polynomials in X. -/
def badd : List (List Int) → List (List Int) → List (List Int)
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => padd a b :: badd p q
def bscale (c : List Int) : List (List Int) → List (List Int) := List.map (fun a => pmul c a)
def bmul : List (List Int) → List (List Int) → List (List Int)
  | [], _ => []
  | a :: p, q => badd (bscale a q) ([] :: bmul p q)
def dropEmpty : List (List Int) → List (List Int)
  | [] => []
  | [] :: p => dropEmpty p
  | (a :: q) :: p => (a :: q) :: p
def rev2 : List (List Int) → List (List Int) → List (List Int)
  | [], acc => acc
  | a :: p, acc => rev2 p (a :: acc)
def btrim (p : List (List Int)) : List (List Int) := rev2 (dropEmpty (rev2 (p.map trim) [])) []
/-- Structural Boolean equality of integer lists and of lists of integer lists. -/
def leq : List Int → List Int → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: p, b :: q => decide (a = b) && leq p q
def lleq : List (List Int) → List (List Int) → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: p, b :: q => leq a b && lleq p q

/-- (2X - 1)(X - 1) = 2X^2 - 3X + 1. -/
theorem b_numerator_factor : pmul [-1, 2] [-1, 1] = [1, -3, 2] := by decide

/-- 96 X^3 b, assembled from the four Taylor contributions of Lemma 4.1,
    k/(12 u0) * 96X^3 = 2kX^2, k(k-1)/(2u0^2) * 96X^3 = 3k(k-1)X,
    -(p s)^2/128 * 96X^3 = -3k^2 X, p s^3/192 * 96X^3 = k  (u0 = 4X, p = 2k, s = 1/X),
    equals k (2X - 1)(X - 1). Polynomials in (k, X), outer index = power of k. -/
def kpoly : List (List Int) := [[], [1]]
def lhs96 : List (List Int) :=
  badd (badd (badd [[], [0, 0, 2]] [[], [0, -3], [0, 3]]) [[], [], [0, -3]]) [[], [1]]
def rhs96 : List (List Int) := bmul kpoly [pmul [-1, 2] [-1, 1]]
theorem b_coefficient_assembly : lleq (btrim lhs96) (btrim rhs96) = true := by decide

/-- c D + 3(1+c)u^2 = F with D = -u(1-c) - c, as polynomials in (c, u): outer index = power
    of c, inner = power of u. -/
def cD_plus : List (List Int) :=
  badd (bmul [[], [1]] (badd (bmul [[0, -1]] [[1], [-1]]) [[], [-1]])) (bmul [[0, 0, 3]] [[1], [1]])
def Fpoly : List (List Int) :=
  badd (badd (bmul [[0, 0, 3]] [[1], [1]]) (bmul [[0, -1]] (bmul [[], [1]] [[1], [-1]]))) [[], [], [-1]]
theorem cD_identity : lleq (btrim cD_plus) (btrim Fpoly) = true := by decide

/-! ## (4) Witness certificates (generated by tools/gen_lean.py) -/

def DEN : Nat := 10 ^ 40
/-- Witness 0: p = 27/20, s = 57899/9084, r = 5417/5981, t = 10874/4725. -/
theorem witness_0 :
    QQ.lt (qq 4 3) (qq 27 20) ∧ QQ.lt (qq 27 20) (QQ.ofInt 2) ∧
    QQ.lt (qq 27 7) (qq 57899 9084) ∧
    (9827464473247858960459377650622921995285 : Int) ≤ 9827464473247858960459377650622921995286 ∧ (9450899901882411125673364403156362348197 : Int) ≤ 9450899901882411125673364403156362348198 ∧ (376572851485359647338830642168696614655 : Int) ≤ 376572851485359647338830642168696614656 ∧
    (9827464473247858960459377650622921995286 : Int) - 9450899901882411125673364403156362348197 - 376572851485359647338830642168696614655 < 0 := by decide

/-- Witness 1: p = 11/8, s = 37281/6437, r = 7134/8489, t = 1937/874. -/
theorem witness_1 :
    QQ.lt (qq 4 3) (qq 11 8) ∧ QQ.lt (qq 11 8) (QQ.ofInt 2) ∧
    QQ.lt (qq 11 3) (qq 37281 6437) ∧
    (10048601135170360160155254098004101081433 : Int) ≤ 10048601135170360160155254098004101081434 ∧ (9133419411907568344974109487855910002324 : Int) ≤ 9133419411907568344974109487855910002325 ∧ (915302926548339732409761264086795357457 : Int) ≤ 915302926548339732409761264086795357458 ∧
    (10048601135170360160155254098004101081434 : Int) - 9133419411907568344974109487855910002324 - 915302926548339732409761264086795357457 < 0 := by decide

/-- Witness 2: p = 7/5, s = 39111/7372, r = 6797/8664, t = 14009/6586. -/
theorem witness_2 :
    QQ.lt (qq 4 3) (qq 7 5) ∧ QQ.lt (qq 7 5) (QQ.ofInt 2) ∧
    QQ.lt (qq 7 2) (qq 39111 7372) ∧
    (10313317028636546347925805872084525663350 : Int) ≤ 10313317028636546347925805872084525663351 ∧ (8881565174859907107744421635024944091442 : Int) ≤ 8881565174859907107744421635024944091443 ∧ (1432218438367606649542635225819865816900 : Int) ≤ 1432218438367606649542635225819865816901 ∧
    (10313317028636546347925805872084525663351 : Int) - 8881565174859907107744421635024944091442 - 1432218438367606649542635225819865816900 < 0 := by decide

/-- Witness 3: p = 29/20, s = 44984/9901, r = 1835/2696, t = 19316/9991. -/
theorem witness_3 :
    QQ.lt (qq 4 3) (qq 29 20) ∧ QQ.lt (qq 29 20) (QQ.ofInt 2) ∧
    QQ.lt (qq 29 9) (qq 44984 9901) ∧
    (10836669863463740611549305471760959268691 : Int) ≤ 10836669863463740611549305471760959268692 ∧ (8436790208296225787101451789785506781661 : Int) ≤ 8436790208296225787101451789785506781662 ∧ (2402077415641948732405954064299650085959 : Int) ≤ 2402077415641948732405954064299650085960 ∧
    (10836669863463740611549305471760959268692 : Int) - 8436790208296225787101451789785506781661 - 2402077415641948732405954064299650085959 < 0 := by decide

/-- Witness 4: p = 3/2, s = 13993/3517, r = 3360/5779, t = 14449/8449. -/
theorem witness_4 :
    QQ.lt (qq 4 3) (qq 3 2) ∧ QQ.lt (qq 3 2) (QQ.ofInt 2) ∧
    QQ.lt (qq 3 1) (qq 13993 3517) ∧
    (11296724067852776060511160614287038287612 : Int) ≤ 11296724067852776060511160614287038287613 ∧ (8024542888684253670344255663555129852541 : Int) ≤ 8024542888684253670344255663555129852542 ∧ (3277740321340272533706954922410790858508 : Int) ≤ 3277740321340272533706954922410790858509 ∧
    (11296724067852776060511160614287038287613 : Int) - 8024542888684253670344255663555129852541 - 3277740321340272533706954922410790858508 < 0 := by decide

/-- Witness 5: p = 31/20, s = 29241/8243, r = 88/181, t = 5999/4173. -/
theorem witness_5 :
    QQ.lt (qq 4 3) (qq 31 20) ∧ QQ.lt (qq 31 20) (QQ.ofInt 2) ∧
    QQ.lt (qq 31 11) (qq 29241 8243) ∧
    (11666839454124035547908673317675792478780 : Int) ≤ 11666839454124035547908673317675792478781 ∧ (7631701222675356656121731803515340973769 : Int) ≤ 7631701222675356656121731803515340973770 ∧ (4045561529089296850046879528143534939729 : Int) ≤ 4045561529089296850046879528143534939730 ∧
    (11666839454124035547908673317675792478781 : Int) - 7631701222675356656121731803515340973769 - 4045561529089296850046879528143534939729 < 0 := by decide

/-- Witness 6: p = 8/5, s = 21359/6654, r = 2818/7119, t = 1184/1111. -/
theorem witness_6 :
    QQ.lt (qq 4 3) (qq 8 5) ∧ QQ.lt (qq 8 5) (QQ.ofInt 2) ∧
    QQ.lt (qq 8 3) (qq 21359 6654) ∧
    (11932616082020957535014158422285760078332 : Int) ≤ 11932616082020957535014158422285760078333 ∧ (7256570040970485601126480830616091566771 : Int) ≤ 7256570040970485601126480830616091566772 ∧ (4692306559244504692838734402397798704570 : Int) ≤ 4692306559244504692838734402397798704571 ∧
    (11932616082020957535014158422285760078333 : Int) - 7256570040970485601126480830616091566771 - 4692306559244504692838734402397798704570 < 0 := by decide

/-- Witness 7: p = 33/20, s = 7202/2449, r = 2657/8530, t = 1597/5411. -/
theorem witness_7 :
    QQ.lt (qq 4 3) (qq 33 20) ∧ QQ.lt (qq 33 20) (QQ.ofInt 2) ∧
    QQ.lt (qq 33 13) (qq 7202 2449) ∧
    (12084538348999245929771013983842188550037 : Int) ≤ 12084538348999245929771013983842188550038 ∧ (6900266724736203848158005395514720316065 : Int) ≤ 6900266724736203848158005395514720316066 ∧ (5206521891453581464837362968026600575079 : Int) ≤ 5206521891453581464837362968026600575080 ∧
    (12084538348999245929771013983842188550038 : Int) - 6900266724736203848158005395514720316065 - 5206521891453581464837362968026600575079 < 0 := by decide

/-- Witness 8: p = 17/10, s = 23733/8716, r = 302/1017, t = 0. -/
theorem witness_8 :
    QQ.lt (qq 4 3) (qq 17 10) ∧ QQ.lt (qq 17 10) (QQ.ofInt 2) ∧
    QQ.lt (qq 17 7) (qq 23733 8716) ∧
    (11327330921662477608795140900993219903796 : Int) ≤ 11327330921662477608795140900993219903797 ∧ (6634677949097150420516488314829064394992 : Int) ≤ 6634677949097150420516488314829064394993 ∧ (4717818936789236451061045860962324782609 : Int) ≤ 4717818936789236451061045860962324782610 ∧
    (11327330921662477608795140900993219903797 : Int) - 6634677949097150420516488314829064394992 - 4717818936789236451061045860962324782609 < 0 := by decide

/-- Witness 9: p = 7/4, s = 19037/7479, r = 813/2810, t = 0. -/
theorem witness_9 :
    QQ.lt (qq 4 3) (qq 7 4) ∧ QQ.lt (qq 7 4) (QQ.ofInt 2) ∧
    QQ.lt (qq 7 3) (qq 19037 7479) ∧
    (10601801346100265305823259917084972831873 : Int) ≤ 10601801346100265305823259917084972831874 ∧ (6389722062794791232677819535521497644579 : Int) ≤ 6389722062794791232677819535521497644580 ∧ (4236380863701592923497140835137611238095 : Int) ≤ 4236380863701592923497140835137611238096 ∧
    (10601801346100265305823259917084972831874 : Int) - 6389722062794791232677819535521497644579 - 4236380863701592923497140835137611238095 < 0 := by decide

/-- Witness 10: p = 9/5, s = 13997/5836, r = 2084/7367, t = 0. -/
theorem witness_10 :
    QQ.lt (qq 4 3) (qq 9 5) ∧ QQ.lt (qq 9 5) (QQ.ofInt 2) ∧
    QQ.lt (qq 9 4) (qq 13997 5836) ∧
    (9962338213719078695717068068026470501579 : Int) ≤ 9962338213719078695717068068026470501580 ∧ (6158540981192472484074788792543985319585 : Int) ≤ 6158540981192472484074788792543985319586 ∧ (3825012071484822137914263457539064250989 : Int) ≤ 3825012071484822137914263457539064250990 ∧
    (9962338213719078695717068068026470501580 : Int) - 6158540981192472484074788792543985319585 - 3825012071484822137914263457539064250989 < 0 := by decide

/-- Witness 11: p = 37/20, s = 8560/3763, r = 1481/5338, t = 0. -/
theorem witness_11 :
    QQ.lt (qq 4 3) (qq 37 20) ∧ QQ.lt (qq 37 20) (QQ.ofInt 2) ∧
    QQ.lt (qq 37 17) (qq 8560 3763) ∧
    (9393992356808753813521618050690097509182 : Int) ≤ 9393992356808753813521618050690097509183 ∧ (5940159190473844745662608953488039212526 : Int) ≤ 5940159190473844745662608953488039212527 ∧ (3470571167469565644344259330112328239098 : Int) ≤ 3470571167469565644344259330112328239099 ∧
    (9393992356808753813521618050690097509183 : Int) - 5940159190473844745662608953488039212526 - 3470571167469565644344259330112328239098 < 0 := by decide

/-- Witness 12: p = 19/10, s = 14694/6773, r = 2447/8968, t = 0. -/
theorem witness_12 :
    QQ.lt (qq 4 3) (qq 19 10) ∧ QQ.lt (qq 19 10) (QQ.ofInt 2) ∧
    QQ.lt (qq 19 9) (qq 14694 6773) ∧
    (8885134720601211078622658149775289125205 : Int) ≤ 8885134720601211078622658149775289125206 ∧ (5733680356243503481861783578077330668691 : Int) ≤ 5733680356243503481861783578077330668692 ∧ (3162911665430265003532291529024287382013 : Int) ≤ 3162911665430265003532291529024287382014 ∧
    (8885134720601211078622658149775289125206 : Int) - 5733680356243503481861783578077330668691 - 3162911665430265003532291529024287382013 < 0 := by decide

/-- Witness 13: p = 39/20, s = 923/444, r = 1897/7052, t = 0. -/
theorem witness_13 :
    QQ.lt (qq 4 3) (qq 39 20) ∧ QQ.lt (qq 39 20) (QQ.ofInt 2) ∧
    QQ.lt (qq 39 19) (qq 923 444) ∧
    (8426552247494929741286433970904765434666 : Int) ≤ 8426552247494929741286433970904765434667 ∧ (5538273883525311106931698255307532021495 : Int) ≤ 5538273883525311106931698255307532021496 ∧ (2894062376553891136462273247239946067995 : Int) ≤ 2894062376553891136462273247239946067996 ∧
    (8426552247494929741286433970904765434667 : Int) - 5538273883525311106931698255307532021495 - 2894062376553891136462273247239946067995 < 0 := by decide

end YM290
