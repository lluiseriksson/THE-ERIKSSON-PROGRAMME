-- Constructive Lean 4.36.0 port (TEP-BUILDER v2 Sprint 9) of ARR-2026-04AQ8AQ16G9KWR1W (src/lean/Vortex.lean).
-- Tactic/decidable-only change replaces Classical.choice-emitting Int BEq/GT in `pivots` with pure Int.decEq/Int.decLt.

import Init

/- Integer checks for the two Hermitian lifts and the central matrix test.
   A pair (r,s) encodes r+s sqrt(-3). Column indexing starts at zero. -/
namespace Vortex
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def coefficients (h : List Int) : List Int :=
  let v := fun i : Nat => h[i]?.getD 0
  [v 0, 2*v 1 + v 13 + v 40, 2*v 3 + v 24 + v 45, 2*v 5 + v 33 + v 48,
   2*(v 14+v 16+v 25), v 7-v 18, v 9-v 29, v 11-v 38,
   v 8+v 19, v 10+v 30, v 12+v 39,
   v 27-v 34+v 46, v 36-v 20+v 43, v 22-v 31+v 41,
   v 28+v 35+v 47, v 21+v 37-v 44, v 23+v 32+v 42]

def target (a b c d e f g : Int) : List Int :=
  [a,a+2*b,a+2*c,a+2*d,2*(b+c+d),0,0,0,e,f,g,0,0,0,e,f,g]

def targets (s : Int) : List (List Int) :=
  [target s 0 0 0 0 0 0, target 0 s 0 0 0 0 0, target 0 0 s 0 0 0 0,
   target 0 0 0 s 0 0 0, target 0 0 0 0 s 0 0, target 0 0 0 0 0 s 0,
   target 0 0 0 0 0 0 s]

def nearColumns : List (List Int) :=
  [[36000, -28332, 0, -28332, 0, -28332, 0, 0, -7632, 0, -7632, 0, -7632, 45000, 0, 3456, 0, -3456, 0, 7632, -2106, -2844, 2106, -2844, 45000, 0, 3456, 2106, -2844, 0, 7632, -2106, -2844, 45000, -2106, -2844, 2106, -2844, 0, 7632, 47664, -4212, 5688, -4212, -5688, 47664, -4212, 5688, 47664],
   [0, -23760, 0, -30852, 10212, -30852, -10212, 0, -26064, -6228, -16200, 6228, -16200, 78840, 15924, -9234, 15924, 9234, 0, 26064, 15684, 11304, -15684, 11304, 55980, 4152, 3780, 5724, 11880, -6228, 16200, 7428, -7272, 55980, -5724, 11880, -7428, -7272, 6228, 16200, 40680, 23112, -4032, 23112, 4032, 5724, -11448, -23760, 5724],
   [0, -30852, -10212, -23760, 0, -30852, 10212, 6228, -16200, 0, -26064, -6228, -16200, 55980, 15924, -9234, 4152, -3780, 6228, 16200, -5724, 11880, -7428, -7272, 78840, 15924, -9234, -15684, 11304, 0, 26064, 15684, 11304, 55980, 7428, -7272, 5724, 11880, -6228, 16200, 5724, 23112, -4032, -11448, 23760, 40680, 23112, -4032, 5724],
   [0, -30852, 10212, -30852, -10212, -23760, 0, -6228, -16200, 6228, -16200, 0, -26064, 55980, 4152, 3780, 15924, 9234, -6228, 16200, 7428, -7272, 5724, 11880, 55980, 15924, -9234, -7428, -7272, 6228, 16200, -5724, 11880, 78840, 15684, 11304, -15684, 11304, 0, 26064, 5724, -11448, -23760, 23112, 4032, 5724, 23112, -4032, 40680],
   [0, 12116, 0, 36440, 6680, 36440, -6680, 0, 37648, -156, 10624, 156, 10624, -34096, -2972, -1476, -2972, 1476, 0, -1648, -1942, -836, 1942, -836, -50452, 5944, -7416, 3258, 6208, -156, -10624, 11518, 3160, -50452, -3258, 6208, -11518, 3160, 156, -10624, 9864, 9576, -2324, 9576, 2324, -22428, -6516, 23584, -22428],
   [0, 36440, -6680, 12116, 0, 36440, 6680, 156, 10624, 0, 37648, -156, 10624, -50452, -2972, -1476, 5944, 7416, 156, -10624, -3258, 6208, -11518, 3160, -34096, -2972, -1476, 1942, -836, 0, -1648, -1942, -836, -50452, 11518, 3160, 3258, 6208, -156, -10624, -22428, 9576, -2324, -6516, -23584, 9864, 9576, -2324, -22428],
   [0, 36440, 6680, 36440, -6680, 12116, 0, -156, 10624, 156, 10624, 0, 37648, -50452, 5944, -7416, -2972, 1476, -156, -10624, 11518, 3160, 3258, 6208, -50452, -2972, -1476, -11518, 3160, 156, -10624, -3258, 6208, -34096, -1942, -836, 1942, -836, 0, -1648, -22428, -6516, 23584, 9576, 2324, -22428, 9576, -2324, 9864]]

theorem near_coefficients : nearColumns.map coefficients = targets 36000 := by decide +kernel

def farColumns : List (List Int) :=
  [[20000, 5166, -602, 4556, 616, 5125, -94, 976, -1138, -344, -204, -134, -494, 1620, 2536, -1250, -758, 424, 976, 1138, 886, -1852, -706, -766, 2126, -1778, -34, -664, -2326, -344, 204, 454, -190, 756, 172, -258, 286, -250, -134, 494, 8048, 1160, 956, 600, -2102, 8762, 836, 2584, 8994],
   [0, 11325, 440, -5483, -1712, -5278, 324, -74, -88, 1920, -1260, -1060, -1670, 10958, 8600, 1026, 5972, -62, -74, 88, -3046, -56, -1482, 2984, 8258, 5428, 1300, 3586, 1396, 1920, 1260, -2590, -1396, 8290, 2016, 510, -862, 1376, -1060, 1670, 6392, -1108, -1588, -2184, 1320, 2708, -1570, -1906, 2266],
   [0, -4474, 376, 14658, 508, 1715, -78, -2626, -198, -1906, -3232, 1504, 1966, 4784, 11918, 190, 3804, -906, -2626, 198, 1854, 1356, 3430, -1642, 3276, 4278, 262, -1290, 1774, -1906, 3232, 2150, 2984, 1134, -2140, -1338, 1688, -666, 1504, -1966, 4164, -1280, -1342, 166, 690, 7408, -850, -436, -4564],
   [0, -1206, -394, 1869, -886, 16987, 402, 794, 1280, 258, 1682, -90, -2502, 3158, 11008, 602, 5574, 1126, 794, -1280, -2648, -450, 298, -788, 1862, 3418, 62, 5252, 44, 258, -1682, -1472, 210, -142, 2954, 738, -1542, 1812, -90, 2502, -746, -1770, 578, -1106, 1362, -5600, -2298, -782, 6168],
   [0, -3073, -446, -6284, -102, -2128, 448, 84, 16514, -3370, 630, 3238, 664, -2626, 5530, -1092, -2734, -50, 84, 3486, -1348, 254, 5200, -1302, 308, -2796, 1242, 1940, 15232, -3370, -630, 6174, 1608, -3600, -762, -180, -1996, -1072, 3238, -664, 8772, 974, -306, 648, -818, 12260, -2702, 4948, 7856],
   [0, -8981, -222, -8256, 980, -6158, -166, 1132, -834, 1832, 16494, -2760, -216, 8394, -6278, -1608, 2654, 182, 1132, 834, 3554, 14626, -6918, -650, 5552, 3624, -854, -5794, -1522, 1832, 3506, -2982, -1284, 6264, -190, -470, 1950, 218, -2760, 216, 9568, 3936, 1934, 1604, -5156, 10960, 5604, 1992, 6052],
   [0, -4569, -684, -781, 960, -5226, -222, -1158, 1370, 960, 1012, -976, 18616, 2528, -4660, -1368, 3004, 374, -1158, -1370, 9204, -1642, -2782, 10050, -256, 1656, 72, -5944, -2164, 960, -1012, -1368, 3848, -5338, -1892, -836, 6138, -626, -976, 1384, 6610, 1414, 6102, 3066, -2268, 1818, 4052, 3000, 15790]]

theorem far_coefficients : farColumns.map coefficients = targets 20000 := by decide +kernel

abbrev C := Int × Int
def prod (z w : C) : C := (z.1*w.1 - 3*z.2*w.2, z.1*w.2 + z.2*w.1)

-- Upper triangle of d times the Schur complement, with d the first pivot.
def reduceRows (d : Int) : List C → List (List C) → List (List C)
  | z::zs, row::rest =>
    let v := List.zipWith (fun h w =>
      let u := prod (z.1, -z.2) w
      (d*h.1-u.1,d*h.2-u.2)) row (z::zs)
    v :: reduceRows d zs rest
  | _, _ => []

def pivots : Nat → List (List C) → Bool
  | 0, [] => true
  | n+1, ((d,b)::zs)::rest =>
    decide (b = 0) && decide (0 < d) && zs.length.beq n && pivots n (reduceRows d zs rest)
  | _, _ => false

def plus (x y : C) : C := (x.1+y.1, x.2+y.2)
def scale (a : Int) (x : C) : C := (a*x.1, a*x.2)
def star (x : C) : C := (x.1,-x.2)
abbrev Matrix := List (List C)
def axis (i : Nat) : List Int := (List.range 7).map (fun j => if i = j then 1 else 0)

def combine (v : List Int) : List Int :=
  (v.zip nearColumns).foldl (fun row col =>
    List.zipWith (fun h x => h + col.1*x) row col.2) (List.replicate 49 0)

def expand (c : List Int) : Matrix :=
  let v := fun i : Nat => c[i]?.getD 0
  let entry := fun (i j : Nat) =>
    let k := i*(14-i)
    let off := k+2*(j-i)
    if i = j then (v k, (0:Int)) else (v (off-1), v off)
  (List.range 7).map (fun i =>
    (List.range 7).map fun j => if i ≤ j then entry i j else star (entry j i))

def trans : Matrix :=
  [[(2,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)],
   [(0,0),(0,0),(0,0),(0,0),(2,0),(0,0),(0,0)],
   [(0,0),(0,0),(0,0),(0,0),(0,0),(2,0),(0,0)],
   [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(2,0)],
   [(2,0),(0,0),(2,0),(2,0),(0,0),(1,1),(-1,1)],
   [(2,0),(2,0),(0,0),(2,0),(-1,1),(0,0),(1,1)],
   [(2,0),(2,0),(2,0),(0,0),(1,1),(-1,1),(0,0)]]

def dot (u v : List C) : C := (List.zipWith prod u v).foldl plus (0,0)
def compress (v : List Int) : Matrix :=
  let h := expand (combine v)
  let cols := trans.map (fun x => h.map (dot x))
  trans.map (fun x => cols.map (dot (x.map star)))

def corner (m : Matrix) : Matrix := (m.drop 4).map (List.drop 4)
def slack : Matrix := corner (compress (axis 0))
def blocks : List Int := [3,2,2,2,-3,-3,-3]
theorem compression :
    (List.range 7).map (fun k => (corner (compress (axis k))).map (List.map (scale 3))) =
    blocks.map (fun n => slack.map (List.map (scale n))) := by decide +kernel

theorem null_columns :
    [[-2,1,1,1,0,0,0],[3,0,0,0,1,1,1]].map (fun v =>
      (compress v).map (List.drop 4)) =
    List.replicate 2 (List.replicate 7 (List.replicate 3 (0,0))) := by decide +kernel

def upper (m : Matrix) : Matrix := m.zipIdx.map fun row => row.1.drop row.2

theorem slack_pivots : pivots 3 (upper slack) = true := by decide +kernel

def get (h : Matrix) (i j : Nat) : C := ((h[i]?.getD [])[j]?).getD (0,0)
def constantBlock := compress [44315655,1668349,1668349,1668349,15884117,15884117,15884117]
def dx := compress [0,0,-57234238,57234238,0,0,0]
def dy := compress [0,66088405,-33044203,-33044203,0,0,0]
def vertex (x y : Int) : Matrix :=
  upper ((List.range 7).map fun i => (List.range 7).map fun j =>
    let z := if i < 4 ∧ j < 4 then scale 20 (get constantBlock i j)
             else if i ≥ 4 ∧ j ≥ 4 then scale 2000000000 (get slack (i-4) (j-4))
             else plus (scale x (get dx i j)) (scale y (get dy i j))
    if i = j then plus z (-2304000000000,0) else z)

theorem central_pivots :
    [(20,9),(20,-9),(-20,9),(-20,-9),(9,20),(9,-20),(-9,20),(-9,-20)].all
      (fun p => pivots 7 (vertex p.1 p.2)) = true := by decide +kernel

end Vortex
