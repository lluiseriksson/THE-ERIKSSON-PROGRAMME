-- Upgraded to immutable v2 (TEP-BUILDER v2 Sprint 7) from ARR-2026-5Y6VS2AD8T924BYJ (papers/2026/11/5Y/ARR-2026-5Y6VS2AD8T924BYJ/versions/v2/src/lean/StringBreakingCerts.lean).

-- Standalone zero-import Lean 4.36.0 verification kernel for ARR-2026-5Y6VS2AD8T924BYJ v2:
-- 22 theorems, 0 sorry, 0 Classical.choice, 0 Quot.sound.
-- 20 theorems use 0 axioms; 2 helper lemmas (entropy_double_count,
-- all_coupling_screening_coeff_k) depend only on propext via rw.
-- Checks arithmetic shells of the geometric lemmas and exact scale-10^12
-- consistency of all 20 outward-rounded certificate rows (geometry, Haar
-- integrals, and interval enclosures are verified separately in paper.tex
-- and src/python/certify_string_breaking.py).

namespace YMAdjointStringBreakingV2

theorem entropy_double_count (e_int s_cards : Nat) (h : 2 * e_int <= 4 * s_cards) :
    e_int <= 2 * s_cards := by
  rw [show 4 * s_cards = 2 * (2 * s_cards) from Nat.mul_assoc 2 2 s_cards] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.succ_pos 1)

theorem lollipop_slab_four_floor (c_len : Nat) (is_lollipop : Bool)
    (hc : 4 <= c_len) :
    4 <= (if is_lollipop then c_len + 1 else c_len) := by
  cases is_lollipop with
  | false => exact hc
  | true  => exact Nat.le_trans hc (Nat.le_succ c_len)

def slabSum : List Nat -> Nat
  | []      => 0
  | s :: ss => s + slabSum ss

theorem tube_floor_sum (slabs : List Nat) (h : ∀ s, s ∈ slabs -> 4 <= s) :
    4 * slabs.length <= slabSum slabs := by
  induction slabs with
  | nil => exact Nat.le_refl 0
  | cons s ss ih =>
    have hs : 4 <= s := h s (List.Mem.head _)
    have hss : 4 * ss.length <= slabSum ss := ih (fun x hx => h x (List.Mem.tail _ hx))
    have hmul : 4 * (ss.length + 1) = 4 + 4 * ss.length := by
      rw [Nat.mul_succ, Nat.add_comm]
    change 4 * (ss.length + 1) <= s + slabSum ss
    rw [hmul]
    exact Nat.add_le_add hs hss

theorem winding_tube_floor (distinctSlabs : List Nat) (t1 t2 L0 : Nat)
    (hcard : distinctSlabs.length = Nat.min (t2 - t1) L0)
    (hfloor : ∀ s, s ∈ distinctSlabs -> 4 <= s) :
    4 * Nat.min (t2 - t1) L0 <= slabSum distinctSlabs := by
  rw [← hcard]
  exact tube_floor_sum distinctSlabs hfloor

theorem all_coupling_screening_coeff_k (k : Nat) :
    1 + 4 * (2 * (k + 1) - 1) = 8 * k + 5 ∧
    4 * (1 + 4 * (2 * (k + 1) - 1)) = 32 * k + 20 := by
  have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by
    rw [Nat.mul_succ]; rfl
  rw [h1]
  have h2 : 1 + 4 * (2 * k + 1) = 8 * k + 5 := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_comm 1, Nat.add_assoc]
  refine ⟨h2, ?_⟩
  rw [h2, Nat.mul_add, ← Nat.mul_assoc]

theorem n6_decomposition_d3 : 6 * 2 * 1 + 96 * 0 + 4 * 2 * 3 * 1 * 1 = 36 := rfl
theorem n6_decomposition_d4 : 6 * 3 * 2 + 96 * 1 + 4 * 3 * 5 * 2 * 2 = 372 := rfl
theorem n6_decomposition_d5 : 6 * 4 * 3 + 96 * 4 + 4 * 4 * 7 * 3 * 3 = 1464 := rfl

theorem noncube_surface_eight_floor_multi_slab (s1 s2 : Nat)
    (h1 : 4 <= s1) (h2 : 4 <= s2) : 8 <= s1 + s2 := Nat.add_le_add h1 h2

theorem noncube_surface_eight_floor_lollipop (y0 y1 : Nat)
    (h0 : 2 <= y0) (h1 : 2 <= y1) : 8 <= 5 + y0 + y1 :=
  Nat.le_trans (Nat.le_succ 8) (Nat.add_le_add (Nat.add_le_add_left h0 5) h1)

theorem noncube_surface_eight_floor_wide_slab (s0 y0 y1 : Nat)
    (hs : 6 <= s0) (h0 : 1 <= y0) (h1 : 1 <= y1) : 8 <= s0 + y0 + y1 :=
  Nat.add_le_add (Nat.add_le_add hs h0) h1

theorem noncube_incidence_pair_bound (k : Nat) (hk : 1 <= k)
    (hpair : 3 * k <= k * (k - 1)) : 4 <= k := by
  match k with
  | 0 => exact absurd hk (Nat.not_succ_le_zero 0)
  | 1 => exact absurd hpair (by decide)
  | 2 => exact absurd hpair (by decide)
  | 3 => exact absurd hpair (by decide)
  | n + 4 => exact Nat.le_add_left 4 n

theorem noncube_surface_eight_floor_extra_spatial (k : Nat) (hk : 1 <= k)
    (hpair : 3 * k <= k * (k - 1)) : 8 <= 4 + k :=
  Nat.add_le_add_left (noncube_incidence_pair_bound k hk hpair) 4

theorem noncube_surface_eight_floor_shifted_cube (y0 y1 : Nat)
    (h0 : 3 <= y0) (h1 : 3 <= y1) : 8 <= 4 + y0 + y1 :=
  Nat.le_trans (Nat.le_trans (Nat.le_succ 8) (Nat.le_succ 9))
    (Nat.add_le_add (Nat.add_le_add_left h0 4) h1)

theorem g0_cancellation_su2 : (1 * 2) * 3 = (2 * 2 - 1) * 2 := rfl
theorem g0_cancellation_sun (N : Nat) : (2 * N) * (N * N - 1) = (N * N - 1) * (2 * N) :=
  Nat.mul_comm (2 * N) (N * N - 1)

theorem crossover_su2_below_one : 2 < 3 := by decide
theorem crossover_sun_above_one_k (k : Nat) :
    (k + 3) * (k + 3) - 1 < (k + 3) * (k + 3) := by
  have hpos : 0 < (k + 3) * (k + 3) := Nat.mul_pos (Nat.succ_pos (k + 2)) (Nat.succ_pos (k + 2))
  exact Nat.sub_lt hpos (Nat.succ_pos 0)

structure GluelumpCertV2 where
  name        : String
  d           : Nat
  N           : Nat
  sigFundLo   : Nat
  sigFundHi   : Nat
  sigAdjLo    : Nat
  sigAdjHi    : Nat
  eGlLo       : Nat
  eGlHi       : Nat
  rBreakLo    : Nat
  rBreakHi    : Nat
  rFundLo     : Nat
  rFundHi     : Nat
  remLeadHi   : Nat
  deltaSlabHi : Nat
  scrUbHi     : Nat
  deriving Repr

def SCALE : Nat := 1000000000000

def certValid (c : GluelumpCertV2) : Bool :=
  (c.d >= 3) && (c.N >= 2) &&
  (0 < c.sigFundLo) && (c.sigFundLo < c.sigFundHi) &&
  (0 < c.sigAdjLo) && (c.sigAdjLo < c.sigAdjHi) &&
  (0 < c.eGlLo) && (c.eGlLo < c.eGlHi) &&
  (0 < c.rBreakLo) && (c.rBreakLo < c.rBreakHi) &&
  (0 < c.rFundLo) && (c.rFundLo < c.rFundHi) &&
  (c.rBreakLo * c.sigAdjHi <= 2 * c.eGlLo * SCALE) &&
  (2 * c.eGlHi * SCALE <= c.rBreakHi * c.sigAdjLo) &&
  (c.rFundLo * c.sigFundHi <= c.eGlLo * SCALE) &&
  (c.eGlHi * SCALE <= c.rFundHi * c.sigFundLo) &&
  (2 * c.eGlLo < c.scrUbHi) &&
  (c.remLeadHi < 10000000000) &&
  (c.deltaSlabHi < 10000000000) &&
  (if c.N == 2 then c.rBreakHi < 4 * SCALE else 4 * SCALE < c.rBreakLo)

def allCerts : List GluelumpCertV2 := [
  { name := "d3_su2_b1e-4", d := 3, N := 2, sigFundLo := 6860166836802, sigFundHi := 10596634735817, sigAdjLo := 21598734574925, sigAdjHi := 21598734574926, eGlLo := 42386324432343, eGlHi := 42387846068720, rBreakLo := 3924889607333, rBreakHi := 3925030507846, rFundLo := 3999979756693, rFundHi := 6178836036659, remLeadHi := 1306280325, deltaSlabHi := 214524715, scrUbHi := 84775077868102 },
  { name := "d3_su2_b1e-6", d := 3, N := 2, sigFundLo := 11465337023519, sigFundHi := 15201804919085, sigAdjLo := 30809074946276, sigAdjHi := 30809074946277, eGlLo := 60807217676286, eGlHi := 60807219676350, rBreakLo := 3947357574501, rBreakHi := 3947357704338, rFundLo := 3999999868433, rFundHi := 5303570191755, remLeadHi := 14, deltaSlabHi := 2000053, scrUbHi := 121614459352674 },
  { name := "d3_su2_b1e-8", d := 3, N := 2, sigFundLo := 16070507209507, sigFundHi := 19806975105073, sigAdjLo := 40019415318252, sigAdjHi := 40019415318253, eGlLo := 79227900400289, eGlHi := 79227900420290, rBreakLo := 3959473159226, rBreakHi := 3959473160227, rFundLo := 3999999998990, rFundHi := 4930018660110, remLeadHi := 1, deltaSlabHi := 20001, scrUbHi := 158455801040579 },
  { name := "d3_su3_b1e-4", d := 3, N := 3, sigFundLo := 7510821202999, sigFundHi := 12100703796975, sigAdjLo := 24083630113038, sigAdjHi := 24083630113039, eGlLo := 48402271243271, eGlHi := 48407779447373, rBreakLo := 4019516245357, rBreakHi := 4019973668436, rFundLo := 3999955048513, rFundHi := 6445071469422, remLeadHi := 4960251497, deltaSlabHi := 544090987, scrUbHi := 96807630372590 },
  { name := "d3_su3_b1e-6", d := 3, N := 3, sigFundLo := 12116009264325, sigFundHi := 16705882232528, sigAdjLo := 33293981484953, sigAdjHi := 33293981484954, eGlLo := 66823526930017, eGlHi := 66823528846825, rBreakLo := 4014150543107, rBreakHi := 4014150658252, rFundLo := 3999999880276, rFundHi := 5515308497129, remLeadHi := 50, deltaSlabHi := 2000093, scrUbHi := 133647077860217 },
  { name := "d3_su3_b1e-8", d := 3, N := 3, sigFundLo := 16721179629063, sigFundHi := 21311052501016, sigAdjLo := 42504321966929, sigAdjHi := 42504321966930, eGlLo := 85244209984060, eGlHi := 85244210003228, rBreakLo := 4011084333982, rBreakHi := 4011084334885, rFundLo := 3999999999061, rFundHi := 5097978246408, remLeadHi := 1, deltaSlabHi := 20001, scrUbHi := 170488420208122 },
  { name := "d3_su4_b1e-4", d := 3, N := 4, sigFundLo := 7759983660729, sigFundHi := 12676076274955, sigAdjLo := 25287614028375, sigAdjHi := 25287614028376, eGlLo := 50700797157460, eGlHi := 50710726445286, rBreakLo := 4009931273117, rBreakHi := 4010716581516, rFundLo := 3999723262760, rFundHi := 6534901188249, remLeadHi := 6400773527, deltaSlabHi := 3514101567, scrUbHi := 101410610197999 },
  { name := "d3_su4_b1e-7", d := 3, N := 4, sigFundLo := 14667738940369, sigFundHi := 19583831553759, sigAdjLo := 39103124586378, sigAdjHi := 39103124586379, eGlLo := 78335326015031, eGlHi := 78335326215033, rBreakLo := 4006601868451, rBreakHi := 4006601878681, rFundLo := 3999999989787, rFundHi := 5340654516249, remLeadHi := 1, deltaSlabHi := 200001, scrUbHi := 156670654430065 },
  { name := "d4_su2_b1e-5", d := 4, N := 2, sigFundLo := 8520336592858, sigFundHi := 12899219826099, sigAdjLo := 26203904760294, sigAdjHi := 26203904760295, eGlLo := 51596857539115, eGlHi := 51596895956587, rBreakLo := 3938104493288, rBreakHi := 3938107425484, rFundLo := 3999998312666, rFundHi := 6055734464744, remLeadHi := 16652067, deltaSlabHi := 21765499, scrUbHi := 103194278608755 },
  { name := "d4_su2_b1e-7", d := 4, N := 2, sigFundLo := 13125506778864, sigFundHi := 17504390012079, sigAdjLo := 35414245132264, sigAdjHi := 35414245132265, eGlLo := 70017559848304, eGlHi := 70017560048314, rBreakLo := 3954203151121, rBreakHi := 3954203162418, rFundLo := 3999999988573, rFundHi := 5334465268882, remLeadHi := 1, deltaSlabHi := 200009, scrUbHi := 140035125296626 },
  { name := "d4_su2_b1e-10", d := 4, N := 2, sigFundLo := 20033262057599, sigFundHi := 24412145291061, sigAdjLo := 49229755690228, sigAdjHi := 49229755690229, eGlLo := 97648581164041, eGlHi := 97648581164242, rBreakLo := 3967055281707, rBreakHi := 3967055281716, rFundLo := 3999999999991, rFundHi := 4874322558328, remLeadHi := 1, deltaSlabHi := 201, scrUbHi := 195297162333683 },
  { name := "d4_su3_b1e-5", d := 4, N := 3, sigFundLo := 9075930214947, sigFundHi := 14403296389535, sigAdjLo := 28688810298965, sigAdjHi := 28688810298966, eGlLo := 57613153600762, eGlHi := 57613320012787, rBreakLo := 4016419851529, rBreakHi := 4016431452710, rFundLo := 3999997781245, rFundHi := 6347924526558, remLeadHi := 135278836, deltaSlabHi := 31957882, scrUbHi := 115226891116268 },
  { name := "d4_su3_b1e-7", d := 4, N := 3, sigFundLo := 13681102952093, sigFundHi := 19008467400522, sigAdjLo := 37899151770941, sigAdjHi := 37899151770942, eGlLo := 76033869402074, eGlHi := 76033869593753, rBreakLo := 4012431194324, rBreakHi := 4012431204440, rFundLo := 3999999989477, rFundHi := 5557583322047, remLeadHi := 2, deltaSlabHi := 200010, scrUbHi := 152067744404170 },
  { name := "d4_su3_b1e-10", d := 4, N := 3, sigFundLo := 20588858250041, sigFundHi := 25916222687829, sigAdjLo := 51714662340005, sigAdjHi := 51714662340006, eGlLo := 103664890751113, eGlHi := 103664890751305, rBreakLo := 4009110223694, rBreakHi := 4009110223702, rFundLo := 3999999999992, rFundHi := 5034999488187, remLeadHi := 1, deltaSlabHi := 201, scrUbHi := 207329781507827 },
  { name := "d4_su4_b1e-5", d := 4, N := 4, sigFundLo := 9320876609486, sigFundHi := 14978661367771, sigAdjLo := 29892784214401, sigAdjHi := 29892784214402, eGlLo := 59914521593668, eGlHi := 59914826033092, rBreakLo := 4008627711887, rBreakHi := 4008648080645, rFundLo := 3999991729740, rFundHi := 6428024803174, remLeadHi := 180545714, deltaSlabHi := 123885084, scrUbHi := 119829810942158 },
  { name := "d4_su4_b1e-8", d := 4, N := 4, sigFundLo := 16228631888483, sigFundHi := 21886416646753, sigAdjLo := 43708294772366, sigAdjHi := 43708294772367, eGlLo := 87545666567008, eGlHi := 87545666587009, rBreakLo := 4005906294123, rBreakHi := 4005906295039, rFundLo := 3999999999086, rFundHi := 5394519216937, remLeadHi := 1, deltaSlabHi := 20001, scrUbHi := 175091333694017 },
  { name := "d5_su2_b1e-6", d := 5, N := 2, sigFundLo := 10409647938041, sigFundHi := 15201804919085, sigAdjLo := 30809074946276, sigAdjHi := 30809074946277, eGlLo := 60807213780016, eGlHi := 60807219716691, rBreakLo := 3947357321571, rBreakHi := 3947357706957, rFundLo := 3999999612130, rFundHi := 5841429035701, remLeadHi := 40354, deltaSlabHi := 5896339, scrUbHi := 121614523352674 },
  { name := "d5_su2_b1e-8", d := 5, N := 2, sigFundLo := 15014805328822, sigFundHi := 19806975105073, sigAdjLo := 40019415318252, sigAdjHi := 40019415318253, eGlLo := 79227900400284, eGlHi := 79227900420290, rBreakLo := 3959473159226, rBreakHi := 3959473160227, rFundLo := 3999999998989, rFundHi := 5276651856965, remLeadHi := 1, deltaSlabHi := 20005, scrUbHi := 158455801680579 },
  { name := "d5_su3_b1e-6", d := 5, N := 3, sigFundLo := 10891450682910, sigFundHi := 16705882232528, sigAdjLo := 33293981484953, sigAdjHi := 33293981484954, eGlLo := 66821947186208, eGlHi := 66823529438371, rBreakLo := 4014055646448, rBreakHi := 4014150693787, rFundLo := 3999905318145, rFundHi := 6135411285774, remLeadHi := 591596, deltaSlabHi := 1582995517, scrUbHi := 133647141860217 },
  { name := "d5_su3_b1e-8", d := 5, N := 3, sigFundLo := 15495970455287, sigFundHi := 21311052501016, sigAdjLo := 42504321966929, sigAdjHi := 42504321966930, eGlLo := 85244209982491, eGlHi := 85244210003228, rBreakLo := 4011084333909, rBreakHi := 4011084334885, rFundLo := 3999999998987, rFundHi := 5501056564944, remLeadHi := 1, deltaSlabHi := 21570, scrUbHi := 170488420848122 }
]

theorem all_20_certs_count : allCerts.length = 20 := rfl
theorem su2_count_is_8 : (allCerts.filter (fun c => c.N == 2)).length = 8 := by decide
theorem sun_count_is_12 : (allCerts.filter (fun c => c.N >= 3)).length = 12 := by decide
theorem all_20_certs_valid : allCerts.all certValid = true := by decide

end YMAdjointStringBreakingV2

#print axioms YMAdjointStringBreakingV2.entropy_double_count
#print axioms YMAdjointStringBreakingV2.lollipop_slab_four_floor
#print axioms YMAdjointStringBreakingV2.tube_floor_sum
#print axioms YMAdjointStringBreakingV2.winding_tube_floor
#print axioms YMAdjointStringBreakingV2.all_coupling_screening_coeff_k
#print axioms YMAdjointStringBreakingV2.n6_decomposition_d3
#print axioms YMAdjointStringBreakingV2.n6_decomposition_d4
#print axioms YMAdjointStringBreakingV2.n6_decomposition_d5
#print axioms YMAdjointStringBreakingV2.noncube_surface_eight_floor_multi_slab
#print axioms YMAdjointStringBreakingV2.noncube_surface_eight_floor_lollipop
#print axioms YMAdjointStringBreakingV2.noncube_surface_eight_floor_wide_slab
#print axioms YMAdjointStringBreakingV2.noncube_incidence_pair_bound
#print axioms YMAdjointStringBreakingV2.noncube_surface_eight_floor_extra_spatial
#print axioms YMAdjointStringBreakingV2.noncube_surface_eight_floor_shifted_cube
#print axioms YMAdjointStringBreakingV2.g0_cancellation_su2
#print axioms YMAdjointStringBreakingV2.g0_cancellation_sun
#print axioms YMAdjointStringBreakingV2.crossover_su2_below_one
#print axioms YMAdjointStringBreakingV2.crossover_sun_above_one_k
#print axioms YMAdjointStringBreakingV2.all_20_certs_count
#print axioms YMAdjointStringBreakingV2.su2_count_is_8
#print axioms YMAdjointStringBreakingV2.sun_count_is_12
#print axioms YMAdjointStringBreakingV2.all_20_certs_valid
