from __future__ import annotations

import importlib.util
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location(
    "verify_frontier_certificates",
    ROOT / "scripts" / "verify_frontier_certificates.py",
)
assert SPEC and SPEC.loader
verifier = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = verifier
SPEC.loader.exec_module(verifier)


def test_frontier_certificates_zero_float_ast_and_all_pillars_pass() -> None:
    res = verifier.run_all_certificates()
    assert res["certs"]["AST"] == {"float_literals": 0, "float_calls": 0, "ast_div": 0}
    assert res["certs"]["CERT-1"]["wf4_short_mirrors_site_rp_straddlers"] == 0
    assert res["certs"]["CERT-1"]["wf4_long_mirrors_asymmetric_straddlers"] == 0
    assert res["certs"]["CERT-2"]["d4_to_2d4star_bijection"] == 24
    assert res["certs"]["CERT-3"]["casimir_exceeds_N_checked_N4_to_N32"] is True
    assert res["certs"]["CERT-4"]["su5_center_closed"] is True
    assert res["certs"]["CERT-5"]["parametrix_crush_gt"] == 401446
    assert res["certs"]["CERT-6"]["d4_lt_z4_checked_N2_to_N64"] is True
    assert res["certs"]["CERT-7"]["cayley_sylvester_7pow_k_verified_steps"] == 12
    assert res["certs"]["CERT-8"]["fcc_defect_cancelled_to_zero"] is True
    assert res["certs"]["CERT-8"]["d4_k4_pinning_per_triangle"] == 3
    assert res["certs"]["CERT-9"]["b1_Q4"] == 17
    assert res["certs"]["CERT-9"]["cycle10_2p2x_eps_below_1000"] is True
    assert res["certs"]["CERT-10"]["finesite16_2step_contractive"] is True
    assert res["certs"]["CERT-10"]["su7_hk_first_zero_seed_gt_dk"] == "0.104268"
    assert res["certs"]["CERT-10"]["wf4_4link_loops_per_cell"] == 282
    assert res["certs"]["CERT-11"]["planar_squares_per_cell"] == 18
    assert res["certs"]["CERT-11"]["planar_rhombi_per_cell"] == 48
    assert res["certs"]["CERT-11"]["su6_center_obstruction_dim"] == 35
    assert res["certs"]["CERT-11"]["finesite16_12step_lt_1_over_75"] is True
    assert res["certs"]["CERT-12"]["b_2_sites_edges"] == [49, 264]
    assert res["certs"]["CERT-12"]["shell2_parents_per_site"] == 6
    assert res["certs"]["CERT-12"]["b_2_depth_mean_all"] == "16/11"
    assert res["certs"]["CERT-12"]["zero_slack_schur_gaps_verified"] is True
    assert res["certs"]["CERT-13"]["creutz_cancellation_exact"] is True
    assert res["certs"]["CERT-13"]["kstring_stability_pairs_N3_to_N32"] == 465
    assert res["certs"]["CERT-13"]["susceptibility_telescoping_checked_L"] == 16
    assert res["certs"]["CERT-14"]["hodge_landau_minimal_norm_exact"] is True
    assert res["certs"]["CERT-14"]["k4_bianchi_d2_zero"] is True
    assert res["certs"]["CERT-14"]["nk_3iter_below_1p32e_15"] is True
    assert res["certs"]["CERT-15"]["su2_clebsch_gordan_pairs_verified"] == 136
    assert res["certs"]["CERT-15"]["suN_tensor_splits_checked_N2_to_N32"] is True
    assert res["certs"]["CERT-15"]["gribov_small_field_interior_pos"] is True
    assert res["certs"]["CERT-16"]["center_orbits_Z2_Z3_Z4_vanish_exact"] is True
    assert res["certs"]["CERT-16"]["twoloop_beta_ratio_102_121_checked_N2_to_N64"] is True
    assert res["certs"]["CERT-16"]["gwp_af_flavor_ceilings"] == {"SU(2)": 10, "SU(3)": 16, "SU(4)": 21, "SU(5)": 27}
    assert res["certs"]["CERT-17"]["d4_vs_z4_conflict_footprint"] == [40, 54]
    assert res["certs"]["CERT-17"]["closed_loop_gauge_invariant"] is True
    assert res["certs"]["CERT-17"]["ym165_physical_links_b1"] == [96, 216]
    assert res["certs"]["CERT-18"]["d4_bfs_2step_and_3step_returns"] == [24, 192]
    assert res["certs"]["CERT-18"]["kallen_lehmann_ceiling_checked_t0_to_10"] is True
    assert res["certs"]["CERT-18"]["rg_physical_corr_length_conserved_8steps"] is True
    assert res["certs"]["CERT-19"]["sub_million_unified_exist_thresholds"] == [728584, 920005]
    assert res["certs"]["CERT-19"]["su2_to_su10_hk_gt_dk_count"] == 9
    assert res["certs"]["CERT-19"]["symanzik_d4_beats_z4_lw_tree_level"] is True
    assert res["certs"]["CERT-20"]["six_plane_glueball_parseval_exact"] is True
    assert res["certs"]["CERT-20"]["bps_self_dual_saturation_exact"] is True
    assert res["certs"]["CERT-21"]["su2_jacobi_and_killing_exact"] is True
    assert res["certs"]["CERT-21"]["suN_casimir_hierarchy_checked_N2_to_N64"] is True
    assert res["certs"]["CERT-22"]["balaban_nonabelian_coercivity_exact"] is True
    assert res["certs"]["CERT-22"]["zero_mode_parseval_split_exact"] is True
    assert res["certs"]["CERT-22"]["d4_torus_cellcomplex_checked_L2_to_L16"] is True
    assert res["certs"]["CERT-23"]["watson_bessel_all_n0_to_100_exact"] is True
    assert res["certs"]["CERT-23"]["q4_krawtchouk_spectra_exact"] is True
    assert res["certs"]["CERT-23"]["q4_krawtchouk_s_diff_frob_sq"] == 1040
    assert res["certs"]["CERT-24"]["cell24_wf4_triality_order"] == 1152
    assert res["certs"]["CERT-24"]["wilson_flow_uv_faster_than_ir_t1_to_9"] is True
    assert res["certs"]["CERT-25"]["ym175_octahedral_beats_equatorial"] is True
    assert res["certs"]["CERT-25"]["bicentennial_200_module_seal"] == 200
    assert res["certs"]["CERT-26"]["cycle12_unconditional_exist"] == [448508, 561890]
    assert res["certs"]["CERT-26"]["cycle12_sym_square_10x_live_isotropy"] is True
    assert res["certs"]["CERT-26"]["ym173_ym176_core_identities_exact"] is True
    assert res["certs"]["CERT-27"]["d4_256tuple_4th_order_isotropy_exact"] is True
    assert res["certs"]["CERT-27"]["rp_log_convexity_checked_t1_to_12"] is True
    assert res["certs"]["CERT-27"]["ym169_k4_duality_and_16cell_exact"] is True
    assert res["certs"]["CERT-27"]["sixty_bridge_milestone_seal"] == 60
    assert res["certs"]["CERT-28"]["creutz_string_tension_isolation_exact"] is True
    assert res["certs"]["CERT-28"]["weighted_popoviciu_variance_ceiling_exact"] is True
    assert res["certs"]["CERT-28"]["q3_and_k4_discrete_bianchi_zero"] is True
    assert res["certs"]["CERT-28"]["fifteen_hundred_theorem_milestone"] == 1501
    assert res["certs"]["CERT-29"]["euler_four_square_and_cayley_exact"] is True
    assert res["certs"]["CERT-29"]["su2_chebyshev_turan_det1_exact"] is True
    assert res["certs"]["CERT-29"]["twoloop_beta_scheme_invariance_and_3loop_comp_exact"] is True
    assert res["certs"]["CERT-29"]["ym177_all_rank_suN_contraction_exact"] is True
    assert res["certs"]["CERT-29"]["seventy_bridge_milestone_seal"] == 70
    assert res["certs"]["CERT-30"]["mat2_cayley_hamilton_and_frobenius_exact"] is True
    assert res["certs"]["CERT-30"]["sylvester_psd_and_rayleigh_ceiling_exact"] is True
    assert res["certs"]["CERT-30"]["binomial_log_concavity_checked_n0_to_14"] is True
    assert res["certs"]["CERT-30"]["discrete_poincare_and_gram_cs_exact"] is True
    assert res["certs"]["CERT-30"]["eighty_bridge_milestone_seal"] == 80
    assert res["certs"]["CERT-31"]["so3_rodrigues_cubic_minimal_poly_exact"] is True
    assert res["certs"]["CERT-31"]["perron_frobenius_collatz_wielandt_exact"] is True
    assert res["certs"]["CERT-31"]["gershgorin_4d_hessian_coercivity_exact"] is True
    assert res["certs"]["CERT-31"]["ninety_bridge_milestone_seal"] == 90
    assert res["certs"]["CERT-32"]["vandermonde_4x4_superfactorial_12_exact"] is True
    assert res["certs"]["CERT-32"]["mat2_jacobi_identity_exact"] is True
    assert res["certs"]["CERT-32"]["sylvester_3x3_ldl_and_jacobi_minor_exact"] is True
    assert res["certs"]["CERT-32"]["hundred_bridge_century_milestone_seal"] == 100
    assert res["certs"]["CERT-33"]["cauchy_binet_4d_and_gr24_plucker_exact"] is True
    assert res["certs"]["CERT-33"]["newton_maclaurin_4var_global_sos_exact"] is True
    assert res["certs"]["CERT-33"]["ym178_allrank_lichnerowicz_weingarten_casimir_exact"] is True
    assert res["certs"]["CERT-33"]["one_hundred_ten_bridge_seal"] == 110
    assert res["certs"]["CERT-34"]["z4_fourier_convolution_theorem_exact"] is True
    assert res["certs"]["CERT-34"]["quaternion_assoc_and_su2_adjoint_hom_exact"] is True
    assert res["certs"]["CERT-34"]["su3_a2_cartan_and_z4_heatflow_contraction_exact"] is True
    assert res["certs"]["CERT-34"]["one_hundred_twenty_bridge_milestone_seal"] == 120
    assert res["certs"]["CERT-35"]["cycle13_sub100k_balaban_thresholds"] == [99177, 93753, 91495]
    assert res["certs"]["CERT-35"]["cycle13_curlmismatch_lt_inv_sqrt2"] is True
    assert res["certs"]["CERT-35"]["mat3_su3_jacobi_identity_exact"] is True
    assert res["certs"]["CERT-35"]["one_hundred_thirty_bridge_seal"] == 130
    assert res["certs"]["CERT-36"]["os_reflection_positivity_and_cs_exact"] is True
    assert res["certs"]["CERT-36"]["transfer_matrix_hankel_logconv_t0_to_9_exact"] is True
    assert res["certs"]["CERT-36"]["wilson_creutz_and_gks2_connected_exact"] is True
    assert res["certs"]["CERT-36"]["spin4_so4_and_su3_z3_polyakov_zero_exact"] is True
    assert res["certs"]["CERT-36"]["kotecky_preiss_and_bakry_emery_cd2_bochner_exact"] is True
    assert res["certs"]["CERT-36"]["one_hundred_forty_bridge_1801_seal"] == [140, 294, 1801]
    assert res["certs"]["CERT-37"]["elitzur_and_peierls_and_vafa_witten_exact"] is True
    assert res["certs"]["CERT-37"]["nonabelian_su2_wilson_plaquette_gauge_invariant"] is True
    assert res["certs"]["CERT-37"]["efron_stein_and_fk_k3_triangle_exact"] is True
    assert res["certs"]["CERT-37"]["hmc_leapfrog_reversible_liouville_shadow_exact"] is True
    assert res["certs"]["CERT-37"]["gww_third_order_transition_at_half_exact"] is True
    assert res["certs"]["CERT-37"]["one_hundred_fifty_bridge_304_module_seal"] == [150, 304, 1841]
    assert res["certs"]["CERT-38"]["gauss_law_and_pauli_fierz_su2_exact"] is True
    assert res["certs"]["CERT-38"]["luscher_weisz_and_wilson_15_doublers_exact"] is True
    assert res["certs"]["CERT-38"]["dirac_gamma_4d_euclidean_clifford_and_g5_trace4"] is True
    assert res["certs"]["CERT-38"]["caswell_banks_zaks_su3_window_9_to_16"] == list(range(9, 17))
    assert res["certs"]["CERT-38"]["ym179_and_160_bridge_315_module_seal"] == [160, 315, 1881, 231]
    assert res["certs"]["CERT-39"]["transfer_matrix_pf_and_su3_gellmann_casimir_4_3_exact"] is True
    assert res["certs"]["CERT-39"]["strang_suzuki_and_d4_wilson_flow_threshold_exact"] is True
    assert res["certs"]["CERT-39"]["kogut_susskind_4d_plaquette_minus_one_all_12_pairs"] is True
    assert res["certs"]["CERT-39"]["hodge_c4_dobrushin_and_4d_ir_lt_quarter_exact"] is True
    assert res["certs"]["CERT-39"]["one_hundred_seventy_bridge_325_module_seal"] == [170, 325, 1918]
    assert res["certs"]["CERT-40"]["su2_peter_weyl_chebyshev_and_kw_bkt_brackets_exact"] is True
    assert res["certs"]["CERT-40"]["os_three_time_cone_and_hankel_logconv_exact"] is True
    assert res["certs"]["CERT-40"]["gribov_horizon_bpst_bogomolnyi_and_weingarten_s2_exact"] is True
    assert res["certs"]["CERT-40"]["one_hundred_eighty_bridge_335_module_seal"] == [180, 335, 1954]
    assert res["certs"]["CERT-41"]["ym179_all_rank_envelope_and_ward_takahashi_exact"] is True
    assert res["certs"]["CERT-41"]["thooft_planar_and_schwinger_inv_pi_bracket_exact"] is True
    assert res["certs"]["CERT-41"]["kstring_casimir_scaling_and_binding_subadditivity_exact"] is True
    assert res["certs"]["CERT-41"]["luscher_bachas_concavity_and_creutz_isolation_exact"] is True
    assert res["certs"]["CERT-41"]["one_hundred_ninety_bridge_345_module_seal"] == [190, 345, 1989]
    assert res["certs"]["CERT-42"]["su2_jacobi_bianchi_and_lagrange_norm_exact"] is True
    assert res["certs"]["CERT-42"]["wilson_kadanoff_split_and_polyakov_nambu_goto_exact"] is True
    assert res["certs"]["CERT-42"]["d4_24cell_root_spectrum_isotropy_and_euler_zero_exact"] is True
    assert res["certs"]["CERT-42"]["bicentennial_200_bridge_355_module_2026_theorem_seal"] == [200, 355, 2026]
    assert res["certs"]["CERT-43"]["stress_tensor_d4_and_cube3_bianchi_zero_exact"] is True
    assert res["certs"]["CERT-43"]["wick_vs_ising_lebowitz_and_lee_yang_unit_circle_exact"] is True
    assert res["certs"]["CERT-43"]["su2_cassini_turan_and_su3_weyl_dims_exact"] is True
    assert res["certs"]["CERT-43"]["two_hundred_ten_bridge_365_module_2060_seal"] == [210, 365, 2060]
    assert res["certs"]["CERT-44"]["njl_brst_and_lepage_tadpole_exact"] is True
    assert res["certs"]["CERT-44"]["wegner_3d_4d_self_duality_and_bracket_exact"] is True
    assert res["certs"]["CERT-44"]["sp2_sl2_symplectic_and_heat_trace_cooling_exact"] is True
    assert res["certs"]["CERT-44"]["ym180_b16_conservation_and_2100_theorems_seal"] == [220, 376, 2100, 232]
    assert res["certs"]["CERT-45"]["wilson_crossover_and_k3_aharonov_bohm_gap1_exact"] is True
    assert res["certs"]["CERT-45"]["eisenstein_norm_mult_and_suN_casimir_hierarchy_exact"] is True
    assert res["certs"]["CERT-45"]["dyson_factorial_chebT_and_poincare_recurrence_exact"] is True
    assert res["certs"]["CERT-45"]["two_hundred_thirty_bridge_386_module_2135_seal"] == [230, 386, 2135]
    assert res["certs"]["CERT-46"]["os_three_mode_hankel_and_4d_hodge_splitting_exact"] is True
    assert res["certs"]["CERT-46"]["symanzik_three_level_o4_and_luscher_weisz_exact"] is True
    assert res["certs"]["CERT-46"]["majorana_clifford_cl31_and_gamma5_over_z_exact"] is True
    assert res["certs"]["CERT-46"]["e8_240_bridge_396_module_2171_theorem_seal"] == [240, 396, 2171]
    assert res["certs"]["CERT-47"]["d4_honeycomb_euler_zero_and_mandelstam_exact"] is True
    assert res["certs"]["CERT-47"]["cayley_hamilton_su2_winding_and_banks_zaks_exact"] is True
    assert res["certs"]["CERT-47"]["cauchy_schwarz_and_all_dim_torus_euler_exact"] is True
    assert res["certs"]["CERT-47"]["two_hundred_fifty_bridge_406_module_2207_seal"] == [250, 406, 2207]
    assert res["certs"]["CERT-48"]["euler_four_square_and_su3_casimir_cg_exact"] is True
    assert res["certs"]["CERT-48"]["hmc_leapfrog_shadow_hamiltonian_and_cfl_exact"] is True
    assert res["certs"]["CERT-48"]["ising_1d_zn_and_dft4_parseval_exact"] is True
    assert res["certs"]["CERT-48"]["two_hundred_sixty_bridge_416_module_2242_seal"] == [260, 416, 2242]
    assert res["certs"]["CERT-49"]["ym180_b16_conservation_and_stein_lift_exact"] is True
    assert res["certs"]["CERT-49"]["chebU_cassini_and_fibonacci_lucas_pell_exact"] is True
    assert res["certs"]["CERT-49"]["legendre_bonnet_and_hadamard_h4_k4_exact"] is True
    assert res["certs"]["CERT-49"]["two_hundred_seventy_bridge_426_module_2277_seal"] == [270, 426, 2277]
    assert res["certs"]["CERT-50"]["ring4_moore_penrose_green_and_weyl_a2_exact"] is True
    assert res["certs"]["CERT-50"]["large_n_planar_catalan_wigner_moments_exact"] is True
    assert res["certs"]["CERT-50"]["feynman_momentum_shift_and_det3_exact"] is True
    assert res["certs"]["CERT-50"]["half_century_cert50_280_bridge_436_module_2311_seal"] == [280, 436, 2311, 50]
    assert res["certs"]["CERT-51"]["d4_even_integral_lattice_and_brahmagupta_exact"] is True
    assert res["certs"]["CERT-51"]["bernoulli_amgm_and_4d_lagrange_6plane_exact"] is True
    assert res["certs"]["CERT-51"]["balaban_rg_contractive_trap_and_sylvester_exact"] is True
    assert res["certs"]["CERT-51"]["two_hundred_ninety_bridge_446_module_2345_seal"] == [290, 446, 2345]
    assert res["certs"]["CERT-52"]["pauli_zi_vandermonde_lorentz_hermite_exact"] is True
    assert res["certs"]["CERT-52"]["kw_2d_ising_6digit_and_wf4_triality_1152_exact"] is True
    assert res["certs"]["CERT-52"]["tricentennial_300_bridge_456_module_2379_seal"] == [300, 456, 2379, 52]
    assert res["certs"]["CERT-53"]["laguerre_and_octonion_eight_square_trace_exact"] is True
    assert res["certs"]["CERT-53"]["exceptional_g2_f4_e8_unimodular_trilogy_exact"] is True
    assert res["certs"]["CERT-53"]["cycle14_uncond_sub100k_and_ym181_b64_exact"] is True
    assert res["certs"]["CERT-53"]["three_hundred_ten_bridge_468_module_2422_seal"] == [310, 468, 2422]
    assert res["certs"]["CERT-54"]["all_five_exceptional_lie_algebras_and_catalan_hankel_exact"] is True
    assert res["certs"]["CERT-54"]["fejer_positivity_and_sharp_c4_sobolev_5_16_exact"] is True
    assert res["certs"]["CERT-54"]["onsager_8digit_and_cycle13_14_balaban_telescoping_exact"] is True
    assert res["certs"]["CERT-54"]["three_hundred_twenty_bridge_478_module_2456_seal"] == [320, 478, 2456, 54]
    assert res["certs"]["CERT-55"]["c6_greens_and_sharp_poincare_gap1_exact"] is True
    assert res["certs"]["CERT-55"]["q3_krawtchouk_and_su2_spin2_character_exact"] is True
    assert res["certs"]["CERT-55"]["bessel_cf_nielsen_ninomiya_and_schur3_exact"] is True
    assert res["certs"]["CERT-55"]["three_hundred_thirty_bridge_488_module_2488_seal"] == [330, 488, 2488]
    assert res["certs"]["CERT-56"]["su3_fabc_casimir3_and_dabc_anomaly_5_3_exact"] is True
    assert res["certs"]["CERT-56"]["chebyshev_semigroup_and_d4_nonabelian_su2_triangle_exact"] is True
    assert res["certs"]["CERT-56"]["all_6_regular_4polytopes_and_su3_z3_potts_exact"] is True
    assert res["certs"]["CERT-56"]["breaking_2500_thms_340_bridge_498_module_2521_seal"] == [340, 498, 2521, 56]
    assert res["certs"]["CERT-57"]["clover_weyl_character_and_symanzik4d_exact"] is True
    assert res["certs"]["CERT-57"]["gram3_det_equals_squared_volume_exact"] is True
    assert res["certs"]["CERT-57"]["d4_b16_b64_cycle13_ym180_record_ladder_exact"] is True
    assert res["certs"]["CERT-57"]["breaking_500_modules_350_bridge_508_module_2555_seal"] == [350, 508, 2555]
    assert res["certs"]["CERT-58"]["su2_adjoint_isometry_and_chiral_projectors_exact"] is True
    assert res["certs"]["CERT-58"]["transfer_log_convex_and_bell_cumulants_exact"] is True
    assert res["certs"]["CERT-58"]["full_360_circle_24_divisors_and_wf4_commensurable"] is True
    assert res["certs"]["CERT-58"]["full_circle_360_bridge_518_module_2588_seal"] == [360, 518, 2588, 58]
    assert res["certs"]["CERT-59"]["dirichlet4_tent_greens_and_su3_cubic_pure_gluon_exact"] is True
    assert res["certs"]["CERT-59"]["ym_dominant_energy_condition_and_pell10_exact"] is True
    assert res["certs"]["CERT-59"]["exceptional_weyl_indices_and_ym182_hk_1365_dk_exact"] is True
    assert res["certs"]["CERT-59"]["breaking_2600_thms_370_bridge_529_module_2624_seal"] == [370, 529, 2624]
    assert res["certs"]["CERT-60"]["su4_tensor_and_all_rank_kstring_binding_exact"] is True
    assert res["certs"]["CERT-60"]["gaussian_cumulants_4_6_8_zero_and_4actions_exact"] is True
    assert res["certs"]["CERT-60"]["traceless_mat2_clifford_and_multistep_creutz_exact"] is True
    assert res["certs"]["CERT-60"]["cert60_380_bridge_539_module_2656_ym182_seal"] == [380, 539, 2656, 60]
    assert res["certs"]["CERT-61"]["dirac_slash_4d_and_heat_cfl_l2_dissipation_exact"] is True
    assert res["certs"]["CERT-61"]["ks_192_plaquettes_and_cheb_lobatto_orthogonality_exact"] is True
    assert res["certs"]["CERT-61"]["d4_24roots_spherical_4design_3to1_and_192_returns_exact"] is True
    assert res["certs"]["CERT-61"]["three_hundred_ninety_bridge_549_module_2688_seal"] == [390, 549, 2688]
    assert res["certs"]["CERT-62"]["all_5_platonic_solids_and_cauchy_binet_2x3_exact"] is True
    assert res["certs"]["CERT-62"]["d4_mcrg_volume_tower_and_24cell_orbit_stabilizer_exact"] is True
    assert res["certs"]["CERT-62"]["quadricentennial_400_bridge_559_module_2720_seal"] == [400, 559, 2720, 62]
    assert res["certs"]["CERT-63"]["hopf_s3_to_s2_and_vandermonde4_exact"] is True
    assert res["certs"]["CERT-63"]["d4_gram_inverse_two_dual_and_bernoulli_exact"] is True
    assert res["certs"]["CERT-63"]["su2_haar_catalan_moments_c1_to_c4_exact"] is True
    assert res["certs"]["CERT-63"]["four_hundred_ten_bridge_569_module_2750_seal"] == [410, 569, 2750]
    assert res["certs"]["CERT-64"]["nicomachus_sp2_and_su3_hadron_singlets_exact"] is True
    assert res["certs"]["CERT-64"]["karamata_quartic_and_dirac_traces_exact"] is True
    assert res["certs"]["CERT-64"]["four_twenty_bridge_579_module_2780_seal"] == [420, 579, 2780, 64]
    assert res["certs"]["CERT-65"]["cycle14_uncond_sub100k_and_b16_sym_square_exact"] is True
    assert res["certs"]["CERT-65"]["cycle15_os94k_purew1_sym2loop_and_ym183_exact"] is True
    assert res["certs"]["CERT-65"]["d4_576_five_shells_and_pfaffian_fib_lucas_exact"] is True
    assert res["certs"]["CERT-65"]["four_thirty_bridge_591_module_2820_seal"] == [430, 591, 2820]
    assert res["certs"]["CERT-66"]["wf4_index_lattice_and_d4_root_profile_exact"] is True
    assert res["certs"]["CERT-66"]["cayley_hamilton_newton_maclaurin_exact"] is True
    assert res["certs"]["CERT-66"]["four_forty_bridge_601_module_2850_seal"] == [440, 601, 2850, 66]
    assert res["certs"]["CERT-67"]["thooft_so4_su2l_su2r_and_24cell_1152_exact"] is True
    assert res["certs"]["CERT-67"]["circulant4_c4_and_symanzik_4actions_exact"] is True
    assert res["certs"]["CERT-67"]["four_fifty_bridge_611_module_2880_seal"] == [450, 611, 2880]
    assert res["certs"]["CERT-68"]["ym181_b64_and_d4_index4_conformal_similarity_exact"] is True
    assert res["certs"]["CERT-68"]["su3_3_8_10_weight_diagrams_and_householder_4d_exact"] is True
    assert res["certs"]["CERT-68"]["four_sixty_bridge_621_module_2910_seal"] == [460, 621, 2910, 68]
    assert res["certs"]["CERT-69"]["k4_gap4_and_d4_16_9_plaquette_stiffness_exact"] is True
    assert res["certs"]["CERT-69"]["sun_asymptotic_freedom_and_all_integer_schur4_exact"] is True
    assert res["certs"]["CERT-69"]["ym184_su3_b16_wilson_hk_exact"] is True
    assert res["certs"]["CERT-69"]["four_seventy_bridge_632_module_2945_seal"] == [470, 632, 2945]
    assert res["certs"]["CERT-70"]["f4_48roots_and_sl2z_s_duality_exact"] is True
    assert res["certs"]["CERT-70"]["heron_k3_circulant_and_mengoli_telescoping_exact"] is True
    assert res["certs"]["CERT-70"]["cert70_480_bridge_642_module_2975_seal"] == [480, 642, 2975, 70]
    assert res["certs"]["CERT-71"]["d4_honeycomb_euler_zero_and_q3_kirchhoff_384_exact"] is True
    assert res["certs"]["CERT-71"]["sun_fund_adj_and_adhm_4nk_moduli_exact"] is True
    assert res["certs"]["CERT-71"]["four_ninety_bridge_652_module_3005_seal"] == [490, 652, 3005]
    assert res["certs"]["CERT-72"]["d4_192_triangles_and_q4_kirchhoff_42467328_exact"] is True
    assert res["certs"]["CERT-72"]["sun_two_gluon_adj_split_and_caswell_jones_exact"] is True
    assert res["certs"]["CERT-72"]["fibonacci_addition_and_psd_trace_bounds_exact"] is True
    assert res["certs"]["CERT-72"]["half_millennium_500_bridge_662_module_3035_seal"] == [500, 662, 3035, 72]
    assert res["certs"]["CERT-73"]["k4_boundary_oh48_and_c5_golden_exact"] is True
    assert res["certs"]["CERT-73"]["odd_cubes_su2_casimir_and_creutz_ab_exact"] is True
    assert res["certs"]["CERT-73"]["five_ten_bridge_672_module_3065_seal"] == [510, 672, 3065]
    assert res["certs"]["CERT-74"]["d4_even_subgroup_600cell_and_c6_minpoly_exact"] is True
    assert res["certs"]["CERT-74"]["balaban_c7_to_c14_collapse_and_b16_ascent_exact"] is True
    assert res["certs"]["CERT-74"]["breaking_2000_bridge_thms_520_bridge_682_module_3095_seal"] == [520, 682, 3095, 74]
    assert res["certs"]["CERT-75"]["cell24_weyl_tower_k33_and_su3_exact"] is True
    assert res["certs"]["CERT-75"]["cycle16_wv16_shatters_1twelfth_banach_rgfp_qos_exact"] is True
    assert res["certs"]["CERT-75"]["five_thirty_bridge_693_module_3130_seal"] == [530, 693, 3130]
    assert res["certs"]["CERT-76"]["d4_theta_octahedron_384_and_twoloop_exact"] is True
    assert res["certs"]["CERT-76"]["breaking_700_modules_540_bridge_703_module_3160_seal"] == [540, 703, 3160, 76]
    assert res["certs"]["CERT-77"]["petersen_2000_q3_384_s4_and_banks_zaks_exact"] is True
    assert res["certs"]["CERT-77"]["five_fifty_bridge_713_module_3190_seal"] == [550, 713, 3190]
    assert res["certs"]["CERT-78"]["prism_75_bell_877_pell_and_casimir_exact"] is True
    assert res["certs"]["CERT-78"]["five_sixty_bridge_723_module_3220_seal"] == [560, 723, 3220, 78]
    assert res["certs"]["CERT-79"]["cell5_cell16_fricke_markov_and_casimir_exact"] is True
    assert res["certs"]["CERT-79"]["ym185_ghostfree_o4_symanzik_octahedral_sos_exact"] is True
    assert res["certs"]["CERT-79"]["five_seventy_bridge_734_module_3255_seal"] == [570, 734, 3255]
    assert res["certs"]["CERT-80"]["h4_14400_wheel_w6_320_and_b64_exact"] is True
    assert res["certs"]["CERT-80"]["octogesimal_cert80_580_bridge_744_module_3285_seal"] == [580, 744, 3285, 80]
    assert res["certs"]["CERT-81"]["w4_45_mobius_m8_392_lorentz_and_dirac_cl40_exact"] is True
    assert res["certs"]["CERT-81"]["breaking_750_mods_590_bridge_754_module_3315_seal"] == [590, 754, 3315]
    assert res["certs"]["CERT-82"]["d4_24_roots_spherical_4design_all_256_tuples_exact"] is True
    assert res["certs"]["CERT-82"]["k44_4096_trees_and_su3_mass_anom_8_11_exact"] is True
    assert res["certs"]["CERT-82"]["sexacentennial_600_bridge_764_module_3345_grand_seal"] == [600, 764, 3345, 82]
    assert res["certs"]["CERT-83"]["d4_long_roots_f4_48_c8_and_lambda_51_121_exact"] is True
    assert res["certs"]["CERT-83"]["six_ten_bridge_774_module_3375_seal"] == [610, 774, 3375]
    assert res["certs"]["CERT-84"]["d4_shell3_96_4design_c7_and_16_9_exact"] is True
    assert res["certs"]["CERT-84"]["six_twenty_bridge_784_module_3405_seal"] == [620, 784, 3405, 84]
    assert res["certs"]["CERT-85"]["coxeter_rank3_4_k6_1296_and_kstring_binding_exact"] is True
    assert res["certs"]["CERT-85"]["six_thirty_bridge_794_module_3435_seal"] == [630, 794, 3435]
    assert res["certs"]["CERT-86"]["d4_dual_t33_11664_and_bessel_beta2_exact"] is True
    assert res["certs"]["CERT-86"]["breaking_800_modules_640_bridge_804_module_3465_seal"] == [640, 804, 3465, 86]
    assert res["certs"]["CERT-87"]["d4_shell4_j52_2048000_and_e8_triality_exact"] is True
    assert res["certs"]["CERT-87"]["cycle17_wv16_hk014485_banach_1e5_symchair_and_ym188_alln_exact"] is True
    assert res["certs"]["CERT-87"]["breaking_3500_theorems_650_bridge_816_mod_3505_seal"] == [650, 816, 3505]
    assert res["certs"]["CERT-88"]["eight_vertex_tower_icosahedron_5184000_and_sl2z_exact"] is True
    assert res["certs"]["CERT-88"]["six_sixty_bridge_826_module_3535_seal"] == [660, 826, 3535, 88]
    assert res["certs"]["CERT-89"]["d4_shell5_144_wf4_cancellation_and_k333_419904_exact"] is True
    assert res["certs"]["CERT-89"]["ym186_wv16_448_partition_and_8609_25000_shatters_1twelfth_exact"] is True
    assert res["certs"]["CERT-89"]["six_seventy_bridge_837_mod_3570_seal"] == [670, 837, 3570]
    assert res["certs"]["CERT-90"]["ym182_lift_peter_weyl_u2_fourth_and_su5_exact"] is True
    assert res["certs"]["CERT-90"]["nonagesimal_cert90_680_bridge_847_mod_exact_3600_sq60_seal"] == [680, 847, 3600, 90]
    assert res["certs"]["CERT-91"]["d4_shell6_96_wf4_cancel_turan_k444_and_e8_weyl_exact"] is True
    assert res["certs"]["CERT-91"]["cycle18_osfp_m8_su3_0483_wv32_zero2loop_and_ym187_su3_w1_exact"] is True
    assert res["certs"]["CERT-91"]["six_ninety_bridge_859_mod_3640_seal"] == [690, 859, 3640]
    assert res["certs"]["CERT-92"]["d4_7shell_600vec_thooft_144_and_q4_42467328_exact"] is True
    assert res["certs"]["CERT-92"]["septicentennial_700_bridge_869_mod_3670_thm_240_arr_cert92_seal"] == [700, 869, 3670, 92]
    assert res["certs"]["CERT-93"]["d4_8shell_624vec_jacobi_theta_and_k35_2025_exact"] is True
    assert res["certs"]["CERT-93"]["seven_ten_bridge_879_mod_3700_seal"] == [710, 879, 3700]
    assert res["certs"]["CERT-94"]["d4_9shell_936vec_k26_192_f4_1152_s6_720_exact"] is True
    assert res["certs"]["CERT-94"]["double_circle_720_bridge_889_mod_3730_cert94_seal"] == [720, 889, 3730, 94]
    assert res["certs"]["CERT-95"]["d4_10shell_1080vec_and_y6_8100_exact"] is True
    assert res["certs"]["CERT-95"]["cycle19_zero_margin_osfp_infvol_su11dk_ym189_to_ym194_contv2_exact"] is True
    assert res["certs"]["CERT-95"]["breaking_900_mods_730_bridge_907_mod_3837_seal"] == [730, 907, 3837]
    assert res["certs"]["CERT-96"]["d4_11shell_1368vec_k36_8748_and_banks_zaks_exact"] is True
    assert res["certs"]["CERT-96"]["breaking_900_mods_740_bridge_917_mod_3867_thm_246_arr_cert96_seal"] == [740, 917, 3867, 96]
    assert res["certs"]["CERT-97"]["d4_12shell_1464vec_e8_e4_fierz_and_k45_32000_exact"] is True
    assert res["certs"]["CERT-97"]["three_quarter_millennium_750_bridge_927_mod_3897_seal"] == [750, 927, 3897]
    assert res["certs"]["CERT-98"]["d4_13shell_1800vec_k3333_6198M_and_su4_spin6_exact"] is True
    assert res["certs"]["CERT-98"]["breaking_3900_thms_760_bridge_937_mod_3927_cert98_seal"] == [760, 937, 3927, 98]
    assert res["certs"]["CERT-99"]["d4_14shell_1992vec_101k_s4_and_k28_1024_exact"] is True
    assert res["certs"]["CERT-99"]["doorstep_cert100_770_bridge_947_mod_3957_cert99_seal"] == [770, 947, 3957, 99]
    assert res["certs"]["CERT-100"]["d4_15shell_2568vec_165k_s4_and_k8_262144_exact"] is True
    assert res["certs"]["CERT-100"]["centennial_cert100_780_bridge_957_mod_3987_seal"] == [780, 957, 3987, 100]
    assert res["certs"]["CERT-101"]["d4_16shell_2592vec_k37_35721_and_weighted_jensen_exact"] is True
    assert res["certs"]["CERT-101"]["post_centennial_790_bridge_967_mod_4017_cert101_seal"] == [790, 967, 4017, 101]
    assert res["certs"]["CERT-102"]["d4_17shell_3024vec_k46_wd4_wf4_and_weighted_cs_exact"] is True
    assert res["certs"]["CERT-102"]["octocentennial_800_bridge_977_mod_4047_cert102_seal"] == [800, 977, 4047, 102]
    assert res["certs"]["CERT-103"]["ym195_cubic_cancellation_d4_18shell_3336vec_k55_su7_exact"] is True
    assert res["certs"]["CERT-103"]["ym195_810_bridge_988_mod_4082_cert103_seal"] == [810, 988, 4082, 103]
    assert res["certs"]["CERT-104"]["d4_19shell_3816vec_jacobi_pow5_pow7_k56_4050000_exact"] is True
    assert res["certs"]["CERT-104"]["doorstep_1000_mods_820_bridge_998_mod_4112_cert104_seal"] == [820, 998, 4112, 104]
    assert res["certs"]["CERT-105"]["cycle15_universal_lift_and_20shell_3960vec_exact"] is True
    assert res["certs"]["CERT-105"]["millennium_crossed_830_bridge_1008_mod_4142_cert105_seal"] == [830, 1008, 4142, 105]
    assert res["certs"]["CERT-106"]["ym183_universal_lift_and_21shell_4728vec_exact"] is True
    assert res["certs"]["CERT-106"]["millennium_1018_mod_840_bridge_4172_thm_cert106_seal"] == [840, 1018, 4172, 106]
    assert res["certs"]["CERT-107"]["d4_22shell_5016_breaking_5000_vectors_and_k48_2pow23_exact"] is True
    assert res["certs"]["CERT-107"]["exact_3000_bridge_thms_850_bridge_1029_mod_4207_cert107_seal"] == [850, 1029, 4207, 107]
    assert res["certs"]["CERT-108"]["d4_23shell_5592vec_and_k57_6125sq_exact"] is True
    assert res["certs"]["CERT-108"]["post_millennium_860_bridge_1039_mod_4237_cert108_seal"] == [860, 1039, 4237, 108]
    assert res["certs"]["CERT-109"]["ym184_su3_b16_universal_lift_and_24shell_5688vec_exact"] is True
    assert res["certs"]["CERT-109"]["post_1024_870_bridge_1049_mod_4267_cert109_seal"] == [870, 1049, 4267, 109]
    assert res["certs"]["CERT-110"]["quarter_century_25shell_6432vec_and_1M_s4_exact"] is True
    assert res["certs"]["CERT-110"]["cert110_880_bridge_1059_mod_4297_seal"] == [880, 1059, 4297, 110]
    assert res["certs"]["CERT-111"]["d4_26shell_6768vec_and_k49_47775744_trees_exact"] is True
    assert res["certs"]["CERT-111"]["cert111_890_bridge_1069_mod_4327_seal"] == [890, 1069, 4327, 111]
    assert res["certs"]["CERT-112"]["d4_27shell_7728vec_and_1512372_s4_exact"] is True
    assert res["certs"]["CERT-112"]["nonacentennial_900_bridge_1079_mod_4357_cert112_seal"] == [900, 1079, 4357, 112]
    assert res["certs"]["CERT-113"]["cycle20_ym197_ym198_250_arr_and_28shell_7920vec_exact"] is True
    assert res["certs"]["CERT-113"]["cert113_910_bridge_1092_mod_4402_250_arr_seal"] == [910, 1092, 4402, 113]
    assert res["certs"]["CERT-114"]["d4_29shell_8640vec_breaking_8000_and_k68_9B_exact"] is True
    assert res["certs"]["CERT-114"]["breaking_1100_mods_920_bridge_1102_mod_4432_cert114_seal"] == [920, 1102, 4432, 114]
    assert res["certs"]["CERT-115"]["cycle16_universal_lift_and_30shell_9216vec_2M_s4_exact"] is True
    assert res["certs"]["CERT-115"]["cert115_930_bridge_1112_mod_4462_seal"] == [930, 1112, 4462, 115]
    assert res["certs"]["CERT-116"]["d4_32shell_10008_breaking_10000_vectors_and_k78_215B_exact"] is True
    assert res["certs"]["CERT-116"]["cert116_940_bridge_1122_mod_4492_seal"] == [940, 1122, 4492, 116]
    assert res["certs"]["CERT-117"]["d4_shell33_1152_wf4_and_breaking_3M_s4_k88_2pow42_exact"] is True
    assert res["certs"]["CERT-117"]["breaking_4500_thms_950_bridge_1132_mod_4522_cert117_seal"] == [950, 1132, 4522, 117]
    assert res["certs"]["CERT-118"]["d4_shell34_11592vec_k11_2357M_and_su20_399_exact"] is True
    assert res["certs"]["CERT-118"]["cert118_960_bridge_1142_mod_4552_seal"] == [960, 1142, 4552, 118]
    assert res["certs"]["CERT-119"]["cycle21_shell35_12744vec_4M_s4_k89_80T_su21_exact"] is True
    assert res["certs"]["CERT-119"]["cycle21_970_bridge_1153_mod_4587_cert119_seal"] == [970, 1153, 4587, 119]
    assert res["certs"]["CERT-120"]["d4_shell36_13056vec_k99_1quadrillion_and_su22_exact"] is True
    assert res["certs"]["CERT-120"]["factorial5_cert120_980_bridge_1163_mod_4617_seal"] == [980, 1163, 4617, 120]
    assert res["certs"]["CERT-121"]["d4_shell37_13968vec_k12_61B_and_su23_528_exact"] is True
    assert res["certs"]["CERT-121"]["square11_cert121_990_bridge_1173_mod_4647_seal"] == [990, 1173, 4647, 121]
    assert res["certs"]["CERT-122"]["d4_shell38_14448vec_5M_s4_k1010_1quintillion_and_su24_exact"] is True
    assert res["certs"]["CERT-122"]["grand_millennium_1000_bridge_1183_mod_4677_cert122_seal"] == [1000, 1183, 4677, 122]
    assert res["certs"]["CERT-123"]["cycles17_to_21_ym186_to_200_and_su25_exact"] is True
    assert res["certs"]["CERT-123"]["post_millennium_ym200_1010_bridge_1194_mod_4714_cert123_seal"] == [1010, 1194, 4714, 123]
    assert res["certs"]["CERT-124"]["k13_1792B_k1011_23Q_su26_and_alln_turan_nogo_exact"] is True
    assert res["certs"]["CERT-124"]["breaking_1200_mods_1020_bridge_1204_mod_4744_cert124_seal"] == [1020, 1204, 4744, 124]
    assert res["certs"]["CERT-125"]["ym199_beta0572_ym200_bogomolny_k14_su27_su28_exact"] is True
    assert res["certs"]["CERT-125"]["cubic_cert125_1030_bridge_1215_mod_4784_seal"] == [1030, 1215, 4784, 125]
    assert res["certs"]["CERT-126"]["k1111_672Q_k15_1946T_su29_su30_f4_1152_exact"] is True
    assert res["certs"]["CERT-126"]["breaking_4800_thms_square_1225_mod_1040_bridge_4814_cert126_seal"] == [1040, 1225, 4814, 126]
    assert res["certs"]["CERT-127"]["all_nk_kstring_su31_su32_k16_k1112_exact"] is True
    assert res["certs"]["CERT-127"]["mersenne_cert127_1050_bridge_1236_mod_4851_seal"] == [1050, 1236, 4851, 127]
    assert res["certs"]["CERT-128"]["ym201_beta_two_loop_euler4_cs_su33_su34_k1212_k17_exact"] is True
    assert res["certs"]["CERT-128"]["power_two_cert128_1060_bridge_1246_mod_4881_seal"] == [1060, 1246, 4881, 128]
    assert res["certs"]["CERT-129"]["all_nk4_adj_su35_su36_k18_k1213_pascal_exact"] is True
    assert res["certs"]["CERT-129"]["cert129_1070_bridge_1257_mod_4930_seal"] == [1070, 1257, 4930, 129]
    assert res["certs"]["CERT-130"]["ym202_wilson_so4_jensen_su37_su38_k19_k1313_exact"] is True
    assert res["certs"]["CERT-130"]["breaking_4900_thms_1080_bridge_1267_mod_4960_cert130_seal"] == [1080, 1267, 4960, 130]
    assert res["certs"]["CERT-131"]["cycle22_su14dk_kstring_bianchi_stokes_su39_su40_k20_k1314_exact"] is True
    assert res["certs"]["CERT-131"]["cert131_1090_bridge_1279_mod_5006_seal"] == [1090, 1279, 5006, 131]
    assert res["certs"]["CERT-132"]["transfer_gap_pontryagin_su41_su42_k21_k1414_exact"] is True
    assert res["certs"]["CERT-132"]["historic_breaking_5000_thms_1100_bridges_1289_mods_5036_cert132_seal"] == [1100, 1289, 5036, 132]
    assert res["certs"]["CERT-133"]["os_rg_polymer_su43_su44_k22_k1415_exact"] is True
    assert res["certs"]["CERT-133"]["breaking_5000_thms_1110_bridge_1294_mod_5014_cert133_seal"] == [1110, 1300, 5071, 133]
    assert res["certs"]["CERT-134"]["symanzik_poynting_24cell_su45_su46_k23_k1515_exact"] is True
    assert res["certs"]["CERT-134"]["breaking_1300_mods_5044_thms_1120_bridge_cert134_seal"] == [1120, 1310, 5101, 134]
    assert res["certs"]["CERT-135"]["ym199_lift_k24_k1516_su47_su48_exact"] is True
    assert res["certs"]["CERT-135"]["post5000_cert135_1130_bridge_1315_mod_5084_seal"] == [1130, 1321, 5139, 135]
    assert res["certs"]["CERT-136"]["k25_k1616_2pow120_su49_su50_hodge_d4_exact"] is True
    assert res["certs"]["CERT-136"]["breaking_5100_thms_1140_bridge_1325_mod_5114_cert136_seal"] == [1140, 1331, 5169, 136]
    assert res["certs"]["CERT-137"]["fine_structure_137_nality_anomaly_ftc_su51_su52_k26_k1617_exact"] is True
    assert res["certs"]["CERT-137"]["fine_structure_cert137_1150_bridge_1335_mod_5144_seal"] == [1150, 1342, 5204, 137]
    assert res["certs"]["CERT-138"]["adj_cg_dirichlet_baccab_d4_su53_su54_k27_k1717_exact"] is True
    assert res["certs"]["CERT-138"]["cert138_1160_bridge_1345_mod_5174_seal"] == [1160, 1352, 5234, 138]
    assert res["certs"]["CERT-139"]["ym201_lift_su55_su56_k28_k1718_exact"] is True
    assert res["certs"]["CERT-139"]["breaking_5200_thms_cert139_1170_bridge_1356_mod_5211_seal"] == [1170, 1362, 5264, 139]
    assert res["certs"]["CERT-140"]["wick_pauli_faulhaber5_su57_su58_k29_k1818_exact"] is True
    assert res["certs"]["CERT-140"]["post5200_cert140_1180_bridge_1366_mod_5241_seal"] == [1180, 1372, 5294, 140]
    assert res["certs"]["CERT-141"]["ym202_dk_shatter_su59_su60_k30_k1819_exact"] is True
    assert res["certs"]["CERT-141"]["cert141_1190_bridge_1382_mod_5324_seal"] == [1190, 1383, 5333, 141]
    assert res["certs"]["CERT-142"]["creutz_z3_altbinom_su61_su62_k31_k1919_exact"] is True
    assert res["certs"]["CERT-142"]["historic_1200_bridges_1392_mods_5354_thms_cert142_seal"] == [1200, 1393, 5363, 142]
    assert res["certs"]["CERT-143"]["ym203_sub260_24cell_weyl_su63_su64_k32_k1920_exact"] is True
    assert res["certs"]["CERT-143"]["cert143_1210_bridge_1403_mod_5393_seal"] == [1210, 1404, 5398, 143]
    assert res["certs"]["CERT-144"]["cycle22_su14dk_oa4_balaban4d_su65_su66_k33_k2020_exact"] is True
    assert res["certs"]["CERT-144"]["breaking_1403_mods_square_cert144_1220_bridge_1413_mod_5423_seal"] == [1220, 1414, 5428, 144]
    assert res["certs"]["CERT-145"]["d4_incidence_dft_dobrushin_su67_su68_k34_k2021_exact"] is True
    assert res["certs"]["CERT-145"]["breaking_5400_thms_cert145_1230_bridge_1424_mod_5458_seal"] == [1230, 1425, 5478, 145]
    assert res["certs"]["CERT-146"]["poincare_z4_vortex_gww_su69_su70_k35_k2121_exact"] is True
    assert res["certs"]["CERT-146"]["post5400_cert146_1240_bridge_1434_mod_5488_seal"] == [1240, 1435, 5508, 146]
    assert res["certs"]["CERT-147"]["su71_fact7_5040_lorentz_schur_su72_k36_k2122_exact"] is True
    assert res["certs"]["CERT-147"]["cert147_1250_bridge_1445_mod_5538_seal"] == [1250, 1445, 5538, 147]
    assert res["certs"]["CERT-148"]["os_rp_kstring_cheb_amgm3_su73_su74_k37_k2222_exact"] is True
    assert res["certs"]["CERT-148"]["breaking_5500_thms_cert148_1260_bridge_1455_mod_5568_seal"] == [1260, 1455, 5568, 148]
    assert res["certs"]["CERT-149"]["dynkin_mat2_cell16_gershgorin_su75_su76_k38_k2223_exact"] is True
    assert res["certs"]["CERT-149"]["prime_cert149_1270_bridge_1465_mod_5598_seal"] == [1270, 1465, 5598, 149]
    assert res["certs"]["CERT-150"]["sesquicentennial_150_cs_psu_wv16_su77_su78_k39_k2323_exact"] is True
    assert res["certs"]["CERT-150"]["sesquicentennial_cert150_1280_bridge_1475_mod_5628_seal"] == [1280, 1475, 5628, 150]
    assert res["certs"]["CERT-151"]["cartan_wilsonflow_hodge_mod4_su79_su80_k40_k2324_exact"] is True
    assert res["certs"]["CERT-151"]["breaking_5600_thms_cert151_1290_bridge_1485_mod_5658_seal"] == [1290, 1485, 5658, 151]
    assert res["certs"]["CERT-152"]["historic_1300b_d4_even_cannonball_su81_su82_k41_k2424_exact"] is True
    assert res["certs"]["CERT-152"]["historic_1300_bridges_1495_mods_5688_thms_cert152_seal"] == [1300, 1495, 5688, 152]
    assert res["certs"]["CERT-153"]["breaking_1500m_5700t_ym204_to_208_su83_su84_k42_k2425_exact"] is True
    assert res["certs"]["CERT-153"]["breaking_1500m_5700t_cert153_1310_bridge_1505_mod_5718_seal"] == [1310, 1506, 5724, 153]
    assert res["certs"]["CERT-154"]["osgns_v4_d4_roots_euler4sq_su85_su86_k43_k2525_exact"] is True
    assert res["certs"]["CERT-154"]["post1500_cert154_1320_bridge_1515_mod_5748_seal"] == [1320, 1516, 5754, 154]
    assert res["certs"]["CERT-155"]["beta2loop_telescoping_nicomachus_su87_su88_k44_k2526_exact"] is True
    assert res["certs"]["CERT-155"]["cert155_1330_bridge_1525_mod_5778_seal"] == [1330, 1526, 5784, 155]
    assert res["certs"]["CERT-156"]["breaking_5800t_casimir_wick_mersenne_su89_su90_k45_k2626_exact"] is True
    assert res["certs"]["CERT-156"]["breaking_5800t_cert156_1340_bridge_1535_mod_5808_seal"] == [1340, 1536, 5814, 156]
    assert res["certs"]["CERT-157"]["prime157_anomaly_haar_octahedron_fib_su91_su92_k46_k2627_exact"] is True
    assert res["certs"]["CERT-157"]["prime_cert157_1350_bridge_1545_mod_5838_seal"] == [1350, 1548, 5873, 157]
    assert res["certs"]["CERT-158"]["adj_trace_div6_stokes_kp_tree_su93_su94_k47_k2727_exact"] is True
    assert res["certs"]["CERT-158"]["cert158_1360_bridge_1555_mod_5868_seal"] == [1360, 1558, 5903, 158]
    assert res["certs"]["CERT-159"]["thooft_hk_semigroup_lsi_pascal_su95_su96_k48_k2728_exact"] is True
    assert res["certs"]["CERT-159"]["cert159_1370_bridge_1565_mod_5898_seal"] == [1370, 1568, 5933, 159]
    assert res["certs"]["CERT-160"]["breaking_5900t_centennial_su100_k50_green_su97_su98_k49_k2828_exact"] is True
    assert res["certs"]["CERT-160"]["breaking_5900t_cert160_1380_bridge_1575_mod_5928_seal"] == [1380, 1578, 5963, 160]
    assert res["certs"]["CERT-161"]["centennial_su100_k50_tree_chessboard_f4_su99_k2829_exact"] is True
    assert res["certs"]["CERT-161"]["cert161_1390_bridge_1585_mod_5958_seal"] == [1390, 1592, 6013, 161]
    assert res["certs"]["CERT-162"]["historic_1400b_su101_10200_banach_su102_k51_k2929_exact"] is True
    assert res["certs"]["CERT-162"]["historic_1400_bridges_1595_mods_5988_thms_cert162_seal"] == [1400, 1602, 6043, 162]
    assert res["certs"]["CERT-163"]["breaking_6000t_1600m_heegner163_su103_su104_k52_k2930_exact"] is True
    assert res["certs"]["CERT-163"]["breaking_6000t_1600m_cert163_1410_bridge_1605_mod_6018_seal"] == [1410, 1612, 6073, 163]
    assert res["certs"]["CERT-164"]["post6000_os_hankel_24cell_su105_su106_k53_k3030_exact"] is True
    assert res["certs"]["CERT-164"]["post6000_cert164_1420_bridge_1615_mod_6048_seal"] == [1420, 1622, 6103, 164]
    assert res["certs"]["CERT-165"]["poincare_leibniz_hyperfact108_su107_su108_k54_k3031_exact"] is True
    assert res["certs"]["CERT-165"]["cert165_1430_bridge_1625_mod_6078_seal"] == [1430, 1632, 6133, 165]
    assert res["certs"]["CERT-166"]["breaking_6100t_1440_d4_sixty_su109_su110_k55_k3131_exact"] is True
    assert res["certs"]["CERT-166"]["breaking_6100t_cert166_1440_bridge_1635_mod_6108_seal"] == [1440, 1642, 6163, 166]
    assert res["certs"]["CERT-167"]["prime167_kstring_dobrushin_sl2_su111_su112_k56_k3132_exact"] is True
    assert res["certs"]["CERT-167"]["prime_cert167_1450_bridge_1645_mod_6138_seal"] == [1450, 1652, 6193, 167]
    assert res["certs"]["CERT-168"]["fano168_torus_w1_jacobsthal_su113_su114_k57_k3232_exact"] is True
    assert res["certs"]["CERT-168"]["fano_cert168_1460_bridge_1655_mod_6168_seal"] == [1460, 1662, 6223, 168]
    assert res["certs"]["CERT-169"]["square169_brahmagupta_walsh_su115_su116_k58_k3233_exact"] is True
    assert res["certs"]["CERT-169"]["square_cert169_1470_bridge_1665_mod_6198_seal"] == [1470, 1672, 6253, 169]
    assert res["certs"]["CERT-170"]["breaking_6200t_chebyshev_16cell_su117_su118_k59_k3333_exact"] is True
    assert res["certs"]["CERT-170"]["breaking_6200t_cert170_1480_bridge_1675_mod_6228_seal"] == [1480, 1682, 6283, 170]
    assert res["certs"]["CERT-171"]["factorial_su120_os_logconv_pell_su119_k60_k3334_exact"] is True
    assert res["certs"]["CERT-171"]["factorial_su120_cert171_1490_bridge_1685_mod_6258_seal"] == [1490, 1692, 6313, 171]
    assert res["certs"]["CERT-172"]["historic_1500b_su121_11sq_peierls_su122_k61_k3434_exact"] is True
    assert res["certs"]["CERT-172"]["historic_1500_bridges_1695_mods_6288_thms_cert172_seal"] == [1500, 1702, 6343, 172]
    assert res["certs"]["CERT-173"]["prime173_cycle23_ym209_to_212_su123_su124_k62_k3435_exact"] is True
    assert res["certs"]["CERT-173"]["prime_cert173_1510_bridge_1712_mod_6373_seal"] == [1510, 1712, 6373, 173]
    assert res["certs"]["CERT-174"]["breaking_6400t_su125_su128_lagrange4d_su126_k63_k3535_exact"] is True
    assert res["certs"]["CERT-174"]["breaking_6400t_cert174_1520_bridge_1722_mod_6403_seal"] == [1520, 1722, 6403, 174]
    assert res["certs"]["CERT-175"]["mersenne_su127_binary_su128_k64_k3536_exact"] is True
    assert res["certs"]["CERT-175"]["cert175_1530_bridge_1732_mod_6433_seal"] == [1530, 1732, 6433, 175]
    assert res["certs"]["CERT-176"]["tetrahedral_1540b_c4_poincare_su129_su130_k65_k3636_exact"] is True
    assert res["certs"]["CERT-176"]["cert176_1540_bridge_1742_mod_6463_seal"] == [1540, 1742, 6463, 176]
    assert res["certs"]["CERT-177"]["d4_hermite4_neumann_bakry_su131_su132_k66_k3637_exact"] is True
    assert res["certs"]["CERT-177"]["cert177_1550_bridge_1752_mod_6493_seal"] == [1550, 1753, 6498, 177]
    assert res["certs"]["CERT-178"]["breaking_6500t_su137_creutz_su133_su134_k67_k3737_exact"] is True
    assert res["certs"]["CERT-178"]["breaking_6500t_cert178_1560_bridge_1762_mod_6523_seal"] == [1560, 1763, 6528, 178]
    assert res["certs"]["CERT-179"]["prime179_casimir_div12_bessel_su135_su136_k68_k3738_exact"] is True
    assert res["certs"]["CERT-179"]["prime_cert179_1570_bridge_1772_mod_6553_seal"] == [1570, 1774, 6564, 179]
    assert res["certs"]["CERT-180"]["finestruct_su137_hurwitz24_su138_k69_k3838_exact"] is True
    assert res["certs"]["CERT-180"]["finestruct_su137_cert180_1580_bridge_1782_mod_6583_seal"] == [1580, 1784, 6594, 180]
    assert res["certs"]["CERT-181"]["breaking_6600t_prime181_wick_coxeter_su139_su140_k70_k3839_exact"] is True
    assert res["certs"]["CERT-181"]["breaking_6600t_prime_cert181_1590_bridge_1792_mod_6613_seal"] == [1590, 1795, 6629, 181]
    assert res["certs"]["CERT-182"]["historic_square_1600b_1802m_6643t_su141_su142_k71_k3939_exact"] is True
    assert res["certs"]["CERT-182"]["historic_square_1600_bridges_1802_mods_6643_thms_cert182_seal"] == [1600, 1805, 6659, 182]
    assert res["certs"]["CERT-183"]["post1600_su144_sq12_abel_ibp_su143_k72_k3940_exact"] is True
    assert res["certs"]["CERT-183"]["cert183_1610_bridge_1812_mod_6673_seal"] == [1610, 1817, 6699, 183]
    assert res["certs"]["CERT-184"]["breaking_6700t_weingarten_amhm_su145_su146_k73_k4040_exact"] is True
    assert res["certs"]["CERT-184"]["breaking_6700t_cert184_1620_bridge_1822_mod_6703_seal"] == [1620, 1827, 6729, 184]
    assert res["certs"]["CERT-185"]["heegner1630_faulhaber4_d4theta_su147_su148_k74_k4041_exact"] is True
    assert res["certs"]["CERT-185"]["cert185_1630_bridge_1832_mod_6733_seal"] == [1630, 1837, 6759, 185]
    assert res["certs"]["CERT-186"]["pronic1640_su149_beta0_fkg_su150_k75_k4141_exact"] is True
    assert res["certs"]["CERT-186"]["cert186_1640_bridge_1842_mod_6763_seal"] == [1640, 1847, 6789, 186]
    assert res["certs"]["CERT-187"]["su151_peierls_kstring_kp_su152_k76_k4142_exact"] is True
    assert res["certs"]["CERT-187"]["cert187_1650_bridge_1852_mod_6793_seal"] == [1650, 1857, 6819, 187]
    assert res["certs"]["CERT-188"]["breaking_6800t_k3k4_poincare_su153_su154_k77_k4242_exact"] is True
    assert res["certs"]["CERT-188"]["breaking_6800t_cert188_1660_bridge_1862_mod_6823_seal"] == [1660, 1867, 6849, 188]
    assert res["certs"]["CERT-189"]["euler4sq_su2_24cell_su155_su156_k78_k4243_exact"] is True
    assert res["certs"]["CERT-189"]["cert189_1670_bridge_1872_mod_6853_seal"] == [1670, 1877, 6879, 189]
    assert res["certs"]["CERT-190"]["historic_1680_7xe8_nicomachus_su157_su158_k79_k4343_exact"] is True
    assert res["certs"]["CERT-190"]["historic_1680_cert190_1882_mod_6883_seal"] == [1680, 1887, 6909, 190]
    assert res["certs"]["CERT-191"]["breaking_6900t_prime191_jacobi_musin24_su159_su160_k80_k4344_exact"] is True
    assert res["certs"]["CERT-191"]["breaking_6900t_prime_cert191_1690_bridge_1892_mod_6913_seal"] == [1690, 1897, 6939, 191]
    assert res["certs"]["CERT-192"]["historic_weyl192_1700b_1902m_6943t_su161_su162_k81_k4444_exact"] is True
    assert res["certs"]["CERT-192"]["historic_weyl192_1700_bridges_1902_mods_6943_thms_seal"] == [1700, 1907, 6969, 192]
    assert res["certs"]["CERT-193"]["twinprime193_heegner_su163_su164_k82_k4445_exact"] is True
    assert res["certs"]["CERT-193"]["cert193_1710_bridge_1912_mod_6973_seal"] == [1710, 1917, 6999, 193]
    assert res["certs"]["CERT-194"]["historic_breaking_7000t_os_logconvex_su165_su166_k83_k4545_exact"] is True
    assert res["certs"]["CERT-194"]["historic_breaking_7000t_cert194_1720_bridge_1922_mod_7003_seal"] == [1720, 1927, 7029, 194]
    assert res["certs"]["CERT-195"]["fano_su168_su167_green_p4_k84_k4546_exact"] is True
    assert res["certs"]["CERT-195"]["cert195_1730_bridge_1932_mod_7033_seal"] == [1730, 1937, 7059, 195]
    assert res["certs"]["CERT-196"]["perfect_square_cert196_su169_weyl_hook_su170_k85_k4646_exact"] is True
    assert res["certs"]["CERT-196"]["perfect_square_cert196_1740_bridge_1942_mod_7063_seal"] == [1740, 1947, 7089, 196]
    assert res["certs"]["CERT-197"]["twinprime197_cartan_rayleigh_su171_su172_k86_k4647_exact"] is True
    assert res["certs"]["CERT-197"]["cert197_1750_bridge_1952_mod_7093_seal"] == [1750, 1957, 7119, 197]
    assert res["certs"]["CERT-198"]["breaking_7100t_d4_even_su173_su174_k87_k4747_exact"] is True
    assert res["certs"]["CERT-198"]["breaking_7100t_cert198_1760_bridge_1962_mod_7123_seal"] == [1760, 1967, 7149, 198]
    assert res["certs"]["CERT-199"]["twinprime199_triangular1770_su175_su176_k88_k4748_exact"] is True
    assert res["certs"]["CERT-199"]["cert199_1770_bridge_1972_mod_7153_seal"] == [1770, 1977, 7179, 199]
    assert res["certs"]["CERT-200"]["historic_bicentennial_cert200_k89_stokes_su177_su178_k4848_exact"] is True
    assert res["certs"]["CERT-200"]["historic_bicentennial_cert200_1780_bridge_1982_mod_7183_seal"] == [1780, 1987, 7209, 200]
    assert res["certs"]["CERT-201"]["breaking_7200t_gershgorin_su179_su180_k90_k4849_exact"] is True
    assert res["certs"]["CERT-201"]["breaking_7200t_cert201_1790_bridge_1992_mod_7213_seal"] == [1790, 1999, 7334, 201]
    assert res["certs"]["CERT-202"]["historic_breaking_2000_mods_2002m_1800b_7243t_su181_su182_k91_k4949_exact"] is True
    assert res["certs"]["CERT-202"]["historic_breaking_2000_mods_1800_bridges_2002_mods_7243_thms_cert202_seal"] == [1800, 2009, 7364, 202]
    assert res["certs"]["CERT-203"]["post2000m_popoviciu_saddle_su183_su184_k92_k4950_exact"] is True
    assert res["certs"]["CERT-203"]["cert203_1810_bridge_2012_mod_7273_seal"] == [1810, 2019, 7394, 203]
    assert res["certs"]["CERT-204"]["breaking_7300t_binom1820_su185_su186_k93_k5050_exact"] is True
    assert res["certs"]["CERT-204"]["breaking_7300t_cert204_1820_bridge_2022_mod_7303_seal"] == [1820, 2029, 7424, 204]
    assert res["certs"]["CERT-205"]["triangular1830_bernoulli_su187_su188_k94_k5051_exact"] is True
    assert res["certs"]["CERT-205"]["cert205_1830_bridge_2032_mod_7333_seal"] == [1830, 2039, 7454, 205]
    assert res["certs"]["CERT-206"]["thooft_planar_parallelogram_su189_su190_k95_k5151_exact"] is True
    assert res["certs"]["CERT-206"]["cert206_1840_bridge_2042_mod_7363_seal"] == [1840, 2049, 7484, 206]
    assert res["certs"]["CERT-207"]["historic_weyl_su192_su191_k96_k5152_exact"] is True
    assert res["certs"]["CERT-207"]["historic_weyl_su192_cert207_1850_bridge_2052_mod_7393_seal"] == [1850, 2059, 7514, 207]
    assert res["certs"]["CERT-208"]["breaking_7400t_cheeger_creutz_su193_su194_k97_k5252_exact"] is True
    assert res["certs"]["CERT-208"]["breaking_7400t_cert208_1860_bridge_2062_mod_7423_seal"] == [1860, 2069, 7544, 208]
    assert res["certs"]["CERT-209"]["ym209_su196_sq14_gibbs_su195_k98_k5253_exact"] is True
    assert res["certs"]["CERT-209"]["cert209_1870_bridge_2072_mod_7453_seal"] == [1870, 2080, 7580, 209]
    assert res["certs"]["CERT-210"]["primorial_cert210_ym210_su197_su198_k99_k5353_exact"] is True
    assert res["certs"]["CERT-210"]["primorial_cert210_1880_bridge_2082_mod_7483_seal"] == [1880, 2090, 7610, 210]
    assert res["certs"]["CERT-211"]["historic_breaking_7500t_su200_k100_su199_k5354_exact"] is True
    assert res["certs"]["CERT-211"]["historic_breaking_7500t_cert211_1890_bridge_2092_mod_7513_seal"] == [1890, 2100, 7640, 211]
    assert res["certs"]["CERT-212"]["historic_breaking_2100m_1900b_7543t_su201_su202_k101_k5454_exact"] is True
    assert res["certs"]["CERT-212"]["historic_breaking_2100m_1900_bridges_2102_mods_7543_thms_cert212_seal"] == [1900, 2110, 7670, 212]
    assert res["certs"]["CERT-213"]["palindrome2112_bps_su203_su204_k102_k5455_exact"] is True
    assert res["certs"]["CERT-213"]["cert213_1910_bridge_2112_mod_7573_seal"] == [1910, 2133, 7765, 213]
    assert res["certs"]["CERT-214"]["historic_1920_10xwd4_7600t_su205_su206_k103_k5555_exact"] is True
    assert res["certs"]["CERT-214"]["historic_1920_cert214_2122_mod_7603_seal"] == [1920, 2143, 7795, 214]
    assert res["certs"]["CERT-215"]["banach_rg_e8_d8_su207_su208_k104_k5556_exact"] is True
    assert res["certs"]["CERT-215"]["cert215_1930_bridge_2132_mod_7633_seal"] == [1930, 2154, 7830, 215]
    assert res["certs"]["CERT-216"]["perfect_cube_cert216_su210_su209_k105_k5656_exact"] is True
    assert res["certs"]["CERT-216"]["perfect_cube_cert216_1940_bridge_2142_mod_7663_seal"] == [1940, 2164, 7860, 216]
    assert res["certs"]["CERT-217"]["prime_su211_baryon_su212_k106_k5657_exact"] is True
    assert res["certs"]["CERT-217"]["cert217_1950_bridge_2152_mod_7693_seal"] == [1950, 2175, 7895, 217]
    assert res["certs"]["CERT-218"]["breaking_7700t_d4_even_l1_su213_su214_k107_k5757_exact"] is True
    assert res["certs"]["CERT-218"]["breaking_7700t_cert218_1960_bridge_2162_mod_7723_seal"] == [1960, 2185, 7925, 218]
    assert res["certs"]["CERT-219"]["perfect_cube_su216_c6_su215_k108_k5758_exact"] is True
    assert res["certs"]["CERT-219"]["cert219_1970_bridge_2172_mod_7753_seal"] == [1970, 2195, 7955, 219]
    assert res["certs"]["CERT-220"]["amicable_cert220_lucas_su217_su218_k109_k5858_exact"] is True
    assert res["certs"]["CERT-220"]["amicable_cert220_1980_bridge_2182_mod_7783_seal"] == [1980, 2205, 7985, 220]
    assert res["certs"]["CERT-221"]["breaking_7800t_metropolis_su219_su220_k110_k5859_exact"] is True
    assert res["certs"]["CERT-221"]["breaking_7800t_cert221_1990_bridge_2192_mod_7813_seal"] == [1990, 2216, 8020, 221]
    assert res["certs"]["CERT-222"]["historic_2000_bridges_2202m_7843t_su221_su222_k111_k5959_exact"] is True
    assert res["certs"]["CERT-222"]["historic_2000_bridges_2202_mods_7843_thms_cert222_seal"] == [2000, 2226, 8050, 222]
    assert res["certs"]["CERT-223"]["prime_cert223_post2000b_su223_su224_k112_k5960_exact"] is True
    assert res["certs"]["CERT-223"]["cert223_2010_bridge_2212_mod_7873_seal"] == [2010, 2236, 8080, 223]
    assert res["certs"]["CERT-224"]["breaking_7900t_repdigit2222m_su225_su226_k113_k6060_exact"] is True
    assert res["certs"]["CERT-224"]["breaking_7900t_cert224_2020_bridge_2222_mod_7903_seal"] == [2020, 2246, 8110, 224]
    assert res["certs"]["CERT-225"]["perfect_square_cert225_os_gram_su227_su228_k114_k6061_exact"] is True
    assert res["certs"]["CERT-225"]["perfect_square_cert225_2030_bridge_2232_mod_7933_seal"] == [2030, 2257, 8146, 225]
    assert res["certs"]["CERT-226"]["85xd4_2040b_alln_casimir_su229_su230_k115_k6161_exact"] is True
    assert res["certs"]["CERT-226"]["cert226_2040_bridge_2242_mod_7963_seal"] == [2040, 2267, 8176, 226]
    assert res["certs"]["CERT-227"]["safeprime227_lsi_euclid_su231_su232_k116_k6162_exact"] is True
    assert res["certs"]["CERT-227"]["cert227_2050_bridge_2252_mod_7993_seal"] == [2050, 2279, 8216, 227]
    assert res["certs"]["CERT-228"]["historic_breaking_8000t_mag_young_su233_su234_k117_k6262_exact"] is True
    assert res["certs"]["CERT-228"]["historic_breaking_8000t_cert228_2060_bridge_2262_mod_8023_seal"] == [2060, 2289, 8246, 228]
    assert res["certs"]["CERT-229"]["fermat_prime229_vandermonde_su235_su236_k118_k6263_exact"] is True
    assert res["certs"]["CERT-229"]["cert229_2070_bridge_2272_mod_8053_seal"] == [2070, 2299, 8276, 229]
    assert res["certs"]["CERT-230"]["triangular2080_t64_combes_su237_su238_k119_k6363_exact"] is True
    assert res["certs"]["CERT-230"]["cert230_2080_bridge_2282_mod_8083_seal"] == [2080, 2309, 8306, 230]
    assert res["certs"]["CERT-231"]["historic_e8_su240_k120_8100t_su239_k6364_exact"] is True
    assert res["certs"]["CERT-231"]["historic_e8_su240_cert231_2090_bridge_2292_mod_8113_seal"] == [2090, 2319, 8336, 231]
    assert res["certs"]["CERT-232"]["historic_2100b_2302m_8143t_k121_k6464_su241_su242_exact"] is True
    assert res["certs"]["CERT-232"]["historic_2100_bridges_2302_mods_8143_thms_cert232_seal"] == [2100, 2329, 8366, 232]
    assert res["certs"]["CERT-233"]["fibprime233_su243_su244_k122_k6465_exact"] is True
    assert res["certs"]["CERT-233"]["cert233_2110_bridge_2312_mod_8173_seal"] == [2110, 2340, 8401, 233]
    assert res["certs"]["CERT-234"]["breaking_8200t_2120b_su245_su246_k123_k6565_exact"] is True
    assert res["certs"]["CERT-234"]["breaking_8200t_cert234_2120_bridge_2322_mod_8203_seal"] == [2120, 2350, 8431, 234]
    assert res["certs"]["CERT-235"]["e8dim_su248_haar_su247_k124_k6566_exact"] is True
    assert res["certs"]["CERT-235"]["cert235_2130_bridge_2332_mod_8233_seal"] == [2130, 2361, 8466, 235]
    assert res["certs"]["CERT-236"]["cube_k125_chebyshev_t3_su249_su250_k6666_exact"] is True
    assert res["certs"]["CERT-236"]["cert236_2140_bridge_2342_mod_8263_seal"] == [2140, 2371, 8496, 236]
    assert res["certs"]["CERT-237"]["pronic2352m_su251_os4mode_su252_k126_k6667_exact"] is True
    assert res["certs"]["CERT-237"]["cert237_2150_bridge_2352_mod_8293_seal"] == [2150, 2382, 8531, 237]
    assert res["certs"]["CERT-238"]["historic_2160_9xe8_8300t_k127_su253_su254_k6767_exact"] is True
    assert res["certs"]["CERT-238"]["historic_2160_cert238_2362_mod_8323_seal"] == [2160, 2392, 8561, 238]
    assert res["certs"]["CERT-239"]["byte_su256_k128_petersen_su255_k6768_exact"] is True
    assert res["certs"]["CERT-239"]["cert239_2170_bridge_2372_mod_8353_seal"] == [2170, 2403, 8597, 239]
    assert res["certs"]["CERT-240"]["historic_e8_cert240_su257_oct_su258_k129_k6868_exact"] is True
    assert res["certs"]["CERT-240"]["historic_e8_cert240_2180_bridge_2382_mod_8383_seal"] == [2180, 2413, 8627, 240]
    assert res["certs"]["CERT-241"]["breaking_8400t_24cell_su259_su260_k130_k6869_exact"] is True
    assert res["certs"]["CERT-241"]["breaking_8400t_cert241_2190_bridge_2392_mod_8413_seal"] == [2190, 2424, 8662, 241]
    assert res["certs"]["CERT-242"]["historic_breaking_2400m_2200b_8443t_su261_su262_k131_k6969_exact"] is True
    assert res["certs"]["CERT-242"]["historic_breaking_2400m_2200_bridges_2402_mods_8443_thms_cert242_seal"] == [2200, 2434, 8692, 242]
    assert res["certs"]["CERT-243"]["pow3x5_cert243_su263_su264_k132_k6970_exact"] is True
    assert res["certs"]["CERT-243"]["cert243_2210_bridge_2412_mod_8473_seal"] == [2210, 2444, 8722, 243]
    assert res["certs"]["CERT-244"]["breaking_8500t_su265_su266_k133_k7070_exact"] is True
    assert res["certs"]["CERT-244"]["breaking_8500t_cert244_2220_bridge_2422_mod_8503_seal"] == [2220, 2454, 8752, 244]
    assert res["certs"]["CERT-245"]["os5mode_c6gap_su267_su268_k134_k7071_exact"] is True
    assert res["certs"]["CERT-245"]["cert245_2230_bridge_2432_mod_8533_seal"] == [2230, 2464, 8782, 245]
    assert res["certs"]["CERT-246"]["cheeger_q4_fermat30_su269_su270_k135_k7171_exact"] is True
    assert res["certs"]["CERT-246"]["cert246_2240_bridge_2442_mod_8563_seal"] == [2240, 2474, 8812, 246]
    assert res["certs"]["CERT-247"]["tri_k136_pronic_su272_su271_k7172_exact"] is True
    assert res["certs"]["CERT-247"]["cert247_2250_bridge_2452_mod_8593_seal"] == [2250, 2484, 8842, 247]
    assert res["certs"]["CERT-248"]["historic_e8_dim_cert248_k137_su273_su274_k7272_exact"] is True
    assert res["certs"]["CERT-248"]["historic_e8_dim_cert248_2260_bridge_2462_mod_8623_seal"] == [2260, 2494, 8872, 248]
    assert res["certs"]["CERT-249"]["asym_freedom_24cell_su275_su276_k138_k7273_exact"] is True
    assert res["certs"]["CERT-249"]["cert249_2270_bridge_2472_mod_8653_seal"] == [2270, 2504, 8902, 249]
    assert res["certs"]["CERT-250"]["quarter_millennium_cert250_su277_su278_k139_k7373_exact"] is True
    assert res["certs"]["CERT-250"]["quarter_millennium_cert250_2280_bridge_2482_mod_8683_seal"] == [2280, 2514, 8932, 250]
    assert res["certs"]["CERT-251"]["breaking_8700t_prime_cert251_su279_su280_k140_k7374_exact"] is True
    assert res["certs"]["CERT-251"]["breaking_8700t_cert251_2290_bridge_2492_mod_8713_seal"] == [2290, 2524, 8962, 251]
    assert res["certs"]["CERT-252"]["historic_breaking_2500m_50sq_2300b_8743t_su281_su282_k141_k7474_exact"] is True
    assert res["certs"]["CERT-252"]["historic_breaking_2500m_2300_bridges_2502_mods_8743_thms_cert252_seal"] == [2300, 2534, 8992, 252]
    assert res["certs"]["CERT-253"]["primorial_2310b_su283_su284_k142_k7475_exact"] is True
    assert res["certs"]["CERT-253"]["cert253_2310_bridge_2512_mod_8773_seal"] == [2310, 2544, 9022, 253]
    assert res["certs"]["CERT-254"]["breaking_8800t_cert254_su285_su286_k143_k7575_exact"] is True
    assert res["certs"]["CERT-254"]["breaking_8800t_cert254_2320_bridge_2522_mod_8803_seal"] == [2320, 2554, 9052, 254]
    assert res["certs"]["CERT-255"]["fib_sq_k144_su287_su288_k7576_exact"] is True
    assert res["certs"]["CERT-255"]["cert255_2330_bridge_2532_mod_8833_seal"] == [2330, 2564, 9082, 255]
    assert res["certs"]["CERT-256"]["historic_byte_cert256_su289_su290_k145_k7676_exact"] is True
    assert res["certs"]["CERT-256"]["historic_byte_cert256_2340_bridge_2542_mod_8863_seal"] == [2340, 2574, 9112, 256]
    assert res["certs"]["CERT-257"]["fermat_prime_cert257_su291_su292_k146_k7677_exact"] is True
    assert res["certs"]["CERT-257"]["fermat_prime_cert257_2350_bridge_2552_mod_8893_seal"] == [2350, 2584, 9142, 257]
    assert res["certs"]["CERT-258"]["breaking_8900t_cert258_su293_su294_k147_k7777_exact"] is True
    assert res["certs"]["CERT-258"]["breaking_8900t_cert258_2360_bridge_2562_mod_8923_seal"] == [2360, 2594, 9172, 258]
    assert res["certs"]["CERT-259"]["countdown47_cert259_su295_su296_k148_k7778_exact"] is True
    assert res["certs"]["CERT-259"]["cert259_2370_bridge_2572_mod_8953_seal"] == [2370, 2604, 9202, 259]
    assert res["certs"]["CERT-260"]["seventeen_from_9000t_cert260_su297_su298_k149_k7878_exact"] is True
    assert res["certs"]["CERT-260"]["cert260_2380_bridge_2582_mod_8983_seal"] == [2380, 2614, 9232, 260]
    assert res["certs"]["CERT-261"]["historic_breaking_9000t_su300_su299_k150_k7879_exact"] is True
    assert res["certs"]["CERT-261"]["historic_breaking_9000t_cert261_2390_bridge_2592_mod_9013_seal"] == [2390, 2624, 9262, 261]
    assert res["certs"]["CERT-262"]["historic_2400b_10xe8_2602m_9043t_su301_su302_k151_k7979_exact"] is True
    assert res["certs"]["CERT-262"]["historic_2400_bridges_2602_mods_9043_thms_cert262_seal"] == [2400, 2634, 9292, 262]
    assert res["certs"]["CERT-263"]["safe_prime_cert263_su303_su304_k152_k7980_exact"] is True
    assert res["certs"]["CERT-263"]["cert263_2410_bridge_2612_mod_9073_seal"] == [2410, 2644, 9322, 263]
    assert res["certs"]["CERT-264"]["breaking_9100t_corpus264_su305_su306_k153_k8080_exact"] is True
    assert res["certs"]["CERT-264"]["breaking_9100t_cert264_2420_bridge_2622_mod_9103_seal"] == [2420, 2654, 9352, 264]
    assert res["certs"]["CERT-265"]["pow3x5_2430b_su307_su308_k154_k8081_exact"] is True
    assert res["certs"]["CERT-265"]["cert265_2430_bridge_2632_mod_9133_seal"] == [2430, 2664, 9382, 265]
    assert res["certs"]["CERT-266"]["k81sq_k33gap_su309_su310_k155_k8181_exact"] is True
    assert res["certs"]["CERT-266"]["cert266_2440_bridge_2642_mod_9163_seal"] == [2440, 2674, 9412, 266]
    assert res["certs"]["CERT-267"]["thirteen_d4_su312_su311_k156_k8182_exact"] is True
    assert res["certs"]["CERT-267"]["cert267_2450_bridge_2652_mod_9193_seal"] == [2450, 2684, 9442, 267]
    assert res["certs"]["CERT-268"]["breaking_9200t_pyth_su313_su314_k157_k8282_exact"] is True
    assert res["certs"]["CERT-268"]["breaking_9200t_cert268_2460_bridge_2662_mod_9223_seal"] == [2460, 2694, 9472, 268]
    assert res["certs"]["CERT-269"]["twin_prime_cert269_su315_su316_k158_k8283_exact"] is True
    assert res["certs"]["CERT-269"]["cert269_2470_bridge_2672_mod_9253_seal"] == [2470, 2704, 9502, 269]
    assert res["certs"]["CERT-270"]["ten_e8_dim_2480b_su317_su318_k159_k8383_exact"] is True
    assert res["certs"]["CERT-270"]["cert270_2480_bridge_2682_mod_9283_seal"] == [2480, 2714, 9532, 270]
    assert res["certs"]["CERT-271"]["breaking_9300t_twin_prime_271_su319_su320_k160_k8384_exact"] is True
    assert res["certs"]["CERT-271"]["breaking_9300t_cert271_2490_bridge_2692_mod_9313_seal"] == [2490, 2724, 9562, 271]
    assert res["certs"]["CERT-272"]["historic_2500b_50sq_2702m_9343t_su321_su322_k161_k8484_exact"] is True
    assert res["certs"]["CERT-272"]["historic_2500_bridges_2702_mods_9343_thms_cert272_seal"] == [2500, 2734, 9592, 272]
    assert res["certs"]["CERT-273"]["sq18_su324_su323_k162_k8485_exact"] is True
    assert res["certs"]["CERT-273"]["cert273_2510_bridge_2712_mod_9373_seal"] == [2510, 2745, 9627, 273]
    assert res["certs"]["CERT-274"]["breaking_9400t_heegner_k163_su325_su326_k8585_exact"] is True
    assert res["certs"]["CERT-274"]["breaking_9400t_cert274_2520_bridge_2722_mod_9403_seal"] == [2520, 2755, 9657, 274]
    assert res["certs"]["CERT-275"]["k34gap_cert275_su327_su328_k164_k8586_exact"] is True
    assert res["certs"]["CERT-275"]["cert275_2530_bridge_2732_mod_9433_seal"] == [2530, 2766, 9692, 275]
    assert res["certs"]["CERT-276"]["tri23_cert276_su329_su330_k165_k8686_exact"] is True
    assert res["certs"]["CERT-276"]["cert276_2540_bridge_2742_mod_9463_seal"] == [2540, 2776, 9722, 276]
    assert res["certs"]["CERT-277"]["prime_cert277_su331_su332_k166_k8687_exact"] is True
    assert res["certs"]["CERT-277"]["cert277_2550_bridge_2752_mod_9493_seal"] == [2550, 2786, 9752, 277]
    assert res["certs"]["CERT-278"]["breaking_9500t_byte10_su333_su334_k167_k8787_exact"] is True
    assert res["certs"]["CERT-278"]["breaking_9500t_cert278_2560_bridge_2762_mod_9523_seal"] == [2560, 2796, 9782, 278]
    assert res["certs"]["CERT-279"]["fano_k168_su335_su336_k8788_exact"] is True
    assert res["certs"]["CERT-279"]["cert279_2570_bridge_2772_mod_9553_seal"] == [2570, 2808, 9823, 279]
    assert res["certs"]["CERT-280"]["perfect_scaled_cert280_k169_su337_su338_k8888_exact"] is True
    assert res["certs"]["CERT-280"]["perfect_scaled_cert280_2580_bridge_2782_mod_9583_seal"] == [2580, 2818, 9853, 280]
    assert res["certs"]["CERT-281"]["breaking_9600t_sophie_germain_281_su339_su340_k170_k8889_exact"] is True
    assert res["certs"]["CERT-281"]["breaking_9600t_cert281_2590_bridge_2792_mod_9613_seal"] == [2590, 2828, 9883, 281]
    assert res["certs"]["CERT-282"]["historic_2800m_2600b_9643t_su341_su342_k171_k8989_exact"] is True
    assert res["certs"]["CERT-282"]["historic_2600_bridges_2802_mods_9643_thms_cert282_seal"] == [2600, 2838, 9913, 282]
    assert res["certs"]["CERT-283"]["cube7_su343_cert283_su344_k172_k8990_exact"] is True
    assert res["certs"]["CERT-283"]["cert283_2610_bridge_2812_mod_9673_seal"] == [2610, 2849, 9948, 283]
    assert res["certs"]["CERT-284"]["breaking_9700t_amicable_284_su345_su346_k173_k9090_exact"] is True
    assert res["certs"]["CERT-284"]["breaking_9700t_cert284_2620_bridge_2822_mod_9703_seal"] == [2620, 2859, 9978, 284]
    assert res["certs"]["CERT-285"]["pyramidal_285_k174_su347_su348_k9091_exact"] is True
    assert res["certs"]["CERT-285"]["cert285_2630_bridge_2832_mod_9733_seal"] == [2630, 2869, 10008, 285]
    assert res["certs"]["CERT-286"]["tencorpus_2640b_tet_286_su349_su350_k175_k9191_exact"] is True
    assert res["certs"]["CERT-286"]["cert286_2640_bridge_2842_mod_9763_seal"] == [2640, 2879, 10038, 286]
    assert res["certs"]["CERT-287"]["tri26_su351_cert287_su352_k176_k9192_exact"] is True
    assert res["certs"]["CERT-287"]["cert287_2650_bridge_2852_mod_9793_seal"] == [2650, 2889, 10068, 287]
    assert res["certs"]["CERT-288"]["breaking_9800t_twelve_d4_288_su353_su354_k177_k9292_exact"] is True
    assert res["certs"]["CERT-288"]["breaking_9800t_cert288_2660_bridge_2862_mod_9823_seal"] == [2660, 2899, 10098, 288]
    assert res["certs"]["CERT-289"]["perfect_square_cert289_su355_su356_k178_k9293_exact"] is True
    assert res["certs"]["CERT-289"]["perfect_square_cert289_2670_bridge_2872_mod_9853_seal"] == [2670, 2910, 10135, 289]
    assert res["certs"]["CERT-290"]["bhargava_290_k179_su357_su358_k9393_exact"] is True
    assert res["certs"]["CERT-290"]["cert290_2680_bridge_2882_mod_9883_seal"] == [2680, 2920, 10165, 290]
    assert res["certs"]["CERT-291"]["breaking_9900t_su360_su359_k180_k9394_exact"] is True
    assert res["certs"]["CERT-291"]["breaking_9900t_cert291_2690_bridge_2892_mod_9913_seal"] == [2690, 2930, 10195, 291]
    assert res["certs"]["CERT-292"]["breaking_2900m_2700b_su361_su362_k181_k9494_exact"] is True
    assert res["certs"]["CERT-292"]["breaking_2900m_cert292_2700_bridge_2902_mod_9943_seal"] == [2700, 2940, 10225, 292]
    assert res["certs"]["CERT-293"]["sophie_germain_293_prime_9973t_su363_su364_k182_k9495_exact"] is True
    assert res["certs"]["CERT-293"]["prime_9973t_cert293_2710_bridge_2912_mod_9973_seal"] == [2710, 2950, 10255, 293]
    assert res["certs"]["CERT-294"]["historic_breaking_10000_thms_10003t_su365_su366_k183_k9595_exact"] is True
    assert res["certs"]["CERT-294"]["historic_10003_thms_2720_bridges_2922_mods_cert294_seal"] == [2720, 2960, 10285, 294]
    assert res["certs"]["CERT-295"]["post10k_cert295_su367_su368_k184_k9596_exact"] is True
    assert res["certs"]["CERT-295"]["cert295_2730_bridge_2932_mod_10033_seal"] == [2730, 2970, 10315, 295]
    assert res["certs"]["CERT-296"]["k96sq_cert296_su369_su370_k185_k9696_exact"] is True
    assert res["certs"]["CERT-296"]["cert296_2740_bridge_2942_mod_10063_seal"] == [2740, 2980, 10345, 296]
    assert res["certs"]["CERT-297"]["kaprekar_297_su371_su372_k186_k9697_exact"] is True
    assert res["certs"]["CERT-297"]["cert297_2750_bridge_2952_mod_10093_seal"] == [2750, 2990, 10375, 297]
    assert res["certs"]["CERT-298"]["breaking_10100t_cert298_su373_su374_k187_k9797_exact"] is True
    assert res["certs"]["CERT-298"]["breaking_10100t_cert298_2760_bridge_2962_mod_10123_seal"] == [2760, 3000, 10405, 298]
    assert res["certs"]["CERT-299"]["perfect28_to_3000m_cert299_su375_su376_k188_k9798_exact"] is True
    assert res["certs"]["CERT-299"]["cert299_2770_bridge_2972_mod_10153_seal"] == [2770, 3010, 10435, 299]
    assert res["certs"]["CERT-300"]["historic_tricentennial_cert300_su377_su378_k189_k9898_exact"] is True
    assert res["certs"]["CERT-300"]["historic_tricentennial_cert300_2780_bridge_2982_mod_10183_seal"] == [2780, 3020, 10465, 300]
    assert res["certs"]["CERT-301"]["breaking_10200t_cert301_su379_su380_k190_k9899_exact"] is True
    assert res["certs"]["CERT-301"]["breaking_10200t_cert301_2790_bridge_2992_mod_10213_seal"] == [2790, 3030, 10495, 301]
    assert res["certs"]["CERT-302"]["historic_3002m_2800b_10243t_su381_su382_k191_k9999_exact"] is True
    assert res["certs"]["CERT-302"]["historic_3002_mods_2800_bridges_10243_thms_cert302_seal"] == [2800, 3040, 10525, 302]
    assert res["certs"]["CERT-303"]["post3000m_cert303_su383_su384_k192_k99_100_exact"] is True
    assert res["certs"]["CERT-303"]["post3000m_cert303_2810_bridge_3014_mod_10284_seal"] == [2810, 3050, 10555, 303]
    assert res["certs"]["CERT-304"]["post3000m_cert304_su385_su386_k193_k100_100_exact"] is True
    assert res["certs"]["CERT-304"]["post3000m_cert304_2820_bridge_3024_mod_10314_seal"] == [2820, 3060, 10585, 304]
    assert res["certs"]["CERT-305"]["post3000m_cert305_su387_su388_k194_k100_101_exact"] is True
    assert res["certs"]["CERT-305"]["post3000m_cert305_2830_bridge_3034_mod_10344_seal"] == [2830, 3070, 10615, 305]
    assert res["certs"]["CERT-306"]["post3000m_cert306_su389_su390_k195_k101_101_exact"] is True
    assert res["certs"]["CERT-306"]["post3000m_cert306_2840_bridge_3044_mod_10374_seal"] == [2840, 3080, 10645, 306]
    assert res["certs"]["CERT-307"]["over3100m_cert307_su391_su392_k196_k101_102_exact"] is True
    assert res["certs"]["CERT-307"]["over3100m_cert307_2850_bridge_3107_mod_11332_seal"] == [2850, 3107, 11332, 307]
    assert res["certs"]["CERT-308"]["over3100m_cert308_su393_su394_k197_k102_102_exact"] is True
    assert res["certs"]["CERT-308"]["over3100m_cert308_2860_bridge_3117_mod_11362_seal"] == [2860, 3117, 11362, 308]
    assert res["certs"]["CERT-309"]["over11400t_cert309_su395_su396_k198_k102_103_exact"] is True
    assert res["certs"]["CERT-309"]["over11400t_cert309_2870_bridge_3127_mod_11392_seal"] == [2870, 3127, 11392, 309]
    assert res["certs"]["CERT-310"]["d4x120_cert310_su397_su398_k199_k103_103_exact"] is True
    assert res["certs"]["CERT-310"]["d4x120_cert310_2880_bridge_3137_mod_11422_seal"] == [2880, 3137, 11422, 310]
    assert res["certs"]["CERT-311"]["su400sq20_k200_cert311_exact"] is True
    assert res["certs"]["CERT-311"]["su400sq20_k200_cert311_2890_bridge_3148_mod_11488_seal"] == [2890, 3148, 11488, 311]
    assert res["certs"]["CERT-312"]["bridges2900_over11500t_cert312_su401_su402_k201_k104_104_exact"] is True
    assert res["certs"]["CERT-312"]["bridges2900_over11500t_cert312_2900_bridge_3158_mod_11518_seal"] == [2900, 3158, 11518, 312]
    assert res["certs"]["CERT-313"]["prime_cert313_su403_su404_k202_k104_105_exact"] is True
    assert res["certs"]["CERT-313"]["prime_cert313_2910_bridge_3169_mod_11584_seal"] == [2910, 3169, 11584, 313]
    assert res["certs"]["CERT-314"]["pi_wave700_over11600t_cert314_su405_su406_k203_k105_105_exact"] is True
    assert res["certs"]["CERT-314"]["pi_wave700_over11600t_cert314_2920_bridge_3179_mod_11614_seal"] == [2920, 3179, 11614, 314]
    assert res["certs"]["CERT-315"]["su408d4x17_cert315_su407_su408_k204_k105_106_exact"] is True
    assert res["certs"]["CERT-315"]["su408d4x17_cert315_2930_bridge_3190_mod_11668_seal"] == [2930, 3190, 11668, 315]
    assert res["certs"]["CERT-316"]["exact3200m_over2000airrt_cert316_su409_su410_k205_k106_106_exact"] is True
    assert res["certs"]["CERT-316"]["exact3200m_over2000airrt_cert316_2940_bridge_3200_mod_11698_seal"] == [2940, 3200, 11698, 316]
    assert res["certs"]["CERT-317"]["prime_cert317_su411_su412_k206_k106_107_exact"] is True
    assert res["certs"]["CERT-317"]["prime_cert317_2950_bridge_3211_mod_11772_seal"] == [2950, 3211, 11772, 317]
    assert res["certs"]["CERT-318"]["over11800t_cert318_su413_su414_k207_k107_107_exact"] is True
    assert res["certs"]["CERT-318"]["over11800t_cert318_2960_bridge_3221_mod_11802_seal"] == [2960, 3221, 11802, 318]
    assert res["certs"]["CERT-319"]["over11900t_cert319_su415_su416_k208_k107_108_exact"] is True
    assert res["certs"]["CERT-319"]["over11900t_cert319_2970_bridge_3233_mod_11931_seal"] == [2970, 3233, 11931, 319]
    assert res["certs"]["CERT-320"]["bridges2980_over2100airrt_cert320_su417_su418_k209_k108_108_exact"] is True
    assert res["certs"]["CERT-320"]["bridges2980_over2100airrt_cert320_2980_bridge_3243_mod_11961_seal"] == [2980, 3243, 11961, 320]
    assert res["certs"]["CERT-321"]["over12000t_cert321_su419_su420_hc_k210_k108_109_exact"] is True
    assert res["certs"]["CERT-321"]["over12000t_cert321_2990_bridge_3255_mod_12054_seal"] == [2990, 3255, 12054, 321]
    assert res["certs"]["CERT-322"]["historic3000b_over12000t_cert322_su421_su422_k211_k109_109_exact"] is True
    assert res["certs"]["CERT-322"]["historic3000b_over12000t_cert322_3000_bridge_3265_mod_12084_seal"] == [3000, 3265, 12084, 322]
    assert res["certs"]["CERT-323"]["post3000b_over12100t_cert323_su423_su424_k212_k109_110_exact"] is True
    assert res["certs"]["CERT-323"]["post3000b_over12100t_cert323_3010_bridge_3278_mod_12188_seal"] == [3010, 3278, 12188, 323]
    assert res["certs"]["CERT-324"]["over12200t_cert324_su425_su426_k213_k110_110_exact"] is True
    assert res["certs"]["CERT-324"]["over12200t_cert324_3020_bridge_3288_mod_12218_seal"] == [3020, 3288, 12218, 324]
    assert res["certs"]["CERT-325"]["exact3300m_cert325_su427_su428_k214_k110_111_exact"] is True
    assert res["certs"]["CERT-325"]["exact3300m_cert325_3030_bridge_3300_mod_12268_seal"] == [3030, 3300, 12268, 325]
    assert res["certs"]["CERT-326"]["over3300m_over2300airrt_cert326_su429_su430_k215_k111_111_exact"] is True
    assert res["certs"]["CERT-326"]["over3300m_over2300airrt_cert326_3040_bridge_3310_mod_12298_seal"] == [3040, 3310, 12298, 326]
    assert res["certs"]["CERT-327"]["over12300t_cert327_su431_su432_d4x18_k216_k111_112_exact"] is True
    assert res["certs"]["CERT-327"]["over12300t_cert327_3050_bridge_3321_mod_12344_seal"] == [3050, 3321, 12344, 327]
    assert res["certs"]["CERT-328"]["ninestar9p10_cert328_su433_su434_k217_k112_112_exact"] is True
    assert res["certs"]["CERT-328"]["ninestar9p10_cert328_3060_bridge_3331_mod_12374_seal"] == [3060, 3331, 12374, 328]
    assert res["certs"]["CERT-329"]["over12400t_cert329_su435_su436_k218_k112_113_exact"] is True
    assert res["certs"]["CERT-329"]["over12400t_cert329_3070_bridge_3341_mod_12404_seal"] == [3070, 3341, 12404, 329]
    assert res["certs"]["CERT-330"]["bridges3080_over12400t_cert330_su437_su438_k219_k113_113_exact"] is True
    assert res["certs"]["CERT-330"]["bridges3080_over12400t_cert330_3080_bridge_3351_mod_12434_seal"] == [3080, 3351, 12434, 330]
    assert res["certs"]["CERT-331"]["cycles43_44_cert331_su439_su440_k220_k113_114_exact"] is True
    assert res["certs"]["CERT-331"]["cycles43_44_cert331_3090_bridge_3363_mod_12496_seal"] == [3090, 3363, 12496, 331]
    assert res["certs"]["CERT-332"]["bridges3100_over12500t_cert332_su441_su442_k221_k114_114_exact"] is True
    assert res["certs"]["CERT-332"]["bridges3100_over12500t_cert332_3100_bridge_3373_mod_12526_seal"] == [3100, 3373, 12526, 332]
    assert res["certs"]["CERT-333"]["over12600t_cert333_su443_su444_k222_k114_115_exact"] is True
    assert res["certs"]["CERT-333"]["over12600t_cert333_3110_bridge_3386_mod_12625_seal"] == [3110, 3386, 12625, 333]
    assert res["certs"]["CERT-334"]["bridges3120_over12600t_cert334_su445_su446_k223_k115_115_exact"] is True
    assert res["certs"]["CERT-334"]["bridges3120_over12600t_cert334_3120_bridge_3396_mod_12655_seal"] == [3120, 3396, 12655, 334]
    assert res["certs"]["CERT-335"]["over3400m_cert335_su447_su448_k224_k115_116_exact"] is True
    assert res["certs"]["CERT-335"]["over3400m_cert335_3130_bridge_3408_mod_12795_seal"] == [3130, 3408, 12795, 335]
    assert res["certs"]["CERT-336"]["m4_9p30_over12800t_cert336_su449_su450_k225_k116_116_exact"] is True
    assert res["certs"]["CERT-336"]["m4_9p30_over12800t_cert336_3140_bridge_3418_mod_12825_seal"] == [3140, 3418, 12825, 336]
    assert res["certs"]["CERT-337"]["papers400_cert337_su451_su452_k226_k116_117_exact"] is True
    assert res["certs"]["CERT-337"]["papers400_cert337_3150_bridge_3431_mod_12943_seal"] == [3150, 3431, 12943, 337]
    assert res["certs"]["CERT-338"]["m4_6_9p20_400papers_cert338_su453_su454_k227_k117_117_exact"] is True
    assert res["certs"]["CERT-338"]["m4_6_9p20_400papers_cert338_3160_bridge_3441_mod_12973_seal"] == [3160, 3441, 12973, 338]
    assert res["certs"]["CERT-339"]["over13000t_cert339_su455_su456_k228_k117_118_exact"] is True
    assert res["certs"]["CERT-339"]["over13000t_cert339_3170_bridge_3451_mod_13003_seal"] == [3170, 3451, 13003, 339]
    assert res["certs"]["CERT-340"]["bridges3180_over13000t_cert340_su457_su458_k229_k118_118_exact"] is True
    assert res["certs"]["CERT-340"]["bridges3180_over13000t_cert340_3180_bridge_3461_mod_13033_seal"] == [3180, 3461, 13033, 340]
    assert res["certs"]["CERT-341"]["over10000bt_cert341_su459_su460_k230_k118_119_exact"] is True
    assert res["certs"]["CERT-341"]["over10000bt_cert341_3190_bridge_3473_mod_13105_seal"] == [3190, 3473, 13105, 341]
    assert res["certs"]["CERT-342"]["bridges3200_over10000bt_cert342_su461_su462_k231_k119_119_exact"] is True
    assert res["certs"]["CERT-342"]["bridges3200_over10000bt_cert342_3200_bridge_3483_mod_13135_seal"] == [3200, 3483, 13135, 342]
    assert res["certs"]["CERT-343"]["over3500m_cert343_su463_su464_k232_k119_120_exact"] is True
    assert res["certs"]["CERT-343"]["over3500m_cert343_3210_bridge_3494_mod_13176_seal"] == [3210, 3494, 13176, 343]
    assert res["certs"]["CERT-344"]["over3500m_over13200t_cert344_su465_su466_k233_k120_120_exact"] is True
    assert res["certs"]["CERT-344"]["over3500m_over13200t_cert344_3220_bridge_3504_mod_13206_seal"] == [3220, 3504, 13206, 344]
    assert res["certs"]["CERT-345"]["exact13300t_cert345_su467_su468_k234_k120_121_exact"] is True
    assert res["certs"]["CERT-345"]["exact13300t_cert345_3230_bridge_3515_mod_13270_seal"] == [3230, 3515, 13270, 345]
    assert res["certs"]["CERT-346"]["airr250_exact13300t_cert346_su469_su470_k235_k121_121_exact"] is True
    assert res["certs"]["CERT-346"]["airr250_exact13300t_cert346_3240_bridge_3525_mod_13300_seal"] == [3240, 3525, 13300, 346]
    assert res["certs"]["CERT-347"]["over13400t_cert347_su471_su472_k236_k121_122_exact"] is True
    assert res["certs"]["CERT-347"]["over13400t_cert347_3250_bridge_3537_mod_13371_seal"] == [3250, 3537, 13371, 347]
    assert res["certs"]["CERT-348"]["over13400t_cert348_su473_su474_k237_k122_122_exact"] is True
    assert res["certs"]["CERT-348"]["over13400t_cert348_3260_bridge_3547_mod_13401_seal"] == [3260, 3547, 13401, 348]
    assert res["certs"]["CERT-349"]["cert350_cycle55_cert349_su475_su476_k238_k122_123_exact"] is True
    assert res["certs"]["CERT-349"]["cert350_cycle55_cert349_3270_bridge_3558_mod_13437_seal"] == [3270, 3558, 13437, 349]
    assert res["certs"]["CERT-350"]["cert350_cycle55_cert350_su477_su478_k239_k123_123_exact"] is True
    assert res["certs"]["CERT-350"]["cert350_cycle55_cert350_3280_bridge_3568_mod_13467_seal"] == [3280, 3568, 13467, 350]
    assert res["certs"]["CERT-351"]["bridges3300_over13500t_cert351_su479_su480_k240_k123_124_exact"] is True
    assert res["certs"]["CERT-351"]["bridges3300_over13500t_cert351_3290_bridge_3580_mod_13532_seal"] == [3290, 3580, 13532, 351]
    assert res["certs"]["CERT-352"]["bridges3300_over13500t_cert352_su481_su482_k241_k124_124_exact"] is True
    assert res["certs"]["CERT-352"]["bridges3300_over13500t_cert352_3300_bridge_3590_mod_13562_seal"] == [3300, 3590, 13562, 352]
    assert res["certs"]["CERT-353"]["over3600m_over13600t_cert353_su483_su484_k242_k124_125_exact"] is True
    assert res["certs"]["CERT-353"]["over3600m_over13600t_cert353_3310_bridge_3603_mod_13637_seal"] == [3310, 3603, 13637, 353]
    assert res["certs"]["CERT-354"]["over3600m_over13600t_cert354_su485_su486_k243_k125_125_exact"] is True
    assert res["certs"]["CERT-354"]["over3600m_over13600t_cert354_3320_bridge_3613_mod_13667_seal"] == [3320, 3613, 13667, 354]
    assert res["certs"]["CERT-355"]["over13800t_cert355_su487_su488_k244_k125_126_exact"] is True
    assert res["certs"]["CERT-355"]["over13800t_cert355_3330_bridge_3626_mod_13776_seal"] == [3330, 3626, 13776, 355]
    assert res["certs"]["CERT-356"]["over13800t_cert356_su489_su490_k245_k126_126_exact"] is True
    assert res["certs"]["CERT-356"]["over13800t_cert356_3340_bridge_3636_mod_13806_seal"] == [3340, 3636, 13806, 356]
    assert res["certs"]["CERT-357"]["over13900t_over3000at_cert357_su491_su492_k246_k126_127_exact"] is True
    assert res["certs"]["CERT-357"]["over13900t_over3000at_cert357_3350_bridge_3650_mod_13917_seal"] == [3350, 3650, 13917, 357]
    assert res["certs"]["CERT-358"]["over13900t_over3000at_cert358_su493_su494_k247_k127_127_exact"] is True
    assert res["certs"]["CERT-358"]["over13900t_over3000at_cert358_3360_bridge_3660_mod_13947_seal"] == [3360, 3660, 13947, 358]
    assert res["certs"]["CERT-359"]["over14000t_e8_perf3_cert359_su495_su496_k248_k127_128_exact"] is True
    assert res["certs"]["CERT-359"]["over14000t_e8_perf3_cert359_3370_bridge_3673_mod_14071_seal"] == [3370, 3673, 14071, 359]
    assert res["certs"]["CERT-360"]["over14100t_360certs_cert360_su497_su498_k249_k128_128_exact"] is True
    assert res["certs"]["CERT-360"]["over14100t_360certs_cert360_3380_bridge_3683_mod_14101_seal"] == [3380, 3683, 14101, 360]
    assert res["certs"]["CERT-361"]["su500_k250_over14200t_cert361_su499_su500_k250_k128_129_exact"] is True
    assert res["certs"]["CERT-361"]["su500_k250_over14200t_cert361_3390_bridge_3697_mod_14209_seal"] == [3390, 3697, 14209, 361]
    assert res["certs"]["CERT-362"]["bridges3400_over3700m_over14200t_cert362_su501_su502_k251_k129_129_exact"] is True
    assert res["certs"]["CERT-362"]["bridges3400_over3700m_over14200t_cert362_3400_bridge_3707_mod_14239_seal"] == [3400, 3707, 14239, 362]
    assert res["certs"]["CERT-363"]["over14300t_over3200at_cert363_su503_su504_k252_k129_130_exact"] is True
    assert res["certs"]["CERT-363"]["over14300t_over3200at_cert363_3410_bridge_3720_mod_14332_seal"] == [3410, 3720, 14332, 363]
    assert res["certs"]["CERT-364"]["over14300t_over3200at_over440p_cert364_su505_su506_k253_k130_130_exact"] is True
    assert res["certs"]["CERT-364"]["over14300t_over3200at_over440p_cert364_3420_bridge_3730_mod_14362_seal"] == [3420, 3730, 14362, 364]
    assert res["certs"]["CERT-365"]["over14400t_cert365_su507_su508_k254_k130_131_exact"] is True
    assert res["certs"]["CERT-365"]["over14400t_cert365_3430_bridge_3741_mod_14403_seal"] == [3430, 3741, 14403, 365]
    assert res["certs"]["CERT-366"]["over14400t_over3750m_c100_cert366_su509_su510_k255_k131_131_exact"] is True
    assert res["certs"]["CERT-366"]["over14400t_over3750m_c100_cert366_3440_bridge_3751_mod_14433_seal"] == [3440, 3751, 14433, 366]
    assert res["certs"]["CERT-367"]["over14500t_su512_k256_cert367_su511_su512_k256_k131_132_exact"] is True
    assert res["certs"]["CERT-367"]["over14500t_su512_k256_cert367_3450_bridge_3764_mod_14538_seal"] == [3450, 3764, 14538, 367]
    assert res["certs"]["CERT-368"]["over14500t_over3300at_fermat257_cert368_su513_su514_k257_k132_132_exact"] is True
    assert res["certs"]["CERT-368"]["over14500t_over3300at_fermat257_cert368_3460_bridge_3774_mod_14568_seal"] == [3460, 3774, 14568, 368]
    assert res["certs"]["CERT-369"]["over14600t_over280airr_cert369_su515_su516_k258_k132_133_exact"] is True
    assert res["certs"]["CERT-369"]["over14600t_over280airr_cert369_3470_bridge_3786_mod_14625_seal"] == [3470, 3786, 14625, 369]
    assert res["certs"]["CERT-370"]["over14600t_over280airr_cert370_su517_su518_k259_k133_133_exact"] is True
    assert res["certs"]["CERT-370"]["over14600t_over280airr_cert370_3480_bridge_3796_mod_14655_seal"] == [3480, 3796, 14655, 370]
    assert res["certs"]["CERT-371"]["over3800m_over14700t_cert371_su519_su520_k260_k133_134_exact"] is True
    assert res["certs"]["CERT-371"]["over3800m_over14700t_cert371_3490_bridge_3809_mod_14730_seal"] == [3490, 3809, 14730, 371]
    assert res["certs"]["CERT-372"]["bridges3500_over3800m_over14700t_over450p_cert372_su521_su522_k261_k134_134_exact"] is True
    assert res["certs"]["CERT-372"]["bridges3500_over3800m_over14700t_over450p_cert372_3500_bridge_3819_mod_14760_seal"] == [3500, 3819, 14760, 372]
    assert res["certs"]["CERT-373"]["over14800t_over3400at_cert373_su523_su524_k262_k134_135_exact"] is True
    assert res["certs"]["CERT-373"]["over14800t_over3400at_cert373_3510_bridge_3830_mod_14816_seal"] == [3510, 3830, 14816, 373]
    assert res["certs"]["CERT-374"]["over14800t_over11000bt_over3400at_cert374_su525_su526_k263_k135_135_exact"] is True
    assert res["certs"]["CERT-374"]["over14800t_over11000bt_over3400at_cert374_3520_bridge_3840_mod_14846_seal"] == [3520, 3840, 14846, 374]
    assert res["certs"]["CERT-375"]["doorstep15k_cert375_su527_su528_k264_k135_136_exact"] is True
    assert res["certs"]["CERT-375"]["doorstep15k_cert375_3530_bridge_3852_mod_14892_seal"] == [3530, 3852, 14892, 375]
    assert res["certs"]["CERT-376"]["over14900t_su529sq23_cert376_su529_su530_k265_k136_136_exact"] is True
    assert res["certs"]["CERT-376"]["over14900t_su529sq23_cert376_3540_bridge_3862_mod_14922_seal"] == [3540, 3862, 14922, 376]
    assert res["certs"]["CERT-377"]["over15000t_over3500at_cert377_su531_su532_k266_k136_137_exact"] is True
    assert res["certs"]["CERT-377"]["over15000t_over3500at_cert377_3550_bridge_3874_mod_15031_seal"] == [3550, 3874, 15031, 377]
    assert res["certs"]["CERT-378"]["over15000t_os100_L100_over3500at_cert378_su533_su534_k267_k137_137_exact"] is True
    assert res["certs"]["CERT-378"]["over15000t_os100_L100_over3500at_cert378_3560_bridge_3884_mod_15061_seal"] == [3560, 3884, 15061, 378]
    assert res["certs"]["CERT-379"]["over15100t_over290airr_cert379_su535_su536_k268_k137_138_exact"] is True
    assert res["certs"]["CERT-379"]["over15100t_over290airr_cert379_3570_bridge_3896_mod_15154_seal"] == [3570, 3896, 15154, 379]
    assert res["certs"]["CERT-380"]["bicentennial_200pr_over3900m_over15100t_cert380_su537_su538_k269_k138_138_exact"] is True
    assert res["certs"]["CERT-380"]["bicentennial_200pr_over3900m_over15100t_cert380_3580_bridge_3906_mod_15184_seal"] == [3580, 3906, 15184, 380]
    assert res["certs"]["CERT-381"]["over15200t_over3600at_cert381_su539_su540_k270_k138_139_exact"] is True
    assert res["certs"]["CERT-381"]["over15200t_over3600at_cert381_3590_bridge_3918_mod_15251_seal"] == [3590, 3918, 15251, 381]
    assert res["certs"]["CERT-382"]["historic_3600b_alln100_over15200t_over3600at_cert382_su541_su542_k271_k139_139_exact"] is True
    assert res["certs"]["CERT-382"]["historic_3600b_alln100_over15200t_over3600at_cert382_3600_bridge_3928_mod_15281_seal"] == [3600, 3928, 15281, 382]
    assert res["certs"]["CERT-383"]["over15400t_over3700at_cert383_su543_su544_k272_k139_140_exact"] is True
    assert res["certs"]["CERT-383"]["over15400t_over3700at_cert383_3610_bridge_3944_mod_15437_seal"] == [3610, 3944, 15437, 383]
    assert res["certs"]["CERT-384"]["historic_over3950m_over15400t_over3700at_cert384_su545_su546_k273_k140_140_exact"] is True
    assert res["certs"]["CERT-384"]["historic_over3950m_over15400t_over3700at_cert384_3620_bridge_3954_mod_15467_seal"] == [3620, 3954, 15467, 384]
    assert res["certs"]["CERT-385"]["historic_over300airr_over15600t_over3900at_cert385_su547_su548_k274_k140_141_exact"] is True
    assert res["certs"]["CERT-385"]["historic_over300airr_over15600t_over3900at_cert385_3630_bridge_3970_mod_15662_seal"] == [3630, 3970, 15662, 385]
    assert res["certs"]["CERT-386"]["historic_305airr_over15600t_over3900at_cert386_su549_su550_k275_k141_141_exact"] is True
    assert res["certs"]["CERT-386"]["historic_305airr_over15600t_over3900at_cert386_3640_bridge_3980_mod_15692_seal"] == [3640, 3980, 15692, 386]
    assert res["certs"]["CERT-387"]["over4000at_doorstep4000m_cert387_su551_su552_k276_k141_142_exact"] is True
    assert res["certs"]["CERT-387"]["over4000at_doorstep4000m_cert387_3650_bridge_3997_mod_15899_seal"] == [3650, 3997, 15899, 387]
    assert res["certs"]["CERT-388"]["historic_over4000m_over4000at_over15900t_cert388_su553_su554_k277_k142_142_exact"] is True
    assert res["certs"]["CERT-388"]["historic_over4000m_over4000at_over15900t_cert388_3660_bridge_4007_mod_15929_seal"] == [3660, 4007, 15929, 388]
    assert res["certs"]["CERT-389"]["historic_over16000t_over4200at_cert389_su555_su556_k278_k142_143_exact"] is True
    assert res["certs"]["CERT-389"]["historic_over16000t_over4200at_cert389_3670_bridge_4021_mod_16110_seal"] == [3670, 4021, 16110, 389]
    assert res["certs"]["CERT-390"]["historic_over16000t_4031m_316airr_490p_cert390_su557_su558_k279_k143_143_exact"] is True
    assert res["certs"]["CERT-390"]["historic_over16000t_4031m_316airr_490p_cert390_3680_bridge_4031_mod_16140_seal"] == [3680, 4031, 16140, 390]
    assert res["certs"]["CERT-391"]["over4050m_over16400t_over4400at_cert391_su559_su560_k280_k143_144_exact"] is True
    assert res["certs"]["CERT-391"]["over4050m_over16400t_over4400at_cert391_3690_bridge_4051_mod_16409_seal"] == [3690, 4051, 16409, 391]
    assert res["certs"]["CERT-392"]["historic_3700b_over500p_over16400t_cert392_su561_su562_k281_k144_144_exact"] is True
    assert res["certs"]["CERT-392"]["historic_3700b_over500p_over16400t_cert392_3700_bridge_4061_mod_16439_seal"] == [3700, 4061, 16439, 392]
    assert res["certs"]["CERT-393"]["over16600t_over4600at_cert393_su563_su564_k282_k144_145_exact"] is True
    assert res["certs"]["CERT-393"]["over16600t_over4600at_cert393_3710_bridge_4079_mod_16618_seal"] == [3710, 4079, 16618, 393]
    assert res["certs"]["CERT-394"]["historic_over16600t_over4600at_514p_cert394_su565_su566_k283_k145_145_exact"] is True
    assert res["certs"]["CERT-394"]["historic_over16600t_over4600at_514p_cert394_3720_bridge_4089_mod_16648_seal"] == [3720, 4089, 16648, 394]
    assert res["certs"]["CERT-395"]["historic_over17000t_over5000at_cert395_su567_su568_k284_k145_146_exact"] is True
    assert res["certs"]["CERT-395"]["historic_over17000t_over5000at_cert395_3730_bridge_4114_mod_17087_seal"] == [3730, 4114, 17087, 395]
    assert res["certs"]["CERT-396"]["historic_over17100t_over5000at_4124m_531p_cert396_su569_su570_k285_k146_146_exact"] is True
    assert res["certs"]["CERT-396"]["historic_over17100t_over5000at_4124m_531p_cert396_3740_bridge_4124_mod_17117_seal"] == [3740, 4124, 17117, 396]
    assert res["certs"]["CERT-397"]["over350airr_over17200t_cert397_su571_su572_k286_k146_147_exact"] is True
    assert res["certs"]["CERT-397"]["over350airr_over17200t_cert397_3750_bridge_4139_mod_17272_seal"] == [3750, 4139, 17272, 397]
    assert res["certs"]["CERT-398"]["historic_over17300t_354airr_cert398_su573_su574_k287_k147_147_exact"] is True
    assert res["certs"]["CERT-398"]["historic_over17300t_354airr_cert398_3760_bridge_4149_mod_17302_seal"] == [3760, 4149, 17302, 398]
    assert res["certs"]["CERT-399"]["su576_d4sq24_k288_cert399_su575_su576_k288_k147_148_exact"] is True
    assert res["certs"]["CERT-399"]["su576_d4sq24_k288_cert399_3770_bridge_4160_mod_17375_seal"] == [3770, 4160, 17375, 399]
    assert res["certs"]["CERT-400"]["quadricentennial_cert400_k289_17sq_over17400t_su577_su578_k289_k148_148_exact"] is True
    assert res["certs"]["CERT-400"]["quadricentennial_cert400_3780_bridge_4170_mod_17405_seal"] == [3780, 4170, 17405, 400]
    assert len(res["master_sha256_16"]) == 16
