-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AlmostSymmetric

@[expose] public section

/-!
# Axiom Audit (`AlmostSymmetric`)

Prints the axioms of all 22 main results in `AlmostSymmetric.Paper`, key unconditional engines
in `AlmostSymmetric.Proofs.*`, and the non-vacuous concrete witness check in
`AlmostSymmetric.Witnesses`.
-/

-- Concrete non-vacuous witnesses
#print axioms AlmostSymmetric.Witnesses.witnesses_nontrivial

-- Part I main results
#print axioms AlmostSymmetric.Paper.thm_vol_main
#print axioms AlmostSymmetric.Paper.thm_vol_filling
#print axioms AlmostSymmetric.Paper.cor_vol_rigid
#print axioms AlmostSymmetric.Paper.cor_vol_uniform

-- Part II main results
#print axioms AlmostSymmetric.Paper.thm_ent_near
#print axioms AlmostSymmetric.Paper.cor_ent_c2cor
#print axioms AlmostSymmetric.Paper.thm_ent_entropy
#print axioms AlmostSymmetric.Paper.prop_ent_compact

-- Part III main result
#print axioms AlmostSymmetric.Paper.thm_diam_size

-- Appendix A main results
#print axioms AlmostSymmetric.Paper.thm_wall_main
#print axioms AlmostSymmetric.Paper.cor_wall_cor

-- Part IV main results
#print axioms AlmostSymmetric.Paper.thm_cb_open
#print axioms AlmostSymmetric.Paper.thm_cb_local
#print axioms AlmostSymmetric.Paper.thm_cb_symmetric
#print axioms AlmostSymmetric.Paper.thm_cb_almost
#print axioms AlmostSymmetric.Paper.thm_cb_path
#print axioms AlmostSymmetric.Paper.prop_cb_meaning
#print axioms AlmostSymmetric.Paper.cor_cb_near
#print axioms AlmostSymmetric.Paper.cor_cb_metrics
#print axioms AlmostSymmetric.Paper.cor_cb_examples
#print axioms AlmostSymmetric.Paper.thm_cb_domains
#print axioms AlmostSymmetric.Paper.thm_cb_fillings_ab
#print axioms AlmostSymmetric.Paper.thm_cb_fillings_c

-- Key unconditional pure-Mathlib proof engines
#print axioms AlmostSymmetric.Extremal.vol_retract
#print axioms AlmostSymmetric.Extremal.vol_retract_lipschitz
#print axioms AlmostSymmetric.Extremal.vol_retract_fixed
#print axioms AlmostSymmetric.Extremal.vol_retract_equivariant
#print axioms AlmostSymmetric.Extremal.vol_heights
#print axioms AlmostSymmetric.Extremal.cb_hull_extension
#print axioms AlmostSymmetric.Extremal.cb_hull_rigidity_of_constant_shift
#print axioms AlmostSymmetric.Extremal.cb_change_limit_eq
#print axioms AlmostSymmetric.DiameterJ.Jfun_concaveOn
#print axioms AlmostSymmetric.DiameterJ.existsUnique_tn
#print axioms AlmostSymmetric.DiameterJ.second_moment_bound
#print axioms AlmostSymmetric.DiameterJ.dim4_numeric_check
#print axioms AlmostSymmetric.DiameterMatrix.eigenvalue_product_min
#print axioms AlmostSymmetric.DiameterMatrix.det_symm_add_skew_ge
#print axioms AlmostSymmetric.DiameterMatrix.det_one_add_ge_one
#print axioms AlmostSymmetric.DiameterMatrix.abs_det_le_one_of_frobenius_le
#print axioms AlmostSymmetric.VolumeCore.rank_one_entropy_gap
#print axioms AlmostSymmetric.VolumeCore.vol_jacobian_weighted_combination
#print axioms AlmostSymmetric.VolumeCore.vol_jacobian_linear_cancellation
#print axioms AlmostSymmetric.VolumeCore.vol_size_subquadratic_bound
#print axioms AlmostSymmetric.VolumeCore.vol_poincare_closing
#print axioms AlmostSymmetric.VolumeCore.triple_angle_pointwise
#print axioms AlmostSymmetric.VolumeCore.defect_absorption_vanishing
#print axioms AlmostSymmetric.PartIVCore.ekeland_variational_principle
#print axioms AlmostSymmetric.PartIVCore.density_ode_step
#print axioms AlmostSymmetric.PartIVCore.density_ode_integrate
#print axioms AlmostSymmetric.PartIVCore.mul_tanh_half_ge
#print axioms AlmostSymmetric.PartIVCore.exists_unit_vector_estimates
#print axioms AlmostSymmetric.PartIVCore.horoball_det_lower_bound
#print axioms AlmostSymmetric.PartIVCore.gromov_thurston_warped_curvatures
#print axioms AlmostSymmetric.EntropyAndWalls.ConjugacyHeightData.ent_heights_a
#print axioms AlmostSymmetric.EntropyAndWalls.ConjugacyHeightData.ent_heights_b
#print axioms AlmostSymmetric.EntropyAndWalls.ConjugacyHeightData.ent_heights_c
#print axioms AlmostSymmetric.EntropyAndWalls.ConjugacyHeightData.ent_heights_d
#print axioms AlmostSymmetric.EntropyAndWalls.wall_det_one_add_posSemidef
#print axioms AlmostSymmetric.EntropyAndWalls.wall_radial_outward
#print axioms AlmostSymmetric.EntropyAndWalls.wall_reversal_shift
#print axioms AlmostSymmetric.AuxiliaryCores.log_cosh_ge_quarter_sq
#print axioms AlmostSymmetric.AuxiliaryCores.vol_angles_a_angle_le_sqrt
#print axioms AlmostSymmetric.AuxiliaryCores.gronwall_linear_bound
#print axioms AlmostSymmetric.AuxiliaryCores.vol_even_partner_lower
#print axioms AlmostSymmetric.AuxiliaryCores.cb_lsc_closing
#print axioms AlmostSymmetric.AuxiliaryCores.cb_path_first_exception
#print axioms AlmostSymmetric.DeepAnalysisCores.vol_size_b_growth
#print axioms AlmostSymmetric.DeepAnalysisCores.ent_bounds_barycentre_dist
#print axioms AlmostSymmetric.DeepAnalysisCores.frobenius_trace_of_cs
#print axioms AlmostSymmetric.DeepAnalysisCores.cb_john_prod_le
#print axioms AlmostSymmetric.DeepAnalysisCores.cb_john_stability_defect
