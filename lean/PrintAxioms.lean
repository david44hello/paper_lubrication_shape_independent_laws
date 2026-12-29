-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LubricationLaws

/-!
# Public Verification Audit (`PrintAxioms.lean`)

Checks the exact types and `#print axioms` dependencies of all 27 headline theorems in
`LubricationLaws.Paper`.
-/

#check @LubricationLaws.Paper.theorem_1_1_EA_hilbert_sphere
#print axioms LubricationLaws.Paper.theorem_1_1_EA_hilbert_sphere
#check @LubricationLaws.Paper.theorem_1_1_VI_hilbert_ball
#print axioms LubricationLaws.Paper.theorem_1_1_VI_hilbert_ball
#check @LubricationLaws.Paper.theorem_1_1_qplus
#print axioms LubricationLaws.Paper.theorem_1_1_qplus
#check @LubricationLaws.Paper.theorem_1_2_poiseuille_ceiling
#print axioms LubricationLaws.Paper.theorem_1_2_poiseuille_ceiling
#check @LubricationLaws.Paper.theorem_1_2_poiseuille_sharp
#print axioms LubricationLaws.Paper.theorem_1_2_poiseuille_sharp
#check @LubricationLaws.Paper.theorem_1_3_cassels_ratio
#print axioms LubricationLaws.Paper.theorem_1_3_cassels_ratio
#check @LubricationLaws.Paper.theorem_1_3_cassels_sharp_1D
#print axioms LubricationLaws.Paper.theorem_1_3_cassels_sharp_1D
#check @LubricationLaws.Paper.theorem_2_1_load_enclosure
#print axioms LubricationLaws.Paper.theorem_2_1_load_enclosure
#check @LubricationLaws.Paper.theorem_2_2_reciprocity
#print axioms LubricationLaws.Paper.theorem_2_2_reciprocity
#check @LubricationLaws.Paper.theorem_2_2_linear_pad_equality
#print axioms LubricationLaws.Paper.theorem_2_2_linear_pad_equality
#check @LubricationLaws.Paper.theorem_2_3_polya_load_ceiling
#print axioms LubricationLaws.Paper.theorem_2_3_polya_load_ceiling
#check @LubricationLaws.Paper.theorem_2_3_positive_pressure_ceiling
#print axioms LubricationLaws.Paper.theorem_2_3_positive_pressure_ceiling
#check @LubricationLaws.Paper.theorem_3_1_weighted_squeeze
#print axioms LubricationLaws.Paper.theorem_3_1_weighted_squeeze
#check @LubricationLaws.Paper.theorem_3_2_stribeck_floor_2D
#print axioms LubricationLaws.Paper.theorem_3_2_stribeck_floor_2D
#check @LubricationLaws.Paper.theorem_3_3a_1D_floor
#print axioms LubricationLaws.Paper.theorem_3_3a_1D_floor
#check @LubricationLaws.Paper.theorem_3_3a_two_level_floor_3
#print axioms LubricationLaws.Paper.theorem_3_3a_two_level_floor_3
#check @LubricationLaws.Paper.theorem_3_3b_three_level_collapse
#print axioms LubricationLaws.Paper.theorem_3_3b_three_level_collapse
#check @LubricationLaws.Paper.theorem_3_3c_2D_disk_collapse
#print axioms LubricationLaws.Paper.theorem_3_3c_2D_disk_collapse
#check @LubricationLaws.Paper.theorem_4_1_primal_first_hit
#print axioms LubricationLaws.Paper.theorem_4_1_primal_first_hit
#check @LubricationLaws.Paper.theorem_4_2_cavity_eddy_floor
#print axioms LubricationLaws.Paper.theorem_4_2_cavity_eddy_floor
#check @LubricationLaws.Paper.theorem_4_2_groove_and_dimple_caps
#print axioms LubricationLaws.Paper.theorem_4_2_groove_and_dimple_caps
#check @LubricationLaws.Paper.theorem_5_1_ehl_footprint_ceiling
#print axioms LubricationLaws.Paper.theorem_5_1_ehl_footprint_ceiling
#check @LubricationLaws.Paper.theorem_5_1_barus_isoviscous_limit
#print axioms LubricationLaws.Paper.theorem_5_1_barus_isoviscous_limit
#check @LubricationLaws.Paper.theorem_5_2_boussinesq_capacity_floor
#print axioms LubricationLaws.Paper.theorem_5_2_boussinesq_capacity_floor
#check @LubricationLaws.Paper.theorem_5_2_boussinesq_specializations
#print axioms LubricationLaws.Paper.theorem_5_2_boussinesq_specializations
#check @LubricationLaws.Paper.theorem_5_3_stokes_squeeze_bound
#print axioms LubricationLaws.Paper.theorem_5_3_stokes_squeeze_bound
#check @LubricationLaws.Paper.theorem_5_3_flat_disk_squeeze
#print axioms LubricationLaws.Paper.theorem_5_3_flat_disk_squeeze
