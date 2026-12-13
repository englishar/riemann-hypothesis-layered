import Main
import Corollaries.DBN.FromStrip
import Strip.New.Strip.SixSevenths
import Strip.New.Strip.FiveSixths
import Strip.New.Strip.FourFifths
import Strip.New.Strip.Cover.FinalMain
import ConditionalH.Main
import SiegelZeros.Main
import Explanations.NoGlobalTwist
import Explanations.LiftCost
import Explanations.SharpnessMultiplier
import Explanations.CMScale
import Explanations.PeriodLiftGram
import Explanations.MainAmountEta
import Explanations.LiftHeightsFlat
import ConditionalH.JointSanity

/-!
# Axioms of the roots

Prints the axioms of the 17 root theorems of the proof, of `SiegelZeros.uniform_exclusion` and of
the theorems of the library `Explanations` (not part of the proof): `New.Data.no_global_twist_rh`
the chain-cost ledger of `Explanations.LiftCost` and the sharper multiplier bound of
`Explanations.SharpnessMultiplier`, the one-sided Chowla–Selberg input of `Explanations.CMScale`,
the main amount in the untwisted rank-one norms of `Explanations.MainAmountEta`, and
`LiftHeights♭ ⇒ LiftHeights` with its consequences (`Explanations.LiftHeightsFlat`).
Every line must read exactly `[propext, Classical.choice, Quot.sound]`. Run from the repository
root with `lake env lean scripts/PrintRootAxioms.lean` (after `lake build`).
-/

#print axioms riemannHypothesis
#print axioms New.grh
#print axioms New.riemannHypothesis_of_galoisInput
#print axioms New.galoisInput
#print axioms New.grh_of_liftHeightsExist
#print axioms New.riemannHypothesis_of_H
#print axioms New.Strip.zeroFree_six_sevenths
#print axioms New.Strip.dirichletL_ne_zero_six_sevenths
#print axioms New.Strip.zeroFree_five_sixths
#print axioms New.Strip.dirichletL_ne_zero_five_sixths
#print axioms New.Strip.zeroFree_four_fifths
#print axioms New.Strip.dirichletL_ne_zero_four_fifths
#print axioms New.Strip34.Cover.riemannZeta_ne_zero_three_quarters_strip34
#print axioms New.Strip34.Cover.dirichletL_ne_zero_three_quarters_strip34
#print axioms New.DBN.H_zeros_real_of_le_nine_fiftieths
#print axioms New.DBN.H_zeros_real_of_le_two_ninths
#print axioms New.DBN.H_zeros_real_of_one_eighth_le
#print axioms SiegelZeros.uniform_exclusion
#print axioms New.Data.no_global_twist_rh
#print axioms New.Data.levelLossPerLift_mem
#print axioms New.Data.levelCharge_mem
#print axioms New.Data.levelAllowedCharge_mem
#print axioms New.Data.card_ladderEntries
#print axioms New.Data.targetParameter_ladder
#print axioms New.Data.k_mul_mainPairHeightBound
#print axioms New.Data.level_absorbs_all_lifts
#print axioms New.Data.allowedLoss_N
#print axioms New.Data.defectBound_eq
#print axioms New.Selmer.low_weights_eq_m
#print axioms New.Rows.card_carrierIndex
#print axioms New.Rows.card_flatIndex
#print axioms New.Rows.card_firstFactorIndex'
#print axioms New.Rows.denominatorExponent_splittingV_le
#print axioms New.Rows.chain_comparison_total
#print axioms New.Data.m_sq_mem
#print axioms New.Data.chain_costs_vs_errorUnit
#print axioms New.Data.sharpExponent_le
#print axioms New.Data.hundred_mul_logB_sq_le_m
#print axioms New.Data.norm_map_mul_intVacuum_le_sharp
#print axioms New.Data.two_mul_k_mul_sharp_bound
#print axioms New.Parameters.cmScale_strip_input
#print axioms New.Data.heightLe_inv_norm_trivialLift_sq_one_of_le
#print axioms New.Data.directionAmount_le_of_norm_trivialLift_sq_ge
#print axioms New.Data.CriticalPair.ratio_one
#print axioms New.Data.directionAmount_le_of_lineDenominator_one
#print axioms New.Data.MFoldTwist.powTwist_one_toTameChar
#print axioms New.Data.directionAmount_le_of_rankOneTargetAbs_one
#print axioms New.Data.six_mul_denominatorBudget_lt_directionAmount_of_rh
#print axioms New.Data.not_rankOneTargetAbs_one_of_rh
#print axioms New.Data.heightLe_untwistedMainConstant
#print axioms New.Data.LiftHeightsFlat.liftHeights
#print axioms New.Data.PartialTargetAbs.liftHeightsFlat
#print axioms New.liftHeightsExist_of_flat
#print axioms New.liftHeightsExistFlat_of_H
#print axioms New.grh_of_liftHeightsExistFlat
#print axioms New.Data.integral_forms_long_flat
#print axioms New.Data.main_cancels_flat
#print axioms New.star_inequality_flat
#print axioms New.TwistedLattice.covolume_add_index_nonneg_of_detCertificate
#print axioms New.grh_of_partialTargetJointExist
#print axioms New.hypothesisHJoint_of_H
#print axioms New.grh_of_HJoint
#print axioms New.riemannHypothesis_of_HJoint
#print axioms New.hypothesisHJoint
#print axioms New.riemannHypothesis_via_HJoint
