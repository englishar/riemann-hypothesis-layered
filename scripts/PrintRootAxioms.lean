import Main
import Corollaries.DBN.FromStrip
import Strip.New.Strip.SixSevenths
import Strip.New.Strip.FiveSixths
import Strip.New.Strip.FourFifths
import Strip.New.Strip.Cover.FinalMain
import ConditionalH.Main
import SiegelZeros.Main
import Explanations.NoGlobalTwist

/-!
# Axioms of the roots

Prints the axioms of the 17 root theorems of the proof, of `SiegelZeros.uniform_exclusion` and of
`New.Data.no_global_twist_rh` (library `Explanations`, not part of the proof).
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
