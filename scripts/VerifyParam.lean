import Main
import Strip.New.Strip.SixSevenths

/-! The proof of RH and the zero-free strip `Re s > 6/7` from the same, parametrised modules
(`New.ExponentProfile`): both import closures in one environment. -/

#print axioms riemannHypothesis
#print axioms riemannZeta_eq_zero_re
#print axioms LFunction_ne_zero_of_half_lt_re
#print axioms LFunction_eq_zero_re
#print axioms LFunction_eq_zero_re_of_isPrimitive
#print axioms New.grh
#print axioms New.Strip.zeroFree_six_sevenths
#print axioms New.Strip.dirichletL_ne_zero_six_sevenths
#print axioms New.Floors.realPlaceLinearDepth
#print axioms New.Floors.finitePlaceLinearDepth

example : ∀ s : ℂ, 6 / 7 < s.re → _root_.riemannZeta s ≠ 0 := New.Strip.zeroFree_six_sevenths

example : ∀ (N : ℕ) [NeZero N] (χ : _root_.DirichletCharacter ℂ N) (s : ℂ),
    6 / 7 < s.re → (χ ≠ 1 ∨ s ≠ 1) → _root_.DirichletCharacter.LFunction χ s ≠ 0 :=
  New.Strip.dirichletL_ne_zero_six_sevenths

#check @riemannHypothesis
#check @New.grh
#check @New.Strip.zeroFree_six_sevenths
#check @New.Strip.dirichletL_ne_zero_six_sevenths
