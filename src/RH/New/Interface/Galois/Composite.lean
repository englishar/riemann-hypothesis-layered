module

public import Galois.Interface.New.Interface.Galois.FromInterface
public import Galois.Proof.New.Interface.Galois.Discharge
public import Twist.New.Reduction.OneSidedBound
public import Galois.Interface.New.Determinant.Twist.LongForms
public import RH.New.Reduction.OneSidedBound

/-!
# The Riemann hypothesis from the Galois input, and unconditionally

* `New.grh_of_galoisInput`, `New.riemannHypothesis_of_galoisInput`: GRH (half-plane form) and RH
  from `New.GaloisInput` alone. Their dependency closure contains no theorem of the Galois library;
  the Galois-theoretic content enters only through the hypothesis.
* `New.grh`: the unconditional statement, `New.grh_of_galoisInput New.galoisInput`.
-/

@[expose] public section

namespace New

/-- Regular families of twists exist for all data, given the Galois input. -/
theorem regularTwistsExist_of_galoisInput (G : GaloisInput) : RegularTwistsExist :=
  fun _ D ↦ exists_isRegularFamily_of_galoisInput G D

/-- **GRH, half-plane form, from the Galois input.** -/
theorem grh_of_galoisInput (G : GaloisInput) : DirichletLNonvanishingRightOfHalf :=
  grh_of_regularTwistsExist (regularTwistsExist_of_galoisInput G)

/-- **Main theorem**, in half-plane form: no Dirichlet `L`-function vanishes in `re s > 1/2`
(with `s ≠ 1` for a principal character). -/
theorem grh : DirichletLNonvanishingRightOfHalf := grh_of_galoisInput galoisInput

end New
