module

public import Statements
public import Twist.New.Reduction.MainInequality
import Strip.New.Reduction.Zeros.Criterion
import Strip.New.Reduction.Zeros.PrimeNumberTheorem
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.ZeroReflection
import TauCeti.Data.Nat.ModEq
public import Galois.Glue.New.Determinant.Twist.LongForms
public import Twist.New.Reduction.Data.Existence
public import Twist.New.Reduction.OneSidedBound

/-! # `Twist.New.Reduction.OneSidedBound`: `RH` part

The `RH`-layer declarations of `Twist.New.Reduction.OneSidedBound`, split out of it in the layered
refactor (stage 3). See `Twist.New.Reduction.OneSidedBound` for the overview. -/

@[expose] public section

open DirichletCharacter Filter Finset Real ZMod

namespace New

/-- **Main theorem from regular twists**, in half-plane form: if regular families of twists exist
(`RegularTwistsExist`), no Dirichlet `L`-function vanishes in `re s > 1/2` (with `s ≠ 1` for a
principal character). -/
theorem grh_of_regularTwistsExist (hreg : RegularTwistsExist) : DirichletLNonvanishingRightOfHalf :=
  grh_of_liftHeightsExist hreg.liftHeightsExist

end New
