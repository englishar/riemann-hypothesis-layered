module

import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.Data.Rat.Cast.OfScientific
public import Twist.Lib.Weil.DualPair.KernelLaws
public import Strip.Lib.Weil.DualPair.GaloisLaw
public import Strip.Lib.ClassField.HeckeCharacter.TameModulus
public import Strip.Lib.General.LinearAlgebra.MatrixPolynomials
public import Twist.New.UpperBound.Objects.Rows
public import Strip.New.OneLift.ComparisonOperator.ExchangeData

/-! # `Galois.Interface.New.OneLift.ComparisonOperator.ExchangeData`: `Twist` part

The `Twist`-layer declarations of `Galois.Interface.New.OneLift.ComparisonOperator.ExchangeData`, split out of it in the layered
refactor (stage 3). See `Galois.Interface.New.OneLift.ComparisonOperator.ExchangeData` for the overview. -/

@[expose] public section

noncomputable section

/-!
## Moduli, index sets, polynomial and functions of the third exchange

The objects of the third exchange for admissible data `D` (`New.Data`), a tame character `ϑ`
(`New.Data.TameChar`) and an index `j`. The spaces `V″` and `V°` are the standard definite spaces
(all signs `+1`) on the index sets `New.Data.FirstFactorIndex` and `New.Data.SecondFactorIndex`.
-/

namespace New.Data

open Ideal Matrix Rows WeilData Fintype Sum LevelPlaces NumberField

variable {P : Parameters} (D : Data P)

instance instNeZeroNatM_1 : NeZero D.m := .of_gt D.ten_thousand_le_m

end New.Data

namespace New.Data

/-!
## Places of the modulus of a twist and tameness of twisted characters

For a twist `ϑ` and `c ≠ 0`, the modulus `D.twistModulus ϑ c` is the `c`-th power of the product of
the chosen places (`New.Data.IsChosen`) times the product of the places in `ϑ.Q`.
-/

section TwistTameness

variable {P : Parameters} {D : Data P}

/-- The powers of `ϖ = D.piM` are not zero. -/
instance fact_piM_pow_ne_zero (c : ℕ) : Fact (D.piM ^ c ≠ 0) := ⟨by simp⟩

end TwistTameness

end New.Data

end
