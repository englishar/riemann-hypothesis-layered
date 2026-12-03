module

import Mathlib.LinearAlgebra.PiTensorProduct.Finite
public import Strip.Lib.Adelic.AutomorphicForms.PAdicGauge
public import Twist.Lib.General.LinearAlgebra.BlockEmbeddings
public import Strip.Lib.Weil.DualPair.KernelDecay
public import Strip.Lib.Weil.DualPair.KernelLaws
public import Strip.Lib.General.Algebra.LevelModulus

/-! # `Strip.Lib.General.Algebra.LevelModulus`: `Twist` part

The `Twist`-layer declarations of `Strip.Lib.General.Algebra.LevelModulus`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.General.Algebra.LevelModulus` for the overview. -/

@[expose] public section

namespace New

/-!
## The level modulus of a set of chosen places and its places

For chosen places `S` (`New.LevelPlaces`: two finite families, with products `M` and `Q`, no place
conjugate to itself or to another), `New.LevelPlaces.levelModulus S c b` is the modulus `M ^ c Q` or
`M ^ c`, according to `b`.
-/

section LevelModulus

open Matrix NumberField Ideal IsPrime Set Finset Rows

variable {E : Type} [Field E] [NumberField E] {ι : Type*} [Fintype ι] {u : ι → FinPlace E}

variable [IsCMField E] (S : LevelPlaces E)

variable {S}

/-- For c ≠ 0 and a place dividing M or Q, the reduction from the residue ring modulo M^c·Q to the
residue field at that place. -/
noncomputable abbrev Rows.levelResidueAt {c : ℕ} [NeZero c] (i : S.ChosenIndex ⊕ S.TwistIndex) :
    (S.levelModulus c).ResidueRing →+* ResField ((S.chosenPlace ⊕ᵥ S.twistPlace) i) :=
  modulusResidue (S.levelModulus c) (places_levelModulus.ge ⟨i, rfl⟩)

end LevelModulus

end New
