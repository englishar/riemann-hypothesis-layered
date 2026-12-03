module

public import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Algebra.Order.Star.Real
public import TauCeti.Analysis.InnerProductSpace.ArrowTriangle.Basic
public import Strip.New.Determinant.Chain.Moduli
public import Strip.New.Determinant.Chain.TriangleLifts
public import Strip.New.UpperBound.Objects.RowChain
import Strip.New.Determinant.Chain.ChainNorms

/-! # `Twist.New.Determinant.Chain.NormOfChain`: `Strip` part

The `Strip`-layer declarations of `Twist.New.Determinant.Chain.NormOfChain`, split out of it in the layered
refactor (stage 3). See `Twist.New.Determinant.Chain.NormOfChain` for the overview. -/

@[expose] public section

noncomputable section

namespace New.Data

open TauCeti.ArrowTriangle

open Finset LinearMap Module

section

variable {P : Parameters} (D : Data P)

/-- The map ι_ϑ (`New.Data.lowerChainAtLevel`) restricted to the target forms, that is to the good
forms on Y₀. It takes values in the algebraic forms on Y_m whose weight has `columnsY` columns of
each height and last entry `lastEntry m`, and whose level is given by `lastResidueLevel` (trivial at
the chosen places, block upper triangular at the places of the twist) with the character
`lastLevelChar` made of the tame characters of the lifts on the diagonal blocks. -/
abbrev Θ (ϑ : D.MFoldTwist) :
    D.targetForms →ₗ[ℂ] (D.levelPlaces ϑ.toTameChar).LevelForm (lastResidueLevel ϑ.toTameChar)
      (lastLevelChar ϑ.toTameChar) D.columnsY (D.lastEntry D.m) :=
        D.lowerChainAtLevel ϑ ∘ₗ D.targetForms.subtype

end

end New.Data

end
