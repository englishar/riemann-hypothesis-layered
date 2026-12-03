module

import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.RingTheory.Coalgebra.CoassocSimps
public import Strip.Lib.Adelic.AutomorphicForms.Basic
public import Strip.Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms
import Strip.Lib.Adelic.AutomorphicForms.RealConvolution
import Strip.Lib.Adelic.Reduction.DefiniteClassSums
import Strip.Lib.DiscreteSeries.FlenstedJensen.PsiKTypes
import Strip.Lib.DiscreteSeries.Rigidity.KernelFixes
import Strip.Lib.GLn.SchurModule.SchurNorm
public import Strip.Lib.Adelic.AutomorphicForms.AutomorphicAsAlgebraic

/-! # `Strip.Lib.Adelic.AutomorphicForms.AutomorphicAsAlgebraic`: `Twist` part

The `Twist`-layer declarations of `Strip.Lib.Adelic.AutomorphicForms.AutomorphicAsAlgebraic`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Adelic.AutomorphicForms.AutomorphicAsAlgebraic` for the overview. -/

@[expose] public section

noncomputable section

namespace New

open NumberField MeasureTheory Fintype Subgroup DiscreteSeries

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ} {l : InfinitePlace E → n → ℤ} {s : n → ℤˣ}
  {V : Space E n s} {φ : AlgForm n κ e}

namespace Space

/-! ### The equivalence and its equivariance -/

attribute [local simp] New.Space.toAlgForm_formRep

variable (V) in
/-- For V standard and l twice the Harish-Chandra parameter of (κ, e), the isomorphism
φ ↦ `ofAlgForm l s φ` from K-fixed algebraic forms to K-fixed forms of type `typeKernel l s`. No
hypothesis is put on K. -/
def algFormEquiv [V.IsStd] (h : IsHCParam (n := n) κ e l) (K : Subgroup (Gf E n)) :
    levelSpace (algFormRep κ e) K ≃ₗ[ℂ] levelSpace (V.formRep (typeKernel l s)) K :=
  -- `V.toAlgForm h` is equivariant, so it matches the vectors fixed by `K`.
  (V.toAlgForm h).symm.ofSubmodules (levelSpace (algFormRep κ e) K)
    (levelSpace (V.formRep (typeKernel l s)) K) <| by
    ext
    simp [-toAlgForm_formRep, ← toAlgForm_formRep]

end Space

end New

end
