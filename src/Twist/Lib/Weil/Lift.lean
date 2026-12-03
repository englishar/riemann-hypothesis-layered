module

import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Integral.Pi
public import Strip.Lib.DiscreteSeries.Theta.BlockRule
public import Strip.Lib.Weil.DualPair.ThetaLiftConvergence
public import Strip.Lib.Adelic.AutomorphicForms.RealConvolution
public import Strip.Lib.DiscreteSeries.Rigidity.KernelFixes
public import Strip.Lib.Weil.DualPair.WeilAction
import Strip.Lib.Adelic.AutomorphicForms.Cuspidality
import Strip.Lib.DiscreteSeries.FlenstedJensen.PsiKTypes
import Strip.Lib.DiscreteSeries.Theta.FockJointHarmonics
import Strip.Lib.DiscreteSeries.Theta.LocalCorrespondence
public import Strip.Lib.Weil.Lift

/-! # `Strip.Lib.Weil.Lift`: `Twist` part

The `Twist`-layer declarations of `Strip.Lib.Weil.Lift`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Weil.Lift` for the overview. -/

@[expose] public section

noncomputable section

namespace New

/-!
## Arrows: the theta lift on forms, equivariance and adjoints

The theta lift as a linear map between spaces of forms. A theta kernel K for spaces S and T
(`New.ThetaKernel`) consists of a representation ω of the pair of their adelic unitary groups and a
functional θ, and `New.Space.lift` integrates a function on the first group against the kernel
θ(ω(g, h)φ). `New.Space.Form S e` is the space of forms of type e on S (`New.Space.IsForm`), and
`New.ThetaKernel.swap` exchanges the two groups, so that its lifts are the transposed lifts.
-/

section Arrow

open ComplexConjugate Space InnerProductSpace Submodule LinearMap

variable {E n n' : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {t : n' → ℤˣ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {S : Space E n s} {T : Space E n' t} (K : ThetaKernel X S T) (e : GInf E s → ℂ)
  (e' : GInf E t → ℂ) {φ φ' : X}

variable {K e e'}

/-- Right translation by a finite adelic point commutes with complex conjugation of forms. -/
lemma formRep_conjForm {e' : GInf E s → ℂ} (h : e' = star e) (k : Gf E n) (y : S.Form e) :
    S.formRep e' k (conjForm h y) = conjForm h (S.formRep e k y) := rfl

/-- Complex conjugation preserves membership in the forms of a given level `K`. -/
lemma conjForm_mem_levelSpace_iff {e' : GInf E s → ℂ} (h : e' = star e) {K : Subgroup (Gf E n)}
    {y : S.Form e} :
    conjForm h y ∈ levelSpace (S.formRep e') K ↔ y ∈ levelSpace (S.formRep e) K := by
  have h_inj : Function.Injective (conjForm (S := S) h) := fun x y hxy ↦
    Subtype.ext <| funext fun g ↦ star_injective (congrFun (congrArg Subtype.val hxy) g)
  simp [formRep_conjForm, h_inj.eq_iff]

end Arrow

end New

end
