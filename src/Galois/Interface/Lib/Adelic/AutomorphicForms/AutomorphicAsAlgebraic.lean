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
public import Twist.Lib.Adelic.AutomorphicForms.AutomorphicAsAlgebraic

/-! # `Strip.Lib.Adelic.AutomorphicForms.AutomorphicAsAlgebraic`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.Adelic.AutomorphicForms.AutomorphicAsAlgebraic`, split out of it in the layered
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
/-- For V standard and l twice the Harish-Chandra parameter of (κ, e), a form y of type
`typeKernel l s` has Hecke polynomial p at the place w (with `star w ≠ w`) if and only if its
algebraic form, as a function on G_f, does. (`HasHeckePolynomial`: fixed by the standard group at w
and an eigenvector of the Hecke operators there, as prescribed by p.) -/
lemma _root_.New.hasHeckePolynomial_toAlgForm_iff [V.IsStd] (h : IsHCParam (n := n) κ e l)
    {y : V.Form (typeKernel l s)} {w : FinPlace E} {p : ℂ → ℂ} {hw : star w ≠ w} :
    HasHeckePolynomial (rightRegular ℂ (Gf E n) (WeylIndex n κ → ℂ)) hw p (V.toAlgForm h y).val ↔
      HasHeckePolynomial (V.formRep (typeKernel l s)) hw p y := by
  -- `L` sends a form to its algebraic form, as a function; it is injective and equivariant.
  let L : V.Form (typeKernel l s) →ₗ[ℂ] Gf E n → WeylIndex n κ → ℂ :=
    (AlgForm n κ e).subtype ∘ₗ (V.toAlgForm h).toLinearMap
  have L_inj : Function.Injective L := Subtype.val_injective.comp (V.toAlgForm h).injective
  have L_hecke (X : ℂ) : L (heckePolyOp (V.formRep _) hw X y) =
      heckePolyOp (rightRegular ℂ (Gf E n) (WeylIndex n κ → ℂ)) hw X (L y) :=
    map_heckePolyOp L X (by simp [L])
  simp [HasHeckePolynomial, ← L_inj.eq_iff, L_hecke, L]

end Space

end New

end
