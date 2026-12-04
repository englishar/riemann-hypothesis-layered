module

import Mathlib.Algebra.Order.Star.Int
import Mathlib.MeasureTheory.Integral.Pi
public import Strip.Lib.GLn.SchurModule.SchurOrthogonality
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Strip.Lib.Weil.Unramified.SplitHecke
public import Strip.Lib.Adelic.Unitary.CongruenceLevels
public import Strip.Lib.ClassField.Places.DecompositionCompletion
public import Strip.Lib.Weil.Construction.ThetaJets
import Strip.Lib.Adelic.Reduction.DefiniteClassSums
import Strip.Lib.Adelic.Unitary.RationalPoints
import Strip.Lib.DiscreteSeries.FlenstedJensen.PsiKTypes
import Strip.Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors
import Strip.Lib.GLn.SchurModule.WeylKernel
public import Twist.Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms

/-! # `Strip.Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms` for the overview. -/

@[expose] public section

noncomputable section

namespace New

/-!
## The invariant pairing of smooth algebraic forms

Here V is a definite hermitian space (`New.Space` with all signs 1), and Γ is the image of the
rational unitary group in G_f under `New.Space.embFin`. A weight κ of type `New.Weight` is a pair:
κ.1 counts the columns of each height and κ.2 gives the powers of the determinant.

* `New.Space.forms`: the functions on G_f fixed by an open subgroup under right translation that
  transform on the left by the weight κ representation `New.Space.weightRep`.
* `New.Space.formTranslation`: the action of G_f on forms by right translation.

`New.classIntegral` is the integral over Γ\G_f normalised by vol K₀ = 1, with K₀ = `New.stdLevel`.
-/

section SmoothFormPairing

variable {E : Type} {n : Type} [Field E] [CMType E] [Fintype n]
  [DecidableEq n] (V : Space E n 1) (κ : Weight E)

/-- The representation of the finite adelic unitary group on forms of weight κ on V by right
translation. -/
@[simps! -fullyApplied apply_apply_coe]
def Space.formTranslation : Representation ℂ (Gf E n) (V.forms κ) :=
  (rightRegular ℂ (Gf E n) (WeylIndex n κ.1 → ℂ)).subrepresentation (V.forms κ) fun a φ hφ ↦
    (smoothFormRep V.embFin (weightRep κ.1 κ.2 V) a ⟨φ, hφ⟩).property

variable {V κ} {σ : ℂ →+* ℂ} {B : (WeylIndex n κ.1 → ℂ) →ₛₗ[σ] (WeylIndex n κ.1 → ℂ) →ₗ[ℂ] ℂ}

attribute [local simp] New.pairing_mem_smoothInvariants

/-- The value of `New.smoothPairing` at two forms is the integral of their pointwise pairing. -/
lemma smoothPairing_apply
    (hB : ∀ (γ : U V.J) (v v' : WeylIndex n κ.1 → ℂ),
      B (V.weightRep κ.1 κ.2 γ v) (V.weightRep κ.1 κ.2 γ v') = B v v')
    (φ φ' : V.forms κ) :
    smoothPairing B hB φ φ' =
      classIntegral V.Γf (stdLevel E n) fun g : Gf E n ↦ B (φ.val g) (φ'.val g) :=
  rfl

/-- The pairing `New.smoothPairing` of forms of weight κ on the definite space V, by a form `B`
invariant under `New.Space.weightRep`, is unchanged when both forms are translated on the right by
the same finite adelic point `a`. -/
lemma smoothPairing_formTranslation
    (hB : ∀ (γ : U V.J) (v v' : WeylIndex n κ.1 → ℂ),
      B (V.weightRep κ.1 κ.2 γ v) (V.weightRep κ.1 κ.2 γ v') = B v v')
    (a : Gf E n) (φ φ' : V.forms κ) :
    smoothPairing B hB (V.formTranslation κ a φ) (V.formTranslation κ a φ') =
      smoothPairing B hB φ φ' := by
  -- The integral over Γ\G_f does not change under right translation of the integrand.
  rw [smoothPairing_apply, smoothPairing_apply]
  exact classIntegral_map_mul_right (.id ℂ) a (pairing_mem_smoothInvariants hB φ φ') fun g ↦ by simp

end SmoothFormPairing

end New

section WeightParameter

open MeasureTheory Complex ComplexConjugate Finset Fintype

namespace New

variable {Φ n : Type} [Fintype Φ] [Fintype n]
  {κ : Φ → ℕ → ℕ} {e : Φ → ℤ} {N : ℕ} {l : Φ → HCParam (n := n) 1}

/-! ### Existence of parameters, and cyclicity of the highest vector -/

variable [DecidableEq Φ]

/-- Let each `l w` be injective, and let v⁺ = `New.highestVector κ l`. A linear form that kills all
translates ρ(x)v⁺ under the compact group (`USign 1` at each place, acting in weight (κ, e) by
ρ = `New.conjWeylRep`) is zero. -/
lemma eq_zero_of_forall_map_translate_highestVector_eq_zero [DecidableEq n]
    (hl : ∀ w : Φ, (l w).Injective) (e : Φ → ℤ) (f : (WeylIndex n κ → ℂ) →ₗ[ℂ] ℂ)
    (hf : ∀ x : Φ → USign 1, f (conjWeylRep κ e (s := 1) x (highestVector κ l)) = 0) :
    f = 0 := by
  exact LinearMap.ext fun u ↦ apply_eq_zero_of_mul_gramForm_highestVector hl e f u (by simp [hf])

/-- Let each `l w` be injective, and let v⁺ = `New.highestVector κ l`. The translates ρ(x)v⁺ under
the compact group (`USign 1` at each place, acting in weight (κ, e) by ρ = `New.conjWeylRep`) span
the space of coordinate vectors. -/
lemma span_translate_highestVector_eq_top [DecidableEq n]
    (hl : ∀ w : Φ, (l w).Injective) (e : Φ → ℤ) :
    Submodule.span ℂ (Set.range fun x : Φ → USign (1 : n → ℤˣ) ↦
      conjWeylRep κ e x (highestVector κ l)) = ⊤ := by
  -- A proper subspace lies in the kernel of a nonzero linear form.
  by_contra h_proper
  obtain ⟨f, hf_ne, hf_ker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h_proper)
  exact hf_ne <| eq_zero_of_forall_map_translate_highestVector_eq_zero hl e f
    fun x ↦ hf_ker (Submodule.subset_span ⟨x, rfl⟩)

end New

end WeightParameter

end
