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
public import Twist.Lib.Weil.Lift

/-! # `Strip.Lib.Weil.Lift`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.Weil.Lift`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Weil.Lift` for the overview. -/

@[expose] public section

noncomputable section

namespace New

section Edge

open NumberField MeasureTheory Matrix ComplexConjugate MvPolynomial Fock Fintype Norms.L2Operator
  Complex CompactlySupported Set Heisenberg.IsVacuum

variable {E n n' ι : Type} [Field E] [CMType E] [WeilData E]
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype ι] [DecidableEq ι]
  {s : n → ℤˣ} {t : n' → ℤˣ} (γ γ' : InfinitePlace E → ℤ) (l : InfinitePlace E → n → ℤ)
  (l' : InfinitePlace E → n' → ℤ) {η : ι → ℤˣ}
  (Ω : GInf E s × GInf E t → fockSpace (realSigns E η) →L[ℂ] fockSpace (realSigns E η))
  (e : GInf E s → ℂ) (e' : GInf E t → ℂ) (Φ : fockSpace (realSigns E η))

/-! ### Corresponding parameters and the chosen joint harmonic -/

variable {γ γ' l l'}

variable {Ω e e' Φ} in
/-- Let `Φ` be a half edge for `Ω` from `e` to `e'`, and let `v` be a polynomial Fock vector. There
is one compactly supported `α` on `GInf E t` with the following property. Take any spaces `V`, `S`,
`T`, any theta kernel `Θ` with `Θ.ω ((x, 1), (x', 1))` acting on `V.integrated u f'` as `Ω (x, x')`
acts on `u`, any `f`, and any form `y` of type `e` (bounded automorphic, fixed by convolution with
`e` if `e` is integrable). Then the lift `F` of `y` with `V.integrated Φ f` is a form of type `e'`
if it has a level, and the lift with `V.integrated v f` is `realConv α F`. -/
theorem IsHalfEdge.lift_isForm_and_eq_realConv (h_edge : IsHalfEdge Ω e e' Φ)
    (v : fockSpace (realSigns E η)) (hv : v ∈ range (polyVector (realSigns E η))) :
    ∃ α : C_c(GInf E t, ℂ), ∀ {V : Space E ι η} {S : Space E n s} {T : Space E n' t}
      {y : G E s → ℂ} {f : 𝒮 V} (Θ : ThetaKernel (𝒮 V) S T),
      (∀ (x : GInf E s) (x' : GInf E t) (u : fockSpace (realSigns E η)) (f' : 𝒮 V),
        Θ.ω ((x, 1), (x', 1)) (V.integrated u f') = V.integrated (Ω (x, x') u) f') →
      S.IsForm e y →
      let F : G E t → ℂ := S.lift Θ (V.integrated Φ f) y
      (∀ K : OpenSubgroup (Gf E n'), HasLevel F K → T.IsForm e' F) ∧
        S.lift Θ (V.integrated v f) y = realConv α F := by
  obtain ⟨α, hα⟩ := h_edge.exists_lift_eq_realConv v hv
  exact ⟨α, fun Θ hΘ hy ↦ ⟨h_edge.isForm_lift Θ hΘ hy, hα Θ hΘ hy⟩⟩

end Edge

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

/-- Let Φ be an edge e → e' for `realPairWeil γ γ'`. This means Φ is a half edge from e to e', and
also, with the two groups exchanged, from ē' to ē. A half edge requires that e is a cusp kernel of
order 0, that ∫⟨Φ, Ω(x,1)Φ⟩·conj e(x)/e(1) dx ≠ 0, and that lifts with Φ of forms of type e are of
type e' once they have a level. Let a, b be automorphic characters of weights γ, γ' with tame parts
ψ, ψ', and let f lie in the finite part of `S.hom T`. Then for every form y' of type e' on T, the
descent by Φ ⊗ f is a form of type e on S. Here the descent is the conjugate of the lift of ȳ' by
Φ ⊗ f for the swapped kernel of `pairThetaKer S T a b`. -/
lemma IsEdge.isForm_star_lift_swap [WeilData E] {γ γ' : NumberField.InfinitePlace E → ℤ}
    {Φ : Fock.fockSpace (realSigns E (homSigns s t))}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ} {f : 𝒮 (S.hom T)}
    (hΦ : IsEdge (realPairWeil γ γ') e e' Φ) (a b : AutChar E) [a.HasWeight γ ψ] [b.HasWeight γ' ψ']
    (hf : f ∈ (S.hom T).finitePart) (y' : T.Form e') :
    S.IsForm e
      (star (lift (pairThetaKer S T a b).swap (integrated (S.hom T) Φ f) (star y'.val))) := by
  have h_swap : IsArrow (pairThetaKer S T a b).swap (star e') (star e) (integrated (S.hom T) Φ f) :=
    (hΦ.isArrow a b hf).right
  have h_conj : S.IsForm (star (star e))
      (star (lift (pairThetaKer S T a b).swap (integrated (S.hom T) Φ f) (star y'.val))) :=
    (h_swap (conjForm rfl y')).right.conj
  rwa [star_star] at h_conj

end Arrow

end New

end
