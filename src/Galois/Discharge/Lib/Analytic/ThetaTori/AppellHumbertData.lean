module

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.RingTheory.PiTensorProduct
public import Strip.Lib.General.Analysis.FourierTransforms
import Strip.Lib.Adelic.Adeles.AdditiveCharacter
import Galois.Discharge.Lib.General.Topology
public import TauCeti.Algebra.Module.ZLattice.Quotient
public import Strip.Lib.Analytic.ThetaTori.AppellHumbertData

/-! # `Strip.Lib.Analytic.ThetaTori.AppellHumbertData`: `Galois.Discharge` part

The `Galois.Discharge`-layer declarations of `Strip.Lib.Analytic.ThetaTori.AppellHumbertData`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Analytic.ThetaTori.AppellHumbertData` for the overview. -/

@[expose] public section

noncomputable section

section ThetaSpace

namespace New

open Complex LinearMap Submodule FourierTransform
open scoped Real

variable {V V' : Type*} [FinComplexSpace V] [FinComplexSpace V'] {L : Submodule ℤ V}
  (φ : V' →L[ℂ] V) (B : RealComplexForm V) (χ : V → ℂ) (u v : V)

attribute [local simp] New.differentiable_thetaShift

variable {B} {B' : RealComplexForm V} {f g : V → ℂ} (n : ℕ)

variable {B B' : ThetaTori.LatticeForm L} {χ} {χ' : V → ℂ} {l : V} {m : ℕ}
  {a : V} [hB : IsAppellHumbert B χ]

include hB

/-! ### Consequences of the Appell–Humbert conditions -/

/-- The sum of the forms and the product of the multipliers of two Appell–Humbert data are again
Appell–Humbert data. -/
lemma IsAppellHumbert.add (hB' : IsAppellHumbert B' χ') : IsAppellHumbert (B + B') (χ * χ') where
  re_symm u v := by simp [hB.re_symm u v, hB'.re_symm u v]
  norm_eq_one l hl := by simp [hB.norm_eq_one l hl, hB'.norm_eq_one l hl]
  semicharacter l hl m hm := by
    simp [hB.semicharacter l hl m hm, hB'.semicharacter l hl m hm, mul_add, exp_add]
    ring

/-- If `(B, χ)` are Appell–Humbert data, then so are `(-B, χ⁻¹)`. -/
lemma IsAppellHumbert.neg : IsAppellHumbert (-B) χ⁻¹ where
  re_symm u v := by simp [hB.re_symm u v]
  norm_eq_one l hl := by simp [hB.norm_eq_one l hl]
  semicharacter l hl m hm := by simp [hB.semicharacter l hl m hm, exp_neg, mul_comm]

/-- For Appell–Humbert data, if n • a and m • b lie in L, then exp(πi E(a, b)) is a root of unity
of order dividing 2nm. -/
lemma IsAppellHumbert.exp_riemannForm_pow_eq_one {n m : ℕ} {b : V} (hna : n • a ∈ L)
    (hmb : m • b ∈ L) :
    exp (π * I * B.riemannForm a b) ^ (2 * n * m) = 1 := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, B.riemannForm (n • a) (m • b) = k := hB.le_dualLattice hna (m • b) hmb
  have h_int : (n : ℂ) * m * B.riemannForm a b = k := by
    rw [← ofReal_intCast, ← hk]
    simp [mul_assoc]
  rw [← exp_natCast_mul, exp_eq_one_iff]
  refine ⟨k, ?_⟩
  push_cast
  linear_combination (2 * π * I) * h_int

end New

end ThetaSpace

/-!
## Factors of automorphy, positive Riemann forms and theta functions without zeros

`L` is a full lattice in a finite-dimensional complex space `V`, and the form `B` is real-linear in
the first variable and complex-linear in the second.

* `New.exists_factor_of_automorphy`: if `f` has no zero and each quotient `w ↦ f (l + w) / f w` has
  constant logarithmic derivative, then for some `B` with symmetric real part
  `f (z + l) = f z * exp (B l z) * f l / f 0`.
* `New.IsPosRiemann.isDualFamily`: for a positive Riemann form `E` the characters
  `x ↦ exp (2πi E(x, a))`, `a` in the dual lattice, separate the points of `V ⧸ L`.
* `New.IsAppellHumbert.eq_exp_of_ne_zero`: a theta function without zeros is
  `f 0 * exp (B z z / 2)`.
-/

namespace New

open FourierTransform Complex Module MeasureTheory QuotientAddGroup Fintype Quotient
  LinearMap.BilinForm Submodule Finset ComplexConjugate IsZLattice

variable {V : Type} [FinComplexSpace V]
  {L : Submodule ℤ V} [IsFullRankLattice L] {B : ThetaTori.LatticeForm L}
  {χ f : V → ℂ} [hB : IsAppellHumbert B χ] [hp : IsPosRiemann B] (hf : f ∈ B.thetaSpace χ)

/-- Let f : V → ℂ have no zero, and for each l in the lattice L let the quotient w ↦ f(l + w)/f(w)
have as logarithmic derivative a constant complex-linear form. Then there is a form B, real-linear
in the first variable and complex-linear in the second, such that (a) f(z + l) =
f(z)·exp(B(l, z))·f(l)/f(0) for l in L and z in V, and (b) the real part of B is symmetric. -/
lemma exists_factor_of_automorphy (hf_ne : ∀ z : V, f z ≠ 0)
    (h_logDeriv : ∀ l : L, ∃ a : V →L[ℂ] ℂ, ∀ z : V,
      HasFDerivAt (fun w ↦ f (l + w) / f w) ((f (l + z) / f z) • a) z) :
    ∃ B : RealComplexForm V,
      -- (a)
      (∀ l ∈ L, ∀ z : V, f (z + l) = f z * exp (B l z) * f l / f 0) ∧
      -- (b)
      ∀ u v : V, (B u v).re = (B v u).re := by
  choose a ha using h_logDeriv
  have a_add (l m : L) : a (l + m) = a l + a m := by
    have h_quot : (fun w : V ↦ f (↑(l + m) + w) / f w) =
        (fun w : V ↦ f (↑m + w) / f w) * fun w : V ↦ f (↑l + (↑m + w)) / f (↑m + w) := by
      ext w
      simp [add_assoc, field, hf_ne]
    have h_prod := (ha m 0).mul ((hasFDerivAt_comp_add_left (m : V)).mpr (ha l ((m : V) + 0)))
    rw [← h_quot] at h_prod
    refine (smul_right_inj (div_ne_zero (hf_ne _) (hf_ne 0))).mp
      ((ha (l + m) 0).unique (h_prod.congr_fderiv ?_))
    match_scalars <;> simp [field, hf_ne]
  obtain ⟨B, rfl⟩ : ∃ B : V →L[ℝ] V →L[ℂ] ℂ, (fun l : L ↦ B l) = a := by
    let F : L →+ V →L[ℂ] ℂ := AddMonoidHom.mk' a a_add
    refine ⟨((finBasis ℤ L).ofZLatticeBasis ℝ L).constrL (F ∘ finBasis ℤ L), ?_⟩
    have h_F : ∀ l : L, F l = a l := fun _ ↦ rfl
    simpa [Int.cast_smul_eq_zsmul, ← map_sum, ← map_zsmul, funext_iff] using h_F
  have factor (l : V) (hl : l ∈ L) (z : V) : f (z + l) = f z * (B l z).exp * f l / f 0 := by
    have h_deriv (w : V) : HasFDerivAt (fun w : V ↦ f (l + w) / f w * exp (-B l w)) 0 w :=
      ((ha ⟨l, hl⟩ w).mul (-B l).hasFDerivAt.cexp).congr_fderiv (by module)
    have const := is_const_of_fderiv_eq_zero (fun w ↦ (h_deriv w).differentiableAt)
      (fun w ↦ (h_deriv w).fderiv) z 0
    simpa [exp_neg, add_comm, field, hf_ne] using const
  refine ⟨B, factor, fun u v ↦ ?_⟩
  have span_top : ∀ x : V, x ∈ span ℝ (L : Set V) := eq_top_iff'.mp IsZLattice.span_top
  induction span_top u, span_top v using span_induction₂ with
  | mem_mem x y hx hy =>
    have h_two : f y * exp (B x y) * f x / f 0 = f x * exp (B y x) * f y / f 0 := by
      rw [← factor x hx y, ← factor y hy x, add_comm]
    have exp_eq : exp (B x y) = exp (B y x) := by
      simpa [mul_comm, mul_left_comm, field, hf_ne] using h_two
    simpa [norm_exp] using congrArg (‖·‖) exp_eq
  | _ => simp [*]

/-! ### Positive Riemann forms and the dual lattice -/

omit [IsFullRankLattice L] in
/-- Positivity of the Riemann form is an open condition on `B`: if the Riemann form of `B` is
positive (instance `hp`), so is that of `B - A` for every `A` near `0`. -/
lemma IsPosRiemann.eventually_add_neg :
    ∀ᶠ A : ThetaTori.LatticeForm L in nhds 0, IsPosRiemann (B + -A) := by
  have sphere_pos : ∀ᶠ A in nhds (0 : RealComplexForm V), ∀ u ∈ Metric.sphere (0 : V) 1,
      (B - A).riemannForm u (I • u) ∈ Set.Ioi 0 := by
    refine (isCompact_sphere 0 1).eventually_forall_mem (fun A u ↦ (B - A).riemannForm u (I • u)) _
      (fun u hu ↦ Ioi_mem_nhds ?_) ?_
    · simpa using hp.riemannForm_pos u (ne_zero_of_mem_unit_sphere ⟨u, hu⟩)
    · simp only [riemannForm_def]
      fun_prop
  filter_upwards [sphere_pos] with A hA
  refine ⟨fun u hu ↦ ?_⟩
  have h_unit : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : V) 1 := by simp [norm_smul, hu]
  simpa [smul_comm I, hu, norm_smul] using hA (‖u‖⁻¹ • u) h_unit

include hB hf

omit hp

/-! ### Theta functions on complex lines -/

/-- If a theta function f (hypothesis `hf`) for Appell–Humbert data (B, χ) (instance `hB`) has no
zero on V, then the Riemann form of B vanishes identically, χ is 1 on L, and
f(z) = f(0)·exp(B(z, z)/2) for all z. -/
lemma IsAppellHumbert.eq_exp_of_ne_zero (hf_ne : ∀ z : V, f z ≠ 0) :
    B.riemannForm = 0 ∧ (∀ l ∈ L, χ l = 1) ∧ ∀ z : V, f z = exp (B z z / 2) * f 0 := by
  have on_line (z : V) (t : ℂ) : f (t • z) = (t * t * B z z / 2).exp * f 0 := by
    rcases le_total (B.riemannForm z (I • z)) 0 with hle | hge
    · exact apply_smul_of_nonpos hf z hle t
    · have inv_mem : f⁻¹ ∈ (-B).thetaSpace χ⁻¹ :=
        ⟨hf.1.inv hf_ne, fun l hl w ↦ by
          simp [hf.2 l hl w, exp_add, exp_neg, field, neg_div]⟩
      simpa [exp_neg, field, hf_ne, neg_div] using
        (hB.neg.apply_smul_of_nonpos inv_mem z (by simpa using hge) t).symm
  have re_eq (z : V) : (B z z).re = (B (I • z) z).im := by
    have h_norm := congrArg (‖·‖) (on_line (I • z) 1)
    simpa [on_line, hf_ne, norm_exp] using h_norm
  refine ⟨LinearMap.ext₂ fun u v ↦ ?_, fun l hl ↦ ?_, fun z ↦ by simpa using on_line z 1⟩
  · have polar := re_eq (u + I • v)
    simp [smul_smul, re_eq, hB.re_symm] at polar
    have h_im : (B u v).im = (B v u).im := by linarith
    simp [riemannForm_def, h_im]
  · have at_l : f l = (B l l / 2).exp * f 0 := by simpa using on_line l 1
    simpa [hf_ne, at_l] using hf.2 l hl 0

end New

end
