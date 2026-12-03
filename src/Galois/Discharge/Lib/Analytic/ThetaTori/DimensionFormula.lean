module

import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.Central.End
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.Order.Star.Real
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
public import Strip.Lib.Analytic.ThetaTori.AppellHumbertData
import Strip.Lib.General.Analysis.HolomorphicIntegrals
public import Strip.Lib.Analytic.ThetaTori.DimensionFormula

/-! # `Strip.Lib.Analytic.ThetaTori.DimensionFormula`: `Galois.Discharge` part

The `Galois.Discharge`-layer declarations of `Strip.Lib.Analytic.ThetaTori.DimensionFormula`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Analytic.ThetaTori.DimensionFormula` for the overview. -/

@[expose] public section

noncomputable section

namespace New

open FourierTransform Complex Module MeasureTheory QuotientAddGroup Fintype Quotient
  LinearMap.BilinForm Submodule Finset ComplexConjugate IsZLattice

variable {V : Type} [FinComplexSpace V]
  {L : Submodule ℤ V} [IsFullRankLattice L] {B : ThetaTori.LatticeForm L}
  {χ f : V → ℂ} [hB : IsAppellHumbert B χ] [hp : IsPosRiemann B] (hf : f ∈ B.thetaSpace χ)

include hB hf

omit hp

omit hf

/-! ### Convergence of theta series -/

include hp

/-- Irreducibility: for Appell–Humbert data with positive Riemann form, a complex space of
functions that contains all twisted translates, by the dual lattice, of one non-zero theta
function contains every theta function. -/
lemma IsAppellHumbert.thetaSpace_le_of_thetaShift_mem (hf : f ∈ B.thetaSpace χ) (h_ne : f ≠ 0)
    (S : Submodule ℂ (V → ℂ)) (hS : ∀ a ∈ B.dualLattice, B.thetaShift a f ∈ S) :
    B.thetaSpace χ ≤ S := by
  -- The translations span all endomorphisms, among them `ℓ ⊗ g` with `ℓ f = 1`, which maps `f` to
  -- `g`. The endomorphisms that map `f` into `S` form a subspace that contains the translations.
  intro g hg
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual ℂ (V → ℂ), ℓ f = 1 := Projective.exists_dual_eq_one ℂ h_ne
  -- `A` sends `f` to `ℓ f • g = g`.
  let A : End ℂ (B.thetaSpace χ) := (ℓ.domRestrict (B.thetaSpace χ)).smulRight ⟨g, hg⟩
  have hA_apply : A ⟨f, hf⟩ = ⟨g, hg⟩ := by simp [A, hℓ]
  let W : Submodule ℂ (End ℂ (B.thetaSpace χ)) :=
    (S.submoduleOf (B.thetaSpace χ)).comap (.applyₗ ⟨f, hf⟩)
  have hA_mem_span : A ∈ span ℂ (Set.range hB.thetaShiftEnd) :=
    hB.span_range_thetaShiftEnd_eq_top.ge mem_top
  have shift_mem (a : B.dualLattice) : hB.thetaShiftEnd a ∈ W := hS a a.prop
  have hA_mem : A ∈ W := mem_span.mp hA_mem_span W (Set.range_subset_iff.mpr shift_mem)
  -- Membership in `W` says that the value at `f` lies in `S`.
  have h_value_mem : ((A ⟨f, hf⟩ : B.thetaSpace χ) : V → ℂ) ∈ S := hA_mem
  rwa [hA_apply] at h_value_mem

/-- Schur's lemma: for Appell–Humbert data (L, B, χ) with positive Riemann form, a linear
endomorphism of the theta functions of type (B, χ) that commutes with the twisted
translations `New.RealComplexForm.thetaShift` by the dual lattice is a scalar. -/
lemma IsAppellHumbert.schur_lemma {Q : End ℂ (B.thetaSpace χ)}
    (h_comm : ∀ a : B.dualLattice, Commute (hB.thetaShiftEnd a) Q) :
    ∃ c : ℂ, Q = c • 1 := by
  -- `Q` commutes with the span of the translations, which is everything, so it is central.
  have central (A : End ℂ (B.thetaSpace χ)) : Commute A Q :=
    Commute.span_left (Set.forall_mem_range.mpr h_comm) A
      (hB.span_range_thetaShiftEnd_eq_top.ge mem_top)
  exact (Algebra.IsCentral.mem_center_iff ℂ).mp (Subring.mem_center_iff.mpr central)

end New

/-!
## The canonical multiplier and normalised translations

* `New.ThetaTori.canonicalMultiplier`: for a linear map `b`, the multiplier `exp (π i E(b x, x))`,
  defined on all of `V`. By `New.ThetaTori.isAppellHumbert_canonicalMultiplier` it satisfies the
  Appell–Humbert conditions `New.IsAppellHumbert` if b + b* = 1 (adjoint for `E`), the real part of
  `B` is symmetric and `E(b L, L)` is integral.
* `New.ThetaTori.normalizedShift`: the twisted translation `New.RealComplexForm.thetaShift B x`
  divided by this multiplier. The theta functions are the entire functions fixed by it along `L`
  (`New.ThetaTori.mem_thetaSpace_iff_normalizedShift`). If b + b* = 1 and `B` admits some
  Appell–Humbert multiplier, it obeys the Heisenberg law
  `New.IsAppellHumbert.normalizedShift_normalizedShift`.
-/

namespace New

open Complex Finset ThetaTori

variable {V V' ι : Type} [FinComplexSpace V] [FinComplexSpace V']
  (B : RealComplexForm V) (b : V →L[ℂ] V) {L : Submodule ℤ V}

variable {B : LatticeForm L} {b} {x y : V} {f : V → ℂ}

section CanonicalMultiplier

variable (adj : ∀ u w : V, B.riemannForm (b u) w = B.riemannForm u w - B.riemannForm u (b w))
include adj

/-- Let E be the Riemann form of `B`. If b + b* = 1 for E, that is E(bu, w) + E(u, bw) = E(u, w)
(hypothesis `adj`), the real part of `B` is symmetric and E(b L, L) is integral, then `B` and the
canonical multiplier are Appell–Humbert data for L. -/
lemma ThetaTori.isAppellHumbert_canonicalMultiplier
    (re_symm : ∀ u w : V, (B u w).re = (B w u).re)
    (h_int : ∀ l ∈ L, ∀ m ∈ L, ∃ n : ℤ, B.riemannForm (b l) m = n) :
    IsAppellHumbert B (canonicalMultiplier B b) := by
  refine ⟨re_symm, fun l _ ↦ ?_, fun l hl m hm ↦ ?_⟩
  · -- The multiplier is the exponential of an imaginary number.
    simp [norm_exp, canonicalMultiplier]
  -- By `adj`, `E(b l, m) + E(b m, l) = E(m, l) + 2 E(b l, m)`, and `E(b l, m)` is an integer.
  obtain ⟨n, hn⟩ : ∃ n : ℤ, B.riemannForm (b l) m = n := h_int l hl m hm
  have h_riemannForm_add :
      B.riemannForm (b (l + m)) (l + m) =
        B.riemannForm (b l) l + B.riemannForm (b m) m + B.riemannForm m l + 2 * n := by
    simp only [map_add, LinearMap.add_apply]
    linear_combination adj m l - riemannForm_swap (B := B) (b l) m + 2 * hn
  simp only [canonicalMultiplier, ← exp_add, h_riemannForm_add]
  refine exp_eq_exp_iff_exists_int.mpr ⟨n, ?_⟩
  simp [fieldEq]

/-- Heisenberg law: if (L, B, χ) are Appell–Humbert data and E(bu, w) + E(u, bw) = E(u, w), the
normalised translation by y followed by that by x is exp(2πi E(bx, y)) times that by x + y. -/
lemma IsAppellHumbert.normalizedShift_normalizedShift {χ : V → ℂ} (h : IsAppellHumbert B χ) :
    normalizedShift B b x (normalizedShift B b y f) =
      B.riemannPhase (b x) y • normalizedShift B b (x + y) f := by
  -- The translations compose with the factor `exp (π i E(x, y))` (`thetaShift_thetaShift`); the
  -- multipliers at `x`, `y` and `x + y` contribute `exp (π i (E(b x, y) + E(b y, x)))`, and by
  -- `adj` `E(b y, x) = E(b x, y) - E(x, y)`.
  have h_exponent : B.riemannForm (b y) x = B.riemannForm (b x) y - B.riemannForm x y := by
    linear_combination adj y x - riemannForm_swap (B := B) (b x) y + riemannForm_swap (B := B) x y
  -- The scalar in front of `thetaShift B (x + y) f` on each side.
  have h_mult :
      (canonicalMultiplier B b y)⁻¹ *
          ((canonicalMultiplier B b x)⁻¹ * exp (Real.pi * I * B.riemannForm x y)) =
        B.riemannPhase (b x) y * (canonicalMultiplier B b (x + y))⁻¹ := by
    simp only [canonicalMultiplier, RealComplexForm.riemannPhase, coe_fourierChar_eq_exp,
      ← exp_neg, ← exp_add, map_add, LinearMap.add_apply]
    congr 1
    simp only [h_exponent]
    push_cast
    ring
  simp only [normalizedShift, LinearMap.smul_apply, map_smul, h.thetaShift_thetaShift x y,
    smul_smul, h_mult]

end CanonicalMultiplier

end New

end
