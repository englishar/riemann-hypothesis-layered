module

import Mathlib.Algebra.Order.Star.Rat
public import Strip.Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms
import Strip.Lib.Adelic.Reduction.DefiniteClassSums
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Strip.Lib.GLn.SchurModule.SchurNorm
import Strip.Lib.GLn.SchurModule.WeylKernel
public import Strip.Lib.Adelic.AutomorphicForms.HeckeEigenforms

/-! # `Strip.Lib.Adelic.AutomorphicForms.HeckeEigenforms`: `Twist` part

The `Twist`-layer declarations of `Strip.Lib.Adelic.AutomorphicForms.HeckeEigenforms`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Adelic.AutomorphicForms.HeckeEigenforms` for the overview. -/

@[expose] public section

namespace New

open DoubleCoset Finset Function LinearMap HasFiniteType Module

variable {G Γ W : Type*} [Group G] [Group Γ] {K : Subgroup G} [AddCommGroup W] [Module ℂ W]
  {e : Γ →* G} {ρ : Representation ℂ Γ W} {χ : K →* ℂ} [TopologicalSpace G]

variable (e ρ χ)
  [o : Fact (χ =ᶠ[nhds 1] 1)] -- `χ` is trivial near `1`
  [H : HasFiniteType e.range K] -- `K` is compact open, with finitely many classes and finite
                                -- stabilisers
  [i : Fact (Injective e)] -- `e` is injective

/-! ### Forms supported on one class -/

variable [IsTopologicalGroup G]

variable {e ρ χ}

/-- Let `e` be injective, `χ` trivial near `1` and `K` of finite type for `e(Γ)`
(`New.HasFiniteType`). If additive maps `L g : W →+ ℂ` satisfy
`L (e γ * x * k) (χ k • ρ γ v) = L x v` for all `γ` and `k`, then the class sum (`New.classSum`,
over `e(Γ) \ G / K`, weighted by the inverse orders of the stabilisers) of `g ↦ L g (δ g)` is
`L x v`, where `δ = deltaForm e ρ χ x v` is the form supported on `e(Γ) x K` made from `v`. -/
lemma classSum_deltaForm (L : G → W →+ ℂ) {x : G} {v : W}
    (hL : ∀ (γ : Γ) (k : K), L (e γ * x * k) (χ k • ρ γ v) = L x v) :
    classSum e.range K (fun g : G ↦ L g ((deltaForm e ρ χ x v).val.val g)) = L x v := by
  -- The value of the form at `y` is a sum over `transporter K e x y`, and `L y` sends each term
  -- to `L x v`.
  have h_term (y : G) (γ : Γ) (h : x⁻¹ * e γ * y ∈ K) :
      L y (χ ⟨x⁻¹ * e γ * y, h⟩ • ρ γ⁻¹ v) = L x v := by
    simpa [mul_assoc] using hL γ⁻¹ ⟨x⁻¹ * e γ * y, h⟩
  have h_value (y : G) :
      L y ((deltaForm e ρ χ x v).val.val y) = #(transporter K e x y) • L x v := by
    rw [deltaForm_apply, map_sum]
    exact sum_eq_card_nsmul fun γ hγ ↦ by rw [dite_eq_left (mem_transporter.1 hγ), h_term]
  -- Only the class of `x` counts, and `classSum` divides by the order of its `classAut`.
  have h_class (c : DoubleCosets e.range K) : mk e.range K c.out = c := DoubleCoset.out_eq' ..
  rw [classSum, finsum_eq_single _ (mk e.range K x)]
  · rw [h_value, card_transporter, ite_eq_left (h_class _).symm, ← card_classAut_out x,
      ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne')]
  · exact fun c hc ↦ by
      rw [h_value, card_transporter, ite_eq_right (by rwa [h_class, eq_comm]), zero_smul, smul_zero]

end New
