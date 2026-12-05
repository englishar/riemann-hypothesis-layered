module

public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.Coalgebra.CoassocSimps
public import TauCeti.LinearAlgebra.Spreading
import TauCeti.Analysis.InnerProductSpace.NearIsometry.SecondMoment
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
public import Comparison.Lib.Speed
public import Strip.New.Spanning.SecondMoment.FewTranslates
import all Strip.New.Spanning.SecondMoment.FewTranslates

/-! # `Strip.New.Spanning.SecondMoment.FewTranslates`: `Twist` part

The `Twist`-layer declarations of `Strip.New.Spanning.SecondMoment.FewTranslates`, split out of it in the layered
refactor (stage 3). See `Strip.New.Spanning.SecondMoment.FewTranslates` for the overview. -/

@[expose] public section

open Module LinearMap Finset

open scoped InnerProductSpace

namespace New

section HilbertSchmidt

open Complex

variable {S T T' : Type}
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
  [NormedAddCommGroup T'] [InnerProductSpace ℂ T'] [FiniteDimensional ℂ T']

open TauCeti.UnitarilyInvariantSeminorm

omit [FiniteDimensional ℂ T] in
/-- The Hilbert–Schmidt norm is nonnegative. -/
lemma hilbertSchmidtNorm_nonneg (A : S →ₗ[ℂ] T) : 0 ≤ hilbertSchmidtNorm A :=
  apply_nonneg (frobenius ℂ S T) A

/-- Let `pr₀` be any endomorphism. If `pr₀ B` is almost an isometry from below in mean square, with
an error `ε` below `1`, and the source `S` is not zero, then the range of `pr₀` is not zero. -/
lemma IsNearIsometry.finrank_range_pos [Nontrivial S] {pr₀ : T →ₗ[ℂ] T} {B : S →ₗ[ℂ] T} {ε : ℝ}
    (h_isom : IsNearIsometry (pr₀ ∘ₗ B) ε) (hε : ε < 1) : 0 < finrank ℂ (range pr₀) := by
  -- Otherwise `pr₀ = 0`, so the composite vanishes, contradicting near-isometry for `ε < 1`.
  have h_ne := ((isNearIsometry_iff_frobenius _ _).1 h_isom).ne_zero hε
  refine Nat.pos_of_ne_zero fun h_zero ↦ ?_
  obtain rfl : pr₀ = 0 := range_eq_bot.1 (Submodule.finrank_eq_zero.1 h_zero)
  exact h_ne (by simp)

variable {Γ : Type} [Group Γ] {ρ : Representation ℂ Γ T}

section UnitaryRep

variable (hρ : ∀ (s : Γ) (x y : T), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ)
include hρ

omit [FiniteDimensional ℂ T] in
/-- A representation that preserves inner products preserves norms. -/
private lemma norm_rep_of_unitary (s : Γ) (x : T) : ‖ρ s x‖ = ‖x‖ := by
  simp only [norm_eq_sqrt_re_inner (𝕜 := ℂ), hρ]

/-- Let `ρ` be a unitary representation of `Γ` on `T`. The vector `hilbertSchmidtVector X` lists the
values of a map `X` on an orthonormal basis, so `⟪hilbertSchmidtVector X, hilbertSchmidtVector Y⟫`
is the Hilbert–Schmidt inner product `tr (X* Y)`. This product of `s B B* s⁻¹` and `t B B* t⁻¹` is
the squared Hilbert–Schmidt norm of `B* s⁻¹ t B`. So `s ↦ ‖B* s B‖²` has positive type in this
norm. -/
lemma inner_hilbertSchmidtVector_translate (B : S →ₗ[ℂ] T) (s t : Γ) :
    ⟪hilbertSchmidtVector ((ρ s ∘ₗ B) ∘ₗ (ρ s ∘ₗ B).adjoint),
      hilbertSchmidtVector ((ρ t ∘ₗ B) ∘ₗ (ρ t ∘ₗ B).adjoint)⟫_ℂ =
      (hilbertSchmidtNorm (B.adjoint ∘ₗ ρ (s⁻¹ * t) ∘ₗ B) ^ 2 : ℝ) := by
  rw [inner_hilbertSchmidtVector]
  exact TauCeti.trace_adjoint_comp_eq_sq_frobenius_adjoint_comp_comp
    (norm_rep_of_unitary hρ) B s t

end UnitaryRep

/-- **One translate.** Let a finite group `Γ` act unitarily on `T` by `ρ`, and let `pr₀` be the
orthogonal projection onto a stable subspace `T₀`, so that `pr₀ s = s pr₀`. Suppose that `pr₀ B` is
almost an isometry in mean square with the error `ε`, and that `dim T₀` times the mean of
`‖B* s B‖²` is at most `(1 + ε) (dim S)²`. Then the maps `pr₀ s B` spread (`TauCeti.IsSpread`):
for every subspace `W` of `T₀`, of dimension `α dim T₀`, the preimage of `W` under some `pr₀ s B`
has dimension at most `(1 + α + 3 ε) / 2 · dim S`. -/
theorem isSpread_of_second_moment [Fintype Γ]
    (hρ : ∀ (s : Γ) (x y : T), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ) {pr₀ : T →ₗ[ℂ] T}
    (hpr₀ : pr₀.IsSymmetricProjection) (h_comm : ∀ s : Γ, Commute pr₀ (ρ s)) {B : S →ₗ[ℂ] T}
    {ε : ℝ} (hε : 0 ≤ ε) (h_isom : IsNearIsometry (pr₀ ∘ₗ B) ε)
    (h_moment : finrank ℂ (range pr₀) * ∑ s : Γ, hilbertSchmidtNorm (B.adjoint ∘ₗ ρ s ∘ₗ B) ^ 2 ≤
      Fintype.card Γ * ((1 + ε) * finrank ℂ S ^ 2)) :
    TauCeti.IsSpread (fun s : Γ ↦ pr₀.rangeRestrict ∘ₗ ρ s ∘ₗ B) (3 / 2 * ε) := by
  -- Identify `pr₀` with the orthogonal projection onto `T₀ = range pr₀` so that `pr₀.rangeRestrict`
  -- agrees with `T₀.orthogonalProjectionOnto`.
  let T₀ : Submodule ℂ T := range pr₀
  obtain ⟨_, h_proj⟩ := pr₀.isSymmetricProjection_iff_eq_coe_starProjection_range.mp hpr₀
  have h_apply (x : T) : pr₀ x = T₀.starProjection x := DFunLike.congr_fun h_proj x
  have h_onto : pr₀.rangeRestrict = (T₀.orthogonalProjectionOnto : T →ₗ[ℂ] T₀) := by
    ext x
    simp [h_apply]
  have h_comm' (s : Γ) (x : T) : T₀.starProjection (ρ s x) = ρ s (T₀.starProjection x) := by
    simpa only [mul_apply_eq_comp, comp_apply, h_apply] using DFunLike.congr_fun (h_comm s).eq x
  -- Transport the near-isometry bound to `T₀.orthogonalProjectionOnto`.
  have h_isom' : ((T₀.orthogonalProjectionOnto : T →ₗ[ℂ] T₀) ∘ₗ B).IsNearIsometry ε := by
    rw [← h_onto]
    refine LinearMap.isNearIsometry_iff.2 fun U ↦ ?_
    rw [← LinearMap.frobenius_linearIsometry_comp T₀.subtypeₗᵢ]
    exact LinearMap.isNearIsometry_iff.1 ((isNearIsometry_iff_frobenius _ _).1 h_isom) U
  have h_spread := TauCeti.isSpread_of_sum_sq_frobenius_le (norm_rep_of_unitary hρ) h_comm' hε
    h_isom' h_moment
  rw [← h_onto] at h_spread
  exact h_spread

end HilbertSchmidt

end New
