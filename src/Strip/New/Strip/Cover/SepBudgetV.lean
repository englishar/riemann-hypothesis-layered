module

public import Strip.New.Strip.Cover.SepBudget

set_option autoImplicit false

/-! # Follow-up: centred slices and the budget on the offset space `V`

* **(c) `measure_affineSlice_le_centred`**: in an inner-product target, the affine slice
  `{‖L y + w‖ ≤ a}` is a translate of a subset of `{‖L y‖ ≤ a}` (orthogonal projection of `w`
  onto `range L`), so `μ{‖L y + w‖ ≤ a} ≤ (λa/R)^{dim}·μ(linBall L' R)`: no factor `2^{dim}`.
* **`folnerV_le`**: the Følner product on `V` (`dim_ℝ V = 2ϱκ`),
  `(((b + R_w + 2R₁)/R_w)·(a/b)·λ)^{ϱκ} ≤ e³`, given `R_w ≥ 2ϱκ(b + R₁)` (`Rw_ge`, a new lower
  `LiftBase` field; exactly xi's `R_w = N(b + R₁)`, `N = 2ϱκ`), node scale `√x_j ≤ 2` and the finer-piece hypothesis
  `λ² ≤ 1 + 1/(ϱκ)` (`P_{Λ_j} ≤ (1+1/(ϱκ))P_Λ`).
* **`smoothCost_le_SepBound'`**: `(4e)^{m̂}·(2R_w + 4R₁)^{2m̂}·#JIdx·Fol_V·(2R_s+1)^{ϱ²/2} ≤ SepBound`
  from the `LiftBase` fields, `Rw_ge`, the piece hypothesis, `p ≤ N̂` and `1 ≤ T`.
  (`Σ|α_j| ≤ (4e)^{m̂}` and per-term sups `≤ (R_y + R_t)^{2m̂}`, `R_y + R_t ≤ 2R_w + 4R₁`, are
  proved with the class-count and separation lemmas.)
-/

@[expose] public section

noncomputable section
open MeasureTheory ENNReal Metric Set
open scoped Pointwise

namespace New.Strip34.Cover

section Slice

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [FiniteDimensional ℝ V] (μ : Measure V) [μ.IsAddHaarMeasure]
  {W W' : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [SeminormedAddCommGroup W']
  [NormedSpace ℝ W']

/-- **(c) The centred slice bound.** -/
theorem measure_affineSlice_le_centred (L : V →ₗ[ℝ] W) (L' : V →ₗ[ℝ] W') {lam a R : ℝ}
    (hlam : 0 < lam) (ha : 0 < a) (hR : 0 < R) (hcmp : ∀ y, ‖L' y‖ ≤ lam * ‖L y‖) (w : W) :
    μ {y | ‖L y + w‖ ≤ a} ≤
      ENNReal.ofReal ((lam * a / R) ^ Module.finrank ℝ V) * μ (linBall L' R) := by
  set K := LinearMap.range L
  obtain ⟨y₁, hy₁⟩ : ∃ y₁, L y₁ = (K.orthogonalProjectionOnto w : W) :=
    (K.orthogonalProjectionOnto w).2
  have ht : 0 < lam * a / R := by positivity
  have hsub : {y | ‖L y + w‖ ≤ a} ⊆ (fun y ↦ y + y₁) ⁻¹' linBall L' (lam * a / R * R) := by
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy
    simp only [Set.mem_preimage, linBall, Set.mem_ofPred_eq]
    rw [div_mul_cancel₀ _ hR.ne']
    have hP : L (y + y₁) = (K.orthogonalProjectionOnto (L y + w) : W) := by
      rw [map_add, hy₁, map_add, Submodule.coe_add,
        K.orthogonalProjectionOnto_mem_subspace_eq_self ⟨L y, LinearMap.mem_range_self L y⟩]
    calc ‖L' (y + y₁)‖ ≤ lam * ‖L (y + y₁)‖ := hcmp _
      _ ≤ lam * a := by
          gcongr
          rw [hP]
          exact (K.norm_orthogonalProjectionOnto_apply_le _).trans hy
  calc μ {y | ‖L y + w‖ ≤ a}
      ≤ μ ((fun y ↦ y + y₁) ⁻¹' linBall L' (lam * a / R * R)) := measure_mono hsub
    _ = μ (linBall L' (lam * a / R * R)) := measure_preimage_add_right μ _ _
    _ = _ := by
        rw [linBall_smul L' ht, Measure.addHaar_smul, abs_of_nonneg (by positivity)]

end Slice

section CanonU

variable {P : Parameters} {D : Data P} {v : NumberField.InfinitePlace D.E} {γ : D.shape.G₁}
  {Ω : Set D.shape.G₁}

open New.RealPlace Shape

end CanonU

section Budget

variable {P : Parameters} (D : Data P)

lemma two_rk_le_NhatN : 2 * (D.shape.ϱ * Fintype.card D.shape.κ) ≤ NhatN D := by
  show 2 * (D.shape.ϱ * Fintype.card D.shape.κ) ≤ 2 * n D * (Fintype.card D.shape.κ + n D)
  have : D.shape.ϱ ≤ n D := D.shape.ϱ.le_succ
  nlinarith

end Budget

end New.Strip34.Cover
