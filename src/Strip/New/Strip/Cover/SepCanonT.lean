module

public import Strip.New.Strip.Cover.FixerChart
public import Strip.New.Strip.Cover.LiftBaseVol

set_option autoImplicit false

/-! # The fixer change of canonical coordinates preserves Lebesgue measure

For `f` in the fixer with columns `(H, Y, B, C)`, `canonY_inv_mul_of_cols`/`canonS_inv_mul_of_cols`
give `(𝒴, 𝒮)(f⁻¹z) = (𝒴 H − Y, 𝒮 − skew(𝒴 B) + skew(C))`: a unitary right multiplication in `𝒴`
followed by a `𝒴`-dependent translation in `𝒮`.

* `measurePreserving_vecMul_unitary`: `v ↦ v ᵥ* H` preserves volume on `κ → ℂ`
  (`|det_ℝ| = |det H|² = 1`, `map_linearMap_addHaar_eq_smul_addHaar`, `LinearMap.det_restrictScalars`);
* `measurePreserving_mul_unitary_sub`: `Y ↦ Y H − Y₀` on `Matrix ϱ κ ℂ` (row by row);
* **`measurePreserving_canonT`**: `q ↦ (q.1 H − Y₀, q.2 + g(q.1))` preserves volume on
  `UnipotentParams` for unitary `H` and measurable `g` (skew product).
-/

@[expose] public section

noncomputable section
open MeasureTheory Matrix

namespace New.Strip34.Cover
open New.RealPlace Shape

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- `v ↦ v ᵥ* H` as a `ℂ`-linear map. -/
def vecMulL (H : Matrix κ κ ℂ) : (κ → ℂ) →ₗ[ℂ] (κ → ℂ) := Matrix.toLin' Hᵀ

lemma vecMulL_apply (H : Matrix κ κ ℂ) (v : κ → ℂ) : vecMulL H v = v ᵥ* H := by
  simp [vecMulL, Matrix.toLin'_apply, Matrix.mulVec_transpose]

lemma measurePreserving_vecMul_unitary {H : Matrix κ κ ℂ} (hH : H ∈ Matrix.unitaryGroup κ ℂ) :
    MeasurePreserving (fun v : κ → ℂ ↦ v ᵥ* H) := by
  set f : (κ → ℂ) →ₗ[ℝ] (κ → ℂ) := (vecMulL H).restrictScalars ℝ
  have hdet : LinearMap.det f = 1 := by
    rw [LinearMap.det_restrictScalars, vecMulL, LinearMap.det_toLin', det_transpose,
      Algebra.norm_complex_apply]
    have h := Matrix.det_of_mem_unitary hH
    have h2 : star H.det * H.det = 1 := Unitary.star_mul_self_of_mem h
    apply Complex.ofReal_injective
    rw [Complex.normSq_eq_conj_mul_self, Complex.ofReal_one]
    exact h2
  have hf : (fun v : κ → ℂ ↦ v ᵥ* H) = f := by
    funext v; simp [f, vecMulL_apply]
  rw [hf]
  refine ⟨f.continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (by rw [hdet]; norm_num), hdet]
  simp

variable {ϱ : ℕ}

lemma measurePreserving_mul_unitary_sub {H : Matrix κ κ ℂ} (hH : H ∈ Matrix.unitaryGroup κ ℂ)
    (Y₀ : Matrix (Fin ϱ) κ ℂ) :
    MeasurePreserving (fun Y : Matrix (Fin ϱ) κ ℂ ↦ Y * H - Y₀) := by
  have hrow : ∀ i, MeasurePreserving (fun v : κ → ℂ ↦ v ᵥ* H - Y₀ i) :=
    fun i ↦ (measurePreserving_sub_right volume (Y₀ i)).comp
      (measurePreserving_vecMul_unitary hH)
  have hpi := measurePreserving_pi (fun _ : Fin ϱ ↦ (volume : Measure (κ → ℂ)))
    (fun _ : Fin ϱ ↦ (volume : Measure (κ → ℂ))) hrow
  have e : (fun Y : Matrix (Fin ϱ) κ ℂ ↦ Y * H - Y₀) =
      fun (a : Fin ϱ → κ → ℂ) i ↦ a i ᵥ* H - Y₀ i := by
    funext Y; funext i j
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.sub_apply]
  rw [New.volume_matrix_eq_pi, e]
  exact hpi

/-- **The fixer change of canonical coordinates preserves volume.** -/
theorem measurePreserving_canonT {𝔰 : Shape} {H : Matrix 𝔰.κ 𝔰.κ ℂ}
    (hH : H ∈ Matrix.unitaryGroup 𝔰.κ ℂ) (Y₀ : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ)
    {g : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ → Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℝ} (hg : Measurable g) :
    MeasurePreserving (fun q : 𝔰.UnipotentParams ↦ (q.1 * H - Y₀, q.2 + g q.1)) := by
  exact (measurePreserving_mul_unitary_sub hH Y₀).skew_product (g := fun a b ↦ b + g a)
    (by fun_prop) (Filter.Eventually.of_forall fun a ↦ map_add_right_eq_self _ _)

end New.Strip34.Cover
