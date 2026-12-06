module

public import Strip.New.Strip.Cover.SepFibre2

set_option autoImplicit false

/-! # The block isometry `𝔸 ≃ E_V × (E_P ⊕ E_W)`

For a finite-dimensional real inner-product space `E` (here `𝔸`), a submodule `K` (`E_V`, the
`Λ`-dependent range of `M ↦ frobL(CM | 0)`) and a submodule `L ≤ Kᗮ` (`E_P`):

* `blockIso K L : E → K × WithLp 2 (ℝ^{d_P} × ℝ^{d_W})` (`L` = `E_P`, `Lᗮ` inside `Kᗮ` = `E_W`,
  identified with Euclidean spaces by orthonormal bases: `perpIso`); `measurePreserving_blockIso`; `blockIso_norm_sq`
  (`‖x‖² = ‖x_V‖² + ‖(x_P, x_W)‖²`); `blockIso_fst` (`x_V = P_K x`);
* `volume_closedBall_eq_radBall`: `|B^E_b| = |radBall K (WithLp 2 (ℝ^{d_P} × ℝ^{d_W})) b|`, the node
  normalisation in `smoothNodeSep_cost_fibre'`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal Metric Set

namespace New.Strip34.Cover

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Product of two linear isometry equivalences on `L²`-products. -/
def prodL2Iso {A B C F : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [NormedAddCommGroup C] [InnerProductSpace ℝ C]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (e₁ : A ≃ₗᵢ[ℝ] C) (e₂ : B ≃ₗᵢ[ℝ] F) :
    WithLp 2 (A × B) ≃ₗᵢ[ℝ] WithLp 2 (C × F) where
  toLinearEquiv := (WithLp.linearEquiv 2 ℝ (A × B)).trans
    ((e₁.toLinearEquiv.prodCongr e₂.toLinearEquiv).trans (WithLp.linearEquiv 2 ℝ (C × F)).symm)
  norm_map' x := by
    rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
    simp only [LinearEquiv.trans_apply]
    simp [LinearIsometryEquiv.norm_map]

/-- `E_P ⊕ E_W ≅ ℝ^{d_P} × ℝ^{d_W}` (`L²`), adapted to `L ≤ Kᗮ`. -/
def perpIso (K : Submodule ℝ E) (L : Submodule ℝ Kᗮ) :
    Kᗮ ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (Module.finrank ℝ L)) ×
      EuclideanSpace ℝ (Fin (Module.finrank ℝ Lᗮ))) :=
  L.orthogonalDecomposition.trans
    (prodL2Iso (stdOrthonormalBasis ℝ L).repr (stdOrthonormalBasis ℝ Lᗮ).repr)

/-- **The block map** `x ↦ (x_V, (x_P, x_W))`. -/
def blockIso (K : Submodule ℝ E) (L : Submodule ℝ Kᗮ) (x : E) :
    K × WithLp 2 (EuclideanSpace ℝ (Fin (Module.finrank ℝ L)) ×
      EuclideanSpace ℝ (Fin (Module.finrank ℝ Lᗮ))) :=
  (K.orthogonalProjectionOnto x, perpIso K L (Kᗮ.orthogonalProjectionOnto x))

theorem measurePreserving_blockIso (K : Submodule ℝ E) (L : Submodule ℝ Kᗮ) :
    MeasurePreserving (blockIso K L) volume
      ((volume : Measure K).prod (volume : Measure (WithLp 2 (EuclideanSpace ℝ
        (Fin (Module.finrank ℝ L)) × EuclideanSpace ℝ (Fin (Module.finrank ℝ Lᗮ)))))) := by
  have h : blockIso K L = Prod.map id (perpIso K L) ∘ (WithLp.ofLp ∘ K.orthogonalDecomposition) := by
    funext x; simp [blockIso, Submodule.orthogonalDecomposition_apply]
  rw [h]
  exact ((MeasurePreserving.id (volume : Measure K)).prod (perpIso K L).measurePreserving).comp
    ((WithLp.volume_preserving_ofLp (U := K) (V := Kᗮ)).comp
      K.orthogonalDecomposition.measurePreserving)

theorem blockIso_norm_sq (K : Submodule ℝ E) (L : Submodule ℝ Kᗮ) (x : E) :
    ‖(blockIso K L x).1‖ ^ 2 + ‖(blockIso K L x).2‖ ^ 2 = ‖x‖ ^ 2 := by
  have h1 := WithLp.prod_norm_sq_eq_of_L2 (K.orthogonalDecomposition x)
  rw [K.orthogonalDecomposition.norm_map] at h1
  rw [h1]
  simp [blockIso, LinearIsometryEquiv.norm_map, Submodule.orthogonalDecomposition_apply]

/-- **The node normalisation through the block isometry.** -/
theorem volume_closedBall_eq_radBall (K : Submodule ℝ E) (L : Submodule ℝ Kᗮ) {b : ℝ}
    (hb : 0 ≤ b) :
    volume (closedBall (0 : E) b) =
      ((volume : Measure K).prod (volume : Measure (WithLp 2 (EuclideanSpace ℝ
        (Fin (Module.finrank ℝ L)) × EuclideanSpace ℝ (Fin (Module.finrank ℝ Lᗮ))))))
        (radBall K (WithLp 2 (EuclideanSpace ℝ (Fin (Module.finrank ℝ L)) ×
          EuclideanSpace ℝ (Fin (Module.finrank ℝ Lᗮ)))) b) := by
  have hpre : blockIso K L ⁻¹' radBall K (WithLp 2 (EuclideanSpace ℝ (Fin (Module.finrank ℝ L)) ×
      EuclideanSpace ℝ (Fin (Module.finrank ℝ Lᗮ)))) b = closedBall (0 : E) b := by
    ext x
    simp only [mem_preimage, radBall, mem_setOf_eq, blockIso_norm_sq, mem_closedBall,
      dist_zero_right]
    exact pow_le_pow_iff_left₀ (norm_nonneg _) hb two_ne_zero
  have hm : MeasurableSet (radBall K (WithLp 2 (EuclideanSpace ℝ (Fin (Module.finrank ℝ L)) ×
      EuclideanSpace ℝ (Fin (Module.finrank ℝ Lᗮ)))) b) :=
    measurableSet_le (by fun_prop) measurable_const
  rw [← (measurePreserving_blockIso K L).measure_preimage hm.nullMeasurableSet, hpre]

end New.Strip34.Cover
