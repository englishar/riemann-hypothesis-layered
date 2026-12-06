module

public import Strip.New.Strip.Cover.TubeSigma
public import Strip.New.Strip.Cover.ClassCells

/-!
# Cover integration: the (box, σ) classes in the σ-shifted tube, and (MB) with σ

* `cellSkew σ`: the skew-Hermitian matrix of a unit S′-cell index `σ` (inverse of the real chart
  `skewCoords` on integer points); `cellSkew_conjTranspose`.
* `norm_sub_cellSkew_le`: if `⌊skewCoords M⌋ = σ` for skew-Hermitian `M`, then
  `‖M − cellSkew σ‖ ≤ √2·ϱ` (every entry is within `√2`).
* **`mem_shiftedBall_of_cell`** (item 3b): a slice point `w` of `γ_Z` whose class frame bound is
  `|C·W(w)|_F ≤ R` (`C = LZ`, `α₀ᴴα₀ = C_EᴴC_E`) and whose chart cell (`Q = 1`) is `σ` lies in
  `shiftedBall α₀ (2R + |C|_F(1 + √2ϱ)) (α₀·cellSkew σ·α₀ᴴ)`. The radius is `T`-free.
* `cellSkew_eq_skewOfReal`, `cellParam`: `cellSkew σ = sk(cellParam σ).2`, so the shift is of the
  form required by `fibre_le_exp_mul_fixerHaar_σ'`.
* `mem_levelTubeσ_of_cell`, `cellRegion_subset_levelTubeσ`: the corresponding level-tube capture.
* `measurableSet_shiftedBall`, `measurableSet_levelTubeσ`.
* **`tubeMass_le_levelTubeσ`** (item 4): (MB) through `tubeMass_le_of_fibre` with the k-free
  σ-Følner fibre bound `e·fixerHaar B` in place of the absolute fibre volume.
* **`tubeMass_le_classσ_real`** (items 4 + 7): with `μ_c𝔅 = μ_c(k⁻¹B) = C_c·fixerHaar B`, the
  `fixerHaar B` cancels and (MB) reduces to `w·e·(2R²)^{2n²} ≤ T^{10⁴n}ρ^{10⁵n²}`.
-/

@[expose] public section

open MeasureTheory Matrix Matrix.Norms.L2Operator
open scoped ENNReal

namespace New.Strip34.Cover

open New.RealPlace New.BesselSystem Shape New.ShearHaar

/-! ### The skew matrix of a cell -/

section CellSkew

variable {ϱ : ℕ}

end CellSkew

/-! ### Capture of a (box, σ) class in the σ-shifted ball (item 3b) -/

section Capture

variable {𝔰 : Shape}

end Capture

/-! ### Measurability -/

section Meas

variable {𝔰 : Shape}

end Meas

/-! ### (MB) with the σ Følner ratio (item 4) -/

section MB

variable {𝔰 : Shape}

end MB

section Class

variable {P : Parameters} {D : Data P}

end Class

/-! ### The side conditions of `RotCellPre.ofBaseT` at `P' = Tρ^{4n}` -/

section BaseT

variable {P : Parameters} {D : Data P}

end BaseT

end New.Strip34.Cover
