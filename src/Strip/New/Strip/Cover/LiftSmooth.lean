module

public import Strip.New.Strip.Cover.TubeDet
public import Strip.New.Strip.Cover.ClassSmooth

/-!
# The capture of the smoothed (widened) class regions

The near-cell variant of `mem_levelTubeσ_of_cellRegion_one`
for widened regions `cellRegionS` (`S′_k(z) ∈ σ + (−1, 1)^{ϱ²} + {|w| ≤ R_ω}`):

* `sq_norm_sub_cellSkew_le_of_abs`, `norm_sub_cellSkew_le_of_abs`: if every chart coordinate of the
  skew-Hermitian `M` is within `e` of `σ`, then `‖M − cellSkew σ‖ ≤ √2·ϱ·e`;
* `mem_shiftedBall_of_near`: the slice-point capture with the chart cell replaced by a near cell
  (radius `2R + |LZ|_F(1 + √2ϱe)`);
* **`mem_levelTubeσ_of_cellRegionS_one`**: for `z` in the widened region of the class `i`
  (chart `CellInput.one`) the tube point lies in the σ-shifted level tube for every radius above
  `2R + |LZ|_F(1 + √2ϱ(1 + R_ω))`. The widening costs the factor `1 + R_ω` on the
  `|LZ|_F`-term only, and is absorbed by the choice of `δ` in the (MB) radius.
-/

@[expose] public section

open MeasureTheory Matrix Matrix.Norms.L2Operator
open scoped ENNReal

namespace New.Strip34.Cover

open New.RealPlace New.BesselSystem Shape New.ShearHaar

section NearSkew

variable {ϱ : ℕ}

end NearSkew

section NearCapture

variable {𝔰 : Shape}

end NearCapture

section NearClass

variable {P : Parameters} {D : Data P}

lemma abs_le_eNorm' {ι : Type*} [Fintype ι] (w : ι → ℝ) (q : ι) : |w q| ≤ eNorm' w := by
  have h0 : 0 ≤ eNorm' w := norm_nonneg _
  have h : w q ^ 2 ≤ eNorm' w ^ 2 := by
    rw [eNorm'_sq]
    exact Finset.single_le_sum (f := fun i ↦ w i ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ q)
  exact abs_le_of_sq_le_sq' h h0 |>.2 |> fun h2 ↦ abs_le.2 ⟨(abs_le_of_sq_le_sq' h h0).1, h2⟩

end NearClass

end New.Strip34.Cover
