module

public import Strip.New.Strip.Cover.TubeClose
public import Strip.New.Strip.Cover.CellFields2

/-!
# Cover integration: the tube-mass numerics and the cell-side adapters

* `measurableSet_levelTube`: `levelTube K β α₀ R` is measurable when `K` is (region shape
  `mem_ownLeviBall_mul_centre_iff` + measurability of `canonY`, `canonS`).
* `norm_det_unitary`: `|det U| = 1` for `Uᴴ U = 1`.
* `volume_unipBall_one_le`: `V₁ = vol(B_1) ≤ 4^{ϱ(k+ϱ)}` (`B_1` inside an entry box).
* `R'_le`: `‖LZ‖·cmpConst·3ρ'² ≤ 3 R₁ n^{3n} ρ'^{2n+2} √T`.
* `hnum_of_real`: the ENNReal `hnum` of `tubeMass_le_class` from a real inequality in which the
  open-cell factor `|I|/(c_G(𝗀/2)^{k−1})` has cancelled against `(μ_c𝔅)⁻¹` (`μ_c𝔅 = C_c · H`).
* `hnum_fibre_le`, `tubeMass_le_class_real`: the fibre factor in closed form, and (MB) for a class
  tube reduced to one real inequality `hreal`.
* `isBoundedInCell_base`, `base_P_bounds`: `IsBoundedInCell Z (Tρ^{4n})` from `|Z_ab| ≤ ρ²` and
  `𝗀(γ) ≤ 𝗀(Z)`, with the side conditions of `RotCellPre.ofBase`/`prod_cellSides_le`.
* `det_pow_le_letterBound_of_type`: `L.Q = (typeP C)⁻¹` feeds `classType_le` into the (LB) input.
-/

@[expose] public section

open MeasureTheory Matrix Matrix.Norms.L2Operator
open scoped ENNReal

namespace New.Strip34.Cover

open New.RealPlace New.BesselSystem Shape New.ShearHaar

variable {𝔰 : Shape}

/-! ### Measurability of the class tube -/

/-! ### `|det β| = 1` -/

/-! ### `V₁ = vol(B_1)` explicitly -/

section V1

end V1

/-! ### `R'` as a power of `T` and `ρ'` -/

/-! ### The fibre factor `X₁` of `hnum` in closed form -/

/-! ### `hnum`: the open-cell factor cancels -/

section Hnum

variable {P : Parameters} {D : Data P}

end Hnum

/-! ### The base bound `IsBoundedInCell Z P'` -/

section Base

variable {P : Parameters} {D : Data P}

lemma n_le_ρ : (n D : ℝ) ≤ ρ D := by
  have h1 := n_add_one_le_b D
  have hb : (1 : ℝ) ≤ D.filling.b := by linarith [D.filling.thousand_le_b]
  have : D.filling.b ≤ ρ D := by
    rw [rho_eq]
    calc D.filling.b = D.filling.b ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hb (by have := one_le_n D; omega)
  linarith

/-- The side conditions of `RotCellPre.ofBase` and `prod_cellSides_le` at `P' = Tρ^{4n}`. -/
theorem base_P_bounds {γ : D.shape.G₁} (hT : 1 ≤ T D γ) :
    4 ≤ T D γ * ρ D ^ (4 * n D) ∧ (n D : ℝ) ≤ T D γ * ρ D ^ (4 * n D) ∧
      T D γ * ρ D ^ (4 * n D) ≤ 2 * T D γ * ρ D ^ (4 * n D) := by
  have hρ1 : 1 ≤ ρ D := one_le_ρ D
  have hn := n_le_ρ (D := D)
  have hb := D.filling.thousand_le_b
  have hρb : D.filling.b ≤ ρ D := by
    rw [rho_eq]
    calc D.filling.b = D.filling.b ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by have := one_le_n D; omega)
  have hρ4 : ρ D ≤ ρ D ^ (4 * n D) := by
    calc ρ D = ρ D ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hρ1 (by have := one_le_n D; omega)
  have hle : ρ D ^ (4 * n D) ≤ T D γ * ρ D ^ (4 * n D) :=
    le_mul_of_one_le_left (by positivity) hT
  refine ⟨by linarith, by linarith, ?_⟩
  have : 0 ≤ T D γ * ρ D ^ (4 * n D) := by positivity
  linarith

end Base

/-! ### `LetterData.Q` is the class type `P⁻¹` -/

section LetterQ

variable {P : Parameters} {D : Data P}

end LetterQ

end New.Strip34.Cover
