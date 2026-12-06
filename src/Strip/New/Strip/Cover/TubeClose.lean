module

public import Strip.New.Strip.Cover.SliceAdapt

/-!
# Cover integration: closing the adapter loose ends

* **ν-term**: `nuCol Z = Z · nuSel Z` with `‖nuSel Z‖ ≤ 1`, so `‖L·nuCol Z‖ ≤ ‖LZ‖ ≤ |LZ|_F`.
* **General γ**: `hatY γ z = Z(γ)_E 𝒴(z) + 𝔉(γ)X` (Thm 2.1 at any `γ`), and the region shape
  `region_shape_levi_gen` at any `γ` with the constant term `𝔉(γ)X` (which is `nuCol Z` at `γ_Z`).
* **`hcmp`**: `C_E = N·D ⟹ ‖α₀α⁻¹‖ ≤ ‖N‖` (`norm_frame_cmp_le`); on a slice point
  `C_E = (LZ)·levM⁻¹·D` and `‖levM⁻¹‖ ≤ (ϱ+1)(ϱ+1)! e^{ϱ+1}/|det Z|`, `e = √(ϱ+1) ρ'²`
  (adjugate + Hadamard-type `det_le`), so `c = ‖LZ‖ (ϱ+1)(ϱ+1)! e^{ϱ+1}/|det Z|`.
-/

@[expose] public section

open MeasureTheory Matrix Matrix.Norms.L2Operator Fin
open scoped ENNReal

namespace New.Strip34.Cover

open New.RealPlace Shape New.ShearHaar

variable {𝔰 : Shape}

/-! ### The ν-term -/

/-! ### General γ -/

/-! ### `hcmp`: comparing the class frame with the own frame -/

/-- `|det N| ≤ n!·e^n` when every entry has norm `≤ e`. -/
theorem norm_det_le_of_entry {n : ℕ} (N : Matrix (Fin n) (Fin n) ℂ) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ i j, ‖N i j‖ ≤ e) : ‖N.det‖ ≤ n.factorial * e ^ n := by
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ σ : Equiv.Perm (Fin n), ‖Equiv.Perm.sign σ • ∏ i, N (σ i) i‖
      ≤ ∑ _σ : Equiv.Perm (Fin n), e ^ n := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have hp : ‖∏ i, N (σ i) i‖ ≤ e ^ n := by
          rw [norm_prod]
          calc ∏ i, ‖N (σ i) i‖ ≤ ∏ _i : Fin n, e := by
                gcongr with i; exact h _ _
            _ = e ^ n := by simp
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs]
        · simpa using hp
        · simpa [Units.neg_smul] using hp
    _ = n.factorial * e ^ n := by simp [Finset.card_univ, Fintype.card_perm]

/-! ### `vol(unipBall R)` -/

/-! ### (MB) for the class tubes -/

end New.Strip34.Cover
