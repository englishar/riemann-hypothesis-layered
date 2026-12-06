module

public import Strip.New.Strip.Cover.Classes
public import Strip.New.Strip.Cover.FibreVol

/-!
# Cover integration: slice-to-cover adapters

* `sliceShear`: abstract `SliceShear` instantiated from the slice package. `𝒜̂(z) = sliceMatP γ z`
  (`[Ŷ(z), Z(γ)]`, columns reindexed to `Fin p`), at a base point with `b.Z = Z(γ)`
  (`exists_sliceBase_fixer(_of_slice)`); `r2_le` is Cor 2.4 `shearR2_sliceMatP_le`
  (`r(𝒜̂)² ≤ 6nρ'⁴ ≤ R̂_*²` for `ρ' ≤ ρ`), and `W(z) = Z⁻¹𝒜̂(z)`.
* `region_shape_levi`: region shape `|C·W(z)|_F ≤ R₁` in the own-Levi-ball language: the
  `κ`-block of `C·W(z)` is `Λ⁻¹Ŷ(z)` (`C = Λ⁻¹Z`), and at `γ = γ_Z` (Thm 2.1, `hatY_gramSection`)
  `Λ⁻¹Ŷ = C_E 𝒴(z) + ν (Λ⁻¹Z e_n) e₀ᵀ`, so with `α_C = (C_EᴴC_E)^{1/2}`
  (`‖α_C 𝒴‖ = ‖C_E 𝒴‖`) the Y-coordinate of `z` lies in the `α_C`-ball of radius
  `R₁ + |ν|‖C e_n‖`.
-/

@[expose] public section

open MeasureTheory Matrix Matrix.Norms.L2Operator

namespace New.Strip34.Cover

open New.RealPlace Shape New.ShearHaar

section Meas

variable {𝔰 : Shape}

lemma continuous_inv_val : Continuous fun z : 𝔰.G₁ => (z⁻¹).val.val :=
  (Units.continuous_val.comp continuous_subtype_val).comp continuous_inv

lemma measurable_canonY : Measurable (canonY (𝔰 := 𝔰)) := by
  have hφ : Continuous fun z : 𝔰.G₁ => phiE z :=
    continuous_inv_val.matrix_mul continuous_const
  have hN : Continuous fun z : 𝔰.G₁ => nX z :=
    continuous_inv_val.matrix_mul continuous_const
  have hP : Continuous fun z : 𝔰.G₁ => (phiE z)ᴴ * phiE z :=
    hφ.matrix_conjTranspose.matrix_mul hφ
  have hinv : Measurable fun z : 𝔰.G₁ => ((phiE z)ᴴ * phiE z)⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (measurable_inv.comp hP.matrix_det.measurable).smul hP.matrix_adjugate.measurable
  have hR : Continuous fun z : 𝔰.G₁ => (phiE z)ᴴ * nX z := hφ.matrix_conjTranspose.matrix_mul hN
  have h2 : Measurable fun z : 𝔰.G₁ => ((phiE z)ᴴ * phiE z)⁻¹ * ((phiE z)ᴴ * nX z) :=
    Measurable.comp (f := fun z => (((phiE z)ᴴ * phiE z)⁻¹, (phiE z)ᴴ * nX z))
      (g := fun p : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ × Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ => p.1 * p.2)
      (continuous_fst.matrix_mul continuous_snd).measurable (hinv.prodMk hR.measurable)
  have h3 : canonY (𝔰 := 𝔰) = fun z => -(((phiE z)ᴴ * phiE z)⁻¹ * ((phiE z)ᴴ * nX z)) := by
    funext z; simp only [canonY, Matrix.mul_assoc]
  rw [h3]
  exact (continuous_neg.measurable).comp h2

lemma measurable_sliceMatP_apply (γ : 𝔰.G₁) (i : Fin (𝔰.ϱ + 1)) (j : Fin (sliceCols 𝔰)) :
    Measurable fun z => sliceMatP γ z i j := by
  simp only [sliceMatP, sliceMatN, Matrix.submatrix_apply, id]
  rcases (Fintype.equivFin _).symm j with k | a
  · simp only [fromCols_apply_inl]
    have hY : Measurable fun z => hatY γ z :=
      ((continuous_const.matrix_mul continuous_id).measurable.comp measurable_canonY).add_const _
    exact (measurable_pi_apply k).comp ((measurable_pi_apply i).comp hY)
  · simp only [fromCols_apply_inr]; exact measurable_const

end Meas

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁}

/-- The column embedding `a ↦ inr a` of `Z` into `𝒜̂`. -/
noncomputable def sliceCol (𝔰 : Shape) : Fin 𝔰.n ↪ Fin (sliceCols 𝔰) :=
  ⟨fun a => Fintype.equivFin _ (Sum.inr a), fun a b h => by simpa using h⟩

/-! ### Region shape → own Levi ball (Y-part) -/

section Shape

variable {𝔰 : Shape}

end Shape

section CanonSMeas
variable {𝔰 : Shape}

/-- The canonical S-coordinate is measurable (shared by TubeNum and SepFlat). -/
lemma measurable_canonS : Measurable (canonS (𝔰 := 𝔰)) := by
  have hφ : Continuous fun z : 𝔰.G₁ => phiE z :=
    continuous_inv_val.matrix_mul continuous_const
  have hΓ : Continuous fun z : 𝔰.G₁ => gammaStar z :=
    continuous_inv_val.matrix_mul continuous_const
  have hP : Continuous fun z : 𝔰.G₁ => (phiE z)ᴴ * phiE z :=
    hφ.matrix_conjTranspose.matrix_mul hφ
  have hinv : Measurable fun z : 𝔰.G₁ => phiGramInv z := by
    simp only [phiGramInv, Matrix.inv_def, Ring.inverse_eq_inv']
    exact (measurable_inv.comp hP.matrix_det.measurable).smul hP.matrix_adjugate.measurable
  have hR : Continuous fun z : 𝔰.G₁ => (phiE z)ᴴ * gammaStar z :=
    hφ.matrix_conjTranspose.matrix_mul hΓ
  have h2 : Measurable fun z : 𝔰.G₁ => phiGramInv z * ((phiE z)ᴴ * gammaStar z) :=
    Measurable.comp (f := fun z => (phiGramInv z, (phiE z)ᴴ * gammaStar z))
      (g := fun p : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ × Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ => p.1 * p.2)
      (continuous_fst.matrix_mul continuous_snd).measurable (hinv.prodMk hR.measurable)
  have hsk : Continuous (skewM (m := Fin 𝔰.ϱ)) := by
    unfold skewM
    exact ((continuous_id (X := Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)).sub
      (continuous_id (X := Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)).matrix_conjTranspose).const_smul (2⁻¹ : ℂ)
  have h3 : canonS (𝔰 := 𝔰) = fun z => skewM (phiGramInv z * ((phiE z)ᴴ * gammaStar z)) := by
    funext z; simp only [canonS, Matrix.mul_assoc]
  rw [h3]
  exact hsk.measurable.comp h2

end CanonSMeas

section ShearBlock

variable {P : Parameters} {D : Data P}

end ShearBlock

end New.Strip34.Cover
