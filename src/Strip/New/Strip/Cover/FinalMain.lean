module

public import Strip.New.Strip.Cover.FinalNorm

set_option autoImplicit false

/-! # Final integration: `SplitInputs` discharged; the 3/4 theorems

* **`splitInputs`**: the `SplitInputs` of every class at the canonical base, at the radii
  `R_w = RwF = ϱκ(2b + 2R₁)`, `R_S = 1`, from a slice point of `γ_{Z₀}` (fields 1–5 from
  `FinalFields`/`FinalNorm`, field 6 from `tubeMass_le_canonZ0`).
* **`coverTheoremVolK_strip34`**, **`riemannZeta_ne_zero_three_quarters_strip34`**,
  **`dirichletL_ne_zero_three_quarters_strip34`**.
-/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal Matrix Matrix.Norms.L2Operator
open scoped ComplexOrder MatrixOrder

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace Shape New.ShearHaar

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁}

local notation "Mϱ" => Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ

lemma one_le_chartK (Q : Mϱ) {Rw RS : ℝ} (hw : 0 ≤ Rw) (hs : 0 ≤ RS) : 1 ≤ chartK Q Rw RS := by
  rw [chartK_eq_sqrt]
  have h1 := Real.sqrt_nonneg (frobSq Q⁻¹)
  have h2 : 0 ≤ √(frobSq Q⁻¹) * Rw := mul_nonneg h1 hw
  have h3 : 0 ≤ √(frobSq Q⁻¹) ^ 2 * (2 * D.shape.ϱ * RS) := by positivity
  have h4 : 0 ≤ (√(frobSq Q⁻¹) * Rw) ^ 2 / 2 := by positivity
  linarith

/-- **The split inputs of class `k`** at `R_w = RwF`, `R_S = 1`, `R_Ω = T⁹/(5·chartK)`,
`e_T = 6`, `e_ρ = 87ϱ + 56`, from a slice point `z₀` of `γ_{Z₀}`. -/
def splitInputs (hD : D.profile = .strip34) (v : NumberField.InfinitePlace D.E)
    (B : SliceBase D γ) (hB : B.Z = realFrameGram γ)
    (hent : ∀ a : Fin (D.shape.ϱ + 1), baseA B.Z a ≤ √(n D : ℝ) * ρ D ^ 2)
    (k : CellClassIdxP (cK hD B hB)) {z₀ : D.shape.G₁} (hz₀ : z₀ ∈ frameBox (ρ D))
    (hlen₀ : besselLength (gramSection (gsMat B.Z) * z₀) ≤ ρ D) :
    SplitInputs hD v B hB hent k where
  Rw := RwF D
  RS := 1
  hw := RwF_pos hD
  hs := one_pos
  Rw_le := RwF_le
  RS_le := RSF_le hD
  Rw_ge := RwF_ge
  one_le_RS := le_rfl
  hRw := hRw_RwF hD
  hRS := hRS_RwF hD
  hK := hK_RwF hD B hB hent k
  RΩ := T D (gramSection (gsMat B.Z)) ^ 9 / (5 * chartK (qK hD B hB k) (RwF D) 1)
  hΩ z hz := by
    have hc := one_le_chartK (qK hD B hB k) (RwF_pos hD).le zero_le_one
    rw [le_div_iff₀ (by linarith)]
    have := norm_region_le hD B hB hent k hz
    linarith
  one_le_RA := by
    have hc := one_le_chartK (qK hD B hB k) (RwF_pos hD).le zero_le_one
    have e : 5 * (chartK (qK hD B hB k) (RwF D) 1 * (T D (gramSection (gsMat B.Z)) ^ 9 /
        (5 * chartK (qK hD B hB k) (RwF D) 1))) = T D (gramSection (gsMat B.Z)) ^ 9 := by
      field_simp
    rw [e]; exact one_le_pow₀ (B.canonZ0 hB).one_le_T
  RA_le := by
    have hc := one_le_chartK (qK hD B hB k) (RwF_pos hD).le zero_le_one
    have e : 5 * (chartK (qK hD B hB k) (RwF D) 1 * (T D (gramSection (gsMat B.Z)) ^ 9 /
        (5 * chartK (qK hD B hB k) (RwF D) 1))) = T D (gramSection (gsMat B.Z)) ^ 9 := by
      field_simp
    rw [e]
  hZ j := hZ_netCell' _ _ _ _ _ _ _ _ _ j
  eT := 6
  eρ := 87 * D.shape.ϱ + 56
  heT := heT_six
  heρ := heρ_87
  hdet j := hdet_capE86 (B.canonZ0 hB).one_le_T j
  tubeMass_le j := tubeMass_le_RwF hD v B hB hent k hz₀ hlen₀ j

/-- **The scalar-`K` cover theorem at the 3/4 profile.** -/
theorem coverTheoremVolK_strip34 : CoverTheoremVolK :=
  coverTheoremVolK_of_slice fun P D hD v γ hγ hs ↦ by
    obtain ⟨B, -, hB⟩ := exists_sliceBase_fixer_of_slice D γ hγ hs
    obtain ⟨z₀, hz₀, hlen₀⟩ := hs
    have hent : ∀ a : Fin (D.shape.ϱ + 1), baseA B.Z a ≤ √(n D : ℝ) * ρ D ^ 2 :=
      fun a ↦ hent_of_slice B hB hz₀ hlen₀ a
    have hsS : B.s₀ * (gsS' B.Z)⁻¹ ∈ besselS :=
      Subgroup.mul_mem _ B.hs₀ (Subgroup.inv_mem _ (gsS'_mem B.hZ))
    have hkF : (gsK' B.Z)⁻¹ * B.k₀ ∈ besselFixer :=
      Subgroup.mul_mem _ (Subgroup.inv_mem _ (gsK'_mem_besselFixer B.hZ)) B.hk₀
    have hz' : (gsK' B.Z)⁻¹ * B.k₀ * z₀ ∈ frameBox (ρ D) := fun a ↦ by
      rw [frameVector_mul_of_mem_besselFixer hkF]; exact hz₀ a
    have hlen' : besselLength (gramSection (gsMat B.Z) * ((gsK' B.Z)⁻¹ * B.k₀ * z₀)) ≤ ρ D := by
      have e : γ * z₀ = (B.s₀ * (gsS' B.Z)⁻¹) * gramSection (gsMat B.Z) *
          ((gsK' B.Z)⁻¹ * B.k₀) * z₀ := congrArg (· * z₀) B.eq_gsMat
      rw [e, mul_assoc, mul_assoc, besselLength_besselS_mul hsS] at hlen₀
      exact hlen₀
    let I : ∀ k : CellClassIdxP (cK hD B hB), CanonLift hD v B hB k :=
      fun k ↦ (splitInputs hD v B hB hent k hz' hlen').toCanonLift
    let S : ClassSepK (wCut hD B hB) (fun k ↦ (I k).L) := classSepK fun k ↦ (I k).presentation
    exact ⟨B.one_le_T, (wCut hD B hB).transportFix hsS hkF B.eq_gsMat (B.gramDisc_Z0 hB),
      (wCut hD B hB).liftTransportFix hsS hkF B.eq_gsMat (B.gramDisc_Z0 hB) (fun k ↦ (I k).L),
      ⟨S.transportFix hsS hkF B.eq_gsMat (B.gramDisc_Z0 hB)⟩⟩

/-- **ζ ≠ 0 on `Re s > 3/4`.** -/
theorem riemannZeta_ne_zero_three_quarters_strip34 :
    ∀ s : ℂ, 3 / 4 < s.re → riemannZeta s ≠ 0 :=
  riemannZeta_ne_zero_three_quarters_of_coverK coverTheoremVolK_strip34 mhatLeKSq

/-- **Dirichlet `L ≠ 0` on `Re s > 3/4`** (twin). -/
theorem dirichletL_ne_zero_three_quarters_strip34 :
    ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M) (s : ℂ),
      3 / 4 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0 :=
  dirichletL_ne_zero_three_quarters_of_coverK coverTheoremVolK_strip34 mhatLeKSq

end New.Strip34.Cover
