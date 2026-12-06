module

public import Strip.New.Strip.Cover.SliceCut
public import Strip.New.Strip.Cover.SliceAdapt
public import Strip.New.Strip.LiftCover

set_option autoImplicit false

/-! # Class-wise saturation of the class weights (Theorem A)

`cutSlice` cuts every class by the one set `sliceFix γ ρ`. Theorem A cuts class `k` by its own
saturation `Sat_k = Fix·(slice⁺ ∩ class level tube)`:

  `classSat γ ρ k₀ α σ R = {z ∈ frameBox ρ | ∃ f ∈ Fix, besselLength(γ f z) < ρ+1 ∧ k₀ f z ∈ LT°(α,σ,R)}`

with `LT°` the open σ-shifted ball (so the existential part is open, hence measurable).
* `continuous_canonY`, `continuous_canonS`, `isOpen_shiftedBallO`;
* `classSat_fixer_mul` (Fix-invariance), `measurableSet_classSat`,
  `mem_classSat_of_slice` (slice points of the closed tube of radius `R' < R` lie in `classSat`);
* `ClassWeights.cutBy`: cut by any measurable class-indexed family `E` that contains every slice
  point where `χ_k ≠ 0` (Theorem A.1, `sum_χ`), and `cutBy_χ_fixer_mul` (Theorem A.2: the cut
  factor is Fix-invariant, so `tube_eq`/`SepPresentation.mulIndicator` see only `1_{E k}(z)`);
* `ClassWeights.cutClassSat`: the instance `E k = classSat … (α k) (σ k) R` from a capture
  hypothesis `χ_k z ≠ 0 → k₀ z ∈ levelTubeσ univ 1 (α k) (σ k) R'` (Lemma O, `cellRegionSP_capture`).
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Matrix.Norms.L2Operator

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar New.BesselSystem

section Cont

variable {𝔰 : Shape}

lemma continuous_phiGram_inv :
    Continuous fun z : 𝔰.G₁ => ((phiE z)ᴴ * phiE z)⁻¹ := by
  have hφ : Continuous fun z : 𝔰.G₁ => phiE z :=
    continuous_inv_val.matrix_mul continuous_const
  have hP : Continuous fun z : 𝔰.G₁ => (phiE z)ᴴ * phiE z :=
    hφ.matrix_conjTranspose.matrix_mul hφ
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact (hP.matrix_det.inv₀ fun z ↦
    ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_phiE_gram z)).ne_zero).smul hP.matrix_adjugate

lemma continuous_canonY : Continuous (canonY (𝔰 := 𝔰)) := by
  have hφ : Continuous fun z : 𝔰.G₁ => phiE z :=
    continuous_inv_val.matrix_mul continuous_const
  have hN : Continuous fun z : 𝔰.G₁ => nX z :=
    continuous_inv_val.matrix_mul continuous_const
  unfold canonY
  exact ((continuous_phiGram_inv.matrix_mul hφ.matrix_conjTranspose).matrix_mul hN).neg

lemma continuous_canonS : Continuous (canonS (𝔰 := 𝔰)) := by
  have hφ : Continuous fun z : 𝔰.G₁ => phiE z :=
    continuous_inv_val.matrix_mul continuous_const
  have hΓ : Continuous fun z : 𝔰.G₁ => gammaStar z :=
    continuous_inv_val.matrix_mul continuous_const
  have h : Continuous fun z : 𝔰.G₁ => phiGramInv z * (phiE z)ᴴ * gammaStar z :=
    (continuous_phiGram_inv.matrix_mul hφ.matrix_conjTranspose).matrix_mul hΓ
  unfold canonS skewM
  exact (continuous_const (y := (2⁻¹ : ℂ))).smul (h.sub h.matrix_conjTranspose)

/-- The open σ-shifted ball. -/
def shiftedBallO (α : GL (Fin 𝔰.ϱ) ℂ) (R : ℝ) (σ : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) : Set 𝔰.G₁ :=
  {z | ‖(α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) * canonY z‖ < R ∧
    ‖(α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) * canonS z * (α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)ᴴ - σ‖ <
      R ^ 2}

lemma isOpen_shiftedBallO (α : GL (Fin 𝔰.ϱ) ℂ) (R : ℝ) (σ : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) :
    IsOpen (shiftedBallO α R σ) := by
  have h1 : Continuous fun z : 𝔰.G₁ ↦ ‖(α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) * canonY z‖ :=
    (continuous_const.matrix_mul continuous_canonY).norm
  have h2 : Continuous fun z : 𝔰.G₁ ↦ ‖(α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) * canonS z *
      (α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)ᴴ - σ‖ :=
    (((continuous_const.matrix_mul continuous_canonS).matrix_mul continuous_const).sub
      continuous_const).norm
  unfold shiftedBallO
  rw [Set.setOf_and]
  exact (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)

lemma shiftedBall_subset_shiftedBallO (α : GL (Fin 𝔰.ϱ) ℂ) {R' R : ℝ} (h0 : 0 ≤ R') (h : R' < R)
    (σ : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) : shiftedBall α R' σ ⊆ shiftedBallO α R σ := by
  rintro z ⟨h1, h2⟩
  exact ⟨h1.trans_lt h, h2.trans_lt (by gcongr)⟩

end Cont

section Sat

variable {𝔰 : Shape}

/-- **The class-wise saturation** `Sat_k` (in the `k₀`-frame of Lemma O). -/
def classSat (γ : 𝔰.G₁) (ρ : ℝ) (k₀ : 𝔰.G₁) (α : GL (Fin 𝔰.ϱ) ℂ)
    (σ : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) (R : ℝ) : Set 𝔰.G₁ :=
  {z | z ∈ frameBox ρ ∧ ∃ f ∈ besselFixer, besselLength (γ * (f * z)) < ρ + 1 ∧
    k₀ * (f * z) ∈ shiftedBallO α R σ}

variable (γ : 𝔰.G₁) (ρ : ℝ) (k₀ : 𝔰.G₁) (α : GL (Fin 𝔰.ϱ) ℂ)
  (σ : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) (R : ℝ)

theorem classSat_fixer_mul {f z : 𝔰.G₁} (hf : f ∈ besselFixer) :
    f * z ∈ classSat γ ρ k₀ α σ R ↔ z ∈ classSat γ ρ k₀ α σ R := by
  have hbox : f * z ∈ frameBox ρ ↔ z ∈ frameBox ρ := by
    simp only [frameBox, Set.mem_setOf_eq, frameVector_mul_of_mem_besselFixer hf]
  constructor
  · rintro ⟨h1, g, hg, h2, h3⟩
    exact ⟨hbox.1 h1, g * f, mul_mem hg hf, by rwa [mul_assoc], by rwa [mul_assoc]⟩
  · rintro ⟨h1, g, hg, h2, h3⟩
    refine ⟨hbox.2 h1, g * f⁻¹, mul_mem hg (inv_mem hf), ?_, ?_⟩
    · rwa [mul_assoc, inv_mul_cancel_left]
    · rwa [mul_assoc, inv_mul_cancel_left]

theorem measurableSet_classSat : MeasurableSet (classSat γ ρ k₀ α σ R) := by
  have hO : IsOpen {z : 𝔰.G₁ | ∃ f ∈ besselFixer, besselLength (γ * (f * z)) < ρ + 1 ∧
      k₀ * (f * z) ∈ shiftedBallO α R σ} := by
    have : {z : 𝔰.G₁ | ∃ f ∈ besselFixer, besselLength (γ * (f * z)) < ρ + 1 ∧
        k₀ * (f * z) ∈ shiftedBallO α R σ} =
        ⋃ (f : 𝔰.G₁) (_ : f ∈ besselFixer), ({z | besselLength (γ * (f * z)) < ρ + 1} ∩
          (fun z ↦ k₀ * (f * z)) ⁻¹' shiftedBallO α R σ) := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
        exists_prop]
    rw [this]
    refine isOpen_iUnion fun f ↦ isOpen_iUnion fun _ ↦ IsOpen.inter ?_ ?_
    · exact isOpen_lt (continuous_besselLength.comp
        (continuous_const.mul (continuous_const.mul continuous_id))) continuous_const
    · exact (isOpen_shiftedBallO α R σ).preimage
        (continuous_const.mul (continuous_const.mul continuous_id))
  exact (isClosed_frameBox ρ).measurableSet.inter hO.measurableSet

/-- Slice points of the closed class tube of radius `R' < R` lie in `classSat` (witness `f = 1`). -/
theorem mem_classSat_of_slice {R' : ℝ} (h0 : 0 ≤ R') (hR : R' < R) {z : 𝔰.G₁}
    (h1 : z ∈ frameBox ρ) (h2 : besselLength (γ * z) ≤ ρ)
    (h3 : k₀ * z ∈ levelTubeσ Set.univ 1 α σ R') : z ∈ classSat γ ρ k₀ α σ R := by
  refine ⟨h1, 1, one_mem _, by rw [one_mul]; linarith, ?_⟩
  rw [one_mul]
  have h := h3.2
  rw [Set.mem_setOf_eq, leviElement_one, inv_one, one_mul] at h
  exact shiftedBall_subset_shiftedBallO α h0 hR σ h

end Sat

section Weights

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁} {ρ Λ : ℝ}

/-- **Cut by a class-indexed family** `E` (Theorem A.1): `χ♭_k = 1_{E k}·χ_k`. `sum_χ` survives
because every slice point with `χ_k ≠ 0` lies in `E k`. -/
def ClassWeights.cutBy (w : ClassWeights D γ ρ Λ) (E : w.K → Set D.shape.G₁)
    (hE : ∀ k, MeasurableSet (E k))
    (hcov : ∀ z, z ∈ frameBox ρ → besselLength (γ * z) ≤ ρ → ∀ k, w.χ k z ≠ 0 → z ∈ E k) :
    ClassWeights D γ ρ Λ where
  K := w.K
  fintypeK := w.fintypeK
  χ k := (E k).indicator (w.χ k)
  measurable_χ k := (w.measurable_χ k).indicator (hE k)
  bounded_χ k := by
    obtain ⟨C, hC⟩ := w.bounded_χ k
    exact ⟨C, fun z ↦ (norm_indicator_le_norm_self _ _).trans (hC z)⟩
  sum_χ z h1 h2 := by
    rw [← w.sum_χ z h1 h2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : w.χ k z = 0
    · simp [hk]
    · exact Set.indicator_of_mem (hcov z h1 h2 k hk) _
  Λ_nonneg := w.Λ_nonneg
  abs_χ z := (Finset.sum_le_sum fun k _ ↦ norm_indicator_le_norm_self _ _).trans (w.abs_χ z)
  label := w.label
  region k := w.region k ∩ E k
  supp k z h := by
    by_cases hz : z ∈ E k
    · rw [Set.indicator_of_mem hz] at h; exact ⟨w.supp k z h, hz⟩
    · exact absurd (Set.indicator_of_notMem hz _) h
  card_le := w.card_le

variable (w : ClassWeights D γ ρ Λ) (E : w.K → Set D.shape.G₁) (hE : ∀ k, MeasurableSet (E k))
  (hcov : ∀ z, z ∈ frameBox ρ → besselLength (γ * z) ≤ ρ → ∀ k, w.χ k z ≠ 0 → z ∈ E k)

lemma ClassWeights.cutBy_χ (k : w.K) (z : D.shape.G₁) :
    (w.cutBy E hE hcov).χ k z = (E k).indicator (w.χ k) z := rfl

/-- **Theorem A.2 (covariance)**: for a Fix-invariant `E k`, at `f·z` the cut factor is `1_{E k}(z)`,
so `tube_eq` for `χ♭` is `1_{E k}(z)` times `tube_eq` for `χ` (`SepPresentation.mulIndicator`). -/
theorem ClassWeights.cutBy_χ_fixer_mul (k : w.K)
    (hinv : ∀ f z, f ∈ besselFixer → (f * z ∈ E k ↔ z ∈ E k)) {f z : D.shape.G₁}
    (hf : f ∈ besselFixer) :
    (w.cutBy E hE hcov).χ k (f * z) = (E k).indicator (fun _ ↦ (1 : ℂ)) z * w.χ k (f * z) := by
  rw [cutBy_χ]
  by_cases hz : z ∈ E k
  · rw [Set.indicator_of_mem ((hinv f z hf).2 hz), Set.indicator_of_mem hz, one_mul]
  · rw [Set.indicator_of_notMem (fun h ↦ hz ((hinv f z hf).1 h)),
      Set.indicator_of_notMem hz, zero_mul]

/-- **`cutClassSat`**: Theorem A's weights, `E k = classSat γ ρ k₀ (α k) (σ k) R`, given the
capture `χ_k z ≠ 0 → k₀ z ∈ LT_k(R')`, `0 ≤ R' < R` (Lemma O). -/
def ClassWeights.cutClassSat (k₀ : D.shape.G₁) (α : w.K → GL (Fin D.shape.ϱ) ℂ)
    (σ : w.K → Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) {R' R : ℝ} (h0 : 0 ≤ R') (hR : R' < R)
    (hcap : ∀ k z, w.χ k z ≠ 0 → k₀ * z ∈ levelTubeσ Set.univ 1 (α k) (σ k) R') :
    ClassWeights D γ ρ Λ :=
  w.cutBy (fun k ↦ classSat γ ρ k₀ (α k) (σ k) R)
    (fun k ↦ measurableSet_classSat γ ρ k₀ (α k) (σ k) R)
    (fun _ h1 h2 k hk ↦ mem_classSat_of_slice γ ρ k₀ (α k) (σ k) R h0 hR h1 h2 (hcap k _ hk))

end Weights

end New.Strip34.Cover
