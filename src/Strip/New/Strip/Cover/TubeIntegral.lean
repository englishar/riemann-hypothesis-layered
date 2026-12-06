module

public import Strip.New.Strip.Cover.TubeBudget
public import Strip.New.Strip.Cover.PieceVol

set_option autoImplicit false

/-! # The `tubeMeasure` integral

* `card_TubeIdx_le`: `#TubeIdx = (mC+1)·#JIdx(n, κ+n) ≤ ρ^{2n²}`.
* `lintegral_tubeMeasure_le`: a bound `K` on the piece gives `∫⁻ ≤ K·vol(piece)·#TubeIdx`.
* `volume_pc_ofK_le`: the `ofK` piece has volume `≤ (R₁^{2n}T)^n`.
-/

@[expose] public section

noncomputable section
open MeasureTheory

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar New.ShearPartition

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁}

variable (D) in
theorem card_TubeIdx_le : (Fintype.card (TubeIdx D) : ℝ) ≤ ρ D ^ (2 * n D ^ 2) := by
  set b := D.filling.b
  set r := ρ D
  have hb := b_ge_1000 D
  have hb1 : (1 : ℝ) ≤ b := by linarith
  have hρ : 1 ≤ r := one_le_ρ D
  have hb37 : b ^ 37 ≤ r := b_pow_le_ρ D
  have h1n : (1 : ℝ) ≤ n D := by exact_mod_cast one_le_n D
  have hN6 : (1 : ℝ) ≤ (Nhat D + 1) ^ 6 := one_le_pow₀ (by linarith [Nhat_nonneg D])
  have hkb := kappa_le_b D
  have hNb := Nhat_add_one_le_b D
  have hn : (n D : ℝ) ≤ b := by nlinarith
  have hκ : (Fintype.card D.shape.κ : ℝ) ≤ b := by
    have : (Fintype.card D.shape.κ : ℝ) ≤ Nhat D + 1 := by
      rw [Nhat]
      have : (Fintype.card D.shape.κ : ℝ) = D.shape.k := rfl
      rw [this]; nlinarith [(Nat.cast_nonneg D.shape.k : (0 : ℝ) ≤ D.shape.k)]
    linarith
  have h12 : 24 * b ^ 2 ≤ r := by
    have : (24 : ℝ) ≤ b ^ 35 := le_trans (by linarith) (le_self_pow₀ hb1 (by norm_num))
    calc 24 * b ^ 2 ≤ b ^ 35 * b ^ 2 := by gcongr
      _ = b ^ 37 := by ring
      _ ≤ r := hb37
  have hcols : (sliceCols D.shape : ℝ) = Fintype.card D.shape.κ + n D := by
    simp [sliceCols, Fintype.card_sum, n, Shape.n]
  have hJ : (Fintype.card (JIdx (n D) (sliceCols D.shape)) : ℝ) ≤ r ^ (n D ^ 2) := by
    have hc := card_JIdx_le (n D) (sliceCols D.shape)
    have hbase : 4 * ((sliceCols D.shape : ℝ) + 1) * ((n D : ℝ) + 1) ≤ r := by
      rw [hcols]
      calc 4 * ((Fintype.card D.shape.κ : ℝ) + n D + 1) * ((n D : ℝ) + 1)
          ≤ 4 * (3 * b) * (2 * b) := by gcongr <;> linarith
        _ ≤ r := by nlinarith
    calc (Fintype.card (JIdx (n D) (sliceCols D.shape)) : ℝ)
        ≤ ((4 * (sliceCols D.shape + 1) * (n D + 1)) ^ (n D * n D) : ℕ) := by exact_mod_cast hc
      _ = (4 * ((sliceCols D.shape : ℝ) + 1) * ((n D : ℝ) + 1)) ^ (n D * n D) := by push_cast; ring
      _ ≤ r ^ (n D * n D) := by gcongr
      _ = r ^ (n D ^ 2) := by rw [sq]
  have hm : ((mC D + 1 : ℕ) : ℝ) ≤ r ^ (n D ^ 2) := by
    have hm1 : (mC D : ℝ) ≤ (n D : ℝ) ^ 2 := by exact_mod_cast card_SLIdx_le (n D)
    have : (n D : ℝ) ^ 2 + 1 ≤ r := by nlinarith
    calc ((mC D + 1 : ℕ) : ℝ) = (mC D : ℝ) + 1 := by push_cast; ring
      _ ≤ r := by linarith
      _ ≤ r ^ (n D ^ 2) := le_self_pow₀ hρ (by positivity)
  have hcard : Fintype.card (TubeIdx D) =
      (mC D + 1) * Fintype.card (JIdx (n D) (sliceCols D.shape)) := by
    show Fintype.card (Fin (mC D + 1) × JIdx (n D) (sliceCols D.shape)) = _
    rw [Fintype.card_prod, Fintype.card_fin]
  rw [hcard]; push_cast
  calc ((mC D : ℝ) + 1) * (Fintype.card (JIdx (n D) (sliceCols D.shape)) : ℝ)
      ≤ r ^ (n D ^ 2) * r ^ (n D ^ 2) := by
        refine mul_le_mul (by exact_mod_cast hm) hJ (by positivity) (by positivity)
    _ = r ^ (2 * n D ^ 2) := by rw [← pow_add]; ring_nf

variable {ρ' : ℝ} {b : SliceBase D γ} {hρ : 1 ≤ ρ'} {hρρ : ρ' ≤ ρ D}

/-- A bound `K` on the piece integrates to `K · vol(piece) · #TubeIdx`. -/
theorem lintegral_tubeMeasure_le (c : CellInputP (sliceShearK b hρ hρρ)) (p : PieceIdx c)
    (F : Coord (n D) × TubeIdx D → ENNReal) {K : ENNReal}
    (hF : ∀ θ : Coord (n D) × TubeIdx D, θ.1 ∈ c.pc p → F θ ≤ K) :
    ∫⁻ θ, F θ ∂(tubeMeasure c p) ≤ K * volume (c.pc p) * Fintype.card (TubeIdx D) := by
  have hmeas : MeasurableSet (c.pc p) := c.measurableSet_piece _ _
  have hae : ∀ᵐ θ ∂(tubeMeasure c p), F θ ≤ K := by
    rw [ae_iff]
    refine measure_mono_null (t := (c.pc p)ᶜ ×ˢ Set.univ) (fun θ hθ ↦ ?_) ?_
    · exact ⟨fun h ↦ hθ (hF θ h), trivial⟩
    · unfold tubeMeasure
      rw [Measure.prod_prod, Measure.restrict_apply' hmeas, Set.compl_inter_self,
        measure_empty, zero_mul]
  calc ∫⁻ θ, F θ ∂(tubeMeasure c p) ≤ ∫⁻ _θ, K ∂(tubeMeasure c p) := lintegral_mono_ae hae
    _ = K * volume (c.pc p) * Fintype.card (TubeIdx D) := by
        rw [lintegral_const]
        unfold tubeMeasure
        rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
          Measure.count_univ, mul_assoc]
        simp

/-- The `ofK` piece volume. -/
theorem volume_pc_ofK_le (hϱ : 1 ≤ D.shape.ϱ) (pp : PieceIdx (CellInputP.ofK b hρ hρρ hϱ)) :
    volume ((CellInputP.ofK b hρ hρρ hϱ).pc pp) ≤
      ENNReal.ofReal ((R1 D ^ (2 * n D) * T D γ) ^ n D) :=
  volume_pieceSet_le (sliceShearK b hρ hρρ) _ _

end New.Strip34.Cover
