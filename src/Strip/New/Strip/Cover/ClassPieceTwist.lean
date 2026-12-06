module

public import Strip.New.Strip.Cover.ClassPieceBase
public import Strip.New.Strip.Cover.LiftBaseVol
public import Strip.New.Strip.Cover.SepTwist

set_option autoImplicit false

/-! # Lift item 1: the four facts of the twisted base `𝔅 = twistBase k₀ S` (compact `S`)

For `k₀ ∈ besselFixer` and a compact parameter set `S` (e.g. a closed ball):

* **`measurableSet_twistBase`**: `twistBase k₀ S` is the preimage of the compact (so closed) set
  `u(S)·U(κ)` under `x ↦ k₀·(fixerShift x)⁻¹`;
* **`fixerMeasure_twistBase_ne_top`**: by left invariance (`fixerMeasure_twist`, a copy of the
  budget agent's `fixerMeasure_twist`), `μ_c(twistBase k₀ S) = μ_c{x : v_x h_x ∈ u(S)U(κ)}`, and
  `u(S)U(κ) ∩ (U⁰·h)` forces `v_x = u(q)` (`embedH_eq_one_of_mem_besselU0`), so the set lies in
  `U(κ) × u(S)` with `u(S)` compact;
* **`fixerMeasure_twistBase_ne_zero`**: `μ_c ≥ C_c·vol U(κ)·vol S > 0` for `c > 0`, `vol S ≠ 0`;
* **`exists_twistBase_norm_le`**: `‖v_x‖ ≤ K` on `twistBase k₀ S`
  (`v_x = k₀⁻¹u(q)·embedH(h)·embedH(h_x)⁻¹`, `S` and `U(κ)` compact).

`RotCellPre.ofClassPieceS` packages `ofClassPiece` with these.
-/

@[expose] public section

noncomputable section
open MeasureTheory ENNReal Matrix Matrix.Norms.L2Operator

namespace New.Strip34.Cover
open New.RealPlace New.BesselSystem Shape

variable {𝔰 : Shape}

lemma fixerShift_inv_eq (x : 𝔰.FixerFactors) :
    (𝔰.fixerShift x)⁻¹ = (x.2 : 𝔰.G₁) * embedH x.1 := by
  simp only [Shape.fixerShift, inv_inv]

lemma baseG_eq_image_mul (S : Set 𝔰.UnipotentParams) :
    baseG S = (fun p : 𝔰.UnipotentParams × U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) ↦
      (unipotentOf p.1 : 𝔰.G₁) * embedH p.2) '' (S ×ˢ Set.univ) := by
  ext g; constructor
  · rintro ⟨q, hq, h, rfl⟩; exact ⟨(q, h), ⟨hq, Set.mem_univ _⟩, rfl⟩
  · rintro ⟨⟨q, h⟩, ⟨hq, -⟩, rfl⟩; exact ⟨q, hq, h, rfl⟩

lemma isCompact_baseG {S : Set 𝔰.UnipotentParams} (hS : IsCompact S) :
    IsCompact (baseG S) := by
  rw [baseG_eq_image_mul]
  exact (hS.prod isCompact_univ).image
    ((continuous_unipotentOf.comp continuous_fst).mul (continuous_embedH.comp continuous_snd))

/-- **Measurability of the twisted base.** -/
theorem measurableSet_twistBase (k₀ : 𝔰.G₁) {S : Set 𝔰.UnipotentParams} (hS : IsCompact S) :
    MeasurableSet (twistBase k₀ S) := by
  rw [twistBase_eq]
  exact (by fun_prop : Measurable fun x : 𝔰.FixerFactors ↦ k₀ * (𝔰.fixerShift x)⁻¹)
    (isCompact_baseG hS).isClosed.measurableSet

/-- **`μ_c(twistBase k₀ S) ≥ C_c·vol U(κ)·vol S`** (`fixerMeasure_ge_of_twistBase`). -/
theorem fixerMeasure_twistBase_ge (c : ℝ) {k₀ : 𝔰.G₁} (hk₀ : k₀ ∈ besselFixer)
    {S : Set 𝔰.UnipotentParams} (hS : IsCompact S) :
    ENNReal.ofReal (𝔰.openCellConst * c ^ (𝔰.k - 1)) *
        ((volume : Measure (U (1 : Matrix 𝔰.κ 𝔰.κ ℂ))) Set.univ * volume S) ≤
      𝔰.fixerMeasure c (twistBase k₀ S) :=
  fixerMeasure_ge_of_twistBase c hk₀ (isCompact_baseG hS).isClosed.measurableSet

/-- **`μ_c(twistBase k₀ S) ≠ 0`** for `c > 0` and `vol S ≠ 0`. -/
theorem fixerMeasure_twistBase_ne_zero {c : ℝ} (hc : 0 < c) {k₀ : 𝔰.G₁} (hk₀ : k₀ ∈ besselFixer)
    {S : Set 𝔰.UnipotentParams} (hS : IsCompact S) (hS0 : volume S ≠ 0) :
    𝔰.fixerMeasure c (twistBase k₀ S) ≠ 0 := by
  have h := fixerMeasure_twistBase_ge c hk₀ hS
  have h1 : ENNReal.ofReal (𝔰.openCellConst * c ^ (𝔰.k - 1)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact mul_pos 𝔰.openCellConst_pos (pow_pos hc _)
  have h2 : (volume : Measure (U (1 : Matrix 𝔰.κ 𝔰.κ ℂ))) Set.univ ≠ 0 := fun h ↦
    NeZero.ne (volume : Measure (U (1 : Matrix 𝔰.κ 𝔰.κ ℂ))) (Measure.measure_univ_eq_zero.1 h)
  intro h0
  rw [h0, nonpos_iff_eq_zero, mul_eq_zero, mul_eq_zero] at h
  rcases h with h | h | h
  · exact h1 h
  · exact h2 h
  · exact hS0 h

/-- **`μ_c(twistBase k₀ S) ≠ ⊤`** for compact `S`. -/
theorem fixerMeasure_twistBase_ne_top (c : ℝ) {k₀ : 𝔰.G₁} (hk₀ : k₀ ∈ besselFixer)
    {S : Set 𝔰.UnipotentParams} (hS : IsCompact S) :
    𝔰.fixerMeasure c (twistBase k₀ S) ≠ ⊤ := by
  rw [twistBase_eq, fixerMeasure_twist c hk₀ (isCompact_baseG hS).isClosed.measurableSet]
  set f : 𝔰.UnipotentParams → (𝔰.middleGram (1 : ℂ)).besselU0 :=
    fun q ↦ ⟨unipotentOf q, unipotentOf_mem_besselU0 q⟩ with hf
  have hfc : Continuous f := continuous_unipotentOf.subtype_mk _
  have hsub : {x : 𝔰.FixerFactors | (𝔰.fixerShift x)⁻¹ ∈ baseG S} ⊆
      (Set.univ : Set (U (1 : Matrix 𝔰.κ 𝔰.κ ℂ))) ×ˢ (f '' S) := by
    rintro ⟨hx, vx⟩ hmem
    obtain ⟨q, hq, h, he⟩ := hmem
    rw [fixerShift_inv_eq] at he
    refine ⟨Set.mem_univ _, q, hq, ?_⟩
    -- `u(q)⁻¹ v = embedH (h · hx⁻¹) ∈ 𝖴⁰`, so it is `1`.
    have h1 : (unipotentOf q : 𝔰.G₁)⁻¹ * (vx : 𝔰.G₁) = embedH (h * hx⁻¹) := by
      calc (unipotentOf q : 𝔰.G₁)⁻¹ * (vx : 𝔰.G₁)
          = (unipotentOf q : 𝔰.G₁)⁻¹ * ((vx : 𝔰.G₁) * embedH hx) * (embedH hx)⁻¹ := by group
        _ = (unipotentOf q : 𝔰.G₁)⁻¹ * ((unipotentOf q : 𝔰.G₁) * embedH h) * (embedH hx)⁻¹ := by
            rw [he]
        _ = embedH h * (embedH hx)⁻¹ := by group
        _ = embedH (h * hx⁻¹) := by simp only [embedH, map_mul, map_inv]
    have hmemU : embedH (h * hx⁻¹) ∈ besselU0 := by
      rw [← h1]; exact mul_mem (inv_mem (unipotentOf_mem_besselU0 q)) vx.2
    have h2 := embedH_eq_one_of_mem_besselU0 hmemU
    apply Subtype.ext
    show unipotentOf q = (vx : 𝔰.G₁)
    rw [h2] at h1
    exact (inv_mul_eq_one.1 h1)
  refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
  rw [Shape.fixerMeasure, smul_apply, smul_eq_mul, Measure.prod_prod]
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (measure_ne_top _ _) ?_)
  exact ((hS.image hfc).measure_lt_top).ne

end New.Strip34.Cover
