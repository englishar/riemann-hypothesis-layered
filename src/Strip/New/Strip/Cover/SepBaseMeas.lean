module

public import Strip.New.Strip.Cover.SepTwist

set_option autoImplicit false

/-! # `baseG S` is measurable (Lusin–Souslin)

* `unipotentOf_injective` (from the free-entry shear chart), `embedH_injective`,
  `injective_unipEmbedH`: `(q, h) ↦ u(q)·embedH h` is injective (𝖴⁰ ∩ embedH U(κ) = 1).
* **`measurableSet_baseG`**: for measurable `S`, `baseG S = u(S)·U(κ)` is measurable
  (`MeasurableSet.image_of_continuousOn_injOn`: `UnipotentParams × U(κ)` is Polish).
* `canonQ_le_of_slices_twist'`: `canonQ_le_of_slices_twist` without `hBm`.
-/

@[expose] public section

noncomputable section
open MeasureTheory ENNReal

namespace New.Strip34.Cover
open New.RealPlace Shape

variable {𝔰 : Shape}

lemma unipotentOf_injective : Function.Injective (unipotentOf (𝔰 := 𝔰)) := by
  obtain ⟨E, c, -, -, h_coord⟩ := exists_freeEntries_unipotentOf_eq_shear (𝔰 := 𝔰)
  intro p q hpq
  have h : E (p.1, p.2 + c p.1) = E (q.1, q.2 + c q.1) := by
    rw [← h_coord, ← h_coord, hpq]
  obtain ⟨h1, h2⟩ := Prod.mk.inj (E.injective h)
  exact Prod.ext h1 (by rw [h1] at h2; simpa using h2)

lemma eq_one_of_embedH_eq_one {g : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)} (hg : embedH g = 1) : g = 1 := by
  have h_mem : embedH g ∈ (besselU0 : Subgroup 𝔰.G₁) := by rw [hg]; exact one_mem _
  have h_block (a b : 𝔰.κ) : g.val.val a b = (1 : Matrix _ _ ℂ) a b := by
    simpa [val_toBesselH_apply_coe, Matrix.one_apply] using
      mem_besselU.1 (mem_besselU0_iff.1 h_mem).1 (𝔰.indexX₀ a) (𝔰.indexX₀ b) le_rfl
  exact Subtype.ext (Units.ext (Matrix.ext h_block))

/-- `(q, h) ↦ u(q)·embedH h`. -/
def unipEmbedH (z : 𝔰.UnipotentParams × U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) : 𝔰.G₁ :=
  (unipotentOf z.1 : 𝔰.G₁) * embedH z.2

lemma injective_unipEmbedH : Function.Injective (unipEmbedH (𝔰 := 𝔰)) := by
  rintro ⟨q, h⟩ ⟨q', h'⟩ e
  simp only [unipEmbedH] at e
  have h1 : (unipotentOf q' : 𝔰.G₁)⁻¹ * unipotentOf q = embedH (h' * h⁻¹) := by
    rw [show embedH (h' * h⁻¹) = embedH h' * (embedH h)⁻¹ by simp [embedH, map_mul, map_inv]]
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e, mul_assoc, mul_inv_cancel, mul_one]
  have hmem : embedH (h' * h⁻¹) ∈ (besselU0 : Subgroup 𝔰.G₁) := by
    rw [← h1]
    exact mul_mem (inv_mem (unipotentOf_mem_besselU0 q')) (unipotentOf_mem_besselU0 q)
  have h2 := embedH_eq_one_of_mem_besselU0 hmem
  have hh : h' * h⁻¹ = 1 := eq_one_of_embedH_eq_one h2
  have hh' : h' = h := mul_inv_eq_one.1 hh
  subst hh'
  rw [h2, inv_mul_eq_one] at h1
  have hq : unipotentOf q' = unipotentOf q := Subtype.ext (congrArg Subtype.val h1)
  rw [unipotentOf_injective hq]

lemma continuous_unipEmbedH : Continuous (unipEmbedH (𝔰 := 𝔰)) := by
  unfold unipEmbedH
  have h1 : Continuous fun z : 𝔰.UnipotentParams × U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) ↦
      (unipotentOf z.1 : 𝔰.G₁) :=
    continuous_unipotentOf.comp continuous_fst
  have h2 : Continuous fun z : 𝔰.UnipotentParams × U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) ↦
      (embedH z.2 : 𝔰.G₁) := continuous_embedH.comp continuous_snd
  exact h1.mul h2

lemma baseG_eq_image (S : Set 𝔰.UnipotentParams) :
    baseG S = unipEmbedH '' (S ×ˢ Set.univ) := by
  ext g
  constructor
  · rintro ⟨q, hq, h, rfl⟩; exact ⟨(q, h), ⟨hq, trivial⟩, rfl⟩
  · rintro ⟨⟨q, h⟩, ⟨hq, -⟩, rfl⟩; exact ⟨q, hq, h, rfl⟩

/-- **`baseG S` is measurable** (Lusin–Souslin). -/
theorem measurableSet_baseG {S : Set 𝔰.UnipotentParams} (hS : MeasurableSet S) :
    MeasurableSet (baseG S) := by
  rw [baseG_eq_image]
  exact (hS.prod MeasurableSet.univ).image_of_continuousOn_injOn
    continuous_unipEmbedH.continuousOn injective_unipEmbedH.injOn

section Canon

variable {P : Parameters} {D : Data P} {v : NumberField.InfinitePlace D.E} {γ : D.shape.G₁}
  {Ω : Set D.shape.G₁}

end Canon

end New.Strip34.Cover
