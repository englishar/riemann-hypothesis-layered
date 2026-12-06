module

public import Strip.New.Strip.Cover.CanonicalBase
public import Strip.New.Strip.Cover.GsNormBounds
public import Strip.New.Strip.Cover.CellCount

set_option autoImplicit false

/-! # The canonical base at `Z₀ = gsMat Z`

`ClassLiftK.transport` asks `realFrameGram γc = realFrameGram γ`, which fails for
`γc = gramSection (gsMat Z)` (its Gram is `Z₀ ≠ Z`). All bounds in `ClassLiftK` see `γ` only through
`gramDiscReal (realFrameGram γ)`, and `𝗀(Z₀) = 𝗀(Z)`, so we transport under that weaker hypothesis.

* **`ClassLiftK.transportDisc`**: transport assuming only equal `gramDiscReal`.
* **`SliceBase.eq_gsMat`**: `γ = (s₀ gsS'⁻¹)·γ_{Z₀}·(gsK'⁻¹ k₀)`.
* **`ClassLiftK.ofCanonicalZ0`**: a lift at `γ_{Z₀}` for `(k⁻¹ * ·)⁻¹' Ω` gives one at `γ`.
-/

@[expose] public section

noncomputable section

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace

variable {P : Parameters} {D : Data P} {v : NumberField.InfinitePlace D.E} {γ : D.shape.G₁}

lemma T_congr_disc {γ γ' : D.shape.G₁}
    (h : gramDiscReal (realFrameGram γ') = gramDiscReal (realFrameGram γ)) : T D γ' = T D γ := by
  unfold T; rw [h]

/-- **Transport under equal discriminants**. -/
def ClassLiftK.transportDisc {γc : D.shape.G₁}
    (hγ : gramDiscReal (realFrameGram γc) = gramDiscReal (realFrameGram γ))
    {s₀ k₀ : D.shape.G₁} (hs₀ : s₀ ∈ besselS) (hk₀ : k₀ ∈ besselFixer) (heq : γ = s₀ * γc * k₀)
    {Ω Ω' : Set D.shape.G₁} (hΩ : ∀ z, z ∈ Ω ↔ k₀ * z ∈ Ω') (L : ClassLiftK D v γc Ω') :
    ClassLiftK D v γ Ω where
  Z := L.Z
  s := s₀ * L.s
  s_mem := Subgroup.mul_mem _ hs₀ L.s_mem
  t x := k₀⁻¹ * L.t x
  t_meas := measurable_const.mul L.t_meas
  t_mem x := Subgroup.mul_mem _ (Subgroup.inv_mem _ hk₀) (L.t_mem x)
  shift_eq x := by
    rw [heq, mul_assoc s₀, mul_assoc s₀, mul_assoc, mul_inv_cancel_left, L.shift_eq x]
    group
  c := L.c
  𝔅 := L.𝔅
  measurableSet_𝔅 := L.measurableSet_𝔅
  𝔅_ne_zero := L.𝔅_ne_zero
  𝔅_ne_top := L.𝔅_ne_top
  A := L.A
  isCompact_A := L.isCompact_A
  R_A := L.R_A
  one_le_R_A := L.one_le_R_A
  R_A_le := by have := L.R_A_le; unfold Rmax at this ⊢; rwa [T_congr_disc hγ] at this
  Kc := L.Kc
  hbound := L.hbound
  tube := by
    filter_upwards [L.tube] with x hx z hz
    exact hx z (by simpa [mul_assoc] using (hΩ _).1 hz)
  mass_le B Bmax hB 𝔇 := by
    have := L.mass_le B Bmax hB 𝔇
    unfold TubeMassBound openCellFactor LiftBound at this ⊢
    rwa [T_congr_disc hγ, hγ] at this

lemma SliceBase.gramDisc_Z0 (B : SliceBase D γ) (hB : B.Z = realFrameGram γ) :
    gramDiscReal (realFrameGram (gramSection (gsMat B.Z))) = gramDiscReal (realFrameGram γ) := by
  rw [realFrameGram_gramSection (gsMat_mem_openCell_of B.hZ), hB]
  exact gramDiscReal_gsMat (hB ▸ B.hZ)

/-- The outer factors: `s = s₀·gsS'⁻¹ ∈ besselS`, `k = gsK'⁻¹·k₀ ∈ besselFixer`. -/
lemma SliceBase.eq_gsMat (B : SliceBase D γ) :
    γ = (B.s₀ * (gsS' B.Z)⁻¹) * gramSection (gsMat B.Z) * ((gsK' B.Z)⁻¹ * B.k₀) := by
  rw [gramSection_gsMat_eq_explicit]; conv_lhs => rw [B.eq]
  group

section Norms

open Matrix Matrix.Norms.L2Operator

end Norms

/-! ### At `Z₀ = gsMat Z` the Gram–Schmidt shift is trivial: `gsK' Z₀ = 1`, `kTw = 1` -/

section Idem

open New.ShearHaar InnerProductSpace Matrix

variable {𝔰 : Shape}

lemma rowVec_gsMat (Z : 𝔰.FrameMatrix) : rowVec (gsMat Z) = gramSchmidt ℂ (rowVec Z) := by
  funext a; rfl

lemma gsRow_gsMat (Z : 𝔰.FrameMatrix) : gsRow (gsMat Z) = gsRow Z := by
  funext a
  simp only [gsRow, rowVec_gsMat]
  rw [gramSchmidt_of_orthogonal ℂ (gramSchmidt_pairwise_orthogonal ℂ (rowVec Z))]

lemma gsMat_gsMat (Z : 𝔰.FrameMatrix) : gsMat (gsMat Z) = gsMat Z := by
  ext a j
  show (gsRow (gsMat Z) a).ofLp j = (gsRow Z a).ofLp j
  rw [gsRow_gsMat]

lemma gsL_gsMat {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) : gsL (gsMat Z) = 1 := by
  have hG := isUnit_det_gsMat (Matrix.isUnit_iff_isUnit_det _ |>.1
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (mem_openCell.1 hZ).1)))
  have h := eq_gsL_mul_gsMat (gsMat Z)
  rw [gsMat_gsMat] at h
  calc gsL (gsMat Z) = gsL (gsMat Z) * gsMat Z * (gsMat Z)⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hG, Matrix.mul_one]
    _ = 1 := by rw [← h, Matrix.mul_nonsing_inv _ hG]

lemma gsRowVec_zero : gsRowVec (𝔰 := 𝔰) 0 = 0 := by
  funext i; unfold gsRowVec; split <;> simp

lemma gsRowU_zero (a : Fin 𝔰.ϱ) : gsRowU a (0 : Fin (𝔰.ϱ + 1) → ℂ) = 1 := by
  apply Subtype.ext; apply Units.ext
  simp [gsRowU, gsRowVec_zero, New.Floors.TraceOne.heisenbergElem, eichlerMap]
  simp [← Pi.zero_def]

lemma gsUAux_one (k : ℕ) : gsUAux (1 : 𝔰.FrameMatrix) k = 1 := by
  suffices ∀ m k, 𝔰.ϱ - k ≤ m → gsUAux (1 : 𝔰.FrameMatrix) k = 1 from this _ k le_rfl
  intro m
  induction m with
  | zero => intro k hk; exact gsUAux_of_le _ (by omega)
  | succ m ih =>
    intro k hk
    by_cases h : k < 𝔰.ϱ
    · rw [gsUAux_of_lt _ h, ih (k + 1) (by omega)]
      have hr : (1 : 𝔰.FrameMatrix) (Fin.castSucc ⟨k, h⟩) - Pi.single (Fin.castSucc ⟨k, h⟩) 1 = 0 := by
        funext j; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
      rw [hr, gsRowU_zero, one_mul]
    · exact gsUAux_of_le _ (by omega)

lemma gsU_gsMat {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) : gsU (gsMat Z) = 1 := by
  rw [gsU, gsL_gsMat hZ, conjTranspose_one, gsUAux_one]

lemma gsW_gsMat {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) : gsW (gsMat Z) = 1 := by
  apply Subtype.ext; apply Units.ext
  rw [coe_gsW (gsMat_mem_openCell_of hZ)]
  simp [wMat, gsP₁, gsP₂, gsU_gsMat hZ, gsMat_gsMat]

/-- **`gsK' Z₀ = 1`** at `Z₀ = gsMat Z`. -/
theorem gsK'_gsMat {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) : gsK' (gsMat Z) = 1 := by
  simp [gsK', gsU_gsMat hZ, gsW_gsMat hZ, gsMat_gsMat]

end Idem

/-- **The canonical base at `γ_c = gramSection (gsMat B.Z)`**: `Z := Z₀`, `s₀ = k₀ = 1`. -/
def SliceBase.canonZ0 (B : SliceBase D γ) (hB : B.Z = realFrameGram γ) :
    SliceBase D (gramSection (gsMat B.Z)) where
  Z := gsMat B.Z
  hZ := gsMat_mem_openCell_of B.hZ
  s₀ := 1
  k₀ := 1
  hs₀ := Subgroup.one_mem _
  hk₀ := Subgroup.one_mem _
  eq := by simp
  detZ := by rw [det_gsMat', T_congr_disc (B.gramDisc_Z0 hB)]; exact B.detZ
  one_le_T := by rw [T_congr_disc (B.gramDisc_Z0 hB)]; exact B.one_le_T

@[simp] lemma SliceBase.canonZ0_Z (B : SliceBase D γ) (hB) : (B.canonZ0 hB).Z = gsMat B.Z := rfl
@[simp] lemma SliceBase.canonZ0_k₀ (B : SliceBase D γ) (hB) : (B.canonZ0 hB).k₀ = 1 := rfl

/-- **`gsK = 1` at the `Z₀` canonical base.** -/
theorem gsK_canonZ0 (B : SliceBase D γ) (hB) : gsK (B.canonZ0 hB) = 1 :=
  gsK'_gsMat B.hZ

/-- **`kTw = k₀ = 1` at the `Z₀` canonical base.** -/
theorem kTw_canonZ0 (B : SliceBase D γ) (hB) : kTw (B.canonZ0 hB) = 1 := by
  simp [kTw, gsK_canonZ0]

lemma baseA_gsMat (Z : D.shape.FrameMatrix) : baseA (gsMat Z) = baseA Z := by
  funext a; simp only [baseA, New.ShearHaar.rowGS, gsRow_gsMat]

/-- **`hent` at the `Z₀` canonical base** (same row lengths). -/
theorem hent_canonZ0 (B : SliceBase D γ) (hB : B.Z = realFrameGram γ)
    (hent : ∀ a : Fin (D.shape.ϱ + 1), baseA B.Z a ≤ √(n D : ℝ) * ρ D ^ 2) :
    ∀ a : Fin (D.shape.ϱ + 1), baseA (B.canonZ0 hB).Z a ≤ √(n D : ℝ) * ρ D ^ 2 := by
  intro a; rw [SliceBase.canonZ0_Z, baseA_gsMat]; exact hent a

end New.Strip34.Cover
