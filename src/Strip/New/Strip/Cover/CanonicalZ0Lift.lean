module

public import Strip.New.Strip.BallVolume
public import Strip.New.Strip.Cover.CanonicalZ0
public import Strip.New.Strip.Cover.G1Compact

set_option autoImplicit false

/-! # Lift inputs at the canonical base `canonZ0`

* **`norm_unipotentOf_le`**: `‖u(q)‖ ≤ 1 + 2a + b` (L² operator norm) from Frobenius bounds
  `‖q.1‖_F ≤ a`, `‖H(q)‖_F ≤ b`; generic in the base set (`norm_unipotentOf_le_of_base`), so it
  serves `baseBall` and the class-chart `chartBase`.
* **`norm_embedH_le_one`**: `embedH h` is unitary.
* **`hKn_canonZ0`**: `hKn` on `twistBase (kTw (canonZ0)) S` with `K = 1 + 2a + b`.
* The split itself (`split86_canonZ0`, on the class-chart base) is in `FinalLift.lean`.
-/

@[expose] public section

noncomputable section

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace Shape New.ShearHaar Matrix Matrix.Norms.L2Operator

variable {𝔰 : Shape}

local notation "𝕄" => Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ

lemma opNorm_le_sqrt_frobSq {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]
    (X : Matrix m l ℂ) : ‖X‖ ≤ √(frobSq X) :=
  New.BallVolume.opNorm_le_sqrt_sum X

lemma coe_unipotentOf_eq (q : 𝔰.UnipotentParams) :
    ((unipotentOf q : 𝔰.G₁) : 𝕄) =
      1 + 𝔰.isotropicCols * q.1 * 𝔰.definiteColsᴴ - 𝔰.definiteCols * q.1ᴴ * 𝔰.dualColsᴴ +
        𝔰.isotropicCols * unipotentH q * 𝔰.dualColsᴴ := by
  change (unipotentOf q).val.val = _
  simp only [val_unipotentOf_coe, unipotentH]

lemma norm_isotropicCols_le : ‖(𝔰.isotropicCols : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ) ℂ)‖ ≤ 1 :=
  norm_inclMatrix_le_one Sum.inl_injective

lemma norm_definiteCols_le : ‖(𝔰.definiteCols : Matrix 𝔰.BesselIndex 𝔰.κ ℂ)‖ ≤ 1 :=
  norm_inclMatrix_le_one (by intro a b h; simpa using h)

lemma norm_dualCols_le : ‖(𝔰.dualCols : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ) ℂ)‖ ≤ 1 := by
  have hi : Function.Injective (eStar : Fin 𝔰.ϱ → 𝔰.BesselIndex) := by
    intro a b h; simpa [eStar] using h
  exact norm_inclMatrix_le_one hi

lemma norm_triple_le {a b c d : Type} [Fintype a] [Fintype b] [Fintype c] [Fintype d]
    [DecidableEq a] [DecidableEq b] [DecidableEq c] [DecidableEq d]
    (X : Matrix a b ℂ) (Y : Matrix b c ℂ) (Z : Matrix c d ℂ) (hX : ‖X‖ ≤ 1) (hZ : ‖Z‖ ≤ 1) :
    ‖X * Y * Z‖ ≤ ‖Y‖ := by
  calc ‖X * Y * Z‖ ≤ ‖X * Y‖ * ‖Z‖ := l2_opNorm_mul _ _
    _ ≤ (‖X‖ * ‖Y‖) * 1 :=
        mul_le_mul (l2_opNorm_mul _ _) hZ (norm_nonneg _)
          (mul_nonneg (norm_nonneg X) (norm_nonneg Y))
    _ ≤ (1 * ‖Y‖) * 1 := by gcongr
    _ = ‖Y‖ := by ring

/-- **Mu**: `‖u(q)‖ ≤ 1 + 2‖q.1‖ + ‖H(q)‖` (L² operator norm). -/
theorem norm_unipotentOf_le' (q : 𝔰.UnipotentParams) :
    ‖((unipotentOf q : 𝔰.G₁) : 𝕄)‖ ≤ 1 + 2 * ‖q.1‖ + ‖unipotentH q‖ := by
  rw [coe_unipotentOf_eq]
  have h1 : ‖(1 : 𝕄)‖ ≤ 1 := l2_opNorm_one_le
  have h2 := norm_triple_le 𝔰.isotropicCols q.1 𝔰.definiteColsᴴ norm_isotropicCols_le
    (by rw [l2_opNorm_conjTranspose]; exact norm_definiteCols_le)
  have h3 := norm_triple_le 𝔰.definiteCols q.1ᴴ 𝔰.dualColsᴴ norm_definiteCols_le
    (by rw [l2_opNorm_conjTranspose]; exact norm_dualCols_le)
  rw [l2_opNorm_conjTranspose] at h3
  have h4 := norm_triple_le 𝔰.isotropicCols (unipotentH q) 𝔰.dualColsᴴ norm_isotropicCols_le
    (by rw [l2_opNorm_conjTranspose]; exact norm_dualCols_le)
  have hA := norm_add_le (1 + 𝔰.isotropicCols * q.1 * 𝔰.definiteColsᴴ -
      𝔰.definiteCols * q.1ᴴ * 𝔰.dualColsᴴ) (𝔰.isotropicCols * unipotentH q * 𝔰.dualColsᴴ)
  have hB := norm_sub_le (1 + 𝔰.isotropicCols * q.1 * 𝔰.definiteColsᴴ)
      (𝔰.definiteCols * q.1ᴴ * 𝔰.dualColsᴴ)
  have hC := norm_add_le (1 : 𝕄) (𝔰.isotropicCols * q.1 * 𝔰.definiteColsᴴ)
  linarith

/-- **Mu, Frobenius form**: `‖u(q)‖ ≤ 1 + 2a + b` from `‖q.1‖_F ≤ a`, `‖H(q)‖_F ≤ b`. -/
theorem norm_unipotentOf_le (q : 𝔰.UnipotentParams) {a b : ℝ}
    (ha : √(frobSq q.1) ≤ a) (hb : √(frobSq (unipotentH q)) ≤ b) :
    ‖((unipotentOf q : 𝔰.G₁) : 𝕄)‖ ≤ 1 + 2 * a + b := by
  have := norm_unipotentOf_le' q
  have := (opNorm_le_sqrt_frobSq q.1).trans ha
  have := (opNorm_le_sqrt_frobSq (unipotentH q)).trans hb
  linarith

/-- **Mu on a base set** with Frobenius bounds `a`, `b` (serves `baseBall` and `chartBase`). -/
theorem norm_unipotentOf_le_of_base {S : Set 𝔰.UnipotentParams} {a b : ℝ}
    (hS : ∀ q ∈ S, √(frobSq q.1) ≤ a ∧ √(frobSq (unipotentH q)) ≤ b) :
    ∀ q ∈ S, ‖((unipotentOf q : 𝔰.G₁) : 𝕄)‖ ≤ 1 + 2 * a + b :=
  fun q hq ↦ norm_unipotentOf_le q (hS q hq).1 (hS q hq).2

/-- `baseBall Rw RS` satisfies the Frobenius bounds with `a = Rw`, `b = RS`. -/
theorem baseBall_frob {Rw RS : ℝ} :
    ∀ q ∈ baseBall (𝔰 := 𝔰) Rw RS, √(frobSq q.1) ≤ Rw ∧ √(frobSq (unipotentH q)) ≤ RS := by
  intro q hq
  have h := baseBall_spec q hq
  have e1 : (@Norm.norm _ (Matrix.frobeniusNormedAddCommGroup).toNorm q.1) = √(frobSq q.1) :=
    frob_norm_eq q.1
  have e2 : (@Norm.norm _ (Matrix.frobeniusNormedAddCommGroup).toNorm (unipotentH q)) =
      √(frobSq (unipotentH q)) := frob_norm_eq _
  exact ⟨e1 ▸ h.1, e2 ▸ h.2⟩

/-- **Mh**: `‖embedH h‖ ≤ 1` (unitary). -/
theorem norm_embedH_le_one (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
    ‖((embedH h : 𝔰.G₁) : 𝕄)‖ ≤ 1 := by
  have e := norm_embedH_mul (u := (1 : 𝔰.G₁)) h
  simp only [mul_one] at e
  have e' : ‖((embedH h : 𝔰.G₁) : 𝕄)‖ = ‖((1 : 𝔰.G₁) : 𝕄)‖ := e
  rw [e']
  exact l2_opNorm_one_le

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁}

/-- **hKn at `canonZ0`**, generic base: `K = 1 + 2a + b` (`k₀ = kTw = 1`, `M_h = 1`). -/
theorem hKn_canonZ0 (B : SliceBase D γ) (hB : B.Z = realFrameGram γ)
    {S : Set D.shape.UnipotentParams} {a b : ℝ}
    (hS : ∀ q ∈ S, √(frobSq q.1) ≤ a ∧ √(frobSq (unipotentH q)) ≤ b) :
    ∀ ω ∈ twistBase (kTw (B.canonZ0 hB)) S,
      ‖((ω.2 : D.shape.G₁) : Matrix D.shape.BesselIndex D.shape.BesselIndex ℂ)‖ ≤
        1 + 2 * a + b := by
  intro ω hω
  have h := twistBase_norm_le (kTw (B.canonZ0 hB)) (norm_unipotentOf_le_of_base hS)
    norm_embedH_le_one ω hω
  have h1 : ‖((kTw (B.canonZ0 hB))⁻¹ : D.shape.G₁).val.val‖ ≤ 1 := by
    rw [kTw_canonZ0, inv_one]; exact l2_opNorm_one_le
  have hn : 0 ≤ 1 + 2 * a + b := by
    obtain ⟨q, hq, -⟩ := hω
    have := hS q hq
    have := Real.sqrt_nonneg (frobSq q.1)
    have := Real.sqrt_nonneg (frobSq (unipotentH q))
    linarith
  calc _ ≤ _ := h
    _ ≤ 1 * (1 + 2 * a + b) * 1 * 1 := by gcongr
    _ = _ := by ring

/-! ### A_norm, hA, hAρ at `canonZ0` (`t = fixerShift`) -/

section Tube

variable {v : NumberField.InfinitePlace D.E}

local notation "𝕄D" => Matrix D.shape.BesselIndex D.shape.BesselIndex ℂ

lemma isClosed_norm_le_G₁ (c : ℝ) : IsClosed {y : D.shape.G₁ | ‖((y : D.shape.G₁) : 𝕄D)‖ ≤ c} :=
  isClosed_le (continuous_norm.comp (Units.continuous_val.comp continuous_subtypeVal))
    continuous_const

/-- Every point of `tubeCap fixerShift 𝔅 Ω` has norm `≤ K·R_Ω`. -/
theorem norm_le_of_mem_tubeCap {𝔅 : Set D.shape.FixerFactors} {Ω : Set D.shape.G₁} {KB RΩ : ℝ}
    (hKn : ∀ ω ∈ 𝔅, ‖((ω.2 : D.shape.G₁) : 𝕄D)‖ ≤ KB) (hΩ : ∀ z ∈ Ω, ‖((z : D.shape.G₁) : 𝕄D)‖ ≤ RΩ) :
    ∀ y ∈ tubeCap D.shape.fixerShift 𝔅 Ω, ‖((y : D.shape.G₁) : 𝕄D)‖ ≤ KB * RΩ := by
  intro y hy
  refine closure_minimal ?_ (isClosed_norm_le_G₁ (D := D) (KB * RΩ)) hy
  rintro _ ⟨_, ⟨x, hx, rfl⟩, z, hz, rfl⟩
  show ‖(((D.shape.fixerShift x)⁻¹ * z : D.shape.G₁) : 𝕄D)‖ ≤ KB * RΩ
  simp only [Subgroup.coe_mul, Units.val_mul]
  have h1 : ‖(((D.shape.fixerShift x)⁻¹ : D.shape.G₁) : 𝕄D)‖ ≤ KB := by
    show ‖((D.shape.fixerShift x)⁻¹ : D.shape.G₁).val.val‖ ≤ KB
    have : IsHermitianInvolution (D.shape.middleGram (1 : ℂ)).splitGram :=
      New.RealPlace.isHermitianInvolution_J₁ (𝔰 := D.shape)
    rw [U.norm_inv]
    exact (norm_fixerShift x).trans_le (hKn x hx)
  refine (l2_opNorm_mul _ _).trans ?_
  exact mul_le_mul h1 (hΩ z hz) (norm_nonneg _) ((norm_nonneg _).trans h1)

/-- **A_norm at `canonZ0`**: `‖ℓ(U)⁻¹ y‖ ≤ 5·K·R_Ω` for unitary `U`. -/
theorem A_norm_canonZ0 {𝔅 : Set D.shape.FixerFactors} {Ω : Set D.shape.G₁} {KB RΩ : ℝ}
    (hKn : ∀ ω ∈ 𝔅, ‖((ω.2 : D.shape.G₁) : 𝕄D)‖ ≤ KB) (hΩ : ∀ z ∈ Ω, ‖((z : D.shape.G₁) : 𝕄D)‖ ≤ RΩ)
    {U₀ : GL (Fin D.shape.ϱ) ℂ} (hU : (U₀ : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)ᴴ * U₀ = 1) :
    ∀ y ∈ tubeCap D.shape.fixerShift 𝔅 Ω,
      ‖((leviElement U₀)⁻¹ * y : D.shape.G₁).val.val‖ ≤ 5 * (KB * RΩ) := by
  intro y hy
  simp only [Subgroup.coe_mul, Units.val_mul]
  exact (l2_opNorm_mul _ _).trans (mul_le_mul (norm_leviElement_inv_unitary_le hU)
    (norm_le_of_mem_tubeCap hKn hΩ y hy) (norm_nonneg _) (by norm_num))

/-- **hA at `canonZ0`**: tubeCap is closed and norm-bounded, hence compact. -/
theorem hA_canonZ0 {𝔅 : Set D.shape.FixerFactors} {Ω : Set D.shape.G₁} {KB RΩ : ℝ}
    (hKn : ∀ ω ∈ 𝔅, ‖((ω.2 : D.shape.G₁) : 𝕄D)‖ ≤ KB) (hΩ : ∀ z ∈ Ω, ‖((z : D.shape.G₁) : 𝕄D)‖ ≤ RΩ) :
    IsCompact (tubeCap D.shape.fixerShift 𝔅 Ω) := by
  exact isCompact_G₁_of_norm_le isClosed_closure (norm_le_of_mem_tubeCap hKn hΩ)

/-- **hAρ at `canonZ0`**: from the pointwise statement on `base⁻¹·Ω` (frameBox is closed). -/
theorem hAρ_canonZ0 {𝔅 : Set D.shape.FixerFactors} {Ω : Set D.shape.G₁} {r : ℝ}
    (h : ∀ x ∈ 𝔅, ∀ z ∈ Ω, (D.shape.fixerShift x)⁻¹ * z ∈ frameBox r) :
    tubeCap D.shape.fixerShift 𝔅 Ω ⊆ frameBox r := by
  refine closure_minimal ?_ (isClosed_frameBox r)
  rintro _ ⟨_, ⟨x, hx, rfl⟩, z, hz, rfl⟩
  exact h x hx z hz

end Tube

/-! ### `split_of_tubeCap` at `canonZ0`, then `ClassLiftK.ofCanonicalZ0` -/

section Split

variable {v : NumberField.InfinitePlace D.E}

local notation "𝕄D" => Matrix D.shape.BesselIndex D.shape.BesselIndex ℂ

lemma canonZ0_hB (B : SliceBase D γ) (hB : B.Z = realFrameGram γ) :
    (B.canonZ0 hB).Z = realFrameGram (gramSection (gsMat B.Z)) :=
  (realFrameGram_gramSection (gsMat_mem_openCell_of B.hZ)).symm

lemma canonZ0_shift_eq (B : SliceBase D γ) (hB : B.Z = realFrameGram γ)
    (x : D.shape.FixerFactors) :
    gramSection (gsMat B.Z) * D.shape.fixerShift x =
      1 * (gramSection (gsMat (B.canonZ0 hB).Z) * D.shape.fixerShift x) := by
  rw [SliceBase.canonZ0_Z, gsMat_gsMat, one_mul]

end Split

end New.Strip34.Cover
