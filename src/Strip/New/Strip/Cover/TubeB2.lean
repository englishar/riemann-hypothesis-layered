module

public import Strip.New.Strip.Cover.TubeB
public import Strip.New.Strip.Cover.HAsub
public import Strip.New.Strip.Cover.LiftSplitChart

set_option autoImplicit false

/-! # (MB) Theorem B, Lemma B2: `G̃ = Φ_Eᴴ Φ_E` on the fixer-saturated slice

* **`phiE_fixer_mul`**, **`phiGramInv_fixer_mul`**: `G̃` is Fix-invariant.
* **`det_gram_mul_le`**: `det((βΦ)ᴴ(βΦ)) ≤ ‖β‖^{2ϱ} det(ΦᴴΦ)`.
* **`det_phiE_gram_ge_of_sliceFix`** (B2): on `sliceFix γ ρ`,
  `det G̃ ≥ |det Z|² / ((ρ+1)⁴ (ρ+1)^{2ϱ})` (`exists_levi_det` at `k₀ f z`, `ρ' = ρ + 1`).
* **`det_one_add_phiGramInv_le_of_sliceFix`**: `det(1 + G̃⁻¹) ≤ (1+ρ²)^ϱ (ρ+1)⁴ (ρ+1)^{2ϱ}/|det Z|²`.
* **`det_one_add_phiGramInv_le_tubeCap`**: the same bound times `T` (via `detZ`) on `tubeCap`
  (Fix-invariance plus closedness).
-/

@[expose] public section

noncomputable section
open MeasureTheory Matrix Matrix.Norms.L2Operator
open scoped ComplexOrder MatrixOrder

namespace New.Strip34.Cover
open New.RealPlace New.BesselSystem Shape New.ShearHaar

section Fix

variable {𝔰 : Shape}

theorem phiE_fixer_mul {f : 𝔰.G₁} (hf : f ∈ besselFixer) (y : 𝔰.G₁) :
    phiE (f * y) = phiE y := by
  ext i a
  rw [phiE_apply, phiE_apply, frameVector_mul_of_mem_besselFixer hf]

/-- `det((βΦ)ᴴ(βΦ)) ≤ (‖β‖²)^ϱ · det(ΦᴴΦ)`. -/
theorem det_gram_mul_le {m l : Type} [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l]
    {ϱ : ℕ} (β : Matrix m l ℂ) (Φ : Matrix l (Fin ϱ) ℂ) :
    ((β * Φ)ᴴ * (β * Φ)).det.re ≤ (‖β‖ ^ 2) ^ ϱ * (Φᴴ * Φ).det.re := by
  have h1 := Matrix.le_iff.1 (conjTranspose_mul_self_le β)
  have h3 : (((‖β‖ ^ 2 : ℝ) : ℂ) • (Φᴴ * Φ) - (β * Φ)ᴴ * (β * Φ)).PosSemidef := by
    have := h1.conjTranspose_mul_mul_same Φ
    convert this using 1
    rw [conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
  have h2 : (β * Φ)ᴴ * (β * Φ) ≤ ((‖β‖ ^ 2 : ℝ) : ℂ) • (Φᴴ * Φ) := Matrix.le_iff.2 h3
  have hd := (Complex.le_def.1 (PosSemidef.det_le_det (posSemidef_conjTranspose_mul_self _) h2)).1
  rw [det_smul, Fintype.card_fin, ← Complex.ofReal_pow, Complex.re_ofReal_mul] at hd
  exact hd

end Fix

section B2

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁}

/-- **Lemma B2** (lower bound): on the fixer-saturated slice,
`|det Z|² ≤ (ρ+1)⁴ (ρ+1)^{2ϱ} det G̃(z)`. -/
theorem det_phiE_gram_ge_of_sliceFix (B : SliceBase D γ) {ρ : ℝ} (hρ : 1 ≤ ρ) {z : D.shape.G₁}
    (hz : z ∈ sliceFix γ ρ) :
    ‖B.Z.det‖ ^ 2 / ((ρ + 1) ^ 4 * ((ρ + 1) ^ 2) ^ D.shape.ϱ) ≤
      ((phiE z)ᴴ * phiE z).det.re := by
  obtain ⟨hbox, f, hf, hlen⟩ := hz
  have hfix : B.k₀ * f ∈ besselFixer := mul_mem B.hk₀ hf
  set z' := B.k₀ * f * z with hz'def
  have hz' : z' ∈ frameBox (ρ + 1) := by
    intro a
    rw [hz'def, frameVector_mul_of_mem_besselFixer hfix]
    linarith [hbox a]
  have hlen' : besselLength (gramSection B.Z * z') ≤ ρ + 1 := by
    have e : γ * (f * z) = B.s₀ * (gramSection B.Z * z') := by
      calc γ * (f * z) = (B.s₀ * gramSection B.Z * B.k₀) * (f * z) := by rw [← B.eq]
        _ = _ := by simp only [hz'def, mul_assoc]
    rw [e, besselLength_besselS_mul B.hs₀] at hlen
    exact hlen.le
  obtain ⟨u, -, k, -, hβ, -, -, hdet, -, -⟩ := exists_levi_det B.hZ (by linarith) hz' hlen'
  have hE : phiE z' = phiE z := by rw [hz'def, phiE_fixer_mul hfix]
  rw [hE] at hdet
  set β := fRows (u * k * (gramSection B.Z * z'))
  have hle := det_gram_mul_le β (phiE z)
  have hG0 : 0 ≤ ((phiE z)ᴴ * phiE z).det.re :=
    (Complex.nonneg_iff.1 (posSemidef_conjTranspose_mul_self _).det_nonneg).1
  have hβ2 : (‖β‖ ^ 2) ^ D.shape.ϱ ≤ ((ρ + 1) ^ 2) ^ D.shape.ϱ :=
    pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hβ.le 2) _
  have h1 := hdet.trans (hle.trans (mul_le_mul_of_nonneg_right hβ2 hG0))
  have hρ4 : 0 < (ρ + 1) ^ 4 := by positivity
  rw [div_le_iff₀ hρ4] at h1
  rw [div_le_iff₀ (by positivity)]
  calc ‖B.Z.det‖ ^ 2 ≤ ((ρ + 1) ^ 2) ^ D.shape.ϱ * ((phiE z)ᴴ * phiE z).det.re * (ρ + 1) ^ 4 := h1
    _ = _ := by ring

/-- **Lemma B2** (upper bound): on the fixer-saturated slice,
`det(1 + G̃⁻¹) ≤ (1+ρ²)^ϱ (ρ+1)⁴ (ρ+1)^{2ϱ} / |det Z|²`. -/
theorem det_one_add_phiGramInv_le_of_sliceFix (B : SliceBase D γ) {ρ : ℝ} (hρ : 1 ≤ ρ)
    {z : D.shape.G₁} (hz : z ∈ sliceFix γ ρ) :
    (1 + phiGramInv z).det.re ≤
      (1 + ρ ^ 2) ^ D.shape.ϱ * ((ρ + 1) ^ 4 * ((ρ + 1) ^ 2) ^ D.shape.ϱ) / ‖B.Z.det‖ ^ 2 := by
  have ha := det_phiE_gram_ge_of_sliceFix B hρ hz
  set G := (phiE z)ᴴ * phiE z
  have hPsd : G.PosSemidef := posSemidef_conjTranspose_mul_self _
  have hZd : B.Z.det ≠ 0 := det_ne_zero_of_mem_openCell B.hZ
  have hd2 : 0 < ‖B.Z.det‖ ^ 2 := by positivity
  have hc : 0 < (ρ + 1) ^ 4 * ((ρ + 1) ^ 2) ^ D.shape.ϱ := by positivity
  have hdP : 0 < G.det.re := lt_of_lt_of_le (div_pos hd2 hc) ha
  -- `det(1 + G) ≤ (1 + ρ²)^ϱ`
  have hb : (1 + G).det.re ≤ (1 + ρ ^ 2) ^ D.shape.ϱ := by
    refine (det_one_add_le_amgm hPsd).trans (pow_le_pow_left₀ ?_ ?_ _)
    · have h0 : 0 ≤ G.trace.re := (Complex.nonneg_iff.1 hPsd.trace_nonneg).1
      positivity
    · rw [trace_conjTranspose_mul_self_re, frob2_phiE]
      have hs : ∑ a : Fin D.shape.ϱ, ‖frameVector z (Fin.castSucc a)‖ ^ 2 ≤ D.shape.ϱ * ρ ^ 2 := by
        calc _ ≤ ∑ _a : Fin D.shape.ϱ, ρ ^ 2 :=
              Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hz.1 _) 2
          _ = _ := by simp
      have : (∑ a : Fin D.shape.ϱ, ‖frameVector z (Fin.castSucc a)‖ ^ 2) / D.shape.ϱ ≤ ρ ^ 2 := by
        rcases eq_or_lt_of_le (Nat.cast_nonneg D.shape.ϱ : (0 : ℝ) ≤ D.shape.ϱ) with h0 | hϱ'
        · rw [← h0, div_zero]; positivity
        · rw [div_le_iff₀ hϱ']; linarith
      linarith
  have hPne : G.det ≠ 0 := fun h => by simp [h] at hdP
  have e : 1 + phiGramInv z = G⁻¹ * (1 + G) := by
    rw [Matrix.mul_add, Matrix.mul_one,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hPne), add_comm]
    rfl
  have hPreal : G.det = (G.det.re : ℂ) :=
    Complex.ext rfl (by simpa using (Complex.nonneg_iff.1 hPsd.det_nonneg).2.symm)
  rw [e, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hPreal,
    ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  have h2 : (G.det.re)⁻¹ ≤ ((ρ + 1) ^ 4 * ((ρ + 1) ^ 2) ^ D.shape.ϱ) / ‖B.Z.det‖ ^ 2 := by
    rw [inv_le_comm₀ hdP (by positivity), inv_div]; exact ha
  have h3 : 0 ≤ (1 + G).det.re :=
    (Complex.nonneg_iff.1 (Matrix.PosSemidef.one.add hPsd).det_nonneg).1
  calc (G.det.re)⁻¹ * (1 + G).det.re ≤
        ((ρ + 1) ^ 4 * ((ρ + 1) ^ 2) ^ D.shape.ϱ) / ‖B.Z.det‖ ^ 2 * (1 + ρ ^ 2) ^ D.shape.ϱ :=
        mul_le_mul h2 hb h3 (by positivity)
    _ = _ := by ring

/-- The `T`-form constant of B2: `κ′ := T (1+ρ²)^ϱ (ρ+1)⁴ (ρ+1)^{2ϱ}`. -/
def b2Const (D : Data P) (γ : D.shape.G₁) (ρ : ℝ) : ℝ :=
  T D γ * ((1 + ρ ^ 2) ^ D.shape.ϱ * ((ρ + 1) ^ 4 * ((ρ + 1) ^ 2) ^ D.shape.ϱ))

theorem det_one_add_phiGramInv_le_b2Const (B : SliceBase D γ) {ρ : ℝ} (hρ : 1 ≤ ρ)
    {z : D.shape.G₁} (hz : z ∈ sliceFix γ ρ) :
    (1 + phiGramInv z).det.re ≤ b2Const D γ ρ := by
  refine (det_one_add_phiGramInv_le_of_sliceFix B hρ hz).trans ?_
  have hZd : B.Z.det ≠ 0 := det_ne_zero_of_mem_openCell B.hZ
  have hT : (‖B.Z.det‖ ^ 2)⁻¹ ≤ T D γ := by
    have := B.detZ; rwa [inv_pow] at this
  rw [div_eq_mul_inv, b2Const, mul_comm (T D γ)]
  exact mul_le_mul_of_nonneg_left hT (by positivity)

lemma continuous_det_one_add_phiGramInv :
    Continuous fun z : D.shape.G₁ => (1 + phiGramInv z).det.re :=
  Complex.continuous_re.comp (continuous_const.add continuous_phiGramInv).matrix_det

/-- **B2 on the tube**: `det(1 + G̃⁻¹) ≤ b2Const` on `tubeCap t 𝔅 Ω` when `Ω ⊆ sliceFix γ ρ` and
the base lies in the fixer. -/
theorem det_one_add_phiGramInv_le_tubeCap (B : SliceBase D γ) {ρ : ℝ} (hρ : 1 ≤ ρ)
    {X : Type*} [MeasurableSpace X] (t : X → D.shape.G₁) (t_mem : ∀ x, t x ∈ besselFixer)
    (𝔅 : Set X) {Ω : Set D.shape.G₁} (hΩ : Ω ⊆ sliceFix γ ρ) :
    ∀ y ∈ tubeCap t 𝔅 Ω, (1 + phiGramInv y).det.re ≤ b2Const D γ ρ := by
  have hcl : IsClosed {y : D.shape.G₁ | (1 + phiGramInv y).det.re ≤ b2Const D γ ρ} :=
    isClosed_le continuous_det_one_add_phiGramInv continuous_const
  intro y hy
  refine (closure_minimal ?_ hcl) hy
  rintro _ ⟨_, ⟨x, -, rfl⟩, z, hz, rfl⟩
  have hz' := hΩ hz
  have hm : (t x)⁻¹ * z ∈ sliceFix γ ρ :=
    (sliceFix_fixer_mul γ ρ (inv_mem (t_mem x))).2 hz'
  exact det_one_add_phiGramInv_le_b2Const B hρ hm

end B2

end New.Strip34.Cover
