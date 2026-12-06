module

public import Strip.New.Strip.Cover.SliceNorm

set_option autoImplicit false

/-! # Cover (part 5): Theorem 2.5, the `Y`-part of the own Levi ball (no vertex)

Theorem 2.5 (1)–(2), `Y`-coordinate, in the square-root-free form
`D 𝒴(z) = Y″` (equivalently `𝒴(z) = Q_w (V_wᴴ Y″)` with `Q_w = (DᴴD)^{−1/2}`, `V_w = D Q_w`).

At `γ = γ_Z`, for `u ∈ besselU`, `h ∈ besselH`, `β = 𝔉(u h γ z)`:
* `D := β Φ_E(z) = L_u Z_E` (`phiE_slice_eq`);
* **`D 𝒴(z) = Y″ := β N^⊥(z) − ν (β ζ(z)) e₀ᵀ`** (`levi_Y_eq`): no `1/ξ`, no vertex;
* **`‖Y″‖ ≤ 3ρ²`** on a slice point with `‖u h γ z‖ < ρ`, `ρ ≥ 1` (`norm_leviY_le`), and the export
  `exists_levi_Y` (for every slice point there are `u`, `h` with these properties).
-/

@[expose] public section

noncomputable section
open Matrix Fin Matrix.Norms.L2Operator

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar

variable {𝔰 : Shape}

/-- `e₀ᵀ = e_{k₀}ᵀ ∈ ℂ^{1 × κ}`. -/
def e0Row (𝔰 : Shape) : Matrix Unit 𝔰.κ ℂ := (inclMatrix ℂ fun _ : Unit => 𝔰.k₀)ᴴ

lemma norm_e0Row_le : ‖e0Row 𝔰‖ ≤ 1 := by
  rw [e0Row, l2_opNorm_conjTranspose]
  exact norm_inclMatrix_le_one fun _ _ _ => rfl

/-- `𝔉(γ) z_col = 𝔷̂` (the last column of `Z(γ)`). -/
lemma fRows_mul_zCol_apply (γ : 𝔰.G₁) (i : Fin (𝔰.ϱ + 1)) :
    (fRows γ * 𝔰.zCol) i () = realFrameGram γ i (last 𝔰.ϱ) := by
  rw [← fRows_mul_frameCols]
  simp [inclMatrix, Matrix.mul_apply, Matrix.one_apply, ← besselFrame_top]

/-- **Lemma 2.3 (1)** in matrix form: `𝔎̂ = ν 𝔷̂ e₀ᵀ`. -/
theorem fRows_gramSection_definite {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) :
    fRows (gramSection Z) * 𝔰.definiteCols =
      ((√(oneSubNormSqInvCorner Z) : ℝ) : ℂ) • (fRows (gramSection Z) * 𝔰.zCol * e0Row 𝔰) := by
  ext i j
  have hK : (fRows (gramSection Z) * 𝔰.definiteCols) i j = fRows (gramSection Z) i (𝔰.indexX₀ j) := by
    simp [inclMatrix, Matrix.mul_apply, Matrix.one_apply]
  have hz : (fRows (gramSection Z) * 𝔰.zCol * e0Row 𝔰) i j =
      (fRows (gramSection Z) * 𝔰.zCol) i () * (if j = 𝔰.k₀ then 1 else 0) := by
    simp [e0Row, inclMatrix, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  rw [hK, Matrix.smul_apply, hz, fRows_mul_zCol_apply, realFrameGram_gramSection hZ]
  split_ifs with h
  · subst h; rw [fRows_gramSection_xk₀ hZ]; simp
  · rw [fRows_gramSection_x_ne hZ h]; simp

/-- `Y″ = β N^⊥(z) − ν (β ζ(z)) e₀ᵀ`. -/
def leviY (Z : 𝔰.FrameMatrix) (β : Matrix (Fin (𝔰.ϱ + 1)) 𝔰.BesselIndex ℂ) (z : 𝔰.G₁) :
    Matrix (Fin (𝔰.ϱ + 1)) 𝔰.κ ℂ :=
  β * midPerp z - ((√(oneSubNormSqInvCorner Z) : ℝ) : ℂ) • (β * zeta z * e0Row 𝔰)

/-- `D = β Φ_E(z) = L_u Z_E`, and `β ζ(z) = L_u 𝔷̂`. -/
theorem phiE_slice_eq {u k : 𝔰.G₁} (hu : u ∈ besselU) (hk : k ∈ besselH) (γ z : 𝔰.G₁) :
    fRows (u * k * (γ * z)) * phiE z = ((frameMatrix u)ᴴ)⁻¹ * (fRows γ * 𝔰.isotropicCols) ∧
      fRows (u * k * (γ * z)) * zeta z = ((frameMatrix u)ᴴ)⁻¹ * (fRows γ * 𝔰.zCol) := by
  have hw := mul_frameCols_of_mem_besselU hu
  have hM : IsUnit (frameMatrix u).det := by rw [det_frameMatrix hu]; exact isUnit_one
  have h := hatY_slice_formulas hw hM γ z
  have hβ : fRows (u * k * (γ * z)) = fRows (u * γ * z) := by
    rw [fRows_besselU_mul_H hu hk, mul_assoc, fRows_mul_of_mul_frameCols hw hM]
  rw [hβ]; exact ⟨h.2.1.symm, h.2.2.symm⟩

/-- **Theorem 2.5 (1), `Y`-part** (xi): at `γ = γ_Z`, `D 𝒴(z) = Y″`. -/
theorem levi_Y_eq {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) {u k : 𝔰.G₁} (hu : u ∈ besselU)
    (hk : k ∈ besselH) (z : 𝔰.G₁) :
    fRows (u * k * (gramSection Z * z)) * phiE z * canonY z =
      leviY Z (fRows (u * k * (gramSection Z * z))) z := by
  set γ := gramSection Z
  set L := ((frameMatrix u)ᴴ)⁻¹
  have hw := mul_frameCols_of_mem_besselU hu
  have hM : IsUnit (frameMatrix u).det := by rw [det_frameMatrix hu]; exact isUnit_one
  have h := hatY_slice_formulas hw hM γ z
  have hβ : fRows (u * k * (γ * z)) = fRows (u * γ * z) := by
    rw [fRows_besselU_mul_H hu hk, mul_assoc, fRows_mul_of_mul_frameCols hw hM]
  obtain ⟨hΦ, hζ⟩ := phiE_slice_eq hu hk γ z
  rw [hΦ, leviY, hβ, ← h.1, hβ.symm, hζ, hatY, fRows_gramSection_definite hZ]
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  abel

/-- **Theorem 2.5 (2), `Y`-part**: `‖Y″‖ ≤ 3ρ²` when `‖β‖ ≤ ρ`, `|ζ(z)| ≤ ρ`, `ρ ≥ 1`. -/
theorem norm_leviY_le {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell)
    {β : Matrix (Fin (𝔰.ϱ + 1)) 𝔰.BesselIndex ℂ} {z : 𝔰.G₁} {ρ' : ℝ} (hρ : 1 ≤ ρ')
    (hβ : ‖β‖ ≤ ρ') (hζ : ‖zeta z‖ ≤ ρ') : ‖leviY Z β z‖ ≤ 3 * ρ' ^ 2 := by
  have hν0 := (oneSubNormSqInvCorner_pos hZ).le
  have hν1 : oneSubNormSqInvCorner Z ≤ 1 := by
    unfold oneSubNormSqInvCorner; nlinarith [norm_nonneg (invCorner Z)]
  have hν : ‖((√(oneSubNormSqInvCorner Z) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr hν1
  have hP : ‖midPerp z‖ ≤ √(1 + ρ' ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (midPerp z))]
    exact Real.sqrt_le_sqrt ((norm_midPerp_sq_le z).trans (by nlinarith [norm_nonneg (zeta z)]))
  have hs : √(1 + ρ' ^ 2) ≤ 2 * ρ' := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have h1 : ‖β * midPerp z‖ ≤ ρ' * (2 * ρ') :=
    (l2_opNorm_mul _ _).trans (mul_le_mul hβ (hP.trans hs) (norm_nonneg _) (by linarith))
  have h2 : ‖β * zeta z * e0Row 𝔰‖ ≤ ρ' * ρ' * 1 := by
    refine (l2_opNorm_mul _ _).trans (mul_le_mul ((l2_opNorm_mul _ _).trans
      (mul_le_mul hβ hζ (norm_nonneg _) (by linarith))) norm_e0Row_le (norm_nonneg _) (by positivity))
  rw [leviY]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul]
  have : ‖((√(oneSubNormSqInvCorner Z) : ℝ) : ℂ)‖ * ‖β * zeta z * e0Row 𝔰‖ ≤ 1 * (ρ' * ρ' * 1) :=
    mul_le_mul hν h2 (norm_nonneg _) zero_le_one
  nlinarith

/-- **Theorem 2.5, `Y`-part, export**: every slice point of `γ_Z` has `u ∈ besselU`, `h ∈ besselH`
with `β = 𝔉(u h γ_Z z)`, `‖β‖ < ρ`, `D 𝒴(z) = Y″` and `‖Y″‖ ≤ 3ρ²`, `D = β Φ_E(z) = L_u Z_E`. -/
theorem exists_levi_Y {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) {z : 𝔰.G₁} {ρ' : ℝ} (hρ : 1 ≤ ρ')
    (hz : z ∈ frameBox ρ') (hlen : besselLength (gramSection Z * z) ≤ ρ') :
    ∃ u : 𝔰.G₁, u ∈ besselU ∧ ∃ k : 𝔰.G₁, k ∈ besselH ∧
      ‖fRows (u * k * (gramSection Z * z))‖ < ρ' ∧
      fRows (u * k * (gramSection Z * z)) * phiE z =
        ((frameMatrix u)ᴴ)⁻¹ * (fRows (gramSection Z) * 𝔰.isotropicCols) ∧
      fRows (u * k * (gramSection Z * z)) * phiE z * canonY z =
        leviY Z (fRows (u * k * (gramSection Z * z))) z ∧
      ‖leviY Z (fRows (u * k * (gramSection Z * z))) z‖ ≤ 3 * ρ' ^ 2 := by
  obtain ⟨u, hu, k, hk, hlt⟩ := exists_besselU_mul_norm_lt hlen
  have hβ : ‖fRows (u * k * (gramSection Z * z))‖ < ρ' := lt_of_le_of_lt (norm_fRows_le _) (by simpa [mul_assoc] using hlt)
  have hζ : ‖zeta z‖ ≤ ρ' := by
    have h := (norm_zeta_sq_le z).trans (pow_le_pow_left₀ (norm_nonneg _) (hz 𝔰.top) 2)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).1 h
  exact ⟨u, hu, k, hk, hβ, (phiE_slice_eq hu hk _ z).1, levi_Y_eq hZ hu hk z,
    norm_leviY_le hZ hρ hβ.le hζ⟩

end New.Strip34.Cover
