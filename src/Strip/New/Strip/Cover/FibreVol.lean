module

public import Strip.New.Strip.Cover.SliceShape
public import Strip.New.Strip.Cover.LiftCell2

/-!
# Cover integration: the fibre volume of the own Levi ball, and the tube adapter

* **The fibre volume** (for `tubeMass_le_of_fibre`). By `unip_fibre_iff`, the `u(q)`-fibre
  through `y` of `α_{α⁻¹}(B_R)·centreSet` is
  `{q : ‖α(𝒴(y) + q.1)‖ ≤ R ∧ ‖α(𝒮(y) − skewM(𝒴(y) q.1ᴴ) − sk q.2)αᴴ‖ ≤ R²}`.
  The affine shear `fibreShear` (translation in `Y`, a `Y`-dependent translation in `S`) has unit
  Jacobian, and turns the fibre into `leviParams α⁻¹ ⁻¹' unipBall R`; Lemma 6.1's Jacobian
  `lintegral_leviParams` then gives
  `vol(fibre) = |det α⁻¹|^{2k+2ϱ} · vol(unipBall R)` (`lintegral_fibre_indicator`).
  Exports: `lintegral_besselHaar₀_fibre_le` (the `h_fibre` input), its eigenframe version
  `lintegral_besselHaar₀_fibre_le_levi` (tube `ℓ(β)·shape`, factor `|det β|^{2k+2ϱ}`), the fixer
  version `lintegral_fixerHaar_fibre_le`, and `tubeMass_le_of_levi_shape`.
* **The tube adapter**: `image2_ownLeviBall_mono` (a class frame `α₀` with `‖α₀α⁻¹‖ ≤ c` absorbs
  every own ball `α` at radius `cR`), and `tube_of_slice`, which turns
  `slice_mem_ownLeviBall_mul_centre` into the `RotClassLift.tube` field for the region
  `levelTube K β α₀ R = K ∩ ℓ(β)·(α₀-ball · centreSet)` in the eigenframe `ℓ(β)⁻¹ y`.
-/

@[expose] public section

open MeasureTheory ENNReal Matrix Fintype Matrix.Norms.L2Operator

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace Shape

variable {𝔰 : Shape}

/-! ### The shear -/

lemma continuous_skewM_mul (Y₀ : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ) :
    Continuous fun Y : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ => skewM (Y₀ * Yᴴ) := by
  have hc : Continuous fun Y : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ => Y₀ * Yᴴ :=
    continuous_const.matrix_mul (continuous_id (X := Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ)).matrix_conjTranspose
  simp only [skewM]
  exact (hc.sub hc.matrix_conjTranspose).const_smul (2⁻¹ : ℂ)

/-- The fibre shear `q ↦ (Y₀ + Y, T − skewCoords(S₀ − skewM(Y₀ Yᴴ)))`. -/
noncomputable def fibreShear (Y₀ : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ) (S₀ : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)
    (q : 𝔰.UnipotentParams) : 𝔰.UnipotentParams :=
  (Y₀ + q.1, q.2 - skewCoords (S₀ - skewM (Y₀ * q.1ᴴ)))

lemma skewOfReal_fibreShear {Y₀ : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ} {S₀ : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ}
    (hS₀ : S₀ᴴ = -S₀) (q : 𝔰.UnipotentParams) :
    skewOfReal (fibreShear Y₀ S₀ q).2 = -(S₀ - skewM (Y₀ * q.1ᴴ) - skewOfReal q.2) := by
  have hsk : (S₀ - skewM (Y₀ * q.1ᴴ))ᴴ = -(S₀ - skewM (Y₀ * q.1ᴴ)) := by
    rw [conjTranspose_sub, hS₀, skewM_conjTranspose]; abel
  change skewOfReal (q.2 - skewCoords (S₀ - skewM (Y₀ * q.1ᴴ))) = _
  rw [map_sub, skewOfReal_skewCoords hsk]
  abel

/-- **Unit Jacobian**: the shear preserves Lebesgue measure on the parameters. -/
theorem lintegral_fibreShear (Y₀ : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ) (S₀ : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)
    {G : 𝔰.UnipotentParams → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ q, G (fibreShear Y₀ S₀ q) = ∫⁻ q, G q := by
  have hg : Continuous fun Y : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ => skewCoords (S₀ - skewM (Y₀ * Yᴴ)) := by
    refine (skewCoords (n := Fin 𝔰.ϱ)).continuous_of_finiteDimensional.comp ?_
    exact continuous_const.sub (continuous_skewM_mul Y₀)
  have hψ : Measurable (fibreShear (𝔰 := 𝔰) Y₀ S₀) :=
    ((continuous_const.add continuous_fst).prodMk
      (continuous_snd.sub (hg.comp continuous_fst))).measurable
  change ∫⁻ q, G (fibreShear Y₀ S₀ q) ∂(volume.prod volume) = ∫⁻ q, G q ∂(volume.prod volume)
  rw [lintegral_prod (fun q => G (fibreShear Y₀ S₀ q)) (hG.comp hψ).aemeasurable,
    lintegral_prod G hG.aemeasurable]
  simp only [fibreShear]
  calc ∫⁻ Y, ∫⁻ T, G (Y₀ + Y, T - skewCoords (S₀ - skewM (Y₀ * Yᴴ)))
      = ∫⁻ Y, ∫⁻ T, G (Y₀ + Y, T) := by
        refine lintegral_congr fun Y => ?_
        exact lintegral_sub_right_eq_self (fun T => G (Y₀ + Y, T)) _
    _ = ∫⁻ Y, ∫⁻ T, G (Y, T) :=
        lintegral_add_left_eq_self (fun Y => ∫⁻ T, G (Y, T)) Y₀

/-! ### The fibre and its volume -/

/-! ### The tube adapter -/

end New.Strip34.Cover
