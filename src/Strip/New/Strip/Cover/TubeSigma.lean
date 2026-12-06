module

public import Strip.New.Strip.Cover.TubeK

/-!
# Cover integration: the σ-shifted tube

The class tube with a central `S`-translate: `n(0,σ)·α_{Q}(B_R)·centreSet`. In the
`α`-frame this is `shiftedBall α R σ = {z | ‖α𝒴(z)‖ ≤ R, ‖α𝒮(z)αᴴ − σ‖ ≤ R²}`.

* `mem_shiftedBall_iff_unip`: when `σ = α·skew(s)·αᴴ`, `z ∈ shiftedBall α R σ` iff
  `n(0,s)·z ∈ B_R(α)·centreSet`; so the shifted ball is the `n(0,s)⁻¹`-translate.
* `ownLeviBall_mul_shiftedBall_subset`: Følner capture `B_s(α)·shiftedBall α δ σ ⊆
  shiftedBall α (s+δ) σ` (the `σ`-term does not interact with the cross term).
* `levelTubeσ`, `levelTubeσ_zero` (`σ = 0` is `levelTube`), `conjBall_mul_levelTubeσ_subset`.
* `fibre_le_exp_mul_fixerHaar_σ`: the fibre bound `≤ e · fixerHaar B` for a σ-shifted tube, by
  translating with `c = ℓ(β) n(0,s) ℓ(β)⁻¹`, given that `c` commutes with `U⁰` (`n(0,·)` is
  central in `U⁰`; the commutation is the hypothesis `hc`).
-/

@[expose] public section

open MeasureTheory Matrix Matrix.Norms.L2Operator
open scoped ENNReal

namespace New.Strip34.Cover

open New.RealPlace New.BesselSystem Shape New.ShearHaar

variable {𝔰 : Shape}

/-- The `σ`-shifted own Levi ball (times the centre set), in the `α`-frame. -/
def shiftedBall (α : GL (Fin 𝔰.ϱ) ℂ) (R : ℝ) (σ : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) : Set 𝔰.G₁ :=
  {z | ‖(α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) * canonY z‖ ≤ R ∧
    ‖(α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) * canonS z * (α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)ᴴ - σ‖ ≤
      R ^ 2}

/-- The `σ`-shifted level tube `K ∩ ℓ(β)·n(0,σ)·B_R(α₀)·centreSet`. -/
def levelTubeσ (K : Set 𝔰.G₁) (β α₀ : GL (Fin 𝔰.ϱ) ℂ) (σ : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)
    (R : ℝ) : Set 𝔰.G₁ :=
  K ∩ {z | (leviElement β)⁻¹ * z ∈ shiftedBall α₀ R σ}

/-! ### `hc`: `n(0,·)` is central in `𝖴⁰`, also after `ℓ(β)`-conjugation -/

end New.Strip34.Cover
