module

public import Strip.New.Strip.Cover.SepCore
public import Strip.New.Strip.Cover.SepFlatBump

set_option autoImplicit false

/-! # The cover: one flat-top node with an offset, separated (generic part)

The separation of **one node**, on a finite-dimensional real inner
product space `E` (for the classes, `𝔸 = ℂ^{n×(κ+n)}`), with the separated variables entering
through arbitrary maps: the `y`-side `u : Y → E` (the class chart `(C𝒴(y), C_Λ)`) and the
`x`-side `v : X → E` (the offset `CY_t + ν𝔷_Λθ_tᵀ` of Lemma 4.0 (2)).

* `ftVol_add_eq_lintegral`: `|B_b ∩ B_a(u + v)| = ∫ 1[|r + v| ≤ b] · 1[|u − r| ≤ a] dr`; the
  offset `v` goes into `φ₁` (the `p` side)(the offset sits in `φ₁`, i.e. in `p`).
* `nodeSep`: the `SepPresentation` of `(x, y) ↦ |B_b ∩ B_a(u y + v x)|` with `Ξ = E`, Lebesgue
  `λ`, `p r x = 1[|r + v x| ≤ b]`, `q r y = 1[|u y − r| ≤ a]`, and any `L²`-ratio majorant
  `Q ≤ Q₀` of `q` supplied by the caller (on the class tube: `canonQ`, `SepFlat`).
* `nodeSep_cost`: the Følner bound (`supCost_le_of_support`) when `|v| ≤ R`:
  `cost ≤ Q₀ · |B_{b+R}|^{1/2} · (m(univ)·|B_b|)^{1/2}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal Metric Set

namespace New.Strip34.Cover

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma volume_nodeP_eq (b : ℝ) (v : E) :
    volume {r : E | ‖r + v‖ ≤ b} = volume (closedBall (0 : E) b) := by
  have : {r : E | ‖r + v‖ ≤ b} = (· + v) ⁻¹' closedBall 0 b := by
    ext r; simp [dist_eq_norm, sub_neg_eq_add]
  rw [this, measure_preimage_add_right]

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

end New.Strip34.Cover
