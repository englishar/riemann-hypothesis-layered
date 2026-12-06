module

public import Strip.New.Strip.Cover.SliceHN
public import Strip.New.Strip.Cover.TubeSliceP
public import Strip.New.Strip.Cover.LetterEigen

set_option autoImplicit false

/-! # Tube fields and the per-class net (item 3/4)

* **`gram_le_Qj_on_piece`** (ym/yp input): on `A ∩ W_j` (tube + `dualGram σ ≤ 2P′`),
  `Γ*ᴴΓ* ≤ Q_j := 6P′ + 3cEnv·QQᴴ`; **`normSq_dualFrame_entry_le`**: the entrywise form via
  `normSq_entry_le`.
* **`tubeMass_le_of_rowGS`**: the `tubeMass_le` field of `ofCellPreT2D` at
  `fixerMeasure 𝔅 ≥ fixerMeasure k⁻¹(baseSet β α₀ (Mδ))`, from `tubeMass_le_classσ_slice_unitary'` and `𝔳_toReal_le_of_rowGS`.
* **`tauW`**, **`RotClassLiftNet.ofTauPieces`**: the net on the transversal pieces of a Loewner net.
-/

@[expose] public section

noncomputable section

open Matrix Matrix.Norms.L2Operator MeasureTheory
open scoped ComplexOrder MatrixOrder ENNReal

namespace New.Strip34.Cover

open New.RealPlace New.BesselSystem Shape New.ShearHaar

section Piece

variable {𝔰 : Shape}

local notation "Mϱ" => Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ

/-- **ym/yp, entrywise**: with `Uᴴ Q_j U = diag λ`, `|(Γ*(y) U)_{a,i}|² ≤ λ_i` on `A ∩ W_j`. -/
theorem normSq_dualFrame_entry_le {Qj U : Mϱ} {lam : Fin 𝔰.ϱ → ℝ} (y : 𝔰.G₁)
    (hQ : (dualFrame y)ᴴ * dualFrame y ≤ Qj) (heig : Uᴴ * Qj * U = diagonal fun i ↦ (lam i : ℂ))
    (a : 𝔰.BesselIndex) (i : Fin 𝔰.ϱ) : ‖(dualFrame y * U) a i‖ ^ 2 ≤ lam i :=
  normSq_entry_le _ Qj U lam (Matrix.le_iff.1 hQ) heig a i

end Piece

/-! ### `tubeMass_le` -/

section Mass

variable {P : Parameters} {D : Data P}

end Mass

/-! ### The net on the transversal pieces -/

section Net

variable {𝔰 : Shape}

variable {P : Parameters}

end Net

end New.Strip34.Cover
