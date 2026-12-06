module

public import Strip.New.Strip.Cover.EnvCols
public import Strip.New.Strip.Cover.SliceCut
public import Strip.New.Strip.Cover.LiftTube
public import Strip.New.Strip.Cover.ClassPieceBall

set_option autoImplicit false

/-! # Merge: the lift of one piece from named inputs, and the conditional lift hypothesis

**`PieceInputs`** collects, for one Loewner piece of one class region `Ω`, the inputs that are
still open elsewhere, as named fields:
* `hU₀` (**U₀ = eigenframe**): the cell's Levi frame is the eigenvector unitary of `Q`;
* `shift_eq` (**k′ base relation**): the shift `t` at the cell base `C.Z₀`;
* `hgram` (**envelope**): `Γ*(y)ᴴΓ*(y) ≤ Q` on the tube `A`;
* `tube` (capture, for a general `Ω`; `tube_cut` discharges it on the cut class region);
together with the cell/tube bookkeeping. **`PieceInputs.toLift`** builds the `RotClassLift`: the
letters from `lettersOfCellT2`, the radii `REnv`, `A_rad` from `A_rad_of_piece`, `det_le` via
`det_pow_le_letterBound_of_det'`.

**`smoothLiftHypothesisCutK_of`**: the cut lift hypothesis (at the recentred chart `sliceShearK`)
from per-class Loewner-net inputs (`ofTauPieces`), with `A ⊆ W_j` (`lift_A`) named.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix Matrix.Norms.L2Operator ProbabilityTheory
open scoped ComplexOrder MatrixOrder ENNReal

namespace New.Strip34.Cover

open New.RealPlace New.BesselSystem Shape New.ShearHaar

variable {P : Parameters} {D : Data P} {v : NumberField.InfinitePlace D.E} {γ : D.shape.G₁}

local notation "Mϱ" => Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ

lemma REnv_pos {𝔰 : Shape} {ρ RA : ℝ} (hρ : 1 ≤ ρ) (hRA : 0 < RA) {lam : Fin 𝔰.ϱ → ℝ}
    (hl : ∀ i, 0 < lam i) (l : 𝔰.ConvolutionDerivIndex) : 0 < REnv ρ RA lam l := by
  have hρ0 : 0 < ρ := by linarith
  have hc : ∀ d, 0 < colEnvSq ρ RA lam d := by
    intro d; rcases d with i | ((_ | _) | i) <;> simp only [colEnvSq]
    · have : (0 : ℝ) < 𝔰.ϱ := Nat.cast_pos.2 (Fin.pos i)
      positivity
    · positivity
    · positivity
    · exact hl i
  have hr : ∀ d, 0 < rowEnvSq ρ RA lam d := by
    intro d; rcases d with i | ((_ | _) | i) <;> simp only [rowEnvSq]
    · exact hl i
    · positivity
    · positivity
    · have : (0 : ℝ) < 𝔰.ϱ := Nat.cast_pos.2 (Fin.pos i)
      positivity
  unfold REnv ymEnv ypEnv
  exact Real.sqrt_pos.2 (mul_pos (lt_min (Real.sqrt_pos.2 (hc _)) hRA)
    (lt_min (Real.sqrt_pos.2 (hr _)) hRA))

end New.Strip34.Cover
