module

public import Strip.Lib.SiegelWeil.Tower.FiniteTateIntegral
public import Galois.Interface.New.Determinant.Twist.FitTwists
import Galois.Proof.Lib.PadicComparison.Descent.TestCategory
public import Galois.Interface.New.OneLift.HeckeValues.TwistedRatio

/-! # `Galois.Interface.New.OneLift.HeckeValues.TwistedRatio`: `Galois.Proof` part

The `Galois.Proof`-layer declarations of `Galois.Interface.New.OneLift.HeckeValues.TwistedRatio`, split out of it in the layered
refactor (stage 3). See `Galois.Interface.New.OneLift.HeckeValues.TwistedRatio` for the overview. -/

@[expose] public section

/-!
## The algebraic part as a multiple of a Hecke L-value

Fix an index set `n` with `2 z` elements, where `z ≥ 2` (`New.Data.CriticalPair.HasLiftRank`).
`TameChar.one` is the trivial character, with `Q = ∅`.
-/

namespace New.Data.CriticalPair

open Fintype

variable {P : Parameters} {D : Data P} {p : D.CriticalPair} {n : Type} [Fintype n] [DecidableEq n]
  (H : p.HasLiftRank n) (ϑ : D.TameChar)

/-- There is a constant `A ≠ 0` such that, for every tame character `ϑ`, `integralAlgebraicPart H ϑ`
is `A` times the `L`-function of `(ν ϑ)⁻¹` at `z`, without the Euler factors at the chosen places
(`New.Data.IsChosen`), the places of the modulus `ϑ.Q` and their conjugates. -/
lemma exists_integralAlgebraicPart_eq_mul_L :
    ∃ A ≠ (0 : ℂ), ∀ ϑ : D.TameChar,
      integralAlgebraicPart H ϑ =
        A * (p.character * ϑ.toAutChar)⁻¹.L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) p.z := by
  obtain ⟨A, hA, h_value⟩ := exists_ne_zero_algPart_eq_mul_L H
  let N : ℂ := (D.chosenGroupOrder * p.denomBound ^ 2 : ℕ)
  refine ⟨N * A, mul_ne_zero p.cast_chosenGroupOrder_mul_denomBound_sq_ne_zero hA, fun ϑ ↦ ?_⟩
  rw [integralAlgebraicPart, h_value ϑ, mul_assoc]

end New.Data.CriticalPair
