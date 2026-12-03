module

import Mathlib.Algebra.Order.Star.Int
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.MvPolynomial.OrderAt
public import Strip.Lib.DiscreteSeries.Theta.FockDualPair
public import Strip.Lib.DiscreteSeries.Theta.FockJointHarmonics

/-! # `Strip.Lib.DiscreteSeries.Theta.FockJointHarmonics`: `Twist` part

The `Twist`-layer declarations of `Strip.Lib.DiscreteSeries.Theta.FockJointHarmonics`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.DiscreteSeries.Theta.FockJointHarmonics` for the overview. -/

@[expose] public section

noncomputable section

section JointHarmonicUnique

open Fintype (card)

namespace New

variable {R C ι : Type} [Fintype R] [Fintype C]
  {ε : R → ℤˣ} {ε' : C → ℤˣ} {l : HCParam ε} {l' : HCParam ε'} {T : FockDualPair ε ε' ι}

attribute [local grind .] New.DiscreteSeries.int_unit_val_eq_one_or_neg_one

open MvPolynomial Finset InnerProductSpace ComplexOrder Fischer Fock Int Units DiscreteSeries
  FockDualPair

attribute [local grind .] New.HCParam.HasGap.two_mul_relWeight

/-! ### The value at the matrix of the matching -/

/-- Let `Φ` be a joint harmonic for `T`, `l`, `l'`: a nonzero polynomial, with `l` and `l'`
matching, that is `K`-highest for the row and column actions with the weights of the two lowest
`K`-types, and termwise harmonic for `T` and `T.swap`. Termwise harmonic means no monomial contains
two variables of one column from rows of opposite signs, or two variables of one row from columns of
opposite signs. Then every polynomial `P` that is termwise harmonic in both ways, is `K`-highest of
weight `l.lowestKType` for the row action `T.oscRows`, and is killed by the compact raising
operators for `l'` of the column action `T.swap.oscRows` is a scalar multiple `c • Φ`. -/
theorem IsJointHarmonic.exists_eq_smul_of_row_weight [DecidableEq R] [DecidableEq C]
    {Φ P : MvPolynomial ι ℂ} (hΦ : IsJointHarmonic T l l' Φ) (h_harmonic : T.IsTermwiseHarmonic P)
    (h_harmonic_swap : T.swap.IsTermwiseHarmonic P)
    (h_rows : l.IsKHighest T.oscRows l.lowestKType P)
    (h_cols : T.swap.oscRows.IsCompactPrimitive l' P) :
    ∃ c : ℂ, P = c • Φ := by
  obtain rfl | h_ne := eq_or_ne P 0
  · exact ⟨0, (zero_smul ℂ Φ).symm⟩
  · have hP : T.IsPreJointHarmonic l l' P := ⟨h_ne, h_cols, h_harmonic.isLaplaceHarmonic, h_rows,
      h_harmonic_swap.isLaplaceHarmonic⟩
    exact hΦ.unique hP hΦ.isJointHighest.isPreJointHarmonic

end New

end JointHarmonicUnique

end
