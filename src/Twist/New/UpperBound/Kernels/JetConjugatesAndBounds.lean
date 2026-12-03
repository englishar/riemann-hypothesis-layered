module

import Mathlib.Algebra.Ring.IsFormallyReal
public import Strip.Lib.Weil.CompactLift.ThetaKernelDefs
public import Strip.Lib.Weil.DualPair.GaloisLaw
public import Strip.New.UpperBound.Seesaw.AdmissibleCombinations
public import Strip.Lib.GLn.SchurModule.GramMatrix
public import Strip.New.Reduction.Data.AdmissibleData
import Strip.Lib.Adelic.Unitary.RationalPoints
import Strip.Lib.ClassField.HeckeCharacter.AlgebraicValues
import Strip.Lib.ClassField.HeckeCharacter.SplitTameCharacters
import Strip.Lib.GLn.SchurModule.SchurNorm
import Strip.Lib.General.Analysis.PackingAndSobolev
import Strip.Lib.General.LinearAlgebra.MatrixNormBounds
import Strip.New.Derivatives.Vacuum.ShortVectors
public import Strip.New.UpperBound.Kernels.JetConjugatesAndBounds

/-! # `Strip.New.UpperBound.Kernels.JetConjugatesAndBounds`: `Twist` part

The `Twist`-layer declarations of `Strip.New.UpperBound.Kernels.JetConjugatesAndBounds`, split out of it in the layered
refactor (stage 3). See `Strip.New.UpperBound.Kernels.JetConjugatesAndBounds` for the overview. -/

@[expose] public section

/-!
## Archimedean bounds for jets

`New.Space.jetSeries V c f` is the Taylor series of the theta function of `f` at scale `c`.
`jetPairing Q` applies the differential operator `Q(∂)` at `0`.
-/

namespace New

open Matrix Fintype Finset Real MvPolynomial MeasureTheory Space Fock NumberField InfinitePlace
  Seesaw

variable (P : Parameters) {s : ℕ} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n']

namespace Parameters

/-- An admissible combination `f = ∑ r x • V.finHeisenbergOp x (intVacuum V)` of size `B` is a
vacuum combination of size `B`. Admissible means that `r` has support in `A`, that each `d * r x` is
integral at the primes not dividing `q`, and, since the argument `True` turns this condition on,
that `∑ ‖σ (r x)‖ ≤ B` for every automorphism `σ` of `ℂ`. Only the last condition is kept. -/
lemma isVacuumCombination_of_isAdmissibleCombination {n : Type*} [Fintype n]
    [DecidableEq n] {ε : n → ℤˣ} {V : Space (P.E s) n ε} {A : Set (n → 𝔸f (P.E s))} {q d : ℕ}
    {B : ℝ} {f : 𝒮 V}
    (hf : IsAdmissibleCombination (fun x : n → 𝔸f (P.E s) ↦ V.finHeisenbergOp x (intVacuum V)) A q d
      True B f) :
    P.IsVacuumCombination V B f :=
  let ⟨r, hr, h_expand⟩ := hf
  ⟨r, hr.sum_norm_le trivial, h_expand⟩

end Parameters

end New
