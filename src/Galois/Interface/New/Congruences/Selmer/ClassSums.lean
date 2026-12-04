module

import Mathlib.Data.Rat.Cast.OfScientific
public import Galois.Interface.Lib.General.Groups.ProfiniteCharacters
public import Galois.Interface.New.Congruences.GaloisRepresentations.SelmerHypotheses
public import Galois.Interface.Lib.ClassField.Global.ArtinMap
public import Galois.Interface.Lib.ClassField.Places.Ideles
public import Strip.Lib.General.NumberTheory.FrobeniusOrbits
public import Galois.Interface.New.OneLift.HeckeValues.AlgebraicPartIntegrality
import Strip.Lib.ClassField.Global.NormTheorems
import Strip.Lib.ClassField.HeckeL.ContinuationAtOne
import Galois.Interface.New.OneLift.ComparisonOperator.FirstFactors
import Galois.Interface.New.OneLift.ComparisonOperator.ThreeExchanges
public import Galois.Interface.New.OneLift.HeckeValues.TwistedRatio
public import Galois.Interface.New.Congruences.Selmer.AuxiliaryPrimes

/-! # `Galois.Proof.New.Congruences.Selmer.ClassSums`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Galois.Proof.New.Congruences.Selmer.ClassSums`, split out of it in the layered
refactor (stage 3). See `Galois.Proof.New.Congruences.Selmer.ClassSums` for the overview. -/

@[expose] public section

open New Matrix Finset Complex Rows WeilData HeckeChar Data AlgHeckeChar AutChar HasWeight Unitary

namespace New.Selmer

variable {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]

/-- If `I` is an auxiliary set of places avoiding `badPlaces D ℓ`, the places dividing `ℓ M N` (with
`M = D.M` and `N = D.N` the level), then the product of the norms of the places of `I` is prime to
`ℓ` and to `M N`. -/
lemma coprime_prod_q_of_isAuxiliary {I : Finset (FinPlace D.E)}
    (hI : IsAuxiliary (badPlaces D ℓ) I) :
    ℓ.Coprime (∏ w ∈ I, w.q) ∧ (D.M * D.N).Coprime (∏ w ∈ I, w.q) := by
  -- If the prime `w.q` divided `ℓ * (D.M * D.N)`, then `w`, which contains `w.q`, would lie in
  -- `badPlaces D ℓ`.
  have h_coprime : ∀ w ∈ I, w.q.Coprime (ℓ * (D.M * D.N)) := by
    intro w hw
    obtain ⟨h_notMem, h_prime, -⟩ := hI w hw
    refine h_prime.coprime_iff_not_dvd.2 fun h_dvd ↦ h_notMem ?_
    simpa [badPlaces] using w.asIdeal.mem_of_dvd h_dvd.natCast w.asIdeal.absNorm_mem
  exact Nat.coprime_mul_iff_left.1 (Nat.Coprime.prod_left h_coprime).symm

end New.Selmer
