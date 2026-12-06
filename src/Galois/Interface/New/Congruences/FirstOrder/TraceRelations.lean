module

import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Rat.Cast.OfScientific
import Mathlib.Topology.Algebra.Module.Compact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
public import Galois.Interface.New.Congruences.GaloisRepresentations.SelmerHypotheses
public import TauCeti.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Algebra.MvPolynomial.Comap
public import Galois.Interface.Lib.ClassField.Global.ExistenceTheorem
public import TauCeti.NumberTheory.DirichletCharacter.GroupDeterminant
import Galois.Interface.New.Congruences.GaloisRepresentations.AttachedRepresentations

/-! # `Galois.Proof.New.Congruences.FirstOrder.TraceRelations`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Galois.Proof.New.Congruences.FirstOrder.TraceRelations`, split out of it in the layered
refactor (stage 3). See `Galois.Proof.New.Congruences.FirstOrder.TraceRelations` for the overview. -/

@[expose] public section

namespace New.Selmer

section RibetElement

open Matrix Polynomial Fintype Module Filter ENNReal Finset CoeffRing

open IsDiscreteValuationRing (addVal)

section Constants

variable {P : Parameters} (D : Data P) (ℓ : ℕ)

/-- `New.Selmer.OddClassSpec N t E X`: the positive integer `X`, at most `2 ^ (4 (N + t + 3) ^ 27) h_E`
for the class number `h_E` of `E`, bounds the odd classes: for every prime `l`, every `l`-adic
integer ring `O` with enough roots of unity and all `e < t`, `ν`, the length of `shaOdd l E O e ν`
is at most `v_O(X)`. This is the conclusion of `New.exists_length_shaOdd_le`, stated as a
predicate so that `oddClassBound` can be defined without its proof (`New.GaloisInput.oddClasses`
supplies the existence). -/
def OddClassSpec (N t : ℕ) (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E]
    [Algebra E Ω] (X : ℕ) : Prop :=
  X ≠ 0 ∧ X ≤ 2 ^ (4 * (N + t + 3) ^ 27) * NumberField.classNumber E ∧
    ∀ (l : ℕ) [ThePrime l] (O : Type) [CommRing O] [PadicIntegerRing O l],
      HasEnoughRootsOfUnity O (Monoid.exponent (ZMod N)ˣ) →
        ∀ e < t, ∀ (n : ℕ), Module.length O ↥(shaOdd l E O e n) ≤ addVal O X

/-- A positive integer, at most `2 ^ (4 (N + t + 3) ^ 27) h_E` for the conductor `N` and the class
number `h_E`, whose valuation in large coefficient rings bounds, for each `0 < e < t`, the length of
the odd classes (`shaOdd`) in `(O/ℓ^ν)(-e)`, and for `e = 0` the length of the unramified
homomorphisms: a choice of `X` with `OddClassSpec`. It is defined by `Classical.epsilon`, so the
definition does not depend on the proof that such `X` exists. -/
noncomputable def oddClassBound : ℕ :=
  Classical.epsilon (OddClassSpec D.cyclotomicConductor D.t D.E)

/-- Given some `X` with `OddClassSpec` (for instance from `New.exists_length_shaOdd_le`),
`oddClassBound D` has it. -/
lemma oddClassBound_spec
    (h : ∃ X, OddClassSpec D.cyclotomicConductor D.t D.E X) :
    OddClassSpec D.cyclotomicConductor D.t D.E (oddClassBound D) :=
  Classical.epsilon_spec h

/-- The number `loc_ℓ = 4 f defect_ℓ`: a bound, per unit of rank, for the local defect above `ℓ`.
Here `f = D.f` is the number of infinite places of `E`, and `defect_ℓ = defectBound D ℓ` is an
explicit number that depends only on `D` and `ℓ`. -/
noncomputable def localDefectBound : NNReal := 4 * D.f * defectBound D ℓ

/-- The error term `e_ℓ`, with crude constants. Its four terms pay for the class group and the odd
classes, the places above `p₀ p₁` (the principal level `D.M`), the idempotent and the automorphisms,
and the congruences between the characters `O(-e)`. Here `D.f` is the number of infinite places of
`E`, `D.halfGap = D.r ^ 8` (`r ^ 10` at `strip34`), and `D.chosenGroupOrder` is the product of the
orders of
`GL (D.r * D.t)` over the residue fields at the chosen places above `p₀` and `p₁`. -/
noncomputable def denominatorError : ℝ≥0∞ :=
  D.t * padicValNat ℓ (oddClassBound D) + 8 * D.f * D.t * padicValNat ℓ D.chosenGroupOrder +
    2 * padicValNat ℓ D.chosenGroupOrder +
    ((4 * D.t + 1) * D.halfGap ^ 22 + D.halfGap) * padicValNat ℓ D.chosenGroupOrder

/-- The error term `denominatorError D ℓ` is the cast of a natural number, a combination of the
`ℓ`-adic valuations of `oddClassBound D` and `D.chosenGroupOrder`. -/
lemma denominatorError_eq_natCast :
    denominatorError D ℓ =
      ((D.t * padicValNat ℓ (oddClassBound D) + 8 * D.f * D.t * padicValNat ℓ D.chosenGroupOrder +
        2 * padicValNat ℓ D.chosenGroupOrder +
        ((4 * D.t + 1) * D.halfGap ^ 22 + D.halfGap) * padicValNat ℓ D.chosenGroupOrder : ℕ) :
          ℝ≥0∞) := by
  simp [denominatorError]

/-- The clearing bound `β_ℓ = loc_ℓ + (1 + 2 t) e'_ℓ + e_ℓ + v_ℓ(N)` per unit of rank of a main
summand at `ℓ`, where `N = D.chosenGroupOrder`. Here `loc_ℓ = localDefectBound D ℓ` bounds the local
defect, `e'_ℓ = twistError ℓ D` is the number `(4 f + 3) r v_ℓ(N) + 2 ^ (-ℓ)` allowed for the Selmer
length and for the ramification of a twist, and `e_ℓ` is the error term `denominatorError`. -/
noncomputable def clearingBound : NNReal :=
  localDefectBound D ℓ + (1 + 2 * D.t) * twistError ℓ D + (denominatorError D ℓ).toNNReal +
    padicValNat ℓ D.chosenGroupOrder

end Constants

end RibetElement

end New.Selmer
