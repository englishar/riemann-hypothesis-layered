module

import Mathlib.Data.Rat.Cast.OfScientific
public import Galois.Interface.New.Interface.Galois.Statement
import Galois.Proof.New.Congruences.FirstOrder.TraceRelations
import Galois.Proof.New.Congruences.GaloisRepresentations.AttachedRepresentations
import Galois.Proof.New.Congruences.GaloisRepresentations.RowsFromEigensystems
public import Galois.Proof.New.Congruences.FirstOrder.DenominatorBound
public import Galois.Proof.New.Congruences.Selmer.TwistingTheorem
public import Galois.Derivation.Boundary
public import Galois.Proof.New.Interface.Galois.Classical

/-!
# Discharging the Galois input

`New.galoisInput` proves the five fields of `New.GaloisInput` from the library: attached
representations (`exists_isMainSummand_descentPair`, `exists_isMainSummand_mainPair`), the twisting
theorem (`exists_mFoldTwist_hasDivisibleSelmerLengthLe`), Ribet's method
(`denominatorLe_clearingBound`) and the bound for odd class groups (`exists_length_shaOdd_le`).
This file and the modules it imports are the only place where these theorems are used.
-/

@[expose] public section

open New Selmer Submodule Data GaloisRep Polynomial Multiset Finset Real

/-- A descent pair `O` consists of the data of a theta lift from a hermitian space `W` to one of
rank `#n`: a finite set of level places, a character of `U(1)` with its weight and tame part, and
the weight of the forms. Here `W` has rank one (index type `Unit`), and `O.ChosenIndex` indexes the
chosen places of `O`. The label of each chosen place, a polynomial over its residue field, is taken
to be `X - 1`. Then the trivial `ℓ`-adic representation of rank one satisfies `IsRepOfType`: it is
conjugate self-dual with the parameter `1`, meets the local conditions of `IsConjSelfDualOfLevel` at
all finite places (the level is `∅`) with the single jump `0` at each embedding of `D.E` in `ℂ`, and
inertia at each chosen place acts through the root of the label. -/
lemma New.Selmer.isRepOfType_one {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] {n : Type} [Fintype n] (O : DescentPair D.E Unit n) :
    IsRepOfType O (Fintype.card Unit) (fun _ : D.E →+* ℂ ↦ {0})
      (fun _ : O.ChosenIndex ↦ Polynomial.X - 1) ∅ (1 : GalRep ℓ D.E Unit) := by
  -- the local clauses are those of the trivial character
  have h_loc (A : ClosurePlace) : IsFiniteTypeAt (1 : GalRep ℓ D.E Unit) A ∧
      HasJumpsAt (1 : GalRep ℓ D.E Unit) A (fun _ : D.E →+* ℂ ↦ {0}) ∧
      ∀ s : AbsGal D, PolyKillsAt (1 : GalRep ℓ D.E Unit) A s (Polynomial.X - 1) := by
    simpa using
      localConditions_char_of_finite_image_inertia (E := D.E) (A := A) (μ := 1) (m := Unit)
        continuous_one (by simp)
  choose h_finite h_jumps h_kills using h_loc
  refine
    { continuous := continuous_one
      nondeg := by simp +contextual [IsTraceNondeg, Matrix.trace, ← Matrix.ext_iff]
      trace_conj := by simp
      local_conditions v _ A _ :=
        ⟨h_finite A, h_jumps A, fun _ ↦ isGoodAt_iff.2 ⟨h_finite A, fun s _ ↦ h_kills A s⟩⟩
      labeled i A s a _ := ?_ }
  -- the only root of the label `X - 1` is `1`
  rw [← C_1, aroots_X_sub_C]
  simpa using h_kills A s

/-- A critical pair `(ν, z)` is a main pair for an index `1 ≤ j ≤ m` if `m < z ≤ r`, the tame part
of `ν` is `D.chiMLocal ^ j`, and the weight `-c` of `ν` has `w + r - t ≤ c ≤ w` at each infinite
place, for `w = D.liftWeight j`. Here `m` is the number of lifts, `r = D.r`, `t = D.t`, and
`D.chiMLocal` is the fixed family of residue characters that is trivial off the chosen places. The
data `lValueData` describe the theta lift of `ν`, untwisted, from `U(1)` to `U(2 z)`. Then there is
an `ℓ`-adic representation `T` of rank one that is a main summand (`IsMainSummand`) for this lift
and the constant system `1` of Hecke eigenvalues: `T` satisfies `IsMainSummandLike`, and for every
twist of the lift the Galois representations attached to lifted eigenforms have, up to
normalisation, the trace of the twisted `T` plus a string of characters. -/
lemma New.Selmer.exists_isMainSummand_mainPair {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    {ι : PadicIso ℓ} (p : {p : D.CriticalPair × D.LiftIndex // p.1.IsMainPair p.2}) :
    ∃ T : GalRep ℓ D.E Unit,
      IsMainSummand (p.val.1.lValueData p.prop.hasLiftRank (1 : D.Twist)).descentPair 1 T := by
  obtain ⟨⟨q, j⟩, hq : q.IsMainPair j⟩ := p
  -- the main summand comes from the trivial representation, whose only jump is `0`
  refine exists_isMainSummand_of_isRepOfType ι (isLiftSetting_mainPair 1 hq) 1 (fun _ ↦ {0}) 1
    (isRepOfType_one _) (by simp) ?_
  -- the shifted jump is that of `isMainSummandWeights_mainPair`
  obtain ⟨h_card, hz_large⟩ : Fintype.card (RankOneIndex q.z) = 2 * q.z ∧ 2 ≤ q.z :=
    hq.hasLiftRank
  have h_weight (v : D.Φ) : q.negWeight v - q.z + 2 * q.z / 2 = q.negWeight v := by
    grind [q.le_negWeight v]
  have h_shift : ((1 : ℕ) - (2 * q.z - 1 : ℕ) : ℤ) / 2 = 1 - q.z := by omega
  have h_jump (s c z : ℤ) : 0 - (1 - z - s * -c) = z - 1 - s * c := by ring
  simpa only [DescentPair.rankDiff, Fintype.card_unit, h_card, h_weight, h_shift,
    Multiset.map_singleton, h_jump] using isMainSummandWeights_mainPair hq

/-- **The glue.** The Galois input follows from the classical Galois input
(`New.Classical.ClassicalGaloisInput`, the boxes of `Galois.Derivation.Boundary`). Each box enters
the Congruences code as an instance `[Fact _]` in place of the library theorem it was copied from,
so the proof of this theorem uses the boxes only through `h`. -/
theorem New.GaloisInput.ofClassical (h : New.Classical.ClassicalGaloisInput) : GaloisInput :=
  haveI : Fact New.Classical.GreenbergWilesBound := ⟨h.greenbergWiles⟩
  haveI : Fact New.Classical.CrystallineDualityDivisibility := ⟨h.crystallineDuality⟩
  haveI : Fact New.Classical.CrystallineCocycleRank := ⟨h.crystallineRank⟩
  haveI : Fact New.Classical.FrameTheorem := ⟨h.frame⟩
  haveI : Fact New.Classical.HigmanOperator := ⟨h.higman⟩
  haveI : Fact New.Classical.OddClasses := ⟨h.oddClasses⟩
  { attached ι _ h_ne_bot j := exists_isMainSummand_descentPair ι h_ne_bot j
    attached_mainPair p := exists_isMainSummand_mainPair p
    twisting D ℓ _ ι _ _ _ _ _ _ hR := exists_mFoldTwist_hasDivisibleSelmerLengthLe D ℓ ι hR
    ribet ι ϑ hϑ _ _ _ _ _ _ _ _ _ h_span := denominatorLe_clearingBound ι ϑ hϑ h_span
    oddClasses N t _ E _ _ _ _ h_sub := h.oddClasses N t E h_sub }

/-- **The Galois input holds.** -/
theorem New.galoisInput : GaloisInput :=
  .ofClassical New.Classical.proof
