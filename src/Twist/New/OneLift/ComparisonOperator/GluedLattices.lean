module

public import Strip.New.Determinant.Exchange.MatchingPartners
public import Strip.Lib.ClassField.HeckeCharacter.TameModulus
public import Twist.Lib.Adelic.Hecke.ClassSums
public import Twist.Lib.Weil.DualPair.KernelLaws
public import Strip.Lib.LocalGL.Green.LabelCharacters
public import Twist.Lib.General.Groups.CharacterTheory
public import Twist.New.UpperBound.Objects.AuxiliaryPair
public import Twist.Lib.Adelic.AutomorphicForms.HeckeEigenforms
public import Twist.Lib.GLn.SchurModule.WeylKernel
public import Twist.Lib.Weil.Unramified.SplitHecke
public import Twist.Lib.General.LinearAlgebra.Eigenvalues
public import Twist.Lib.Adelic.Hecke.Basic
import Strip.Lib.General.LinearAlgebra.HermiteForm

/-! # `Galois.Interface.New.OneLift.ComparisonOperator.GluedLattices`: `Twist` part

The `Twist`-layer declarations of `Galois.Interface.New.OneLift.ComparisonOperator.GluedLattices`, split out of it in the layered
refactor (stage 3). See `Galois.Interface.New.OneLift.ComparisonOperator.GluedLattices` for the overview. -/

@[expose] public section

noncomputable section

namespace New.Rows

/-!
## Residue rings modulo ϖ² and ϖ²Q and the divided splitting

* `New.Rows.DividedSplitting.genResidue_smul_eq_inclMatrix_iff`: a matrix agrees with an inclusion
  matrix modulo `ϖ²` after multiplication by `ϖ` exactly when they agree at every chosen place.
-/

section DividedSplitting

open Matrix NumberField Ideal Modulus Set Gf Sum LevelPlaces Quotient

section

variable {E r n N m a : Type} [Field E] [NumberField E] [IsCMField E] [Fintype r] [DecidableEq r]
  [Fintype n] [DecidableEq n] [Fintype N] [Fintype m] {S : LevelPlaces E}

/-- The block diagonal matrix of two integral unitary matrices, reindexed by `ε`, is integral. Its
reduction along a homomorphism `f` from the integral finite adeles is the block diagonal matrix of
the two reductions. -/
lemma map_block_eq_blockGL [DecidableEq m] [DecidableEq N] {R : Type*} [CommRing R] (f : Ô E →+* R)
    (ε : N ⊕ m ≃ n) (k : stdLevel E N) (l : stdLevel E m) :
    ∃ h, stdLevel.map (S := R) n f ⟨U.block ε (k, l), h⟩ =
      reindexGL ε (blockGL (stdLevel.map N f k, stdLevel.map m f l)) := by
  -- Compare entries, indexed through `ε` by the indices of the two blocks.
  refine ⟨?_, ?_⟩
  · simp [mem_stdLevel, mem_stdLevel.1, reindex_equiv ε]
  · simp [Units.ext_iff, ← ext_iff, reindex_equiv ε, ← ZeroMemClass.zero_def]

end

end DividedSplitting

end New.Rows

end
