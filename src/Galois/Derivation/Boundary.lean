module

public import Galois.Derivation.Boundary.GreenbergWiles
public import Galois.Derivation.Boundary.LocalDuality
public import Galois.Derivation.Boundary.CrystallineRank
public import Galois.Derivation.Boundary.KisinFrame
public import Galois.Derivation.Boundary.OddClasses
public import Galois.Derivation.Boundary.TaylorWilesFreeness

/-!
# The classical Galois input, as one structure

`New.Classical.ClassicalGaloisInput` collects the classical theorems, in the weak forms the proof
uses, that sit below `New.GaloisInput`. Each ("box") is stated in its own module under
`Galois.Derivation.Boundary`, copied from the Lean declaration that proves it, with a docstring
saying how it is weaker than the textbook theorem. `New.Classical.proof` (in
`Galois.Proof.New.Interface.Galois.Classical`) proves the structure from the library, and
`New.GaloisInput.ofClassical` (in `Galois.Proof.New.Interface.Galois.Discharge`) derives
`New.GaloisInput` from it: the Congruences code takes each box as an instance `[Fact _]`.

Not yet boxed: box 1 (attached representations, `AttachedRepsInput`), box 7 (Chebotarev, a
re-export of Tau Ceti), and the classical helpers of `DenominatorBound`.
-/

@[expose] public section

namespace New.Classical

/-- **The classical Galois input** (boxes 2a, 2b, 3, 4, 6 and 8 of the re-cut). -/
structure ClassicalGaloisInput : Prop where
  /-- Box 2a: the Greenberg–Wiles count, one inequality. -/
  greenbergWiles : GreenbergWilesBound
  /-- Box 2b: one divisibility of crystalline local duality. -/
  crystallineDuality : CrystallineDualityDivisibility
  /-- Box 3: the Bloch–Kato rank of the crystalline cocycles. -/
  crystallineRank : CrystallineCocycleRank
  /-- Box 4: the frame theorem for Kisin modules. -/
  frame : FrameTheorem
  /-- Box 6: odd class groups of abelian CM fields. -/
  oddClasses : OddClasses
  /-- Box 8: Higman's criterion at Taylor–Wiles places. -/
  higman : HigmanOperator

end New.Classical
