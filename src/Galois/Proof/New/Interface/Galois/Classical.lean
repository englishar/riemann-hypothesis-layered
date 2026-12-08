module

public import Galois.Derivation.Boundary
import Galois.Proof.Lib.Cyclotomic.OddSha

/-!
# The classical Galois input holds

`New.Classical.proof` proves `New.Classical.ClassicalGaloisInput`: each box is the library theorem
its statement was copied from.
-/

@[expose] public section

/-- **The classical Galois input holds.** -/
theorem New.Classical.proof : New.Classical.ClassicalGaloisInput where
  greenbergWiles := @New.RelationSetting.exists_card_cocycles_le
  crystallineDuality := @New.Period.IsPotentiallyCrystalline.relIndex_dvd_of_orthogonal
  crystallineRank := @New.Period.crysCocycles.finrank_eq
  frame := @New.Lift.KummerChart.JumpLattice.frame_theorem
  oddClasses N t _ E _ _ _ _ h_sub := New.exists_length_shaOdd_le N t E h_sub
  higman := @New.Patching.BaseLevel.exists_higman_operator
