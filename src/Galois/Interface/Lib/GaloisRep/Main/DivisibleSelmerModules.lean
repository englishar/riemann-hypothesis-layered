module

public import Galois.Interface.Lib.GaloisRep.Main.SelmerModules
public import Galois.Interface.Lib.General.Algebra.BlockFittingBound

/-! # `Galois.Proof.Lib.GaloisRep.Main.DivisibleSelmerModules`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Galois.Proof.Lib.GaloisRep.Main.DivisibleSelmerModules`, split out of it in the layered
refactor (stage 3). See `Galois.Proof.Lib.GaloisRep.Main.DivisibleSelmerModules` for the overview. -/

@[expose] public section

noncomputable section

namespace New.Selmer

section DivisibleLength

variable {E O n : Type} [Field E] [EmbeddedNumberField E] [CommRing O] [Fintype n] [DecidableEq n]
  {ρ : Gal(Ω/E) → Matrix n n O} {S : Set (FinPlace E)} {L : Set (Gal(Ω/E) →₀ Matrix n n O)}

variable (ρ S L) in
/-- For an embedded number field `E`, the length over `O` of the Selmer module with coefficients
in `Frac(O) / O`: the locally constant cocycles for `ρ`
that are unramified outside `S` and obey the relations `L`. -/
noncomputable def divisibleSelmerLength : ℕ∞ :=
  Module.length O (selmerModule ρ S L (DivisibleQuot O))

end DivisibleLength

end New.Selmer

end
