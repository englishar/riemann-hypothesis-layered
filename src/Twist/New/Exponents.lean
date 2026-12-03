module

public import Strip.Lib.General.Groups.BesselGroups
public import Strip.New.Exponents

/-! # `Strip.New.Exponents`: `Twist` part

The `Twist`-layer declarations of `Strip.New.Exponents`, split out of it in the layered
refactor (stage 5: the local bounds move up). See `Strip.New.Exponents` for the overview. -/

@[expose] public section

noncomputable section

namespace New

variable (𝔰 : Shape)

/-- The error unit `10¹³ n⁶` of the main term of Theorem B (the proof of RH only): the head weights cost
`b ^ (120 n² · hexp₆ · n)`. -/
def Shape.uexp₆ : ℕ := 10 ^ 13 * 𝔰.n ^ 6

end New

end
