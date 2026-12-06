module

public import Strip.Lib.General.Groups.BesselGroups

/-!
# The exponents of Theorem B

The exponents of Theorem B, shared by the proof of the Riemann hypothesis and by the zero-free
strips (`Strip.New.ExponentProfile`): `10¹⁸ (2ϱ + 2)⁴ ≤ k` (`New.Filling.pow_le_k`) and

* `New.Shape.hexp₆`: the head-weight exponent `10¹⁰ n³`; in the proof of RH it pays the shell loss
  `L ^ (10⁹ n³)` of the linear depth relations (in `Twist`);
* `New.Shape.uexp₄`: the error unit `10¹³ n⁴` of the remaining terms.

The main term of Theorem B (RH only) also needs `10¹⁷ (2ϱ + 2)⁶ ≤ k` (`New.Filling.HasMainScale`)
and the error unit `New.Shape.uexp₆ = 10¹³ n⁶`; both are in `Twist` (`Twist.New.Exponents`).
The decay loss `Shape.dexp = 4 · 10¹⁰ n⁴` of `Strip.Lib.General.Groups.BesselGroups` is also
used.
-/

@[expose] public section

noncomputable section

namespace New

variable (𝔰 : Shape)

/-- The head-weight exponent `10¹⁰ n³` of Theorem B (for both profiles); it must pay the shell loss
`L ^ (10⁹ n³)` of the linear depth relations. -/
def Shape.hexp₆ : ℕ := 10 ^ 10 * 𝔰.n ^ 3

/-- The error unit `10¹³ n⁴` of the remaining terms of Theorem B (for every profile): the rows
`tailScale`, Count, OrbitSize, SchurOrbit, LatticesOfCorank and Sum are paid in powers `b ^ e` with
`e ≤ 10⁵ uexp₄ f` (`New.Filling.pow_le_tailScale`). -/
def Shape.uexp₄ : ℕ := 10 ^ 13 * 𝔰.n ^ 4

/-- The error unit `10¹³ n³` of the remaining terms at the strip34 scale `k ≈ e⁵⁰ m³`: the rows
that are already `O(n³)` (Count, LatticesOfCorank, SchurOrbit) are paid in powers `b ^ e` with
`e ≤ 10⁵ uexp₃ f` (`New.Filling.pow_le_tailScale₃`). -/
def Shape.uexp₃ : ℕ := 10 ^ 13 * 𝔰.n ^ 3

end New

end
