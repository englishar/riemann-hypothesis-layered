module

public import Mathlib.Data.Nat.Basic

/-!
# The exponent profile

The proof of the Riemann hypothesis (`riemannHypothesis`, `New.grh`) and the zero-free strips
`Re s > 6/7`, `5/6` and `4/5` (`New.Strip.zeroFree_six_sevenths`, `New.Strip.zeroFree_five_sixths`,
`New.Strip.zeroFree_four_fifths` and their Dirichlet analogues) run
through the same modules. They differ only in the sizes of the number `m` of lifts and of the rank
`r` of the admissible data (`New.Data`), which are fixed by an exponent profile
(`Strip.New.ExponentProfile`, a field `New.Data.profile` of the data):

| | `ExponentProfile.rh` | `ExponentProfile.strip` | `ExponentProfile.strip56` | `ExponentProfile.strip45` |
|---|---|---|---|---|
| `m` | `[x^{1/2}, 2 x^{1/2}]` | `[x^{1/7}, 2 x^{1/7}]` | `[x^{1/6}, 2 x^{1/6}]` | `[x^{1/5}, 2 x^{1/5}]` |
| `r` | `[e⁵⁰ x^{7/2}, 3 e⁵⁰ x^{7/2}]` | `[e⁵⁰ x^{6/7}, 3 e⁵⁰ x^{6/7}]` | `[e⁵⁰ x^{5/6}, 3 e⁵⁰ x^{5/6}]` | `[e⁵⁰ x^{4/5}, 3 e⁵⁰ x^{4/5}]` |

that is `m ≈ x^{1/μ}` and `r ≈ e⁵⁰ x^{ν/μ}` with `(μ, ν) = (mDen, rNum)`.

The profile also fixes the exponent `c = towerMul` of the tower: the field `E = K(ζ_{q₁})` of the
data has `2 ^ s = m ^ c` (`New.Data.towerExp`), so about `m ^ c` infinite places. The proof needs
`2 ^ s` above `k t ≈ r²` (the sparse set of places, `New.Parameters.IsSparse`) and the number of
places below `r⁴ / m²` (the sizes of the Bessel systems and of the deep levels), that is
`2 ν + 4 ≤ c ≤ 4 ν - 2`. RH and the strip `6/7` use `c = 22`; the strip `5/6` (`ν = 5`) uses `c = 16`
and the strip `4/5` (`ν = 4`) uses `c = 13`.

The exponents of Theorem B shared by all profiles are `10¹⁸ (2ϱ + 2)⁴ ≤ k` (`New.Filling.pow_le_k`),
the remaining-terms error unit `Shape.uexp₄ = 10¹³ n⁴`, the head-weight exponent
`Shape.hexp₆ = 10¹⁰ n³` and the decay loss `Shape.dexp = 4 · 10¹⁰ n⁴`. The main term of Theorem B
is used by RH only (profile `rh`): it needs `10¹⁷ (2ϱ + 2)⁶ ≤ k` (`New.Filling.HasMainScale`) and
the error unit `Shape.uexp₆ = 10¹³ n⁶`, which the linear depth relations
`New.Floors.realPlaceLinearDepth` and `New.Floors.finitePlaceLinearDepth` pay for. Those four live
in the library `Twist` (`Twist.New.Spanning.Unfolding.Setup`, `Twist.New.Exponents`,
`Twist.New.Spanning.Frames.BlockStep`, `Twist.New.Spanning.Frames.FiniteLinearDepth`); the strips
do not use them.

`Shape.hexp₆` and `Shape.uexp₄` are defined in `Strip.New.Exponents`, `Shape.uexp₆` in
`Twist.New.Exponents`, `Shape.dexp` in `Strip.Lib.General.Groups.BesselGroups`.
-/

@[expose] public section

noncomputable section

namespace New

/-- The exponent profile of the admissible data: `m ≈ x^{1/mDen}` and `r ≈ e⁵⁰ x^{rNum/mDen}`. -/
structure ExponentProfile where
  /-- The number `m` of lifts lies in `[x^{1/mDen}, 2 x^{1/mDen}]`. -/
  mDen : ℕ
  /-- The rank `r` lies in `[e⁵⁰ x^{rNum/mDen}, 3 e⁵⁰ x^{rNum/mDen}]`. -/
  rNum : ℕ
  /-- The exponent of the tower: `2 ^ s = m ^ towerMul` for the field `P.E s` of the data. -/
  towerMul : ℕ

namespace ExponentProfile

/-- The profile of the proof of the Riemann hypothesis: `m ≈ x^{1/2}`, `r ≈ e⁵⁰ x^{7/2}`. -/
def rh : ExponentProfile := ⟨2, 7, 22⟩

/-- The profile of the zero-free strip `Re s > 6/7`: `m ≈ x^{1/7}`, `r ≈ e⁵⁰ x^{6/7}`. -/
def strip : ExponentProfile := ⟨7, 6, 22⟩

/-- The profile of the zero-free strip `Re s > 5/6`: `m ≈ x^{1/6}`, `r ≈ e⁵⁰ x^{5/6}`. Here
`k ≈ m⁵` only, so the main term of Theorem B (`New.Filling.HasMainScale`) is not available; the
strip does not use it. The tower is lower, `2 ^ s = m ^ 16`, so that the number of infinite places of
`E` stays below `r⁴ / m²`. -/
def strip56 : ExponentProfile := ⟨6, 5, 16⟩

/-- The profile of the zero-free strip `Re s > 4/5`: `m ≈ x^{1/5}`, `r ≈ e⁵⁰ x^{4/5}`. Here
`k ≈ m⁴` only, so the main term of Theorem B (`New.Filling.HasMainScale`) is not available; the
strip does not use it. The tower is `2 ^ s = m ^ 13`, inside the window `2 ν + 4 ≤ c ≤ 4 ν - 2`
(`12 ≤ c ≤ 14`). -/
def strip45 : ExponentProfile := ⟨5, 4, 13⟩

/-- The profiles for which the proof is carried out: `rh`, `strip`, `strip56` and `strip45`. -/
def IsStandard (pf : ExponentProfile) : Prop :=
  pf = rh ∨ pf = strip ∨ pf = strip56 ∨ pf = strip45

lemma isStandard_strip : strip.IsStandard := .inr (.inl rfl)

lemma isStandard_strip56 : strip56.IsStandard := .inr (.inr (.inl rfl))

lemma isStandard_strip45 : strip45.IsStandard := .inr (.inr (.inr rfl))

/-- The numerical bounds on a standard profile: `2 ≤ mDen ≤ 7` and `rNum ≤ 7`. -/
lemma IsStandard.bounds {pf : ExponentProfile} (h : pf.IsStandard) :
    2 ≤ pf.mDen ∧ pf.mDen ≤ 7 ∧ pf.rNum ≤ 7 := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [rh, strip, strip56, strip45]

/-- The exponent of the tower of a standard profile: `2 ν + 4 ≤ c ≤ 22` and `c + 2 ≤ 4 ν`, with
`c = towerMul` and `ν = rNum`; and `3 ν + 1 ≤ c`, `13 ≤ c`. -/
lemma IsStandard.towerMul_bounds {pf : ExponentProfile} (h : pf.IsStandard) :
    2 * pf.rNum + 4 ≤ pf.towerMul ∧ pf.towerMul ≤ 22 ∧ pf.towerMul + 2 ≤ 4 * pf.rNum ∧
      3 * pf.rNum + 1 ≤ pf.towerMul ∧ 13 ≤ pf.towerMul := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [rh, strip, strip56, strip45]

end ExponentProfile

end New

end
