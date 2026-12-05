module

public import Strip.Lib.SiegelWeil.RallisInner.SharpData
public import Strip.New.UpperBound.Objects.Rows
public import Strip.Lib.Adelic.AutomorphicForms.AutomorphicAsAlgebraic
public import Strip.Lib.Weil.DualPair.GaloisLaw
public import Comparison.New.Reduction.Lattices.Heights

/-! # `Galois.Interface.New.Determinant.Twist.FitTwists`: `Strip` part

The `Strip`-layer declarations of `Galois.Interface.New.Determinant.Twist.FitTwists`, split out of it in the layered
refactor (stage 3). See `Galois.Interface.New.Determinant.Twist.FitTwists` for the overview. -/

@[expose] public section

namespace New.Data

/-!
## The ratio of twisted to untwisted Hecke L-values of a pair

`New.AutChar.L S` omits the Euler factors at `S` and its conjugate. The inverse in the denominator
does not change the L-value (`New.Data.CriticalPair.L_inv`).
-/

section LValueRatio

variable {P : Parameters} {D : Data P}

/-- The trivial twist has the trivial character of `U(1)(𝔸)`. -/
lemma Twist.toAutChar_one : (1 : D.Twist).toAutChar = 1 :=
  rfl

/-- The modulus `Q` of the trivial twist, its finite set of finite places, is empty. -/
lemma Twist.Q_one : (1 : D.Twist).Q = ∅ :=
  rfl

/-- The twist underlying the trivial `m`-fold twist is the trivial twist. -/
lemma MFoldTwist.toTwist_one : (1 : D.MFoldTwist).toTwist = 1 :=
  rfl

/-- Let `D` be admissible data, with CM field `E = D.E` and number of lifts `m = D.m`. The trivial
twist has the trivial character, underlies the trivial `m`-fold twist, and has empty modulus. -/
lemma toAutChar_one_and_toTwist_one_and_Q_one :
    ((1 : D.Twist).toAutChar = 1 ∧ (1 : D.MFoldTwist).toTwist = 1) ∧
      (1 : D.Twist).Q = ∅ :=
  ⟨⟨Twist.toAutChar_one, MFoldTwist.toTwist_one⟩, Twist.Q_one⟩

/-- For a pair `p = (ν, z)`, a tame character `ϑ` and a sign `s` (by default `1`), the ratio
`|L(z, (ν ϑ^s)⁻¹)| / |L(z, ν⁻¹)|`, as a complex number. Both L-functions omit the Euler factors at
the chosen places and their conjugates. The numerator also omits those at the places `Q` of `ϑ` and
their conjugates. -/
noncomputable def CriticalPair.ratio (p : D.CriticalPair) (ϑ : D.TameChar) (s : ℤˣ := 1) : ℂ :=
  (‖(p.character * ϑ.toAutChar ^ (s : ℤ))⁻¹.L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) p.z‖ /
    ‖p.character⁻¹.L {w : FinPlace D.E | D.IsChosen w} p.z‖ : ℂ)

end LValueRatio

/-!
## Lifts, ramified pairs, main pairs and regular families

Valuations at `ι : ℂ ≃ ℚ̄_ℓ` are written as norms: `v_ι (y) ≥ -β_ℓ` reads `‖ι y‖ ≤ exp β` with
`β = β_ℓ log ℓ`.
-/

section FitTwists

open Set Selmer

variable {P : Parameters} (D : Data P)

/-- A pair `p = (ν, z)` is ramified if the tame part `ψ` of `ν`, a character `ψ_w` of the residue
field at each finite place `w` of `E`, is nontrivial exactly at the chosen places, those dividing
the integer `D.piM` of norm `p₀ p₁` of the imaginary quadratic field `K`. -/
def CriticalPair.IsRamified {D : Data P} (p : D.CriticalPair) : Prop :=
  ∀ w : FinPlace D.E, p.tamePart w ≠ 1 ↔ D.IsChosen w

end FitTwists

end New.Data
