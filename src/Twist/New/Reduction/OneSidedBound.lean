module

public import Statements
public import Strip.New.Reduction.Data.AdmissibleData
public import Strip.New.Reduction.OneSidedBound
public import Twist.New.Reduction.MainInequality
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.ZeroReflection -- shake: keep (`RH.New.Main` uses it)
public import Twist.New.ExponentProfile

/-!
# The one-sided bound, and the theorem in half-plane form

For the profile of RH (`ExponentProfile.rh`: `m ∈ [√x, 2 √x]`), the main inequality
`New.star_inequality` holds at every datum once single-lift heights exist (`LiftHeightsExist`).
The one-sided bound and the zero-free half-plane then follow as for the zero-free strips
(`Strip.New.Reduction.OneSidedBound`, with `μ = 2`): the term `log⁶ b / m` gives the exponent
`-1/2 + 6 δ`, so `R_{q₀}(y) ≤ (128 φ(q₀) + 32) y ^ (-1/2 + ε)` for all large real `y`, and the
one-sided criterion gives non-vanishing of Dirichlet `L`-functions in `re s > 1/2`, with the pole
of the principal character at `s = 1` excluded.

Notions from other files:
* `Parameters`: a multiple `q₀ = P.q₀` of `18480` and a prime `d = P.d ≡ q₀ / 2 - 1` modulo `q₀`.
* `primeRemainder d q x`: the remainder `R_q(x) = ∑_{n ≤ x} λ(n) (1/n - 1/x) - log x / φ(q) - c_q`.
* `Data P`: admissible data, among them the scales `x`, `x₁`, `b`, `a = x b`, the number of lifts
  `m` and two finite sets of places of a number field, `Φ_a = D.aPlaces` and `Φ_b = D.bPlaces`.
-/

@[expose] public section

namespace New

/-- Let `q₀ = P.q₀` and `d = P.d` be the modulus and the prime of the parameters `P`. Let
`R_q(y) = primeRemainder d q y = ∑_{n ≤ y} λ(n) (1/n - 1/y) - log y / φ(q) - c_q`. Admissible data
`D` for `P` include scales `x = D.x`, `x₁ = D.x₁` and `b` (`D.logB = log b`) with
`(log b) ^ 100 ≤ x`, `x ^ 1000 ≤ x₁`, `x₁ ^ 100 ≤ b` and `log log b ≥ 100 P.constantBound`, and an
integer `m = D.m` in `[√x, 2 √x]`. Then `R_{q₀}(x) ≤ φ(q₀) log⁶ b / m + |R_{q₀}(x₁)| + log
b · |R₁(x₁)|`. -/
lemma Data.primeRemainder_le (hreg : LiftHeightsExist) {P : Parameters} (D : Data P)
    [Fact (D.profile ≠ .strip56 ∧ D.profile ≠ .strip45)] [D.profile.IsFullScale] :
    primeRemainder P.d P.q₀ D.x ≤ P.q₀.totient * D.logB ^ 6 / D.m +
      |primeRemainder P.d P.q₀ D.x₁| + D.logB * |primeRemainder P.d 1 D.x₁| :=
  D.primeRemainder_le_of_star (star_inequality hreg D)

/-- The main inequality holds at every datum of the profile of RH, once single-lift heights exist. -/
lemma ExponentProfile.hasMainInequality_rh (hreg : LiftHeightsExist) :
    ExponentProfile.rh.HasMainInequality := fun D hD ↦
  haveI : Fact (D.profile ≠ .strip56 ∧ D.profile ≠ .strip45) :=
    ⟨hD ▸ ⟨ExponentProfile.rh_ne_strip56, ExponentProfile.rh_ne_strip45⟩⟩
  haveI : D.profile.IsFullScale := hD ▸ ExponentProfile.isFullScale_rh
  star_inequality hreg D

/-- **Main theorem from single-lift heights**, in half-plane form: if single-lift heights exist for
all data (`LiftHeightsExist`), no Dirichlet `L`-function vanishes in `re s > 1/2` (with `s ≠ 1`
for a principal character). The unconditional `New.grh` is in `RH.New.Interface.Galois.Composite`. -/
theorem grh_of_liftHeightsExist (hreg : LiftHeightsExist) : DirichletLNonvanishingRightOfHalf := by
  intro N _ χ s hs h_pole
  have h_edge : (1 : ℝ) - 1 / (ExponentProfile.rh.mDen : ℝ) = 1 / 2 := by
    norm_num [ExponentProfile.rh]
  exact ExponentProfile.HasMainInequality.dirichletL_ne_zero (ExponentProfile.hasMainInequality_rh hreg)
    ExponentProfile.isStandard_rh N χ s (by rw [h_edge]; exact hs) h_pole

end New
