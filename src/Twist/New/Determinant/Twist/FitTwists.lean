module

public import Twist.New.Determinant.Norms.AdjointThetaLift
public import Strip.Lib.Weil.DualPair.GaloisLaw
public import Twist.Lib.Adelic.AutomorphicForms.HeckeEigenforms
public import Twist.Lib.Weil.DualPair.KernelLaws
public import Comparison.New.Reduction.Lattices.Heights
public import Strip.New.Determinant.Twist.FitTwists

/-! # `Galois.Interface.New.Determinant.Twist.FitTwists`: `Twist` part

The `Twist`-layer declarations of `Galois.Interface.New.Determinant.Twist.FitTwists`, split out of it in the layered
refactor (stage 3). See `Galois.Interface.New.Determinant.Twist.FitTwists` for the overview. -/

@[expose] public section

namespace New.Data

/-!
## Lifts, ramified pairs, main pairs and regular families

Valuations at `ι : ℂ ≃ ℚ̄_ℓ` are written as norms: `v_ι (y) ≥ -β_ℓ` reads `‖ι y‖ ≤ exp β` with
`β = β_ℓ log ℓ`.
-/

section FitTwists

open Set Selmer

variable {P : Parameters} (D : Data P)

/-- The theta lift `New.Data.singleLift` for the tame character `ϑ` and index `j`, restricted to the
good forms. It takes forms on the hermitian space `W_j = D.spaceW j` of rank `D.r` to forms on the
definite space `V` of rank `D.r + D.t`; `D.descentPair ϑ j` is the datum of this lift. The good
forms are the forms fixed by the principal congruence subgroup at the chosen places that lie in the
image of `D.e₀`, an idempotent of the group algebra of the product of the groups `GL_r (k_w)` over
the residue fields `k_w` of the chosen places. -/
noncomputable abbrev goodLift (ϑ : D.TameChar) (j : ℕ) :
    D.goodForms (D.spaceW j) →ₗ[ℂ] (D.descentPair ϑ j).FormV :=
  D.singleLift ϑ j ∘ₗ (D.goodForms (D.spaceW j)).subtype

/-- A family of `m`-fold twists `θ ι`, one for each prime `ℓ` and `ι : ℂ ≃ ℚ̄_ℓ`, has small ratios
if the modulus of `θ ι` is prime to `ℓ` and, for `1 ≤ j ≤ m`, the `j`-th powers `(θ ι).powTwist j`
and their inverses have, for every ramified pair, inverse ratios of L-values of height at most
`D.x₁`, the second cut-off of the data. -/
structure HasSmallRatios (θ : PrimePadicIso → D.MFoldTwist) : Prop where
  /-- The norm of the modulus of `θ ι` is prime to the prime `ℓ = ι.1` of `ι`. -/
  coprime (ι : PrimePadicIso) : Nat.Coprime ι.prime (θ ι).normQ
  /-- For a ramified pair, the inverse ratios of L-values at the `j`-th powers of the twists
  (`s = 1`) or at their inverses (`s = -1`) form a family of height at most `D.x₁`. -/
  height_le (j : D.LiftIndex) (p : D.CriticalPair) (s : ℤˣ) (hp : p.IsRamified) :
    HeightLe (fun ι : PrimePadicIso ↦ (p.ratio ((θ ι).powTwist j) s)⁻¹) D.x₁

end FitTwists

end New.Data
