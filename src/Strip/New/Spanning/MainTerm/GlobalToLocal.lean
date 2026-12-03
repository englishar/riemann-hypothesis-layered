module

import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Topology.UniformSpace.Uniformizable
import TauCeti.NumberTheory.NumberField.Countable
public import Strip.New.Spanning.Frames.BesselVector
public import Strip.New.Spanning.MainTerm.FillingLevel
import Strip.Lib.DiscreteSeries.Bessel.SchurBound
import Strip.New.Spanning.Unfolding.AmplitudeSums
import Strip.New.Spanning.Unfolding.CutoffIntegral
import Strip.New.Spanning.Unfolding.Link
import Strip.New.Spanning.Unfolding.Packing

/-! # `Twist.New.Spanning.MainTerm.GlobalToLocal`: `Strip` part

The `Strip`-layer declarations of `Twist.New.Spanning.MainTerm.GlobalToLocal`, split out of it in the layered
refactor (stage 3). See `Twist.New.Spanning.MainTerm.GlobalToLocal` for the overview. -/

@[expose] public section

namespace New.Filling

open NumberField MeasureTheory Matrix ENNReal Fintype Floors FloorGroups Function
  ComplexOrder SemilocalField Measure Filter Complex Set

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape}

variable {S : Filling E 𝔰} {T : Finset (FinPlace E)} [T.StarStable] {x : S.GFin}

/-! ### Global against local: levels, moduli and characters -/

variable [P : IntegralPlace (LocProd T)]
  {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5)}

/-- Let `F` be a filling datum at `T` (`hF`): a large lattice datum on the completions at `T` whose
modulus `F.levelUnit` is the component of `M = p₀p₁ = S.ideleM`. Let `M⁻¹` be integral off `T`
(`hM_inv`). A finite adelic point `x` lies in the principal level `K(M)` exactly when it is integral
off `T` and its projection to `T` lies in the group `K(M) = F.congruenceSubgroup`. -/
theorem IsFillingData.mem_principalLevel_iff [hF : S.IsFillingData T F]
    [hM_inv : Fact (S.ideleM⁻¹.val ∈ integralOff T)] :
    x ∈ S.principalLevel ↔ S.IsIntegralOff T x ∧ S.toPlaces T x ∈ F.congruenceSubgroup := by
  rw [principalLevel_eq_unitaryLevel, mem_unitaryLevel_iff hM_inv.out, ← hF.levelUnit_eq]

/-- Let `F` be a filling datum at `T` (`hF`): a large lattice datum on the completions at `T` whose
modulus `F.levelUnit` is the component of `M = p₀p₁ = S.ideleM`. Let `M⁻¹` be integral off `T`
(`hM_inv`). Two elements `k`, `l` of the group `K` of integral points have the same reduction modulo
`M` exactly when their projections to `T` are in the same left coset of
`K(M) = F.congruenceSubgroup`. -/
theorem IsFillingData.reduction_eq_iff [hF : S.IsFillingData T F]
    [hM_inv : Fact (S.ideleM⁻¹.val ∈ integralOff T)] (k l : S.latticeStabilizer) :
    S.reduction k = S.reduction l ↔ (S.toPlaces T k)⁻¹ * S.toPlaces T l ∈ F.congruenceSubgroup := by
  obtain ⟨l, rfl⟩ : ∃ a : S.latticeStabilizer, k * a = l := mul_left_surjective k l
  simpa [principalLevel, mem_latticeStabilizer_iff.mp l.prop] using hF.mem_principalLevel_iff
    (x := l)

/-- Let `F` be a filling datum at `T` (`hF`): a large lattice datum on the completions at `T` whose
modulus `F.levelUnit` is the component of `M = p₀p₁ = S.ideleM`. Let `M⁻¹` be integral off `T`
(`hM_inv`). For a finite adelic point `x` integral off `T`, the character `P.ψ` at the sum of the
simple root coordinates of its projection, divided by `F.levelUnit`, is the unipotent character of
`S` at `x`. -/
theorem IsFillingData.psi_simpleRootSum_eq_unipotentChar [hF : S.IsFillingData T F]
    [hM_inv : Fact (S.ideleM⁻¹.val ∈ integralOff T)] (h_off : S.IsIntegralOff T x) :
    P.ψ (F.levelUnit⁻¹.val * simpleRootSum (S.toPlaces T x)) = S.unipotentChar x := by
  have h_int : S.ideleM⁻¹.val * simpleRootSum x ∈ integralOff T :=
    mul_mem hM_inv.out (sum_mem fun _ _ ↦ h_off.isIntMatrix _ _)
  calc
    _ = S.charOnPlaces T (evalPlaces T (S.ideleM⁻¹.val * simpleRootSum x)) := by
      simp [hF.levelUnit_eq, hF.psi_eq, simpleRootSum, toPlaces, U.map]
    _ = _ := S.charOnPlaces_evalPlaces T h_int

end New.Filling
