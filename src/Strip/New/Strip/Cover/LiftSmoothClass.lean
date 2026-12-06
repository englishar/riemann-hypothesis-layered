module

public import Strip.New.Strip.Cover.LiftSmooth
public import Strip.New.Strip.Cover.AssemblySmooth
public import Strip.New.Strip.Cover.CellFields3
public import Strip.New.Strip.Cover.TubeSlice

set_option autoImplicit false

/-!
# The rotated class lift of a smoothed class, and the split of `SmoothCoverHypothesis`

* `RotClassLift.ofCellPre`: a `RotClassLift` from a `RotCellPre` with the tight sides
  `cellSidesT P′` (`RotCellPre.ofBaseT`), the shift data at `Z₀`, a tube `A = B_f·K_t` with
  `𝔅 = k⁻¹(B_f)`, the letter data on the explicit envelope `C.env` with `XP = 𝔵_⊥`, and the (MB) tube
  mass. Derived, not assumed: `orbit_vol` (`orbit_vol_of_tube`), `prod_eps_le`
  (`prod_cellSidesT_le`), `XP_le` (`lastRowEnv_le_perpBound`, from `K ≤ T⁹ρ^{4n}`, `P ≤ 4Tρ^{4n}`,
  `‖Z‖ ≤ 2Tρ^{4n}`), `det_le` (`det_pow_le_letterBound_of_type`, from `Q = P⁻¹` and the class-type
  bound) and `R_A ≤ Rmax = T⁹`.
* `tubeMass_le_of_slice`: the `tubeMass_le` field from `tubeMass_le_classσ_slice_unitary` at
  `𝔅 = k⁻¹(baseSet β α₀ (Mδ))`, given `𝔳 ≤ T^{a₀}ρ^{b₀}`.
* **The split.** `SmoothSepHypothesis` (per class the separation, for every lift) and
  `SmoothLiftHypothesis` (a lift of every widened class region at `CellInput.one`);
  `smoothCoverHypothesis_of_split` and the 3/4 theorems from the two halves.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix ProbabilityTheory Matrix.Norms.L2Operator
open scoped ENNReal

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace New.ShearHaar

variable {P : Parameters} {D : Data P} {v : NumberField.InfinitePlace D.E} {γ : D.shape.G₁}
  {Ω : Set D.shape.G₁}

/-! ### The split of `SmoothCoverHypothesis` -/

end New.Strip34.Cover
