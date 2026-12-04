module

public import Strip.Lib.Weil.Construction.AdelicRepresentation
public import Strip.Lib.Weil.MixedModel.SchwartzBruhat
import Strip.Lib.General.Measure.HaarNormalisation
import Strip.Lib.Weil.Fock.PolynomialVectors
public import Strip.Lib.Weil.Construction.VacuumProjections

/-! # `Strip.Lib.Weil.Construction.VacuumProjections`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.Weil.Construction.VacuumProjections`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Weil.Construction.VacuumProjections` for the overview. -/

@[expose] public section

noncomputable section

namespace New.Space

section Projections

open MeasureTheory Matrix Set AddChar Prod Heisenberg Rep Gf Circle Fock stdLattice _root_.Sum
  OrthogonalSum Set.Sum IsVacuum

variable {E : Type*} [Field E] [CMType E] [WeilData E] {n : Type*} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} (V : Space E n s) {S : Set (FinPlace E)}
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  (v : Model (realHeisenberg (realSigns E s))) (w : Model (realHeisenberg (realSigns E s)))
  (f f' : 𝒮 V) (L : 𝒮 V →L[ℂ] Y)

/-! ### Real data and the vacuum -/

attribute [local simp] New.Space.finHeisenbergOp_add

/-- The adjoint of `ω g` for `dataInner` is `ω g⁻¹`. -/
lemma dataInner_omega_left (g : G E s) (f f' : 𝒮 V) :
    V.dataInner (V.ω g f) f' = V.dataInner f (V.ω g⁻¹ f') := by
  simp [← V.dataInner_omega g f, rep_apply_apply]

end Projections

end New.Space

end
