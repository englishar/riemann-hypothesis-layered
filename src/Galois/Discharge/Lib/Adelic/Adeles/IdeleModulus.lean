module

public import TauCeti.RingTheory.Norm.Units
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField
import TauCeti.NumberTheory.NumberField.Global.Adeles.FiniteBaseChange
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compatibility
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Open
import TauCeti.NumberTheory.LocalField.Haar.AdicCompletion
import TauCeti.NumberTheory.NumberField.Global.Places.PowerClasses
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Haar
import TauCeti.Topology.Algebra.Algebra.Norm
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.TotallySplit
public import Strip.Lib.ClassField.Places.Ideles
public import Strip.Lib.General.NumberTheory.EmbeddingsAndDifferent
import Strip.Lib.Adelic.Adeles.StrongApproximation
public import Twist.Lib.Adelic.Adeles.IdeleModulus
public import Galois.Discharge.Lib.Adelic.Adeles.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.GeneralizedIndex
import TauCeti.NumberTheory.NumberField.Countable

/-! # `Strip.Lib.Adelic.Adeles.IdeleModulus`: `Galois.Discharge` part

The `Galois.Discharge`-layer declarations of `Strip.Lib.Adelic.Adeles.IdeleModulus`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Adelic.Adeles.IdeleModulus` for the overview. -/

@[expose] public section

/-!
## The norm map on finite adeles

For an extension `L / K` of number fields the finite adeles of `L` are a finite free module over
those of `K` (`New.adeleBasis`), so they have an algebra norm `New.adeleNorm`. It is continuous and
extends the field norm, so identities can be checked on the dense field.
-/

section AdeleNorm

open Module Algebra NumberField Units

namespace New

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

variable {K L} in
/-- The adelic coordinates of a diagonal element are its field coordinates viewed as adeles. -/
lemma adeleBasis_repr_algebraMap {ι : Type*} [Fintype ι] (b : Basis ι K L) (x : L) (i : ι) :
    (adeleBasis b).repr (x : 𝔸f L) i = (b.repr x i : 𝔸f K) := by
  simp [adeleBasis, ← adeleCombination_repr b]

/-- For Galois `L / K`, the norm of a finite adele `y` of `L`, included back in the adeles of `L`,
is the product of the images of `y` under the Galois group. -/
lemma finAdeleIncl_adeleNorm [IsGalois K L] :
    ∀ y : 𝔸f L, finAdeleIncl K L (adeleNorm K L y) = ∏ σ : Gal(L/K), adeleMap σ y :=
  -- both sides are continuous, so it suffices to compare them on the dense subset `L`
  denseRange_algebraMap_finAdele.eq (by simp [norm_eq_prod_automorphisms])

variable {K L}

/-- Shows that `adeleNorm K L y` lies in `Ô K` whenever `y ∈ Ô L`. -/
lemma adeleNorm_mem_Ô {y : 𝔸f L} (hy : y ∈ Ô L) : adeleNorm K L y ∈ Ô K := by
  -- `𝓞 L` is dense in `Ô L`, the set `Ô K` is closed, and norms of integers are integers
  refine Set.MapsTo.closure_left ?_ (by fun_prop) isCompact_Ô.isClosed
    (Subtype.dense_iff.1 denseRange_algebraMap_Ô hy)
  simpa using fun a ↦ isIntegral_norm K a.prop

/-- If every component of the finite idele `y` of `L` is a unit of the local integers, that is, `y`
is in `idelesUnitOff ∅`, then every component of its norm to `K` has valuation `1`. -/
lemma v_adeleNorm_eq_one {y : (𝔸f L)ˣ} (hy : y ∈ idelesUnitOff ∅)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) : Valued.v (adeleNorm K L y.val v) = 1 := by
  -- `y` is a unit of `Ô L`, and the norm maps `y` and `y⁻¹` into `Ô K`.
  have h_unit : y.map (adeleNorm K L) ∈ (Ô K).units :=
    (idelesUnitOff_empty.le hy).imp adeleNorm_mem_Ô adeleNorm_mem_Ô
  exact mem_idelesUnitOff.1 (idelesUnitOff_empty.ge h_unit) v (Set.notMem_empty v)

variable [IsCMField K] [IsCMField L]

/-- For an extension `L / K` of CM fields, the norm `adeleNorm K L` of finite adeles commutes with
complex conjugation, written `star`. -/
@[simp]
lemma adeleNorm_star (z : 𝔸f L) : adeleNorm K L (star z) = star (adeleNorm K L z) := by
  -- conjugation on both rings of adeles is compatible with the inclusion, so it respects the norm
  rw [norm_eq_of_equiv_equiv starRingAut starRingAut (RingHom.ext (adeleMap_star _)) (star z)]
  simp [RingEquiv.symm_apply_eq]

/-- For CM fields the norm of finite ideles commutes with conjugation. -/
lemma units_map_adeleNorm_star (w : (𝔸f L)ˣ) :
    map (adeleNorm K L) (star w) = star (w.map (adeleNorm K L)) := Units.ext (adeleNorm_star w.val)

end New

end AdeleNorm
