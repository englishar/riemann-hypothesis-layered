module

import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter
import TauCeti.NumberTheory.ClassFieldTheory.Global.HasseNorm.Basic
public import Strip.Lib.ClassField.HeckeL.EulerProduct
public import Strip.Lib.ClassField.Local.ArtinMap
import Strip.Lib.Adelic.Hecke.ClassSums
import Strip.Lib.ClassField.Cohomology.TateIndexFormula
import Strip.Lib.ClassField.Global.ArtinMap
import Strip.Lib.ClassField.HeckeL.ContinuationAtOne
import Galois.Discharge.Lib.General.NumberTheory.SUnitsAndClassNumber
public import Galois.Glue.Lib.ClassField.Global.AlbertBrauerHasseNoether
import all Strip.Lib.ClassField.Global.AlbertBrauerHasseNoether
public import Galois.Glue.Lib.ClassField.Places.GaloisDefs

/-! # `Strip.Lib.ClassField.Global.AlbertBrauerHasseNoether`: `Galois.Discharge` part

The `Galois.Discharge`-layer declarations of `Strip.Lib.ClassField.Global.AlbertBrauerHasseNoether`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.ClassField.Global.AlbertBrauerHasseNoether` for the overview. -/

@[expose] public section

/-!
## Symbols of totally positive elements at the real places

`New.IsComplexConj c` says that `c` acts as complex conjugation under some embedding of `Ω` in `ℂ`.
`New.cyclicClass _ χ w` is the class in `H²` of the cocycle `(g, h) ↦ carry (χ g) (χ h) • w`, which
stands for `δχ ∪ w`. For `w` coming from `x : Kˣ` with coefficients `Ωˣ`, it is the symbol `(χ, x)`.
-/

namespace New

open NumberField Complex DiscreteUnits Cohomology QZChar DiscreteModule ComplexEmbedding NeZero
  Units

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K]

/-- In a totally complex field `K` every element `x` is totally positive (`New.IsTotallyPositive`:
`φ x > 0` for every ring homomorphism `φ : K →+* ℝ`), since there is no such `φ`. -/
lemma Cohomology.isTotallyPositive_of_isTotallyComplex [t : IsTotallyComplex K] (x : K) :
    IsTotallyPositive x := by
  intro φ
  -- There is no `φ : K →+* ℝ`: it would give a real embedding of `K` in `ℂ`.
  refine (t.complexEmbedding_not_isReal (ofRealHom.comp φ) ?_).elim
  ext
  simp

variable {c : Γ} [Algebra K Ω] [MulSemiringAction Γ Ω] [G : IsProGalois Γ K Ω]

omit [TopologicalSpace Γ] in
/-- The `l`-adic cyclotomic character `New.cyclotomicChar` is `-1` at a complex conjugation `c`
(`hc`). -/
lemma IsComplexConj.cyclotomicChar_eq_neg_one (hc : IsComplexConj c) (l : ℕ) [Fact (Nat.Prime l)] :
    cyclotomicChar Ω l c = -1 := by
  exact TauCeti.cyclotomicCharacter_eq_neg_one l fun n _ hζ ↦
    hc.smul_mul_eq_one_of_pow_eq_one (pow_ne_zero n (Fact.out : l.Prime).ne_zero) hζ

end New
