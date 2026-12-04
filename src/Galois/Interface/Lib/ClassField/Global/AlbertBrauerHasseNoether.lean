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
import Strip.Lib.General.NumberTheory.ImaginaryQuadraticField
public import Strip.Lib.ClassField.Global.AlbertBrauerHasseNoether

/-! # `Strip.Lib.ClassField.Global.AlbertBrauerHasseNoether`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.ClassField.Global.AlbertBrauerHasseNoether`, split out of it in the layered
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

variable {c : Γ} [Algebra K Ω] [MulSemiringAction Γ Ω] [G : IsProGalois Γ K Ω]

variable (Γ) in
/-- If the field `K` has a real place `w`, some `c` in `Γ` acts on the field `Ω` (`New.Ω`,
the algebraic closure of `ℚ`) as complex conjugation (`New.IsComplexConj`: under some embedding
`j : Ω →+* ℂ`, `j (c • x)` is the complex conjugate of `j x`). -/
lemma exists_isComplexConj {w : InfinitePlace K} (hw : w.IsReal) :
    ∃ c : Γ, IsComplexConj c := by
  -- An extension `j` of the real embedding to `Ω` and its conjugate agree on `K`, so they differ
  -- by an element `c` of `Γ`.
  let j : Ω →+* ℂ := lift Ω w.embedding
  have h_agree : j.comp (algebraMap K Ω) = (star j).comp (algebraMap K Ω) := by aesop
  obtain ⟨c, hc⟩ := exists_apply_smul_eq_of_comp_algebraMap_eq Γ (K := K) j (star j) h_agree
  exact ⟨c, j, hc⟩

end New

/-!
## Albert–Brauer–Hasse–Noether with a stronger hypothesis at real places

Γ is the Galois group of an algebraic closure Ω of a number field K, and χ is a character of Γ
(`New.QZChar`). L is the field cut out by χ, that is, the fixed field of its kernel. The local
symbol of x at v is `New.QZChar.abelianLift χ (New.artinAt Γ v x)`, and `New.adeleNorm` is the
adelic norm.
-/

namespace New

open Ideal NumberField Cohomology Units NeZero Algebra QZChar

variable {Γ K L : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] [Field L]
  [NumberField L] [Algebra K L]

attribute [local simp] New.map_adeleNorm_principalIdele

variable [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω] [Algebra L Ω]
  [IsScalarTower K L Ω] {χ : QZChar Γ} [IsProGalois (ker χ) L Ω]

open InfinitePlace Subgroup Finset Nat DiscreteModule MulSemiringAction Function

/-- Let f : E → G be a homomorphism to a commutative group, J, N subgroups of G with f(E)·J = G,
and U = f⁻¹J. Then [G : f(E)(N ∩ J)] · [U : U ∩ f⁻¹N] = [J : J ∩ N]. -/
lemma relIndex_mul_index_sup {E G : Type*} [Group E] [CommGroup G] {f : E →* G} {J N : Subgroup G}
    {U : Subgroup E} (h_top : f.range ⊔ J = ⊤) (h_mem : ∀ {x : E}, f x ∈ J ↔ x ∈ U) :
    (N.comap f).relIndex U * (f.range ⊔ N ⊓ J).index = N.relIndex J := by
  -- The tower formula for the subgroups `N ⊓ J ≤ (N ⊓ J ⊔ f.range) ⊓ J ≤ J`; its two steps
  -- are the two factors on the left.
  obtain rfl : J.comap f = U := Subgroup.ext fun _ ↦ h_mem
  -- Upper step: joining `J` to `N ⊓ J ⊔ f.range` gives all of `G`.
  have h_relIndex_upper : (N ⊓ J ⊔ f.range).relIndex J = (f.range ⊔ N ⊓ J).index := by
    rw [← relIndex_sup_left J, sup_comm (N ⊓ J), sup_assoc, sup_of_le_right (inf_le_right (a := N)),
      h_top, relIndex_top_right]
  -- Lower step: by the modular law the middle group is `N ⊓ J ⊔ f.range ⊓ J`, and
  -- `f.range ⊓ J` is the image of `U`.
  have h_relIndex_lower :
      (N ⊓ J).relIndex ((N ⊓ J ⊔ f.range) ⊓ J) = (N.comap f).relIndex (J.comap f) := by
    rw [sup_inf_assoc_of_le _ inf_le_right, relIndex_sup_left, ← map_comap_eq, ← relIndex_comap,
      N.comap_inf, inf_relIndex_right]
  rw [← h_relIndex_upper, ← h_relIndex_lower, relIndex_inf_mul_relIndex,
    inf_of_le_left le_sup_left, inf_relIndex_right]

end New
