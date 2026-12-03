module

import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.GroupTheory.Nilpotent
import Strip.Lib.ClassField.Local.InvariantMap
public import Strip.Lib.ClassField.LocalDuality.KummerFiniteness
import Strip.Lib.ClassField.Places.LocalFields

/-! # `Galois.Discharge.Lib.ClassField.LocalDuality.DualityInequality`: `Strip` part

The `Strip`-layer declarations of `Galois.Discharge.Lib.ClassField.LocalDuality.DualityInequality`, split out of it in the layered
refactor (stage 3). See `Galois.Discharge.Lib.ClassField.LocalDuality.DualityInequality` for the overview. -/

@[expose] public section

namespace New

open DiscreteUnits Cohomology DFunLike DiscreteModule QZChar NeZero QZ Ideal AddSubgroup
  IsLocalGalois Nat Function

variable {Γ k Ω : Type} [Group Γ] [TopologicalSpace Γ] [Field k] [Field Ω] [Algebra k Ω]
  [MulSemiringAction Γ Ω] {A : ValuationSubring Ω} [J : IsLocalGalois Γ k A]
  {l r : ℕ} [Fact l.Prime] {R S : Type} [CommRing R] [CommRing S]
  {M : DiscreteModule R Γ} {N : DiscreteModule S Γ}

/-- Over a local field `k`, a continuous character `χ : Γ → ℚ/ℤ` whose cyclic class `δχ ∪ w` in
`H²(Γ, Ωˣ)` vanishes for every `w` in `kˣ` is zero. -/
lemma Cohomology.char_eq_zero_of_cyclicClass_eq_zero {χ : QZChar Γ}
    (h : ∀ w : Additive kˣ, cyclicClass unitsRep χ (DiscreteUnits.ofBase Γ Ω w) = 0) (g : Γ) :
    χ.val g = 0 := by
  -- The class with invariant `χ g` dies over the fixed field of `ker χ`, since restriction
  -- multiplies the invariant by the index. So it is a symbol `(χ, w)`, hence zero.
  have h_index : (ker χ).index • χ.val g = 0 :=
    congrArg Multiplicative.toAdd
      (by simpa using (ker χ).pow_index_mem g : toHom χ g ^ (ker χ).index = 1)
  obtain ⟨w, hw⟩ : ∃ w : kˣ, classOfInvariant Γ k A (χ.val g) = cyclicClass _ χ
    (ofBase Γ Ω (.ofMul w)) :=
    ((cyclicClass_spec χ).1 _).mp (resH2_classOfInvariant_eq_zero _ h_index)
  -- `classOfInvariant` is injective
  exact (map_eq_zero_iff _ isClassOfInvariant_classOfInvariant.left).mp (hw.trans (h _))

end New
