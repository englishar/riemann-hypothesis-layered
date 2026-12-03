module

public import Strip.Lib.SiegelWeil.SingularForms.CentreCoefficients
public import Strip.Lib.Weil.DualPair.KernelDecay
public import Strip.Lib.Weil.DualPair.KernelLaws
public import Strip.Lib.Adelic.Unitary.CongruenceLevels
import Strip.Lib.ClassField.HeckeCharacter.SplittingCharacters
import Strip.Lib.ClassField.Local.ArtinMap
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Strip.Lib.General.LinearAlgebra.PartnerAlgebra
public import Strip.Lib.ClassField.HeckeCharacter.TameModulus

/-! # `Strip.Lib.ClassField.HeckeCharacter.TameModulus`: `Twist` part

The `Twist`-layer declarations of `Strip.Lib.ClassField.HeckeCharacter.TameModulus`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.ClassField.HeckeCharacter.TameModulus` for the overview. -/

@[expose] public section

noncomputable section

namespace New

open Ideal MulChar NumberField stdLevel Rows Set Modulus Function AutChar Finset Subgroup

attribute [local instance low] Fintype.ofFinite

section

variable {E n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  {𝔪 : Modulus E} {a : 𝓞 E} (g : GL n 𝔪.ResidueRing) {H : Subgroup (GL n 𝔪.ResidueRing)}

/-! ### Reduction modulo 𝔪 -/

/-- If `a ∈ 𝔪`, the principal level of `a` (the elements of `K₀` congruent to `1` modulo `a`) lies
in the level `𝔪.levelOfSubgroup H` of every subgroup `H`. -/
lemma Modulus.principalLevel_le_levelOfSubgroup (ha : a ∈ 𝔪.ideal) :
    principalLevel n a ≤ 𝔪.levelOfSubgroup H := by
  -- An element of level `a` reduces to `1` modulo `𝔪`, because `a` reduces to `0`.
  intro k hk
  have hk_int : k ∈ stdLevel E n := hk.left
  have h_red : 𝔪.reduction (algebraMap (𝓞 E) (Ô E) a) = 0 := by simpa [← RingHom.mem_ker] using ha
  have h_one : 𝔪.reductionGL ⟨k, hk_int⟩ = 1 := map_eq_one_of_mem_principalLevel hk h_red
  exact ⟨⟨k, hk_int⟩, H.ker_le_comap _ h_one, rfl⟩

/-- `𝔪.levelOfSubgroup H` is a level: it lies in `K₀` and is open. -/
instance instIsLevelLevelOfSubgroup : IsLevel (𝔪.levelOfSubgroup H) where
  le := map_subtype_le _
  -- it contains the open principal level of the norm of `𝔪`
  isOpen := isOpen_mono (principalLevel_le_levelOfSubgroup 𝔪.ideal.absNorm_mem)
    (isOpen_principalLevel (by simp [ne_bot, absNorm_eq_zero_iff]))

end

end New

end
