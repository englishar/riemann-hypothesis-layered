module

import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Separation.CompletelyRegular
public import Strip.Lib.ClassField.Local.ArtinMap
import TauCeti.NumberTheory.RamificationInertia.Galois
public import Strip.Lib.ClassField.Global.ArtinMap
public import Galois.Interface.Lib.Adelic.Adeles.Basic

/-! # `Strip.Lib.ClassField.Global.ArtinMap`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.ClassField.Global.ArtinMap`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.ClassField.Global.ArtinMap` for the overview. -/

@[expose] public section

namespace New

open Module QZChar Set FinPlace IsGalois

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [EmbeddedNumberField K]

/-! ### The global Artin map -/

/- `χ` is a character of `Γ` and `L` a number field over `K`. -/
variable (χ : QZChar Γ) {L : Type} [Field L] [EmbeddedNumberField L] [Algebra K L]
  [MulSemiringAction Γ Ω] [G : IsProGalois Γ K Ω]

attribute [local simp] New.abelianLift_artinMap_eq_finprod

omit [Algebra K L] in
/-- Let `e : L ≃+* K`. Suppose `j` extends `e.symm` and `j (g • z) = h • j z` for every `z`.
If the Artin symbol of `x` over `L` is the class of `h`, then the Artin symbol over `K` of
`x.map (adeleMap e.toRingHom).toMonoidHom` is the class of `g`. -/
lemma artinMap_map_equiv {Δ : Type} [Group Δ] [TopologicalSpace Δ]
    [MulSemiringAction Δ Ω] [IsProGalois Δ L Ω] (e : L ≃+* K)
    {x : (𝔸f L)ˣ} {g : Γ} {h : Δ} (hx : artinMap Δ x = h) (j : Ω →+* Ω)
    (hj : ∀ a : K, j (algebraMap K Ω a) = algebraMap L Ω (e.symm a))
    (hg : ∀ z : Ω, j (g • z) = h • j z) :
    artinMap Γ (x.map (adeleMap e.toRingHom).toMonoidHom) = g := by
  let : Algebra K L := e.symm.toRingHom.toAlgebra
  -- The degree-one norm inverts the inclusion induced by the inverse isomorphism.
  have back : finAdeleIncl K L (adeleMap e.toRingHom x.val) = x.val :=
    adeleMap_ringEquiv_symm_apply_apply e x.val
  have norm : x.map (adeleNorm K L) = x.map (adeleMap e.toRingHom).toMonoidHom := by
    apply Units.ext
    change adeleNorm K L x.val = adeleMap e.toRingHom x.val
    conv_lhs => rw [← back, adeleNorm_finAdeleIncl]
    rw [finrank_of_bijective_algebraMap e.symm.bijective, pow_one]
  rw [← norm]
  exact artinMap_map_adeleNorm hx j hj hg

end New
