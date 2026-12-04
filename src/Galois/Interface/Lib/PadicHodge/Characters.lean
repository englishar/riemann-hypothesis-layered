module

import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.PicardGroup
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Separation.CompletelyRegular
import TauCeti.FieldTheory.Galois.IsometricAction
public import Strip.Lib.Weil.Unramified.SplitHecke
public import Strip.Lib.Adelic.Unitary.CongruenceLevels
public import Strip.Lib.ClassField.HeckeL.EulerProduct
import Strip.Lib.ClassField.Global.ArtinMap
import Galois.Interface.Lib.ClassField.Global.ExistenceTheorem
import Strip.Lib.ClassField.Global.NormTheorems
import Strip.Lib.ClassField.HeckeL.ContinuationAtOne
import Strip.Lib.ClassField.Places.LocalFields
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Smooth.AdicCompletion
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
public import Galois.Interface.Lib.ClassField.Local.ArtinMap
public import Galois.Interface.Lib.General.NumberTheory.PadicLimitsValuation

/-! # `Galois.Proof.Lib.PadicHodge.Characters`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Galois.Proof.Lib.PadicHodge.Characters`, split out of it in the layered
refactor (stage 3). See `Galois.Proof.Lib.PadicHodge.Characters` for the overview. -/

@[expose] public section

/-!
## p-adic avatars of algebraic Hecke characters

Let `K` be a totally complex number field with absolute Galois group `Γ`, and fix `ι : ℂ ≃ ℚ̄_p`. An
algebraic Hecke character (`New.AlgHeckeChar`) is a pair `(θ, n)`: a character of the finite ideles
with open kernel (`θ.character` in the code) and integers `n σ` (`θ.infinityType σ`), with
`θ x = ∏ σ, σ x ^ (-n σ)` on `Kˣ`. Correcting `ι ∘ θ` at the places above `p` gives a character that
is trivial on `Kˣ`, so it comes from `Γ` by `New.exists_comp_artinMap`.
-/

namespace New

open NumberField Subgroup Finset

variable {K : Type} [Field K] [EmbeddedNumberField K] {p : ℕ} [Fact p.Prime] [PadicIso p]
  [IsTotallyComplex K] (θ : AlgHeckeChar K)

/-- There is a homomorphism `av` from algebraic Hecke characters `(θ, n)` to characters of `Γ` with
values in `ℚ̄_pˣ` such that (a) `av θ` is continuous and (b) if `g` maps to the Artin symbol of the
finite idele `x`, then `av θ g = ι (θ x) * ∏ σ, (ι σ x) ^ n σ`. Here `Γ = Gal(Ω/K)` with `Ω` an
algebraic closure of `K`, and `ι` is the fixed isomorphism `ιℓ : ℂ ≃ ℚ̄_p`, `θ x` is
`θ.character x`, `n σ` is `θ.infinityType σ`, and `ι σ x` (written with `adeleExtension`) is the
image of the component of `x` at the prime induced by `ι ∘ σ`.

A case of Weil's construction of Galois characters attached to algebraic Hecke characters, for `K`
totally complex. -/
lemma exists_avatar :
    ∃ av : AlgHeckeChar K →* Gal(Ω/K) →* (PadicAlgCl p)ˣ, ∀ θ : AlgHeckeChar K,
      -- (a) the avatar is continuous
      Continuous (av θ) ∧
      -- (b) its value on the Artin symbol of an idele `x`
      ∀ (x : (𝔸f K)ˣ) (g : Gal(Ω/K)), artinMap Gal(Ω/K) x = ⟦g⟧ →
        (av θ g).val = ιℓ (θ.character x) *
          ∏ σ : K →+* ℂ, adeleExtension (ιℓ.toRingHom.comp σ) x ^ θ.infinityType σ := by
  -- The right-hand side `ψ θ` is a continuous character of the ideles, trivial on `Kˣ`, so it
  -- factors through the Artin map by `exists_comp_artinMap`.
  let ψ (θ : AlgHeckeChar K) : (𝔸f K)ˣ →* (PadicAlgCl p)ˣ :=
    (Units.map ιℓ).comp θ.character * ∏ σ : K →+* ℂ,
      Units.map (adeleExtension (ιℓ.toRingHom.comp σ)).toMonoidHom ^ θ.infinityType σ
  have hψ_cont (θ : AlgHeckeChar K) : Continuous (ψ θ) := by
    -- `θ` has open kernel, and the embeddings `adeleExtension` are continuous.
    refine .mul
      (MonoidHom.continuous_of_isOpen_ker _ (isOpen_mono (fun x hx ↦ ?_) θ.property.1)) ?_
    · simp [MonoidHom.mem_ker.1 hx]
    · simp only [MonoidHom.coe_finsetProd, Finset.prod_fn]
      exact continuous_finsetProd _ fun σ _ ↦ (continuous_adeleExtension _).units_map.zpow _
  have hψ_rat (θ : AlgHeckeChar K) (x : Kˣ) : ψ θ (principalIdele x) = 1 := by
    -- `θ x = ∏ σ, σ x ^ (-n σ)` cancels the product.
    have h_rat : (θ.character (principalIdele x)).val = ∏ σ : K →+* ℂ, σ x ^ (-θ.infinityType σ) :=
      θ.property.2 x
    simp [ψ, Units.ext_iff, h_rat, prod_eq_zero_iff, zpow_ne_zero]
  have h_factor (θ : AlgHeckeChar K) : ∃ μ : Gal(Ω/K) →* (PadicAlgCl p)ˣ, Continuous μ ∧
      ∀ (x : (𝔸f K)ˣ) (g : Gal(Ω/K)), artinMap Gal(Ω/K) x = ⟦g⟧ → μ g = ψ θ x :=
    exists_comp_artinMap Gal(Ω/K) (ψ θ) (hψ_cont θ) (hψ_rat θ)
  choose μ hμ_cont hμ using h_factor
  -- The Artin map is onto, so `μ θ` is determined by `ψ θ`, which is multiplicative in `θ`.
  have hμ_mul (θ θ' : AlgHeckeChar K) : μ (θ * θ') = μ θ * μ θ' := by
    ext g : 1
    obtain ⟨x, hx⟩ := artinMap_surjective Gal(Ω/K) ⟦g⟧
    have hψ_mul : ψ (θ * θ') x = ψ θ x * ψ θ' x := by
      simpa [ψ, AlgHeckeChar.character, AlgHeckeChar.infinityType, zpow_add, prod_mul_distrib]
        using mul_mul_mul_comm ..
    rw [MonoidHom.mul_apply, hμ _ x g hx, hμ θ x g hx, hμ θ' x g hx, hψ_mul]
  exact ⟨.mk' μ hμ_mul, fun θ ↦ ⟨hμ_cont θ, fun x g hg ↦ by simp [ψ, hμ θ x g hg]⟩⟩

namespace AlgHeckeChar

/-- The p-adic avatar: a chosen homomorphism sending the algebraic Hecke character (θ, n) to the
continuous character μ of Γ with μ(Art x) = ι(θ(x)) ∏_σ (ισ)(x)^{n_σ}. Here ι is `ιℓ` and (ισ)(x) is
the image under ισ of the component of x at the prime induced by ισ. Its defining properties are
`continuous_avatar` and `avatar_apply_of_artinMap_eq`. -/
noncomputable def avatar : AlgHeckeChar K →* Gal(Ω/K) →* (PadicAlgCl p)ˣ :=
  (exists_avatar (K := K)).choose

end AlgHeckeChar

end New
