module

import Mathlib.Topology.Sheaves.Presheaf
public import Strip.Lib.Weil.Construction.ProductsAndTransport
public import Strip.Lib.Weil.Construction.VacuumProjections
import Strip.Lib.General.Measure.HaarNormalisation
public import Twist.Lib.Weil.MixedModel.NamedData
public import Galois.Interface.Lib.Weil.Construction.ProductsAndTransport

/-! # `Strip.Lib.Weil.MixedModel.NamedData`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.Weil.MixedModel.NamedData`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Weil.MixedModel.NamedData` for the overview. -/

@[expose] public section

noncomputable section

/-!
## Names under changes of coordinates and products of data

Names on the vacuum are transported by a change of coordinates
(`New.CoordChange.map_schrodingerOp`).
-/

namespace New

open NumberField Matrix Finset Submodule Space Heisenberg

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
  {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} {V : Space E n s} {V₁ : Space E n₁ s₁} {V₂ : Space E n₂ s₂}
  {S : Set (FinPlace E)} {Ψ : (n₁ → 𝔸f E) → ℂ} {Ψ' : (n₂ → 𝔸f E) → ℂ}
  {e : n₁ ⊕ n₂ ≃ n} (hs : s ∘ e = s₁ ⊕ᵥ s₂)

/-- The projection P^S commutes with products of data: the product `V.boxProd hs` (the product of
the underlying functions, for a splitting `e : n₁ ⊕ n₂ ≃ n` of the coordinates compatible with the
signs, `hs`) of the projected vectors of `V₁` and `V₂` is the projection of their product. -/
lemma Space.boxProd_projOn (f₁ : 𝒮 V₁) (f₂ : 𝒮 V₂) :
    V.boxProd hs (V₁.projOn S f₁) (V₂.projOn S f₂) = V.projOn S (V.boxProd hs f₁ f₂) := by
  classical
  -- The coefficient function of a product is the product of the coefficient functions, and
  -- `projOn S` multiplies a coefficient function by the indicator of a box.
  refine IsVacuum.ext fun x ↦ ?_
  rw [projOn_val, boxProd_val, boxProd_val]
  -- A vector lies in the box for `n` iff its two parts lie in the boxes for `n₁` and `n₂`.
  -- (`using!`: one condition reads the finite coordinates of `x` at `e (.inl a)`, the other those
  -- of the part `x ∘ e ∘ .inl` at `a`; these agree only by unfolding)
  simpa [projOn_val, reindex_equiv e, ← ite_and, mem_integralBox] using! if_congr and_comm rfl rfl

end New

end
