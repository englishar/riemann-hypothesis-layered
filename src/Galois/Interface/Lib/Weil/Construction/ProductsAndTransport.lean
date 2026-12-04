module

import Mathlib.RingTheory.Coalgebra.CoassocSimps
public import Strip.Lib.Weil.Construction.AdelicRepresentation
import Strip.Lib.Adelic.Adeles.StrongApproximation
import Strip.Lib.Adelic.Unitary.RationalPoints
public import Strip.Lib.Weil.Construction.ProductsAndTransport

/-! # `Strip.Lib.Weil.Construction.ProductsAndTransport`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.Weil.Construction.ProductsAndTransport`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Weil.Construction.ProductsAndTransport` for the overview. -/

@[expose] public section

noncomputable section

namespace New

section DataProduct

open NumberField Matrix Fock Function Heisenberg Rep Sum OrthogonalSum G

variable {E : Type*} [Field E] [CMType E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {n₂ : Type*} [Fintype n₂] [DecidableEq n₂] {s₂ : n₂ → ℤˣ}
  {n₁ : Type*} [Fintype n₁] [DecidableEq n₁] {s₁ : n₁ → ℤˣ}
  {e : n₁ ⊕ n₂ ≃ n} (hs : s ∘ e = s₁ ⊕ᵥ s₂) {V : Space E n s} {V₁ : Space E n₁ s₁}
  {V₂ : Space E n₂ s₂}

variable [WeilData E]

include hs

/-! ### The product of data -/

namespace Space

/-- On the underlying integrable functions, (f₁ ⊠ f₂)(x) = f₁(x₁) f₂(x₂), where x₁ and x₂ are the
two parts of the vector x. -/
lemma boxProd_val (f₁ : 𝒮 V₁) (f₂ : 𝒮 V₂) (x : n → 𝔸 E) :
    (boxProd (V := V) hs f₁ f₂).val x = f₁.val (x ∘ e ∘ inl) * f₂.val (x ∘ e ∘ inr) :=
  tmul_apply _ f₁ f₂ x

end Space

end DataProduct

end New

end
