module

import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Submodule.CardFinrank
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
public import Strip.Lib.Speed

/-! # `Galois.Discharge.Lib.General.Combinatorics`: `Strip` part

The `Strip`-layer declarations of `Galois.Discharge.Lib.General.Combinatorics`, split out of it in the layered
refactor (stage 3). See `Galois.Discharge.Lib.General.Combinatorics` for the overview. -/

@[expose] public section

/-! ## The q-binomial theorem over the subspaces of a finite vector space -/

section QBinomial

open Finset Module Submodule

-- Finite types of vectors and of subspaces are summed over through `Fintype.ofFinite`.
attribute [local instance low] Fintype.ofFinite

/-- The product of `1 - q ^ l * X` over `0 ≤ l < m`. For `q` the norm of a split place, it is the
Hecke polynomial of the trivial representation in rank `m`. -/
@[simp]
noncomputable abbrev New.SiegelWeil.qPochhammer (q m : ℕ) (X : ℂ) : ℂ :=
  ∏ l ∈ range m, (1 - (q : ℂ) ^ l * X)

/-- The number `(-X) ^ d * q ^ (d choose 2)` attached to a subspace `U` of `k^n` of dimension `d`,
where `q` is the number of elements of `k`. -/
noncomputable abbrev New.heckePolyCoeff {n k : Type*} [Field k] (X : ℂ) (U : Submodule k (n → k)) :
    ℂ :=
  (-X) ^ finrank k U * (Nat.card k : ℂ) ^ (finrank k U).choose 2

open scoped Classical in
/-- The q-binomial theorem for subspaces: for a subspace `W` of `k^n`, with `n` finite and `k` a
field with `q` elements, and for `X : ℂ`, the sum of `(-X) ^ dim U * q ^ (dim U choose 2)`
(`heckePolyCoeff X U`) over the subspaces `U ≤ W` is `∏ l < dim W, (1 - q ^ l * X)`
(`SiegelWeil.qPochhammer q (dim W) X`).

A variant of the finite q-binomial theorem as in Macdonald, with a sum over subspaces in place of
Gaussian binomial coefficients. -/
lemma New.q_binomial_submodule (n k : Type*) [Finite n] [Field k] [Finite k]
    (W : Submodule k (n → k)) (X : ℂ) :
    ∑ U : Submodule k (n → k) with U ≤ W, heckePolyCoeff X U =
      SiegelWeil.qPochhammer (Nat.card k) (finrank k W) X := by
  let q := Fintype.card k
  let d := finrank k W
  let weight (j : ℕ) : ℂ := (-X) ^ j * (q : ℂ) ^ j.choose 2
  -- Submodules below W are the subspaces of W itself.
  have subspaces : (∑ U : Submodule k (n → k) with U ≤ W, heckePolyCoeff X U) =
      ∑ U : Submodule k W, weight (finrank k U) := by
    rw [sum_subtype (p := fun U ↦ U ∈ Set.Iic W) _ (fun U ↦ by simp)]
    symm
    apply Fintype.sum_equiv W.mapIic.toEquiv
    intro T
    change weight (finrank k T) = heckePolyCoeff X (T.map W.subtype)
    unfold heckePolyCoeff
    rw [Nat.card_eq_fintype_card,
      ← (T.equivMapOfInjective W.subtype W.subtype_injective).finrank_eq]
  -- Collect the terms of each dimension and apply the finite q-binomial theorem.
  have ranks (U : Submodule k W) (_ : U ∈ univ) : finrank k U ∈ range (d + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le U.finrank_le)
  rw [subspaces, ← sum_fiberwise_of_maps_to' ranks weight]
  have product := TauCeti.prod_one_add_pow_mul_eq_sum_gaussianBinomial (q : ℂ) (-X) d
  simp only [mul_neg, ← sub_eq_add_neg] at product
  unfold SiegelWeil.qPochhammer
  rw [Nat.card_eq_fintype_card, product]
  apply sum_congr rfl
  intro j _
  rw [sum_const, nsmul_eq_mul, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    TauCeti.card_submodule_finrank_eq_gaussianBinomial]
  rw [show ((TauCeti.gaussianBinomial q d j : ℕ) : ℂ) = TauCeti.gaussianBinomial (q : ℂ) d j
    from TauCeti.map_gaussianBinomial (Nat.castRingHom ℂ) q d j]
  dsimp only [weight]
  ring

end QBinomial
