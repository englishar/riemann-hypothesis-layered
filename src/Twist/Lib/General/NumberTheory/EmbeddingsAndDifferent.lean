module

public import Mathlib.Algebra.AffineMonoid.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.RingTheory.Ideal.Int
import TauCeti.NumberTheory.NumberField.ComplexConjugation.MaximalRealSubfield
import TauCeti.RingTheory.Norm.Quadratic
public import Strip.Lib.Adelic.Adeles.AdditiveCharacter
import TauCeti.RingTheory.DedekindDomain.Different.Basic
public import Strip.Lib.General.NumberTheory.EmbeddingsAndDifferent

/-! # `Strip.Lib.General.NumberTheory.EmbeddingsAndDifferent`: `Twist` part

The `Twist`-layer declarations of `Strip.Lib.General.NumberTheory.EmbeddingsAndDifferent`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.General.NumberTheory.EmbeddingsAndDifferent` for the overview. -/

@[expose] public section

/-! ## Complex embeddings of a totally complex field in conjugate pairs -/

section Embeddings

open NumberField Polynomial ComplexEmbedding InfinitePlace Finset IsTotallyComplex

namespace New.Variety

/-- For a polynomial `P` over a totally complex field, the roots of `P` under the conjugate of an
embedding `σ` are the complex conjugates of its roots under `σ`, with multiplicity. -/
lemma roots_map_conjugate {E : Type*} [Field E] (P : E[X]) (σ : E →+* ℂ) :
    (P.map (conjugate σ)).roots = (P.map σ).roots.map star := by
  -- Conjugating the coefficients of a split polynomial conjugates its roots.
  have h_conj : conjugate σ = (starRingEnd ℂ).comp σ := RingHom.ext (conjugate_coe_eq σ)
  simp only [h_conj, ← Polynomial.map_map, (IsAlgClosed.splits (P.map σ)).roots_map,
    starRingEnd_apply]

end New.Variety

end Embeddings
