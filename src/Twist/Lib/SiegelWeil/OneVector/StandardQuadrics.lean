module

public import Strip.Lib.DiscreteSeries.Bruhat.QuadricBlocks
public import Strip.Lib.SiegelWeil.OneVector.FinitePlaceDensity
public import Strip.Lib.SiegelWeil.OneVector.StandardQuadrics

/-! # `Strip.Lib.SiegelWeil.OneVector.StandardQuadrics`: `Twist` part

The `Twist`-layer declarations of `Strip.Lib.SiegelWeil.OneVector.StandardQuadrics`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.SiegelWeil.OneVector.StandardQuadrics` for the overview. -/

@[expose] public section

noncomputable section

namespace New.Floors

open Matrix MeasureTheory Measure ProbabilityTheory ENNReal Fintype FloorGroups Place SemilocalField
  Function

/-! ### The standard form -/

variable {A κ : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A] [Fintype κ]

/-- A finite type with at least two elements has the cardinality of a pair plus a rest. -/
lemma card_eq_card_pair_sum (h : 2 ≤ card κ) : card κ = card (Fin 2 ⊕ Fin (card κ - 2)) := by
  rw [card_sum, card_fin, card_fin, Nat.add_sub_cancel' h]

/-- At a finite place, the standard hermitian form of rank at least two has a basis that begins
with a hyperbolic pair and ends with orthonormal vectors: its Gram matrix is `planeSumGram 1`. -/
lemma IntegralPlace.exists_hyperbolic_basis (h : 2 ≤ card κ) :
    ∃ B : Matrix κ (Fin 2 ⊕ Fin (card κ - 2)) A, Bᴴ * B = planeSumGram 1 := by
  -- Take no additional hyperbolic pairs. The remaining columns form the orthonormal block.
  let ν := Fin (card κ - 2)
  obtain ⟨B, hB, -⟩ := P.exists_split_basis (σ := Empty) (ν := ν)
    (by simpa [ν] using card_eq_card_pair_sum h)
  let cols : Fin 2 ⊕ ν → Fin 2 ⊕ Empty ⊕ ν ⊕ Empty := Sum.map id (Sum.inr ∘ Sum.inl)
  refine ⟨B.submatrix (Equiv.refl κ) cols, ?_⟩
  rw [conjTranspose_submatrix, submatrix_mul_equiv, hB]
  ext (i | i) (j | j) <;> rfl

variable [DecidableEq κ]

/-- Let `A` be a finite place and let `κ` have at least two elements. Let `B` be a basis for the
standard form on `κ → A` with Gram matrix `planeSumGram 1`: a hyperbolic pair, then orthonormal
vectors. It carries the measures `P.quadricMeasure 1 b`, for skew `b`, on the quadrics of norm
`δ⁻¹ b` for `planeSumGram 1` (`δ = P.skewUnit`), to a disintegration of the volume along
`x ↦ x* x`: they are its fiber measures on the quadrics `x* x = δ⁻¹ b`. -/
lemma IntegralPlace.isDisintegration_of_hyperbolic_basis (h_rank : 2 ≤ card κ)
    {B : Matrix κ (Fin 2 ⊕ Fin (card κ - 2)) A} (hB : Bᴴ * B = planeSumGram 1) :
    P.IsDisintegration volume (1 : Matrix κ κ A)
      fun b : skewAdjoint A ↦ (P.quadricMeasure 1 b).map (B *ᵥ ·) :=
  have h_gram : Bᴴ * (1 : Matrix κ κ A) * B = planeSumGram 1 := by rw [Matrix.mul_one, hB]
  have h_det : P.modulus (1 : Matrix κ κ A).det = 1 := by simp
  isDisintegration_map_quadricMeasure h_gram (card_eq_card_pair_sum h_rank) h_det
    conjTranspose_one (mul_one 1)

end New.Floors
