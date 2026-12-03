module

import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.LinearAlgebra.Matrix.Module
import Strip.Lib.General.LinearAlgebra.BlockEmbeddings
import Strip.New.Spanning.Frames.FiniteShells
import Strip.Lib.SiegelWeil.OneVector.SiegelClassSum
import Strip.Lib.SiegelWeil.OneVector.StandardQuadrics
import Strip.New.Spanning.MainTerm.FillingLevel
import Strip.New.Spanning.RemainingTerms.Sum
import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Strip.New.Spanning.Unfolding.SquareExpansion

/-! # `Twist.New.Spanning.Unfolding.MomentBounds`: `Strip` part

The `Strip`-layer declarations of `Twist.New.Spanning.Unfolding.MomentBounds`, split out of it in the layered
refactor (stage 3). See `Twist.New.Spanning.Unfolding.MomentBounds` for the overview. -/

@[expose] public section

namespace New

open Matrix Complex Module InnerProductSpace EuclideanSpace Finset Fintype

attribute [local instance low] Fintype.ofFinite

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

namespace Filling

/-! ### The second moment over the whole group -/

/-- The second moment of a family of blocks at one element `σ`: `unipotentCovolume⁻²` times the sum
of the squared norms of the blocks over `σ`. -/
lemma secondMoment_singleton {V : Type} [NormedAddCommGroup V]
    (A : S.Classes → S.ResidueGL → S.Classes → V) (σ : S.ResidueGL) :
    secondMoment A {σ} = ∑ c : S.Classes, ∑ c' : S.Classes,
      ‖A c σ c'‖ ^ 2 / S.unipotentCovolume ^ 2 :=
  sum_congr rfl fun c _ ↦ sum_congr rfl fun c' _ ↦
    sum_eq_single_of_mem σ (by simp) (by simp +contextual)

/-- The second moment of a family of blocks over a set `Ω` is the sum of its second moments at the
elements of `Ω`. -/
lemma secondMoment_eq_sum_secondMoment_singleton {V : Type} [NormedAddCommGroup V]
    (A : S.Classes → S.ResidueGL → S.Classes → V) (Ω : Set S.ResidueGL) [DecidablePred (· ∈ Ω)] :
    secondMoment A Ω = ∑ s : S.ResidueGL with s ∈ Ω, secondMoment A {s} := by
  simp only [secondMoment_singleton]
  rw [secondMoment, sum_comm_cycle]
  congr!

end Filling

end New
