module

public import TauCeti.Analysis.InnerProductSpace.ArrowTriangle.Basic
public import Strip.New.UpperBound.Objects.RowChain
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Basic

/-! # `Twist.New.Determinant.Chain.TriangleNorms`: `Strip` part

The `Strip`-layer declarations of `Twist.New.Determinant.Chain.TriangleNorms`, split out of it in the layered
refactor (stage 3). See `Twist.New.Determinant.Chain.TriangleNorms` for the overview. -/

@[expose] public section

/-! ## Commutation along chains from square moduli -/

namespace New.Exchange

open Finset TauCeti.ArrowTriangle

variable {I : Type} {F : ℕ → ℕ → Type} [∀ i n, NormedAddCommGroup (F i n)]
  [∀ i n, InnerProductSpace ℂ (F i n)]
  {m : ℕ} {w : I → ℕ → ℝ} {M : (I → ℂ) → (I → ℝ) → Prop}
  {L : ℕ → ℕ → I → ℝ}
  {a : I → ∀ i n, F i n →ₗ[ℂ] F i (n + 1)}
  {d : I → ∀ i n, F i (n + 1) →ₗ[ℂ] F (i + 1) n}

/-- The weighted chain is the composite of the weighted arrows. -/
lemma weightedChain_eq_compUpTo (t : I) (i n : ℕ) :
    weightedChain w a t i n = compUpTo (fun k ↦ (w t k : ℂ) • a t i k) n := by
  induction n with
  | zero => ext y; simp [compUpTo_zero_apply]
  | succ n ih => ext y; simp [compUpTo_succ_apply, ih]

end New.Exchange
