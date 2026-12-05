module

public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
public import Comparison.Lib.Speed
import Comparison.Lib.General.LinearAlgebra.FischerInequality
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
public import Comparison.Lib.General.LinearAlgebra.GramDeterminant

/-! # Gram determinants under a linear map, and completing a family to a basis

The second half of `Comparison.Lib.General.LinearAlgebra.GramDeterminant` (see there for the
overview). It was split off in the layered refactor (stage 3), when it belonged to `Twist`. -/

@[expose] public section

open Module Submodule Real LinearMap Matrix Fintype NormedField InnerProductSpace

open scoped ComplexOrder

namespace New

section Basis

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] [Module.Finite F V]

/-- A linearly independent family `y` in a finite-dimensional space is completed to a basis by
finitely many members `z` of a given spanning set `S`. -/
lemma exists_extend_basis_of_span_eq_top {n : ℕ} {S : Set V} {y : Fin n → V}
    (hy : LinearIndependent F y) (hS : span F S = ⊤) :
    ∃ (n' : ℕ) (z : Fin n' → V),
      (∀ i : Fin n', z i ∈ S) ∧
      LinearIndependent F (Sum.elim y z) ∧
      finrank F V = n + n' := by
  -- Choose a basis `w` of `V ⧸ span y` among the images of members of `S`, and lift it to `z`.
  let Y : Submodule F V := span F (Set.range y)
  obtain ⟨w, hw, -, w_indep⟩ := exists_fun_fin_finrank_span_eq F (Y.mkQ '' S)
  choose z hz hzw using fun i ↦ (Set.mem_image _ _ _).mp (hw i)
  have z_indep : LinearIndependent F (Y.mkQ ∘ z) := by rwa [← funext hzw] at w_indep
  refine ⟨_, z, hz, (linearIndependent_span hy).sumElim_of_quotient z z_indep, ?_⟩
  have image_spans : span F (Y.mkQ '' S) = ⊤ := by simp [span_image, hS, range_mkQ]
  rw [image_spans, finrank_top, ← Y.finrank_quotient_add_finrank, finrank_span_eq_card hy,
    Fintype.card_fin, add_comm]

end Basis

section Gram

variable {W H S : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [Module.Finite ℂ W]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype S] [DecidableEq S]

/-- For a linear map `u` and a family `x` of `dim W` vectors of `W`, the Gram determinant of
`u ∘ x` is that of `x` times `(normDet u) ^ 2`, where `normDet u` is the square root of
`det (u* u)`. -/
lemma det_gram_comp (u : W →ₗ[ℂ] H) (x : S → W) (h_card : finrank ℂ W = card S) :
    (gram ℂ (u ∘ x)).det = u.normDet ^ 2 * (gram ℂ x).det := by
  -- With `X` sending the standard basis to `x`, the two Gram determinants are the squared volumes
  -- of `u ∘ X` and of `X`.
  let e : OrthonormalBasis S ℂ (EuclideanSpace ℂ S) := EuclideanSpace.basisFun S ℂ
  let X : EuclideanSpace ℂ S →ₗ[ℂ] W := e.toBasis.constr ℂ x
  have hX (i : S) : X (e i) = x i := e.toBasis.constr_basis ℂ x i
  have h_comp : (gram ℂ (u ∘ x)).det = (u ∘ₗ X).normDet ^ 2 := by
    simpa [hX, Function.comp_def] using ((u ∘ₗ X).normDet_sq_eq_det_gram e).symm
  have h_id : (gram ℂ x).det = X.normDet ^ 2 := by
    simpa [hX] using (X.normDet_sq_eq_det_gram e).symm
  rw [h_comp, h_id, normDet_comp_of_finrank_eq X u (by simp [h_card]), Complex.ofReal_mul, mul_pow]

end Gram

end New
