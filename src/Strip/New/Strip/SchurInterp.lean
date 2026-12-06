module

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

/-!
# Interpolation through a projection that commutes with the derivatives
(abstract form)

In a complex inner product space `H`, let `Q` be an orthogonal projection (self-adjoint and
idempotent), and `v : List α → H` a family of vectors indexed by words such that every letter can be
moved from the first slot of `⟪·, Q ·⟫` to the second at the price of a unimodular scalar and the
dagger `dag` of the letter (Lemma 5.2):
`⟪v (l :: u), Q (v u')⟫ = -(s l) * ⟪v u, Q (v (dag l :: u'))⟫`. Then (Proposition 5.3)

  `‖Q (v w)‖ ^ 2 ≤ ‖Q (v [])‖ * ‖v ((w.map dag).reverse ++ w)‖`.

Also the derivative step of Lemma 5.2: if `⟪c s, Q (c' s)⟫` is constant along two differentiable
curves, then `⟪c' 0, Q c'_0⟫ + ⟪c_0, Q d'⟫ = 0` (`inner_deriv_add_inner_deriv_eq_zero`).
-/

@[expose] public section

noncomputable section

namespace New.SchurInterp

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- An orthogonal projection, in the form used here: self-adjoint for the inner product and
idempotent. -/
structure IsOrthProj (Q : H →L[ℂ] H) : Prop where
  adjoint : ∀ x y : H, ⟪Q x, y⟫_ℂ = ⟪x, Q y⟫_ℂ
  idem : ∀ x : H, Q (Q x) = Q x

lemma IsOrthProj.inner_self_eq {Q : H →L[ℂ] H} (hQ : IsOrthProj Q) (x : H) :
    ⟪Q x, Q x⟫_ℂ = ⟪x, Q x⟫_ℂ := by
  rw [hQ.adjoint, hQ.idem]

lemma IsOrthProj.norm_sq_eq {Q : H →L[ℂ] H} (hQ : IsOrthProj Q) (x : H) :
    ‖Q x‖ ^ 2 = ‖⟪x, Q x⟫_ℂ‖ := by
  rw [← hQ.inner_self_eq, inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

lemma IsOrthProj.norm_le {Q : H →L[ℂ] H} (hQ : IsOrthProj Q) (x : H) : ‖Q x‖ ≤ ‖x‖ := by
  have h := hQ.norm_sq_eq x
  have h2 : ‖⟪x, Q x⟫_ℂ‖ ≤ ‖x‖ * ‖Q x‖ := norm_inner_le_norm _ _
  rcases (norm_nonneg (Q x)).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  · nlinarith

variable {α : Type*}

/-- Moving all letters of `w` across: `|⟪v w, Q (v u')⟫| = |⟪v [], Q (v (w† ++ u'))⟫|`. -/
lemma norm_inner_word_eq (Q : H →L[ℂ] H) (v : List α → H) (dag : α → α) (s : α → ℂ)
    (hs : ∀ l, ‖s l‖ = 1)
    (h_parts : ∀ l u u', ⟪v (l :: u), Q (v u')⟫_ℂ = -(s l) * ⟪v u, Q (v (dag l :: u'))⟫_ℂ) :
    ∀ (w u' : List α),
      ‖⟪v w, Q (v u')⟫_ℂ‖ = ‖⟪v [], Q (v ((w.map dag).reverse ++ u'))⟫_ℂ‖
  | [], u' => by simp
  | l :: w, u' => by
    rw [h_parts, norm_mul, norm_neg, hs, one_mul, norm_inner_word_eq Q v dag s hs h_parts w]
    simp

/-- **Proposition 5.3 (interpolation)**, abstract form:
`‖Q (v w)‖² ≤ ‖Q (v [])‖ · ‖v (w†w)‖` with `w†w = (w.map dag).reverse ++ w`. -/
theorem norm_sq_proj_word_le {Q : H →L[ℂ] H} (hQ : IsOrthProj Q) (v : List α → H) (dag : α → α)
    (s : α → ℂ) (hs : ∀ l, ‖s l‖ = 1)
    (h_parts : ∀ l u u', ⟪v (l :: u), Q (v u')⟫_ℂ = -(s l) * ⟪v u, Q (v (dag l :: u'))⟫_ℂ)
    (w : List α) :
    ‖Q (v w)‖ ^ 2 ≤ ‖Q (v [])‖ * ‖v ((w.map dag).reverse ++ w)‖ := by
  rw [hQ.norm_sq_eq, norm_inner_word_eq Q v dag s hs h_parts w w, ← hQ.adjoint]
  exact norm_inner_le_norm _ _

/-- **The derivative step of Lemma 5.2**: if `s ↦ ⟪c s, Q (c' s)⟫` is constant and `c`, `c'` are
differentiable at `0`, then `⟪d, Q (c' 0)⟫ + ⟪c 0, Q d'⟫ = 0`. -/
theorem inner_deriv_add_inner_deriv_eq_zero (Q : H →L[ℂ] H) {c c' : ℝ → H} {d d' : H}
    (hc : HasDerivAt c d 0) (hc' : HasDerivAt c' d' 0)
    (h_const : ∀ s : ℝ, ⟪c s, Q (c' s)⟫_ℂ = ⟪c 0, Q (c' 0)⟫_ℂ) :
    ⟪d, Q (c' 0)⟫_ℂ + ⟪c 0, Q d'⟫_ℂ = 0 := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  have h1 : HasDerivAt (fun s ↦ ⟪c s, Q (c' s)⟫_ℂ) (⟪c 0, Q d'⟫_ℂ + ⟪d, Q (c' 0)⟫_ℂ) 0 :=
    HasDerivAt.inner ℂ hc ((Q.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hc')
  have h2 : HasDerivAt (fun s ↦ ⟪c s, Q (c' s)⟫_ℂ) 0 0 := by
    simpa [funext h_const] using hasDerivAt_const (0 : ℝ) (⟪c 0, Q (c' 0)⟫_ℂ)
  rw [add_comm]
  exact h1.unique h2

end New.SchurInterp
