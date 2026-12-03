module

import Mathlib.Algebra.Order.Star.Int
import Mathlib.MeasureTheory.Integral.Pi
public import Strip.Lib.GLn.SchurModule.SchurOrthogonality
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Strip.Lib.Weil.Unramified.SplitHecke
public import Strip.Lib.Adelic.Unitary.CongruenceLevels
public import Strip.Lib.ClassField.Places.DecompositionCompletion
public import Strip.Lib.Weil.Construction.ThetaJets
import Strip.Lib.Adelic.Reduction.DefiniteClassSums
import Strip.Lib.Adelic.Unitary.RationalPoints
import Strip.Lib.DiscreteSeries.FlenstedJensen.PsiKTypes
import Strip.Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors
import Strip.Lib.GLn.SchurModule.WeylKernel
public import Strip.Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms

/-! # `Strip.Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms`: `Twist` part

The `Twist`-layer declarations of `Strip.Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms` for the overview. -/

@[expose] public section

noncomputable section

section WeightParameter

open MeasureTheory Complex ComplexConjugate Finset Fintype

namespace New

variable {Φ n : Type} [Fintype Φ] [Fintype n]
  {κ : Φ → ℕ → ℕ} {e : Φ → ℤ} {N : ℕ} {l : Φ → HCParam (n := n) 1}

/-! ### Existence of parameters, and cyclicity of the highest vector -/

/-- In rank `N`, for `p + 1 < N`, entries `p` and `p + 1` of the parameter `New.hcParameter`
differ by twice the number `κ w (p + 1)` of columns of height `p + 1`, plus two. -/
lemma hcParameter_sub_succ {N p : ℕ} (w : Φ) (hp : p + 1 < N) :
    hcParameter κ e N w p - hcParameter κ e N w (p + 1) = 2 * κ w (p + 1) + 2 := by
  classical
  have h_row : diagramWeight (fun _ ↦ N) κ (w, p) =
      diagramWeight (fun _ ↦ N) κ (w, p + 1) + κ w (p + 1) := by
    rw [GL.diagramWeight_eq_succ_add, ite_eq_left hp]
  simp only [hcParameter, h_row]
  push_cast
  ring

/-- Let L be a sequence of integers with L(p) − L(p+1) = 2κ_w(p+1) + 2 whenever p + 1 < N. If L
agrees with `New.hcParameter κ e N w` at one index q < N, then it agrees with it at every p < N.
That sequence is the decreasing parameter for rank N, and it has these same steps. -/
lemma hcParameter_eq_of_steps (w : Φ) (L : ℕ → ℤ)
    (h_step : ∀ p : ℕ, p + 1 < N → L p = L (p + 1) + 2 * κ w (p + 1) + 2) {q : ℕ} (hq : q < N)
    (h_agree : L q = hcParameter κ e N w q) :
    ∀ p : ℕ, p < N → hcParameter κ e N w p = L p := by
  -- `L` and `hcParameter κ e N w` have the same steps, so their difference is constant; it is `0`
  -- at `q`.
  have diff_const (p : ℕ) (hp : p < N) :
      L p - hcParameter κ e N w p = L 0 - hcParameter κ e N w 0 := by
    induction p with
    | zero => rfl
    | succ p ih =>
      linarith [ih (Nat.lt_of_succ_lt hp), h_step p hp,
        hcParameter_sub_succ (κ := κ) (e := e) w hp]
  intro p hp
  linarith [diff_const p hp, diff_const q hq]

end New

end WeightParameter

end
