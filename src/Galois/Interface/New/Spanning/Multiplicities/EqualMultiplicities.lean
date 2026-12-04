module

import TauCeti.LinearAlgebra.Charpoly.Trace
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import Mathlib.Data.Rat.Cast.OfScientific
import Mathlib.LinearAlgebra.PID
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
public import Twist.New.Determinant.Norms.AdjointThetaLift
import Twist.Lib.Adelic.TraceFormula.CuspidalComparison
import Twist.Lib.Adelic.TraceFormula.CuspidalType
import Strip.New.Reduction.Data.Sizes
public import Twist.New.Spanning.Multiplicities.EqualMultiplicities
public import Strip.Lib.General.Algebra.BezoutFlat
public import Galois.Interface.New.Spanning.Multiplicities.HeckeEigensystems

/-! # `Twist.New.Spanning.Multiplicities.EqualMultiplicities`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Twist.New.Spanning.Multiplicities.EqualMultiplicities`, split out of it in the layered
refactor (stage 3). See `Twist.New.Spanning.Multiplicities.EqualMultiplicities` for the overview. -/

@[expose] public section

namespace New

namespace Data

open Module Submodule LinearMap Gf MonoidAlgebra Representation

variable {P : Parameters} (D : Data P) {s s' : D.RowIndex → ℤˣ}

variable (V : Space D.E D.RowIndex s) (V' : Space D.E D.RowIndex s')
  [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
  [hs' : ∀ v : D.Φ, (toHCParam s' (D.paramW v)).HasGap D.gap]

open scoped Classical in
/-- Let `V` be a hermitian space with signs `s`, such that for each `v : D.Φ` the doubled parameter
`toHCParam s (D.paramW v)` has gap `D.gap` (`HasGap`). If `T` in `D.heckeAlgebra`, a spherical Hecke
operator away from the level, is `1` on `D.eigenPart V q` and `0` on `D.eigenPart V d` for `d ≠ q`,
then its trace on the good forms is the dimension of the good forms in `D.eigenPart V q`. -/
lemma trace_heckeOnGood_eq_finrank {T : D.heckeAlgebra} {q : FinPlace D.E × ℕ → ℂ}
    (hT : ∀ d : FinPlace D.E × ℕ → ℂ, ∀ y ∈ D.eigenPart V d, T.val V y = if d = q then y else 0) :
    trace ℂ (D.goodForms V) (D.heckeOnGood V T) =
      finrank ℂ (D.goodForms V ⊓ D.eigenPart V q : Submodule ℂ (D.principalForms V)) := by
  -- `T` maps each eigenpart into the `q`-part, and the eigenparts span.
  have h_le : ⨆ d, D.eigenPart V d ≤ (D.eigenPart V q).comap (T.val V) := by
    refine iSup_le fun d y hy ↦ ?_
    rw [mem_comap, hT d y hy]
    aesop
  have h_proj : IsProj ((D.goodForms V ⊓ D.eigenPart V q).comap (D.goodForms V).subtype)
      (D.heckeOnGood V T) := by
    refine ⟨fun y ↦ mem_inf.2 ⟨(D.heckeOnGood V T y).prop,
      h_le ((D.iSup_eigenPart_eq_top V).ge mem_top)⟩,
      fun y ⟨_, hy_eigen⟩ ↦ Subtype.ext ?_⟩
    rw [coe_heckeOnGood_apply, hT q y hy_eigen, ite_eq_left rfl]
  rw [h_proj.trace, (comapSubtypeEquivOfLe inf_le_left).finrank_eq]

/-- Let `V`, `V'` be hermitian spaces with signs `s`, `s'`, which may differ, and let the parameter
`D.paramW` have gap `D.gap` for both. For each eigensystem `q`, the good forms with eigensystem `q`
on `V` and on `V'` make up spaces of the same dimension. -/
theorem finrank_goodForms_inf_eigenPart_eq (q : FinPlace D.E × ℕ → ℂ) :
    finrank ℂ (D.goodForms V ⊓ D.eigenPart V q : Submodule ℂ (D.principalForms V)) =
      finrank ℂ (D.goodForms V' ⊓ D.eigenPart V' q : Submodule ℂ (D.principalForms V')) := by
  classical
  -- Finitely many eigensystems occur for `V` or `V'`, and one Hecke operator projects both spaces
  -- of forms onto their `q`-parts.
  let F : Finset (FinPlace D.E × ℕ → ℂ) :=
    ((D.finite_setOf_inf_eigenPart_ne_bot V ⊤).union
      (D.finite_setOf_inf_eigenPart_ne_bot V' ⊤)).toFinset
  obtain ⟨T, hT⟩ := D.exists_hecke_proj_eigenPart q F
  -- `T` acts as the projection also on the eigenparts outside `F`, as these are zero.
  have h_proj {s : D.RowIndex → ℤˣ} (W : Space D.E D.RowIndex s)
      (hF : ∀ d ∉ F, D.eigenPart W d = ⊥) (d : FinPlace D.E × ℕ → ℂ) :
      ∀ y ∈ D.eigenPart W d, T.val W y = if d = q then y else 0 := fun y hy ↦ by
    by_cases hd : d ∈ F
    · exact hT d (Finset.mem_insert_of_mem hd) y hy
    · simp [(Submodule.mem_bot ℂ).1 ((hF d hd).le hy)]
  have h_trace := D.trace_heckeOnGood_eq V V' T
  rw [D.trace_heckeOnGood_eq_finrank V (h_proj V (by simp +contextual [F, top_inf_eq])),
    D.trace_heckeOnGood_eq_finrank V' (h_proj V' (by simp +contextual [F, top_inf_eq]))] at h_trace
  exact_mod_cast h_trace

/-- Let the parameter `D.paramW` have gap `D.gap` for the signs of `V` and of `V'`. An eigensystem
`q` that does not occur in the good forms of `V'` does not occur in those of `V`. -/
lemma goodForms_inf_eigenPart_eq_bot_of_eq_bot {q : FinPlace D.E × ℕ → ℂ}
    (h_bot : D.goodForms V' ⊓ D.eigenPart V' q = ⊥) : D.goodForms V ⊓ D.eigenPart V q = ⊥ := by
  rw [← finrank_eq_zero, D.finrank_goodForms_inf_eigenPart_eq V V', h_bot, finrank_bot]

end Data

end New
