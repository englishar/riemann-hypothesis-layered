module

public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import TauCeti.LinearAlgebra.PolynomialFamily
public import Strip.Lib.Adelic.Hecke.ClassSums
public import Strip.Lib.Adelic.Unitary.Defs
import Strip.Lib.Adelic.Adeles.StrongApproximation
import Strip.Lib.Weil.Unramified.HeckeGL
public import Strip.Lib.Weil.Unramified.SplitHecke
public import Twist.Lib.Adelic.Unitary.ComponentsAndBlockSums

/-! # `Strip.Lib.Weil.Unramified.SplitHecke`: `Twist` part

The `Twist`-layer declarations of `Strip.Lib.Weil.Unramified.SplitHecke`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Weil.Unramified.SplitHecke` for the overview. -/

@[expose] public section

namespace New

section OpenSubgroups

open Gf

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]

/-- For an open subgroup `H` of the finite adelic unitary group there is a finite set `S` of
places such that (a) neither `w` nor its conjugate is in `S` when `H` contains `maxCompactAt n w`,
the integral points supported at `w, w̄`, and (b) `H` contains all integral points (`stdLevel E n`)
that are trivial at `S`. -/
lemma exists_inf_trivialOn_le {H : Subgroup (Gf E n)} (hH : H.IsOpen) :
    ∃ S : Finset (FinPlace E), (∀ w : FinPlace E, maxCompactAt n w ≤ H → w ∉ S ∧ star w ∉ S) ∧
      stdLevel E n ⊓ trivialOn n S ≤ H := by
  classical
  -- The compact set `stdLevel \ H` is covered by the open sets `{g | g.atPlace w ≠ 1}`; a finite
  -- subcover is a finite `S` with `stdLevel ⊓ trivialOn S ≤ H`. Take a minimal such `S`.
  have hex : ∃ S : Finset (FinPlace E), stdLevel E n ⊓ trivialOn n S ≤ H := by
    have h_cover : (stdLevel E n : Set (Gf E n)) \ H ⊆ ⋃ w : FinPlace E, {g | g.atPlace w ≠ 1} := by
      intro g hg
      have hg_ne : g ≠ 1 := (H.one_mem.ne_of_notMem hg.right).symm
      simpa using mt Gf.ext hg_ne
    obtain ⟨S, hS⟩ := (isCompact_stdLevel.diff hH).elim_finite_subcover _
      (fun w ↦ isOpen_ne_fun (continuous_atPlace w) continuous_const) h_cover
    refine ⟨S, fun g ⟨hg, hoff⟩ ↦ by_contra fun hgH ↦ ?_⟩
    simpa +contextual [mem_trivialOn.1 hoff] using hS ⟨hg, hgH⟩
  obtain ⟨S, hS, hmin⟩ := exists_minimal_of_wellFoundedLT _ hex
  refine ⟨S, fun w hw ↦ ?_, hS⟩
  -- If `maxCompactAt n w ≤ H`, the places `w, w̄` can be dropped from `S`: write `g = a * b` with
  -- `a` supported at `w, w̄` and `b` trivial there; `a ∈ maxCompactAt n w`, and `b` is trivial on
  -- all of `S`.
  have hdrop : stdLevel E n ⊓ trivialOn n (S \ {w, star w} : Finset _) ≤ H := by
    rintro g ⟨hg, hoff⟩
    obtain ⟨a, ha, b, hb, rfl, hab⟩ := exists_supportedOn_mul_trivialOn {w} g
    obtain ⟨ha_int, hb_int⟩ : a ∈ stdLevel E n ∧ b ∈ stdLevel E n := hab hg
    refine mul_mem (hw ⟨ha_int, ha⟩) (hS ⟨hb_int, mem_trivialOn.2 fun u hu ↦ ?_⟩)
    have hoff_u : u ∈ (↑(S \ {w, star w}) : Set (FinPlace E)) → (a * b).atPlace u = 1 :=
      mem_trivialOn.1 hoff u
    grind [mem_trivialOn, mem_supportedOn, atPlace_star_eq_one_iff, star_star]
  have hsub : S ⊆ S \ {w, star w} := hmin hdrop Finset.sdiff_subset
  grind

/-- An open subgroup `K` of the finite adelic group contains `maxCompactAt n v`, the integral
elements supported at `v` and its conjugate, for almost all places `v`. -/
lemma eventually_maxCompactAt_le {K : Subgroup (Gf E n)} (hK : K.IsOpen) :
    ∀ᶠ v : FinPlace E in Filter.cofinite, maxCompactAt n v ≤ K := by
  obtain ⟨S, -, hS⟩ := exists_inf_trivialOn_le hK
  filter_upwards [S.finite_toSet.conjClosure.eventually_cofinite_notMem] with v hv
  -- Elements supported at `v` and its conjugate are trivial at every place of `S`.
  have h_trivial : supportedOn n {v} ≤ trivialOn n (S : Set (FinPlace E)) := by
    rw [← supportedOn_compl]
    exact supportedOn_mono (Set.singleton_subset_iff.2 hv)
  exact le_trans (inf_le_inf_left (stdLevel E n) h_trivial) hS

end OpenSubgroups

end New
