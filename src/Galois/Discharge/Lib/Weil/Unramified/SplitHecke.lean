module

public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import TauCeti.LinearAlgebra.PolynomialFamily
public import Strip.Lib.Adelic.Hecke.ClassSums
public import Strip.Lib.Adelic.Unitary.Defs
import Strip.Lib.Adelic.Adeles.StrongApproximation
import Galois.Discharge.Lib.General.LinearAlgebra.Eigenvalues
import Strip.Lib.Weil.Unramified.HeckeGL
public import Galois.Glue.Lib.Weil.Unramified.SplitHecke
public import Galois.Discharge.Lib.Weil.Unramified.HeckeGL

/-! # `Strip.Lib.Weil.Unramified.SplitHecke`: `Galois.Discharge` part

The `Galois.Discharge`-layer declarations of `Strip.Lib.Weil.Unramified.SplitHecke`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Weil.Unramified.SplitHecke` for the overview. -/

@[expose] public section

namespace New

section SplitHecke

open Matrix NumberField Gf Set RingHom

variable {n A W W' E : Type*} [Fintype n] [DecidableEq n] [Field E] [NumberField E] [IsCMField E]
  [CommRing A] [AddCommGroup W] [Module A W] [AddCommGroup W'] [Module A W']
  {w u : FinPlace E} (π : Representation A (Gf E n) W) {π' : Representation A (Gf E n) W'} {v : W}

variable {π} {σ : A →+* A}

/-- For a finite set S of places containing neither w nor w̄, every vector of π fixed by the
elements of K₀ with component 1 at all places of S is spherical at w. -/
lemma levelSpace_le_sphericalAt {S : Finset (FinPlace E)} (hw : w ∉ S) (hw' : star w ∉ S) :
    levelSpace π (stdLevel E n ⊓ trivialOn n S) ≤ sphericalAt π w := by
  -- An element supported at `w, w̄` has component 1 at the places of `S`.
  have h_supp : supportedOn n {w} ≤ trivialOn n S := by
    rw [← supportedOn_compl]
    exact supportedOn_mono (Set.singleton_subset_iff.2 (by simp [Set.conjClosure, hw, hw']))
  exact levelSpace_anti (inf_le_inf_left (stdLevel E n) h_supp)

/-! ### The operators on spherical vectors -/

/-- For a uniformiser `ϖ` of `E_w`, `n = i + j` and `v` spherical at the split place `w`: applying
`T_{w̄,i}` and then the scalar matrix `ϖ` embedded at `w` gives `T_{w,j} v`. -/
lemma heckeSplit_dual (hw : w.IsSplit) (i j : ℕ) (hv : v ∈ sphericalAt π w) {ϖ : (LocField w)ˣ}
    (hϖ : Valued.v ϖ.val = WithZero.exp (-1)) (hn : Fintype.card n = i + j) :
    π (ofSplitPlace hw (GeneralLinearGroup.scalar n ϖ)) (heckeSplit π hw.star i v) =
      heckeSplit π hw j v := by
  rw [heckeSplit_star hw i hv]
  exact heckeGL_dual ((mem_sphericalAt_iff hw).mp hv) hϖ hn

end SplitHecke

/-!
## Spherical eigenvectors and adjoints of the Hecke polynomial

Eigenvectors of the `T_{w,i}` and of the Hecke polynomial, equivariant maps and adjoints.
-/

section SphericalHecke

open Finset PowerSeries Polynomial NumberField

variable {E n W W' : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {π : Representation ℂ (Gf E n) W} {w : FinPlace E} {p : ℂ → ℂ} {y : W}
  {π' : Representation ℂ (Gf E n) W'} {hw : star w ≠ w} {σ : ℂ →+* ℂ} (L : W →ₛₗ[σ] W')

/-- Let `π` be a complex representation of the finite adelic unitary group `Gf E n` on `W`, and let
`w` be a finite place of the CM field `E` that is split, so `star w ≠ w` (witnessed by `hw`). If a
ℂ-linear subspace `N` of the endomorphisms of `W` contains the Hecke polynomial operator
`heckePolyOp π hw X = ∑ i ≤ n, (-X)^i q^(i choose 2) T_{w,i}` for every `X : ℂ`, then `N` contains
the Hecke operator `heckeSplit π hw i` (that is, `T_{w,i}`) for every `i`. -/
theorem heckeSplit_mem_of_heckePolyOp (N : Submodule ℂ (Module.End ℂ W))
    (hN_mem : ∀ X : ℂ, heckePolyOp π hw X ∈ N) (i : ℕ) :
    heckeSplit π hw i ∈ N := by
  by_cases hi : i ∈ range (Fintype.card n + 1)
  · -- modulo `N` the Hecke polynomial vanishes at every point, so its coefficients vanish
    let a (j : ℕ) : Module.End ℂ W ⧸ N := (w.q ^ j.choose 2 : ℂ) • N.mkQ (heckeSplit π hw j)
    have h_eval (U : ℂ) : ∑ j ∈ range (Fintype.card n + 1), U ^ j • a j = 0 := by
      have h_zero : N.mkQ (heckePolyOp π hw (-U)) = 0 :=
        (Submodule.Quotient.mk_eq_zero N).mpr (hN_mem (-U))
      simpa [a, hw, mul_smul, heckePolyOp, heckePolyEval] using h_zero
    have h_a_zero : a i = 0 :=
      TauCeti.eq_zero_of_forall_sum_range_pow_smul_eq_zero h_eval (Finset.mem_range.mp hi)
    -- the factor, a power of `q`, is nonzero
    have h_mkQ : N.mkQ (heckeSplit π hw i) = 0 :=
      (smul_eq_zero.mp h_a_zero).resolve_left (by simp [w.q_bounds])
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h_mkQ
  · -- for `i > card n` the double coset `basicDoubleCoset` is empty and the operator is zero
    have h_gt : Fintype.card n < i := by simpa [Nat.add_one_le_iff] using hi
    have h_empty : basicDoubleCoset n w i = ∅ :=
      Set.eq_empty_of_forall_notMem fun g hg ↦ (le_card_of_mem_basicDoubleCoset hg).not_gt h_gt
    simp [heckeSplit_eq_heckeFun, h_empty, heckeFun]

/-- The eigenvalue `p` of the Hecke polynomial determines eigenvalues `t i` of the operators `T_i`,
the same for all spherical eigenvectors. -/
theorem exists_heckeSplit_eq_smul (p : ℂ → ℂ) :
    ∃ t : ℕ → ℂ, ∀ y : W, HasHeckePolynomial π hw p y → ∀ i : ℕ, heckeSplit π hw i y = t i • y := by
  -- `N`: the operators that act by a single scalar on all `y` with `HasHeckePolynomial π hw p y`
  let N : Submodule ℂ (Module.End ℂ W) :=
    { carrier := {A | ∃ c : ℂ, ∀ y, HasHeckePolynomial π hw p y → A y = c • y}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨c, hc⟩ ⟨d, hd⟩ ↦ ⟨c + d, by simp +contextual [hc, hd, add_smul]⟩
      smul_mem' := fun a _ ⟨c, hc⟩ ↦ ⟨a * c, by simp +contextual [hc, mul_smul]⟩ }
  choose t ht using heckeSplit_mem_of_heckePolyOp N fun T ↦ ⟨p T, fun _ hy ↦ hy.2 T⟩
  exact ⟨t, fun y hy i ↦ ht i y hy⟩

end SphericalHecke

end New
