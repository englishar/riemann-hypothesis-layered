module

import Mathlib.FieldTheory.Finite.Extension
import TauCeti.LinearAlgebra.TensorProduct.Basis
public import Strip.Lib.Adelic.Unitary.ComponentsAndBlockSums
public import Strip.Lib.LocalGL.Shintani.CosetRootChoice
public import Strip.Lib.LocalGL.Green.HallAlgebra
import Strip.Lib.General.LinearAlgebra.MatrixPolynomials
import Strip.Lib.LocalGL.Green.CuspidalFunctions
import TauCeti.LinearAlgebra.Matrix.ToLin
public import Strip.Lib.LocalGL.Shintani.CosetDescent

/-! # `Strip.Lib.LocalGL.Shintani.CosetDescent`: `Galois.Discharge` part

The `Galois.Discharge`-layer declarations of `Strip.Lib.LocalGL.Shintani.CosetDescent`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.LocalGL.Shintani.CosetDescent` for the overview. -/

@[expose] public section

namespace New

section CharacterLifts

open Finset Matrix GeneralLinearGroup Hall SemidirectProduct Function Fintype Submodule

variable {k k' Z : Type*} {k₀ R : Type*} [Field k] [Field k'] [Field k₀] [Algebra k k']
  [Algebra k₀ k'] [Finite k₀] [CommSemiring Z] [Algebra Z ℂ] [CommRing R] [Algebra R ℂ]
  {F G : Hall k} {F' G' : Hall k'} {σ : Gal(k'/k)} {n : Type*} [Fintype n] [DecidableEq n]
  {Φ : GalSemidirect k k' n → ℂ} (X : Hall k₀)

/-! ### First properties and examples of lifts -/

/-- Suppose Gal(k'/k) is trivial, F' on GL_n(k') is a Z-combination of characters, and F' agrees
with F on GL_n(k). Then some Z-combination of characters of GL_n(k') ⋊ Gal(k'/k) descends
(`New.DescendsTo`) to both F and F'. -/
lemma hasCommonLift_of_gal_trivial (h_triv : ∀ σ : Gal(k'/k), σ = 1)
    (h : F'.evalGL ∈ virtualChars Z (GL n k'))
    (h_ev : ∀ g : GL n k, F'.evalGL (g.map (algebraMap k k')) = F.evalGL g) :
    HasCommonLift Z F F' n := by
  -- With trivial Galois group, `left` is a homomorphism; pull `F'.evalGL` back along it.
  have h_left_mul (a b : GalSemidirect k k' n) : (a * b).left = a.left * b.left := by
    rw [mul_left, h_triv a.right, map_one, MulAut.one_apply]
  let π : GalSemidirect k k' n →* GL n k' := .mk' left h_left_mul
  -- The only `σ` is `1`, of order one, so `s ^ orderOf σ = inl γ` says that `s` is `inl` of the
  -- image of `γ`, and `π s` is that image; `h_ev` gives the value over `k`.
  have h_desc_k : DescendsTo (F'.evalGL ∘ π) F := by simp_all [π, DescendsTo, DescendsOnCoset]
  have h_desc_k' : DescendsTo (F'.evalGL ∘ π) F' := by simp_all [π, DescendsTo, DescendsOnCoset]
  exact ⟨F'.evalGL ∘ π, comp_mem_virtualChars h π, h_desc_k, h_desc_k'⟩

end CharacterLifts

end New
