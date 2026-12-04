module

public import Strip.Lib.Weil.DualPair.ShortIsotropicVectors
import Strip.Lib.Adelic.Reduction.DefiniteClassSums
import Strip.Lib.Base
import Strip.Lib.Weil.DualPair.ThetaLiftConvergence
import Strip.Lib.Weil.DualPair.WeilAction
public import Twist.Lib.Weil.DualPair.KernelDecay

/-! # `Strip.Lib.Weil.DualPair.KernelDecay`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.Weil.DualPair.KernelDecay`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Weil.DualPair.KernelDecay` for the overview. -/

@[expose] public section

noncomputable section

namespace New

section KernelDecay

open MeasureTheory Matrix Kronecker
  Fock WeilData Space Prod G IsDualFamily Heisenberg ENNReal

variable {E : Type} [Field E] [CMType E] {n n' p q : Type} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} (S : Space E n s) (T : Space E n' s')
  (a b : AutChar E) (g : G E s) (c : Matrix n q E)

variable {g c} {R : Type*} [CommRing R] [Nontrivial R] {φ : 𝔸f E →+* R} [Fintype p] [DecidableEq p]

variable [WeilData E] [Fintype q] {S T}

/-! ### Short pairs -/

variable {E : Type} [Field E] [CMType E] {n n' p q : Type} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} {R : Type*} [CommRing R] [Nontrivial R]
  [Fintype p] [WeilData E] [Fintype q]

section ShortPair

variable {S : Space E n s} {T : Space E n' s'} {g : G E s} {h : G E s'} {d : Matrix n' p E}
  {c : Matrix n q E}

omit [WeilData E] in
/-- If `d` is invertible, the maps `dᵢ ⟨cⱼ, ·⟩` span the space of all maps `z cᴴ S.J`. -/
lemma mem_span_rankOneMaps_iff {d : Matrix n' n' E} (hd : IsUnit d) {c : Matrix n q E}
    (γ : n' × n → E) :
    γ ∈ Submodule.span E (Set.range (S.rankOneMaps d c).col) ↔
      ∃ z : Matrix n' q E, matrixToVec (z * (cᴴ * S.J)) = γ := by
  obtain ⟨d, rfl⟩ := hd
  rw [← range_mulVecLin]
  constructor
  · rintro ⟨ξ, rfl⟩
    exact ⟨d.val * vecToMatrix ξ, by simp [kronecker_mulVec_eq_matrixToVec]⟩
  · rintro ⟨z, rfl⟩
    use matrixToVec (d⁻¹.val * z)
    simp [kronecker_mulVec_eq_matrixToVec, ← Matrix.mul_assoc]

end ShortPair

end KernelDecay

end New

end
