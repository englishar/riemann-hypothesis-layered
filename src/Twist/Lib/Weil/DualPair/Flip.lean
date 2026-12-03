module

public import Strip.Lib.Weil.DualPair.FiniteAction
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Strip.Lib.Weil.Construction.CanonicalTheta
import Strip.Lib.Weil.DualPair.KernelLaws
import Strip.Lib.Weil.DualPair.WeilAction
public import Strip.Lib.Weil.DualPair.Flip

/-! # `Strip.Lib.Weil.DualPair.Flip`: `Twist` part

The `Twist`-layer declarations of `Strip.Lib.Weil.DualPair.Flip`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Weil.DualPair.Flip` for the overview. -/

@[expose] public section

noncomputable section

namespace New

/-!
## Flipped and conjugate theta kernels modulo an ideal

A theta kernel `New.modKernel` S T a b 𝔪 D P g h is attached to spaces S, T, characters a, b of
[U(1)], a function D on matrices modulo 𝔪 and a polynomial P. A kernel of one pair is written as a
constant times a kernel of the reversed pair.

The idea: the indicator of a class modulo 𝔪 comes from a translate of the vacuum, and after the flip
this translate is the datum of an additive character modulo 𝔪. Throughout υ is
`New.WeilData.upsilonU1`, and a constant is controlled only through the square of its modulus.
-/

section KernelFlip

open NumberField Matrix ComplexConjugate WeilData Space Fintype G Gf CoordChange Weil Exchange

variable {E n m : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] {s : n → ℤˣ} {t : m → ℤˣ} [WeilData E]
  (𝔪 : Modulus E) (S : Space E n s) (T : Space E m t)

/-- Flip for lines. Let S have rank n, let ε = ±1 in ℤˣ, and let L, L′ be the standard lines
`New.signedSpace` of signs −ε and ε. For every modulus 𝔪, characters b, a′ and k in the finite
unitary group of rank one there are an additive character ψ of O_E/𝔪 and a nonzero c such that
(a) |c|² · N𝔪ⁿ = 1, N𝔪ⁿ being the number of columns of length n over O_E/𝔪, and
(b) θ^{L,S}_{1,b}[D,P](k,h) = c θ^{S,L′}_{a′,υ}[D̂,P′](h,kf) for all P, D, h.
Here θ[D,P] is `New.modKernel`, υ is `New.WeilData.upsilonU1`, D̂ is the Fourier transform
`New.Exchange.matrixFourier` of D for ψ, P′ is the signed transpose `New.flipPoly` of P,
f = `New.Modulus.flipScalar`, and k, kf are placed at the finite places. Any a′ is allowed since c
may depend on k. -/
lemma exists_modKernel_flip_line (ε : ℤˣ) (𝔪 : Modulus E) (b a' : AutChar E) (k : Gf E Unit) :
    ∃ ψ : AddChar 𝔪.ResidueRing ℂ, ∃ c : ℂˣ,
      ‖(c : ℂ)‖ ^ 2 * card (n → 𝔪.ResidueRing) = 1 ∧
      ∀ (P : MvPolynomial (InfinitePlace E × n × Unit) ℂ) (D : Matrix n Unit 𝔪.ResidueRing → ℂ)
        (h : G E s),
        modKernel (signedSpace E fun _ : Unit ↦ -ε) S 1 b 𝔪 D P (1, k) h =
          c * modKernel S (signedSpace E fun _ : Unit ↦ ε) a' upsilonU1 𝔪 (matrixFourier ψ D)
            (flipPoly (fun _ : Unit ↦ ε) s P) h (1, k * 𝔪.flipScalar Unit) := by
  -- The line of sign `-ε` is the flip of the line of sign `ε` for the unit `c₀ = normNegOne ^ ε`;
  -- passing to an arbitrary character `a'` costs a phase by `modKernel_twist`.
  let c₀ : (Ô E)ˣ := normNegOne ^ (ε : ℤ)
  have h_star_c₀ : star (c₀ : 𝔸f E) * c₀ = -1 := by
    fin_cases ε <;> simp [c₀, normNegOne_inv, mul_comm ((normNegOne : (Ô E)ˣ) : 𝔸f E)]
  have h_point :
      ((1, c₀) : 𝔸 E) • ((signedSpace E fun _ : Unit ↦ ε).x : Matrix Unit Unit (𝔸 E)) =
        (signedSpace E fun _ : Unit ↦ -ε).x := by
    fin_cases ε <;> simp [c₀, signedSpace, ← ext_iff, normNegOneIdele, normNegOne_inv]
  -- The flip of a pair, for T the line of sign `ε` and V the line of sign `-ε`.
  obtain ⟨C, hC, h_flip⟩ := 𝔪.exists_modKernel_flip S _ c₀ h_star_c₀ _ h_point 1 b
  have hC_ne : C ≠ 0 := fun hC_zero ↦ by simp [hC_zero] at hC
  let μ : AutChar E := b⁻¹ * upsilonU1 ^ card n / a'
  let g : G E fun _ : Unit ↦ ε := (1, k * 𝔪.flipScalar Unit)
  let c : ℂˣ := Units.mk0 C hC_ne * Circle.toUnits (μ.val g.det)
  refine ⟨𝔪.primAddChar.mulShift (𝔪.reduction (-star c₀)), c,
    by simpa [c, Circle.norm_coe] using hC, fun P D h ↦ (h_flip D P (1, k) h).trans ?_⟩
  rw [← mul_div_cancel a' (_ * _), inv_one, mul_comm 1, modKernel_twist]
  simp [c, μ, g, field]

end KernelFlip

end New

end
