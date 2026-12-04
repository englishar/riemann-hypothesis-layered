module

import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.RingTheory.PiTensorProduct
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.ValuationPair
import TauCeti.LinearAlgebra.Matrix.Defs
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
public import Strip.Lib.Adelic.Hecke.Basic
public import Strip.Lib.General.Groups.BesselGroups
public import TauCeti.RingTheory.Valuation.Pair
public import Strip.Lib.General.LinearAlgebra.IntegralLattices
public import Galois.Interface.Lib.Adelic.Hecke.Basic

/-! # `Strip.Lib.General.LinearAlgebra.IntegralLattices`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.General.LinearAlgebra.IntegralLattices`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.General.LinearAlgebra.IntegralLattices` for the overview. -/

@[expose] public section

noncomputable section

namespace New

open QuotientGroup Matrix Units

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R] {O : Subring R}

variable {A W W' F : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W] [AddCommMonoid W']
  [Module A W'] [Field F]
  {O : ValuationSubring F} {π : Representation A (GL n F) W} {π' : Representation A (GL n F) W'}
  {f f' : GL n F → A} {v : W}

/-! ### Gelfand's trick -/

/-- Let `O` be a valuation subring of a field `F`. A function `f` on `GL n F` that is left and right
invariant under `K = GL n O` and supported on finitely many cosets `g K` takes the same value at `g`
and at its transpose `invTransposeGL g⁻¹`. -/
lemma IsHeckeFunction.apply_invTransposeGL_inv (hf : IsHeckeFunction (intGL n O.toSubring) f)
    (g : GL n F) : f (invTransposeGL g⁻¹) = f g := by
  obtain ⟨k, hk, hg⟩ := exists_invTransposeGL_inv_eq (isValuationPair_valuationSubring O) g
  obtain ⟨-, hf_inv⟩ := hf
  simp [hg, hf_inv, hk, -map_inv]

/-- Let `K` be a subgroup of `GL n F`, let `f`, `f'` be left and right `K`-invariant and supported
on finitely many cosets `g K`, and let `v` be fixed by `K` in the representation `π`. The operator
of `f'` applied after the operator of `f` acts on `v` as the operator of the convolution
`x ↦ ∑ f' q * f (q⁻¹ * x)`, here written as a sum over representatives `q` of all cosets. -/
lemma IsHeckeFunction.heckeFun_heckeFun_eq_finsum {K : Subgroup (GL n F)} (hf : IsHeckeFunction K f)
    (hf' : IsHeckeFunction K f') (hv : v ∈ levelSpace π K) :
    heckeFun π K f' (heckeFun π K f v) =
      heckeFun π K (fun x : GL n F ↦ ∑ᶠ q : GL n F ⧸ K, f' q.out * f (q.out⁻¹ * x)) v := by
  obtain ⟨hf'_fin, -⟩ := hf'
  obtain ⟨hf_fin, hf_inv⟩ := hf
  have sum_eq (x : GL n F) : ∑ᶠ q : GL n F ⧸ K, f' q.out * f (q.out⁻¹ * x) =
      ∑ q ∈ hf'_fin.toFinset, f' q.out * f (q.out⁻¹ * x) :=
    finsum_eq_sum_of_support_subset _ fun q hq ↦ by simpa using left_ne_zero_of_mul hq
  simp only [sum_eq]
  exact heckeFun_heckeFun hf_fin (fun g k ↦ by simp [hf_inv]) hv hf'_fin

/-- Gelfand's trick. Let `O` be a valuation subring of a field `F`, `K = GL n O` in `GL n F`, and
`π` a representation of `GL n F` over a commutative semiring `A` on `W`. For `f : GL n F → A`,
`heckeFun π K f` is the operator `∑ f g • π g` over representatives `g` of the cosets `g K`. If `f`
and `f'` are left and right `K`-invariant and each is supported on finitely many cosets `g K`, then
their operators commute on every vector `v` fixed by `K`.

This is the commutativity of the spherical Hecke algebra (Gelfand, Satake) for `GL n` and
`K = GL n O`, stated for its action on `K`-fixed vectors. -/
lemma IsHeckeFunction.heckeFun_comm (hf : IsHeckeFunction (intGL n O.toSubring) f)
    (hf' : IsHeckeFunction (intGL n O.toSubring) f')
    (hv : v ∈ levelSpace (A := A) π (intGL n O.toSubring)) :
    letI T : (GL n F → A) → Module.End A W := heckeFun π (intGL n O.toSubring)
    T f (T f' v) = T f' (T f v) := by
  set K : Subgroup (GL n F) := intGL n O.toSubring
  -- Both composites are operators of convolutions; compare these at each `x`.
  rw [hf'.heckeFun_heckeFun_eq_finsum hf hv, hf.heckeFun_heckeFun_eq_finsum hf' hv]
  congr with x
  obtain ⟨b, hb_mem, hb_eq⟩ : ∃ b ∈ K, invTransposeGL x⁻¹ = invTransposeGL b * x * b :=
    exists_invTransposeGL_inv_eq (isValuationPair_valuationSubring O) x
  have hb_mem' : invTransposeGL b ∈ K := (invTransposeGL_mem_intGL b).2 hb_mem
  -- The bijection `e : q ↦ x * b * invTransposeGL q` of the coset space exchanges the two
  -- convolutions term by term.
  let e : GL n F ⧸ K ≃ GL n F ⧸ K :=
    Quotient.congr (invTransposeGL.toEquiv.trans (.mulLeft (x * b))) fun g g' ↦ by
      simp [leftRel_apply, K, ← invTransposeGL_mem_intGL (g⁻¹ * g'), mul_assoc]
  have e_mk (g : GL n F) : e ↑g = ↑(x * b * invTransposeGL g) := rfl
  refine .trans (finsum_congr fun q ↦ ?_) (finsum_comp_equiv e)
  obtain ⟨k, hk⟩ : ∃ k : K, (e q).out = x * b * invTransposeGL q.out * k := by
    simpa [← e_mk] using mk_out_eq_mul K (x * b * invTransposeGL q.out)
  -- By invariance under the transpose the right sides are
  -- `f' (invTransposeGL x⁻¹ * invTransposeGL q.out)` and `f (invTransposeGL q.out)⁻¹`.
  have hf'_eq : f' (x * b * invTransposeGL q.out * k) = f' (q.out⁻¹ * x) := by
    rw [← hf'.apply_invTransposeGL_inv (q.out⁻¹ * x), _root_.mul_inv_rev, map_mul, hb_eq]
    simp [hf'.right, mul_assoc (invTransposeGL b), hb_mem']
  have hf_eq : f ((x * b * invTransposeGL q.out * k)⁻¹ * x) = f q.out := by
    rw [← hf.apply_invTransposeGL_inv q.out]
    simp [mul_assoc, hf.right, hb_mem]
  rw [hk, hf'_eq, hf_eq, mul_comm]

end New

end
