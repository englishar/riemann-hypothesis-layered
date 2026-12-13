module

import Mathlib.Data.Rat.Cast.OfScientific
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
public import ConditionalH.Gateway
public import Twist.New.Reduction.OneSidedBound

/-!
# The joint determinant gateway: one clause (CCdet) in place of the `m` Gram clauses

This file is part of the side library `ConditionalH` and not of the proof. The proof of GRH is
Levent Alpöge's, with Claude. The joint clause (CCdet) arose while studying which part of the Galois input
the closing step needs.

The gateway of `ConditionalH.Gateway` consumes, for every `1 ≤ j ≤ m` separately, a bound on
`Δ_j(ξ_ι ^ j) = det (pr U_{ξ_ι ^ j})` (`DetBudgetWeak`, the clause G1 or `gram` of (H)). Theorem C
uses these bounds only through their product over `j`, multiplied by the Gram determinant of the
chain. This file replaces the `m` clauses by that one product, in the form (CCdet):

  for all families `v`, `v'` of target forms whose chain lifts `Θ_ξ v_i` are integral at `ι` and
  `Θ_ξ v'_i` integral at `ῑ`: `‖ι (det ⟨Θ_ξ v'_i, Θ_ξ v_k⟩ · ∏_j Δ_j(ξ ^ j))‖ ≤ exp (β l)`.

The chain determinant may pay for the denominators of the `m` single-lift projections jointly. The
bilinear form (two families, integral at `ι` and at `ῑ`) is what the index matrices of Theorem C
produce; for `v = v'` it is the Gram form `Gram^ch_ξ(v) · ∏_j Δ_j`. The factor `n ^ N` of the
written statement is `1` here, as the target lattice pairs integral forms integrally.

## Main results

Abstract, on any twisted lattice with a family of scalars `Δ_ξ`:
* `New.TwistedLattice.DetCertificateAt`: the clause (CCdet) at `ι` for the twist `ξ`.
* `New.TwistedLattice.detCertificateAt_of_norm_le`: a bound on `‖ι Δ_ξ‖` alone gives it (the
  chain Gram of integral families is integral). This is how (H) implies the joint variant.
* `New.TwistedLattice.covolume_add_index_nonneg_of_detCertificate`: the closing step
  `covolume_add_index_nonneg` with the hypothesis `hZ` (height of `Z(1) / Z(ξ_ι)`) replaced by
  (CCdet) with a budget, an archimedean bound on `Δ_1`, and the height of the twist-free-up-to-abelian
  ratio `Z(1) Δ_1 / (Z(ξ_ι) Δ_{ξ_ι})`.

For the data `D`:
* `New.Data.jointCompressionDet ξ = ∏_j det (pr U_{ξ ^ j})`.
* `New.Data.heightLe_chainDeterminant_ratio_mul_jointCompressionDet_ratio`: the ratio
  `Z(1) Δ(1) / (Z(ξ_ι) Δ(ξ_ι))` is abelian (`NormOfChain` times `LiftVolumeHeight`, over `j`) and
  has the height that G2/G3 pay, with no Gram clause.
* `New.Data.PartialTargetJoint`: small ratios, (CCdet) with the budget `d m r denominatorBudget`, and
  the absolute rank-one target.
* `New.Data.integral_forms_long_of_partialTargetJoint` (Theorem C),
  `New.star_inequality_of_partialTargetJoint` (the main inequality) and
  `New.grh_of_partialTargetJointExist` (GRH in half-plane form). These copy the proofs of
  `integral_forms_long`, `star_inequality` and `grh_of_liftHeightsExist` with the closing step
  above; the per-`j` heights `LiftHeights` are not formed.

As in `ConditionalH.Gateway`, nothing from `Galois.Proof` is used: the declaration closure of
`New.grh_of_HJoint` meets no `Galois.Proof` module and the same 83 `Galois.Interface` modules as that
of `New.grh_of_H` (checked by a closure walk over the environment).
-/

@[expose] public section

open Finset Real Module Matrix
open scoped InnerProductSpace

namespace New.TwistedLattice

section Certificate

variable {V T : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [One T]
  {L : TwistedLattice V T}

variable (L) in
/-- **The joint determinant clause (CCdet)** at `ι` for the twist `ξ`, with loss `e` (nats): for all
families `v`, `v'` of vectors whose lifts `Θ_ξ v_i` are integral at `ι` and `Θ_ξ v'_i` integral at
`ῑ`, `‖ι (det ⟨Θ_ξ v'_i, Θ_ξ v_k⟩ · Δ_ξ)‖ ≤ exp e`. For the target forms of the proof, `Δ_ξ` is the
product over the `m` single lifts of `det (pr U_{ξ ^ j})` (`New.Data.jointCompressionDet`). -/
def DetCertificateAt (Δ : T → ℂ) (ι : PrimePadicIso) (ξ : T) (e : ℝ) : Prop :=
  ∀ {S : Type} [Fintype S] [DecidableEq S] (v v' : S → V),
    (∀ i, L.lift ξ (v i) ∈ L.lattice ξ ι) → (∀ i, L.lift ξ (v' i) ∈ L.lattice ξ ι.bar) →
      ‖ι.iso ((Matrix.of fun i k ↦ ⟪L.lift ξ (v' i), L.lift ξ (v k)⟫_ℂ).det * Δ ξ)‖ ≤ exp e

/-- A square matrix whose entries are integral under a ring map `ι` to a nonarchimedean normed
field has integral determinant. -/
lemma norm_det_le_one_of_norm_apply_le_one {F : Type} [NormedField F] [IsUltrametricDist F]
    (ι : ℂ →+* F) {S : Type} [Fintype S] [DecidableEq S] {M : Matrix S S ℂ}
    (h : ∀ a b, ‖ι (M a b)‖ ≤ 1) : ‖ι M.det‖ ≤ 1 := by
  have h_det : ‖(ι.mapMatrix M).det‖ ≤ 1 :=
    Matrix.abv_det_le_one_of_isNonarchimedean (abv := NormedField.toAbsoluteValue F)
      IsUltrametricDist.isNonarchimedean_norm fun a b ↦ by
        simpa only [NormedField.toAbsoluteValue_apply, RingHom.mapMatrix_apply,
          Matrix.map_apply] using h a b
  rw [← ι.map_det] at h_det
  exact h_det

/-- For `ξ` allowed at the prime of `ι`, the determinant of the products of a family integral at
`ῑ` with a family integral at `ι` is integral at `ι`. -/
lemma norm_det_pairing_le_one {ι : PrimePadicIso} {ξ : T} (hξ : L.IsAllowed ι.prime ξ)
    {S : Type} [Fintype S] [DecidableEq S] {v v' : S → V}
    (hv : ∀ i, L.lift ξ (v i) ∈ L.lattice ξ ι) (hv' : ∀ i, L.lift ξ (v' i) ∈ L.lattice ξ ι.bar) :
    ‖ι.iso (Matrix.of fun i k ↦ ⟪L.lift ξ (v' i), L.lift ξ (v k)⟫_ℂ).det‖ ≤ 1 := by
  exact norm_det_le_one_of_norm_apply_le_one ι.iso.toRingHom
    (M := Matrix.of fun i k ↦ ⟪L.lift ξ (v' i), L.lift ξ (v k)⟫_ℂ) fun a b ↦
      L.norm_inner_le_one ι hξ _ (hv' a) _ (hv b)

/-- **Today's bound gives (CCdet).** If `ξ` is allowed at the prime of `ι` and `‖ι Δ_ξ‖ ≤ exp e`,
then (CCdet) holds at `ι` for `ξ` with the same loss: the chain factor is integral. -/
lemma detCertificateAt_of_norm_le {Δ : T → ℂ} {ι : PrimePadicIso} {ξ : T}
    (hξ : L.IsAllowed ι.prime ξ) {e : ℝ} (hΔ : ‖ι.iso (Δ ξ)‖ ≤ exp e) :
    L.DetCertificateAt Δ ι ξ e := by
  intro S _ _ v v' hv hv'
  rw [map_mul, norm_mul]
  calc _ ≤ 1 * exp e :=
        mul_le_mul (norm_det_pairing_le_one hξ hv hv') hΔ (norm_nonneg _) zero_le_one
    _ = exp e := one_mul _

end Certificate

section Closing

variable {V T : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V] [One T]
  {L : TwistedLattice V T}

omit [Module.Finite ℂ V] in
/-- **(CCdet), valuations.** As `norm_pow_mul_det_gram_le`, with the factor `Δ_ξ` and the clause
(CCdet) in place of integrality of the Gram determinant alone: for `ξ` allowed at `l = ι.prime`,
index matrices `u`, `u'` of loss `a` at `ι` and `ῑ`, and `γ Θ_ξ z_i` integral at `ι` and `ῑ`,
`‖ι (|γ| ^ (2 n') Gram(ξ) Δ_ξ)‖ ≤ l ^ (2 a) exp e`. -/
lemma norm_pow_mul_det_gram_mul_le_of_detCertificateAt {n n' : ℕ} {y : Fin n → V}
    {z : Fin n' → V} {ι : PrimePadicIso} {ξ : T} (hξ : L.IsAllowed ι.prime ξ) {Δ : T → ℂ}
    {e : ℝ} (hcert : L.DetCertificateAt Δ ι ξ e) {a : ℝ}
    {u : Matrix (Fin n) (Fin n) ι.valuationSubring}
    {u' : Matrix (Fin n) (Fin n) ι.bar.valuationSubring}
    (hu : ι.Carries u y (L.integralVectors ι) a)
    (hu' : ι.bar.Carries u' y (L.integralVectors ι.bar) a) {γ : ℂ}
    (hz : ∀ i : Fin n', γ • L.lift ξ (z i) ∈ L.lattice ξ ι)
    (hz' : ∀ i : Fin n', γ • L.lift ξ (z i) ∈ L.lattice ξ ι.bar) :
    ‖ι.iso (((‖γ‖ : ℂ) ^ 2) ^ n' * ((gram ℂ (L.lift ξ ∘ Sum.elim y z)).det * Δ ξ))‖ ≤
      exp (2 * (a * log ι.prime) + e) := by
  obtain ⟨v, hv_det, hv_mem⟩ := exists_matrix_elim_mem_lattice hξ hu.sum_smul_mem hz
  obtain ⟨v', hv'_det, hv'_mem⟩ :=
    exists_matrix_elim_mem_lattice (ι := ι.bar) hξ hu'.sum_smul_mem hz'
  -- The certificate, for the two cleared families.
  set w : Fin n ⊕ Fin n' → V := Sum.elim y z
  have h_cert := hcert (fun a ↦ ∑ k, v a k • w k) (fun a ↦ ∑ k, v' a k • w k)
    (fun a ↦ by simpa only [map_sum, map_smul] using hv_mem a)
    (fun a ↦ by simpa only [map_sum, map_smul] using hv'_mem a)
  beta_reduce at h_cert
  -- Its pairing determinant is `conj (det v') · Gram(ξ) · det v`.
  have h_mat : (Matrix.of fun a b ↦
      ⟪L.lift ξ (∑ k, v' a k • w k), L.lift ξ (∑ k, v b k • w k)⟫_ℂ) =
        v'ᴴᵀ * (gram ℂ (L.lift ξ ∘ w) * vᵀ) := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
      Matrix.conjTranspose_apply, Matrix.gram_apply, Function.comp_apply, map_sum, map_smul,
      inner_sum, sum_inner, inner_smul_left, inner_smul_right, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [starRingEnd_apply]
    ring
  set Gram : ℂ := (gram ℂ (L.lift ξ ∘ w)).det
  have h_pair : ‖ι.bar.iso v'.det‖ * ‖ι.iso (Gram * Δ ξ)‖ * ‖ι.iso v.det‖ ≤ exp e := by
    rw [h_mat, det_mul, det_mul, det_transpose, det_transpose, det_conjTranspose] at h_cert
    rw [ι.bar_snd_apply]
    convert h_cert using 1
    simp only [map_mul, norm_mul, starRingEnd_apply]
    ring
  set β : ℝ := a * log ι.prime with hβ
  have h_exp_loss : exp (-β) = ((ι.prime : ℕ) : ℝ) ^ (-a) := by
    rw [rpow_def_of_pos (mod_cast ι.fact_prime.out.pos), mul_neg, mul_comm, hβ]
  have h_det_lower : exp (-β) ≤ ‖ι.iso (u.det : ℂ)‖ := h_exp_loss.trans_le hu.le_norm_det
  have hu'_det : exp (-β) ≤ ‖ι.bar.iso (u'.det : ℂ)‖ := h_exp_loss.trans_le hu'.le_norm_det
  calc ‖ι.iso (((‖γ‖ : ℂ) ^ 2) ^ n' * (Gram * Δ ξ))‖
      = ‖ι.bar.iso γ‖ ^ n' * ‖ι.iso (Gram * Δ ξ)‖ * ‖ι.iso γ‖ ^ n' := by
        rw [map_mul, norm_mul, ι.bar_snd_apply]
        simp only [← Complex.conj_mul', mul_pow, map_mul, map_pow, norm_mul, norm_pow]
        ring
    _ = exp (2 * β) * (exp (-β) * ‖ι.bar.iso γ‖ ^ n' * ‖ι.iso (Gram * Δ ξ)‖ *
          (exp (-β) * ‖ι.iso γ‖ ^ n')) := by
        rw [two_mul, Real.exp_add, Real.exp_neg]
        field_simp
    _ ≤ exp (2 * β) * (‖ι.bar.iso v'.det‖ * ‖ι.iso (Gram * Δ ξ)‖ * ‖ι.iso v.det‖) := by
        simp only [hv_det, hv'_det, map_mul, map_pow, norm_mul, norm_pow]
        gcongr
    _ ≤ exp (2 * β) * exp e := mul_le_mul_of_nonneg_left h_pair (exp_nonneg _)
    _ = exp (2 * β + e) := (Real.exp_add _ _).symm

omit [Module.Finite ℂ V] in
/-- **(CCdet), heights.** Let `y` have index at most `δ`, let `ξ_ι = θ ι` be allowed at the prime of
`ι`, let `γ_ι Θ_{ξ_ι} z_i` be integral at `ι` and `ῑ`, and let (CCdet) hold at every `ι` for `ξ_ι`
with losses `β l` of sum at most `b_cert`. Then `|γ_ι| ^ (2 n') Gram(ξ_ι) Δ_{ξ_ι}` has height at
most `2 δ + b_cert`. -/
lemma heightLe_pow_mul_det_gram_mul_of_detCertificate {n n' : ℕ} {y : Fin n → V}
    {z : Fin n' → V} {δ : ℝ} (hδ : L.IndexLe y δ) {θ : PrimePadicIso → T}
    (hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι)) {Δ : T → ℂ} {β : ℕ → ℝ}
    {b_cert : ℝ} (hβ : ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) → ∑ l ∈ S, β l ≤ b_cert)
    (hcert : ∀ ι : PrimePadicIso, L.DetCertificateAt Δ ι (θ ι) (β ι.prime))
    {γ : PrimePadicIso → ℂ}
    (hz : ∀ (ι : PrimePadicIso) (i : Fin n'), γ ι • L.lift (θ ι) (z i) ∈ L.lattice (θ ι) ι)
    (hz' : ∀ (ι : PrimePadicIso) (i : Fin n'), γ ι • L.lift (θ ι) (z i) ∈ L.lattice (θ ι) ι.bar) :
    HeightLe (fun ι : PrimePadicIso ↦ ((‖γ ι‖ : ℂ) ^ 2) ^ n' *
      ((gram ℂ (L.lift (θ ι) ∘ Sum.elim y z)).det * Δ (θ ι))) (2 * δ + b_cert) := by
  obtain ⟨e, -, he_sum, h_carries⟩ := hδ
  refine .of_le (e := fun l ↦ 2 * (e l * log l) + β l) (fun S hS ↦ ?_) fun ι ↦ ?_
  · rw [sum_add_distrib, ← mul_sum]
    linarith [he_sum S hS, hβ S hS]
  · obtain ⟨⟨u, hu⟩, ⟨u', hu'⟩⟩ := h_carries ι, h_carries ι.bar
    exact norm_pow_mul_det_gram_mul_le_of_detCertificateAt (hθ ι) (hcert ι) hu hu' (hz ι)
      (hz' ι)

/-- **A twist for each prime, through the joint determinant clause (CCdet).** Let `L` be a twisted
lattice with maps `Θ_ξ = L.lift ξ` and volumes `Z(ξ)`, and `Δ_ξ` scalars, one for each twist. Let
`y, z` be a basis of `V`, `ξ_ι = θ ι` allowed at the prime of `ι`, and suppose, as in
`covolume_add_index_nonneg`, that `y` has covolume at most `c` and index at most `δ`, that
`γ_ι Θ_{ξ_ι} z_i` is integral at `ι` and `ῑ`, that `‖Θ_1 z_i‖_σ² ≤ exp b_short` and that
`|γ_ι| ^ (-2)` has height at most `b_denom`. Suppose moreover that
* (CCdet) holds at every `ι` for `ξ_ι`, with losses of sum at most `b_cert`;
* every conjugate of `Δ_1 ≠ 0` has size at most `exp h_arch`;
* the ratio `Z(1) Δ_1 / (Z(ξ_ι) Δ_{ξ_ι})` has height at most `b_ratio`.

Then `0 ≤ c + 2 δ + n' (b_short + b_denom) + (b_cert + h_arch + b_ratio)`. This is the conclusion of
`covolume_add_index_nonneg` with `b_volume = b_cert + h_arch + b_ratio`. Neither `Δ_{ξ_ι}` alone nor
`Z(1) / Z(ξ_ι)` alone is bounded: only their product with the chain Gram determinant. -/
theorem covolume_add_index_nonneg_of_detCertificate {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V}
    (h_inj : Function.Injective (L.lift 1))
    (h_indep : LinearIndependent ℂ (Sum.elim y z)) (h_card : finrank ℂ V = n + n')
    {θ : PrimePadicIso → T} (hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι))
    (h_volume_ne : ∀ ι : PrimePadicIso, L.volume (θ ι) ≠ 0)
    {Δ : T → ℂ} (hΔ_one : Δ 1 ≠ 0) (hΔ_ne : ∀ ι : PrimePadicIso, Δ (θ ι) ≠ 0)
    {c δ b_short b_denom b_cert h_arch b_ratio : ℝ} (hc : L.CovolumeLe y c) (hδ : L.IndexLe y δ)
    {γ : PrimePadicIso → ℂ} (hγ_ne : ∀ ι, γ ι ≠ 0)
    (hz_int : ∀ (ι : PrimePadicIso) (i : Fin n'), γ ι • L.lift (θ ι) (z i) ∈ L.lattice (θ ι) ι)
    (hz_conj : ∀ (ι : PrimePadicIso) (i : Fin n'),
      γ ι • L.lift (θ ι) (z i) ∈ L.lattice (θ ι) ι.bar)
    (hz_short : ∀ (i : Fin n') (σ : ℂ ≃+* ℂ), L.normSqAt (z i) σ ≤ exp b_short)
    (hγ : HeightLe (fun ι : PrimePadicIso ↦ ((‖γ ι‖ : ℂ) ^ 2)⁻¹) b_denom)
    {β : ℕ → ℝ} (hβ : ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) → ∑ l ∈ S, β l ≤ b_cert)
    (hcert : ∀ ι : PrimePadicIso, L.DetCertificateAt Δ ι (θ ι) (β ι.prime))
    (hΔ_arch : ∀ σ : ℂ ≃+* ℂ, ‖σ (Δ 1)‖ ≤ exp h_arch)
    (hρ : HeightLe (fun ι : PrimePadicIso ↦ L.volume 1 / L.volume (θ ι) * (Δ 1 / Δ (θ ι)))
      b_ratio) :
    0 ≤ c + 2 * δ + n' * (b_short + b_denom) + (b_cert + h_arch + b_ratio) := by
  set g : ℂ := (gram ℂ (Sum.elim y z)).det
  have hG (ξ : T) : (gram ℂ (L.lift ξ ∘ Sum.elim y z)).det = L.volume ξ * g :=
    det_gram_comp (L.lift ξ) _ (by simpa using h_card)
  have hg : g ≠ 0 := det_gram_ne_zero_iff_linearIndependent.2 h_indep
  have h_vol_one : L.volume 1 ≠ 0 := volume_ne_zero h_inj
  -- Archimedean side: `Gram(1) Δ_1`, from the covolume and `h_arch`.
  have h_arch_one (σ : ℂ ≃+* ℂ) :
      ‖σ ((gram ℂ (L.lift 1 ∘ Sum.elim y z)).det * Δ 1)‖ ≤ exp ((c + n' * b_short) + h_arch) := by
    rw [map_mul, norm_mul, Real.exp_add]
    exact mul_le_mul ((hc.sumElim (covolumeLe_of_normSqAt_le hz_short)).norm_map_det_gram_le σ)
      (hΔ_arch σ) (norm_nonneg _) (exp_nonneg _)
  have h_inv : HeightLe (fun _ ↦ ((gram ℂ (L.lift 1 ∘ Sum.elim y z)).det * Δ 1)⁻¹)
      ((c + n' * b_short) + h_arch) := .inv_const h_arch_one
  -- Finite places: (CCdet) for the cleared families.
  have h_fin := heightLe_pow_mul_det_gram_mul_of_detCertificate hδ hθ hβ hcert hz_int hz_conj
  -- The four families multiply to one.
  have h_one : HeightLe 1
      ((2 * δ + b_cert) + n' * b_denom + b_ratio + ((c + n' * b_short) + h_arch)) := by
    convert ((h_fin.mul (hγ.pow n')).mul hρ).mul h_inv using 1
    funext ι
    have hγ' : (‖γ ι‖ : ℂ) ≠ 0 := by simpa using hγ_ne ι
    have hV := h_volume_ne ι
    have hD := hΔ_ne ι
    simp only [Pi.one_apply, Pi.mul_apply, Pi.pow_apply, hG]
    field_simp
    rw [← mul_pow, mul_one_div_cancel (pow_ne_zero 2 hγ'), one_pow]
  linarith [h_one.nonneg_of_one]

end Closing

end New.TwistedLattice

namespace New.Data

open Submodule LinearMap CriticalPair Exchange LevelPlaces.LevelForm

variable {P : Parameters} {D : Data P} [D.profile.IsFullScale]

/-! ### The joint compression determinant -/

variable (D) in
/-- **The joint compression determinant** `Δ(ξ) = ∏_{1 ≤ j ≤ m} det (pr U_{ξ ^ j})`, the product over
the single lifts of the determinant of the comparison operator `comparisonOp j` compressed to the
range of the lift (`liftCompression`). Clause G1 bounds each factor; (CCdet) bounds the product,
times the Gram determinant of the chain. -/
noncomputable def jointCompressionDet (ξ : D.MFoldTwist) : ℂ :=
  ∏ j : D.LiftIndex, (liftCompression (comparisonOp j) (ξ.powTwist j)).det

omit [D.profile.IsFullScale] in
variable (D) in
/-- There are `m` single lifts. -/
lemma card_liftIndex : Fintype.card D.LiftIndex = D.m := by
  simp

/-- The `j`-th power of the trivial `m`-fold twist is the trivial twist. -/
lemma mFoldTwist_one_powTwist (j : D.LiftIndex) : (1 : D.MFoldTwist).powTwist j = 1 := by
  have h_ext : ∀ {a b : D.Twist}, a.toTameChar = b.toTameChar → a = b := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    cases h
    rfl
  exact h_ext (by exact mFoldTwist_one_pow j)

/-- The compression `pr U_ϑ` is invertible. -/
lemma det_liftCompression_ne_zero (j : D.LiftIndex) (ϑ : D.Twist) :
    (liftCompression (comparisonOp j) ϑ).det ≠ 0 := by
  obtain ⟨C, hC, h_cancel⟩ := (isComparisonOperator_comparisonOp j).exists_normDet_sq_mul_det_eq
  exact right_ne_zero_of_mul ((h_cancel ϑ).trans_ne
    (mul_ne_zero hC (pow_ne_zero _ (heckeValueProd_div_ne_zero j ϑ))))

lemma jointCompressionDet_ne_zero (ξ : D.MFoldTwist) : D.jointCompressionDet ξ ≠ 0 :=
  prod_ne_zero_iff.2 fun j _ ↦ det_liftCompression_ne_zero j _

/-- The joint compression determinant at the trivial twist has all conjugates of size at most
`exp (m d · 3 f m b log² b)` (`IsComparisonOperator.norm_map_det_liftCompression_le`, for each `j`). -/
lemma norm_map_jointCompressionDet_one_le (σ : ℂ ≃+* ℂ) :
    ‖σ (D.jointCompressionDet 1)‖ ≤
      exp (D.m * (D.targetDim * (3 * (D.f * D.m * D.b * D.logB ^ 2)))) := by
  calc ‖σ (D.jointCompressionDet 1)‖ = ∏ j : D.LiftIndex,
        ‖σ (liftCompression (comparisonOp j) ((1 : D.MFoldTwist).powTwist j)).det‖ := by
        rw [jointCompressionDet, map_prod, norm_prod]
    _ ≤ ∏ _j : D.LiftIndex, exp (D.targetDim * (3 * (D.f * D.m * D.b * D.logB ^ 2))) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
        rw [mFoldTwist_one_powTwist, D.targetDim_eq_finrank_goodForms_spaceW j]
        exact (isComparisonOperator_comparisonOp j).norm_map_det_liftCompression_le σ
    _ = _ := by rw [prod_const, Finset.card_univ, D.card_liftIndex, ← Real.exp_natCast_mul]

/-- A copy of the private `liftDeterminant_one_div_eq` of `Galois.Interface.New.OneLift.LiftVolumeHeight`. -/
private lemma liftDeterminant_one_div_eq'' {j : D.LiftIndex} {C : ℂ} {d : ℕ} (hC : C ≠ 0)
    (h_cancel : ∀ ϑ : D.Twist,
      (D.goodLift ϑ j).normDet ^ 2 * (liftCompression (comparisonOp j) ϑ).det =
        C * (heckeValueProd j ϑ / heckeValueProd j 1) ^ d)
    (h_ratio : ∀ ϑ : D.Twist, heckeValueProd j ϑ / heckeValueProd j 1 ≠ 0)
    (hΔ_ne : ∀ ϑ : D.Twist, (liftCompression (comparisonOp j) ϑ).det ≠ 0)
    (ξ : D.MFoldTwist) :
    D.liftDeterminant 1 j / D.liftDeterminant ξ j =
      (liftCompression (comparisonOp j) (ξ.powTwist j)).det /
          (liftCompression (comparisonOp j) 1).det *
        (heckeValueProd j (ξ.powTwist j) / heckeValueProd j 1)⁻¹ ^ d := by
  set ρ : ℂ := heckeValueProd j (ξ.powTwist j) / heckeValueProd j 1
  have h_twist : D.liftDeterminant ξ j * (liftCompression (comparisonOp j) (ξ.powTwist j)).det =
      C * ρ ^ d :=
    h_cancel (ξ.powTwist j)
  have h_trivial : D.liftDeterminant 1 j * (liftCompression (comparisonOp j) 1).det = C := by
    rw [liftDeterminant, mFoldTwist_one_pow]
    exact (h_cancel 1).trans (by simp [(div_ne_zero_iff.1 (h_ratio 1)).2])
  have hρ : ρ ≠ 0 := h_ratio (ξ.powTwist j)
  rw [eq_div_of_mul_eq (hΔ_ne _) h_twist, eq_div_of_mul_eq (hΔ_ne _) h_trivial, inv_pow]
  field [hΔ_ne, pow_ne_zero d hρ, hC]

/-- **One lift, jointly with its compression.** `Z_j(1) / Z_j(ξ ^ j)` times
`det (pr U_1) / det (pr U_{ξ ^ j})` is the abelian number `ρ_{ξ ^ j} ^ (-d)`
(`IsComparisonOperator.exists_normDet_sq_mul_det_eq`). -/
lemma liftDeterminant_ratio_mul_det_ratio (j : D.LiftIndex) (ξ : D.MFoldTwist) :
    D.liftDeterminant 1 j / D.liftDeterminant ξ j *
        ((liftCompression (comparisonOp j) ((1 : D.MFoldTwist).powTwist j)).det /
          (liftCompression (comparisonOp j) (ξ.powTwist j)).det) =
      (heckeValueProd j (ξ.powTwist j) / heckeValueProd j 1)⁻¹ ^ D.targetDim := by
  obtain ⟨C, hC, h_cancel⟩ := (isComparisonOperator_comparisonOp j).exists_normDet_sq_mul_det_eq
  have hΔ_ne := det_liftCompression_ne_zero (D := D) j
  rw [D.targetDim_eq_finrank_goodForms_spaceW j, mFoldTwist_one_powTwist,
    liftDeterminant_one_div_eq'' hC h_cancel (heckeValueProd_div_ne_zero j) hΔ_ne ξ]
  have h1 := hΔ_ne 1
  have h2 := hΔ_ne (ξ.powTwist j)
  field_simp

/-- **The joint ratio is abelian.** For a family with small ratios whose main pairs have the
absolute rank-one target, `Z(1) Δ(1) / (Z(ξ_ι) Δ(ξ_ι))`, with `Z` the chain determinant and `Δ` the
joint compression determinant, has height at most
`d (b + m (10 m x₁ + k (6 denominatorBudget - directionAmount)))`. It is
`|scalar(ξ_ι)| ^ (-d) ∏_j ρ_{ξ_ι ^ j} ^ (-d)`: the factorisation of the chain determinant
(`exists_chainDeterminant_one_div_eq`) times, for each `j`, `liftDeterminant_ratio_mul_det_ratio`.
No Gram clause enters. -/
lemma heightLe_chainDeterminant_ratio_mul_jointCompressionDet_ratio
    {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.HasSmallRatios θ)
    (h_rank : ∀ (j : D.LiftIndex) (p : D.CriticalPair) (hp : p.IsMainPair j),
      D.RankOneTargetAbs θ j p hp) :
    HeightLe (fun ι : PrimePadicIso ↦ D.chainDeterminant 1 / D.chainDeterminant (θ ι) *
        (D.jointCompressionDet 1 / D.jointCompressionDet (θ ι)))
      (D.targetDim * (D.b + D.m * (10 * D.m * D.x₁ +
        D.k * (6 * D.denominatorBudget - D.directionAmount)))) := by
  obtain ⟨e, h_factor⟩ := D.exists_chainDeterminant_one_div_eq
  let scalar (ϑ : D.MFoldTwist) : ℝ := (ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
    ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ
  have h_scalar : HeightLe (fun ι : PrimePadicIso ↦ (scalar (θ ι) : ℂ)⁻¹) D.b := by
    have h_cost : D.m * D.m * (D.t * D.x₁) ≤ D.b := D.le_of_hasLogBound
    exact (hθ.heightLe_inv_rpow_mul_prod_quotientRatio e).mono h_cost fun _ ↦ le_rfl
  have h_lifts : HeightLe
      (∏ j : D.LiftIndex, (fun ι : PrimePadicIso ↦
        (heckeValueProd j ((θ ι).powTwist j) / heckeValueProd j 1)⁻¹) ^ D.targetDim)
      (∑ _j : D.LiftIndex, D.targetDim *
        (10 * D.m * D.x₁ + D.k * (6 * D.denominatorBudget - D.directionAmount))) :=
    TauCeti.PrimePadicIso.HeightLe.prod fun j _ ↦
      (heightLe_inv_heckeValueProd_div_of_rankOneTargetAbs hθ j (h_rank j)).pow D.targetDim
  refine ((h_scalar.pow D.targetDim).mul h_lifts).mono (le_of_eq ?_) fun ι ↦ le_of_eq ?_
  · rw [sum_const, Finset.card_univ, D.card_liftIndex, nsmul_eq_mul]
    ring
  · congr 2
    have h_conv : ∏ j ∈ Icc 1 D.m, D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j =
        ∏ j : D.LiftIndex, D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j :=
      Finset.prod_subtype _ (fun x ↦ by simp) _
    rw [h_factor, h_conv, jointCompressionDet, jointCompressionDet, ← prod_div_distrib,
      mul_assoc, ← prod_mul_distrib]
    simp only [Pi.mul_apply, Pi.pow_apply, Finset.prod_apply, scalar]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ liftDeterminant_ratio_mul_det_ratio j (θ ι)

/-! ### The joint partial target -/

variable (D) in
/-- **(CCdet) with its budget** along the family `θ`: losses `β l` (nats per prime) with
`∑_{l ∈ T} β l ≤ d m r denominatorBudget` over every finite set of primes, such that (CCdet) holds at
every `ι` for the twist `θ ι`, with `Δ` the joint compression determinant. The budget is the sum
over the `m` lifts of the budgets `d r denominatorBudget` of `DetBudgetWeak`. -/
def JointDetBudget (θ : PrimePadicIso → D.MFoldTwist) : Prop :=
  ∃ β : ℕ → ℝ, (∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) →
      ∑ l ∈ T, β l ≤ D.targetDim * (D.m * (D.r * D.denominatorBudget))) ∧
    ∀ ι : PrimePadicIso, D.targetLattice.DetCertificateAt D.jointCompressionDet ι (θ ι) (β ι.prime)

variable (D) in
/-- **Joint partial target**: one family of `m`-fold twists `θ ι` with small ratios, the joint
determinant clause (CCdet) with its budget, and the absolute rank-one target for every main pair.
It is `PartialTargetAbs` with the `m` clauses `DetBudgetWeak θ j` replaced by `JointDetBudget θ`. -/
def PartialTargetJoint : Prop :=
  ∃ θ : PrimePadicIso → D.MFoldTwist, D.HasSmallRatios θ ∧ D.JointDetBudget θ ∧
    ∀ (j : D.LiftIndex) (p : D.CriticalPair) (hp : p.IsMainPair j), D.RankOneTargetAbs θ j p hp

/-- The `m` determinant budgets give the joint one: `PartialTargetAbs ⇒ PartialTargetJoint`. -/
theorem PartialTargetAbs.partialTargetJoint (h : D.PartialTargetAbs) : D.PartialTargetJoint := by
  obtain ⟨θ, hθ, h_det, h_rank⟩ := h
  choose β hβ_sum hβ using h_det
  refine ⟨θ, hθ, ⟨fun l ↦ D.targetDim * (D.r * ∑ j : D.LiftIndex, β j l), fun T hT ↦ ?_,
    fun ι ↦ TwistedLattice.detCertificateAt_of_norm_le (hθ.coprime ι) ?_⟩, h_rank⟩
  · rw [← mul_sum, ← mul_sum, sum_comm]
    have h_le : ∑ j : D.LiftIndex, ∑ l ∈ T, β j l ≤ ∑ _j : D.LiftIndex, D.denominatorBudget :=
      sum_le_sum fun j _ ↦ hβ_sum j T hT
    rw [sum_const, Finset.card_univ, D.card_liftIndex, nsmul_eq_mul] at h_le
    calc _ ≤ (D.targetDim : ℝ) * (D.r * (D.m * D.denominatorBudget)) := by gcongr
      _ = _ := by ring
  · dsimp only
    rw [jointCompressionDet, map_prod, norm_prod, mul_sum, mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
    have := hβ j ι
    rwa [← D.targetDim_eq_finrank_goodForms_spaceW j] at this

/-! ### Theorem C, the main inequality and GRH from the joint partial target -/

section LowerBound

variable (hJ : D.PartialTargetJoint) {n : ℕ} {y : Fin n → D.targetForms} {δ c : ℝ}
  (hy : LinearIndependent ℂ y)
include hJ hy

/-- **Theorem C with its completion cost, from the joint partial target.** As
`integral_forms_long_with_completion_cost`, with `LiftHeightsExist` replaced by
`D.PartialTargetJoint` and the closing step by `covolume_add_index_nonneg_of_detCertificate`. -/
theorem integral_forms_long_with_completion_cost_of_partialTargetJoint
    (hδ : D.targetLattice.IndexLe y δ) (hc : D.targetLattice.CovolumeLe y c) :
    D.targetDim * (D.mainAmount - D.f * D.a * D.logB ^ 4 - D.b) ≤
      c + 2 * δ + ((D.targetDim : ℝ) - n) * (2 * D.x₁ ^ 2 * D.b ^ 2 + D.b) := by
  obtain ⟨θ, h_small_ratios, ⟨β, hβ_sum, h_cert⟩, h_rank⟩ := hJ
  obtain ⟨e, γ, hγ_ne, -, hγ_norm, h_auxiliary_span⟩ := D.exists_span_isAuxiliaryForm_eq_top
  obtain ⟨n', z, hz, h_completed_indep, h_completed_card⟩ :=
    exists_extend_basis_of_span_eq_top hy h_auxiliary_span
  have hz_aux (i : Fin n') : D.IsAuxiliaryForm γ (z i) := hz i
  have hz_int (i : Fin n') (ι : PrimePadicIso) (ϑ : D.MFoldTwist)
      (hϑ : Nat.Coprime ι.prime ϑ.normQ) : γ ϑ • D.Θ ϑ (z i) ∈ integralForms ι.place :=
    (hz_aux i).smul_lift_mem_integralForms ι ϑ hϑ
  have hz_short (i : Fin n') (σ : ℂ ≃+* ℂ) :
      D.targetLattice.normSqAt (z i) σ ≤ exp (2 * D.x₁ ^ 2 * D.b ^ 2) :=
    (normSqAt_targetLattice (z i) σ).trans_le ((hz_aux i).normSqAt_lift_le σ)
  have h_auxiliary_scalar_height :
      HeightLe (fun ι : PrimePadicIso ↦ ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹) D.b := by
    have h_cost : 2 * (D.m * D.m * (D.t * D.x₁)) ≤ D.b := D.le_of_hasLogBound
    refine ((h_small_ratios.heightLe_inv_rpow_mul_prod_turnRatio e).pow 2).mono (mod_cast h_cost)
      fun ι ↦ le_of_eq ?_
    rw [hγ_norm, Pi.pow_apply, inv_pow]
  -- The joint ratio `Z(1) Δ(1) / (Z(ξ_ι) Δ(ξ_ι))` is abelian.
  have h_ratio_height : HeightLe (fun ι : PrimePadicIso ↦
      D.targetLattice.volume 1 / D.targetLattice.volume (θ ι) *
        (D.jointCompressionDet 1 / D.jointCompressionDet (θ ι)))
      (D.targetDim * (D.b + D.m * (10 * D.m * D.x₁ +
        D.k * (6 * D.denominatorBudget - D.directionAmount)))) :=
    heightLe_chainDeterminant_ratio_mul_jointCompressionDet_ratio h_small_ratios h_rank
  have h_product_formula := TwistedLattice.covolume_add_index_nonneg_of_detCertificate
      (injective_lift_targetLattice 1) h_completed_indep h_completed_card h_small_ratios.coprime
      (fun ι ↦ TwistedLattice.volume_ne_zero (injective_lift_targetLattice (θ ι)))
      (jointCompressionDet_ne_zero 1) (fun ι ↦ jointCompressionDet_ne_zero (θ ι))
      hc hδ (γ := fun ι ↦ γ (θ ι)) (fun ι ↦ hγ_ne (θ ι))
      (fun ι i ↦ hz_int i ι (θ ι) (h_small_ratios.coprime ι))
      (fun ι i ↦ hz_int i ι.bar (θ ι) (h_small_ratios.coprime ι))
      hz_short h_auxiliary_scalar_height hβ_sum h_cert norm_map_jointCompressionDet_one_le
      h_ratio_height
  -- The three budgets add up to the single-lift budget of `LiftHeights`, summed over `j`.
  have h_bound : 3 * (D.f * D.m * D.b * D.logB ^ 2) + D.r * D.denominatorBudget +
      (10 * D.m * D.x₁ + D.k * (6 * D.denominatorBudget - D.directionAmount)) ≤
        D.k * (D.logB * D.denominatorBudget - D.directionAmount) := by
    simpa [mul_sub, add_sub] using D.le_of_hasLogBound
  have h_budget : D.k * (D.logB * D.denominatorBudget) = D.f * D.a * D.logB ^ 4 / D.m := by
    rw [denominatorBudget, errorUnit]
    have hk : (D.k : ℝ) ≠ 0 := (HasLogBound.pos D).ne'
    field_simp
  have hm_pos : (0 : ℝ) < D.m := HasLogBound.pos D
  have h_main : D.m * (D.k * (D.logB * D.denominatorBudget - D.directionAmount)) =
      D.f * D.a * D.logB ^ 4 - D.mainAmount := by
    rw [mul_sub, h_budget, mainAmount]
    field_simp
  have h_total : D.targetDim * (D.m * (D.r * D.denominatorBudget)) +
      D.m * (D.targetDim * (3 * (D.f * D.m * D.b * D.logB ^ 2))) +
      D.targetDim * (D.b + D.m * (10 * D.m * D.x₁ +
        D.k * (6 * D.denominatorBudget - D.directionAmount))) ≤
        D.targetDim * (D.b + D.f * D.a * D.logB ^ 4 - D.mainAmount) := by
    have hd : (0 : ℝ) ≤ D.targetDim := Nat.cast_nonneg _
    have h_m := mul_le_mul_of_nonneg_left h_bound hm_pos.le
    rw [h_main] at h_m
    have h_d := mul_le_mul_of_nonneg_left h_m hd
    nlinarith [h_d]
  have h_dim : (D.targetDim : ℝ) = n + n' := mod_cast h_completed_card
  have h_missing_dimension : (n' : ℝ) = D.targetDim - n := by linarith
  rw [h_missing_dimension] at h_product_formula
  linarith

/-- **Theorem C from the joint partial target.** As `integral_forms_long`. -/
theorem integral_forms_long_of_partialTargetJoint (hn : (1 - 4 / D.b ^ 2) * D.targetDim ≤ n)
    (hδ : D.targetLattice.IndexLe y δ) (hc : D.targetLattice.CovolumeLe y c) :
    D.targetDim * (D.mainAmount - 3 * (D.f * D.a * D.logB ^ 4)) ≤ c + 2 * δ := by
  have h_long := integral_forms_long_with_completion_cost_of_partialTargetJoint hJ hy hδ hc
  have h_completion := mul_completion_cost_le hn
  have h_b_le_error : D.targetDim * D.b ≤ D.targetDim * (D.f * D.a * D.logB ^ 4) :=
    mul_le_mul_of_nonneg_left D.le_of_hasLogBound D.targetDim.cast_nonneg
  linarith

end LowerBound

end New.Data

namespace New

open Real Finset Data Module Submodule

/-- **The joint partial target exists** for all data. The analogue of `LiftHeightsExist`. -/
def PartialTargetJointExist : Prop :=
  ∀ (P : Parameters) (D : Data P) [D.profile.IsFullScale], D.PartialTargetJoint

/-- The `m` determinant budgets give the joint one, for all data. -/
theorem partialTargetJointExist_of_partialTargetAbs
    (h : ∀ (P : Parameters) (D : Data P) [D.profile.IsFullScale], D.PartialTargetAbs) :
    PartialTargetJointExist :=
  fun P D _ ↦ (h P D).partialTargetJoint

/-- **Main inequality from the joint partial target.** The proof of `New.star_inequality`, with
`integral_forms_long_of_partialTargetJoint` in place of `integral_forms_long`. -/
theorem star_inequality_of_partialTargetJoint {P : Parameters} (D : Data P)
    [Fact (D.profile ≠ .strip56 ∧ D.profile ≠ .strip45)] [D.profile.IsFullScale]
    (hJ : D.PartialTargetJoint) :
    D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5 := by
  obtain ⟨h_dim_pos, t, h_translate_budget, h_span_dimension⟩ :
      0 < D.targetDim ∧ ∃ t : Finset D.chosenGL,
      #t * finrank ℂ D.ramifiedSourceForms ≤ 5 * D.targetDim * log (1 + 2 * D.b ^ 2) ∧
      (1 - 4 / D.b ^ 2) * D.targetDim ≤ finrank ℂ ↥(⨆ g ∈ t, (D.normalizedPoincare g).range) :=
    D.enough_forms
  let sizeError : ℝ := D.f * D.a * D.logB ^ 4
  let logNormBound : ℝ := D.mainAmount - D.m * D.totalRemainder + sizeError
  let indexBudgetPerDim : ℝ := 20 * log (1 + 2 * D.b ^ 2) * D.errorUnit
  let short : Set D.ramifiedSourceForms :=
    {φ ∈ D.integralRamified | ∀ (g : D.chosenGL) (σ : ℂ ≃+* ℂ),
      (D.Θ 1 (D.normalizedPoincare g φ)).normSqAt σ ≤ exp logNormBound}
  have h_short_span : span ℂ short = ⊤ := D.span_short_integralRamified_eq_top
  obtain ⟨n, y, h_indep, h_near_full_rank, h_image_short⟩ : ∃ (n : ℕ) (y : Fin n → D.targetForms),
      LinearIndependent ℂ y ∧ (1 - 4 / D.b ^ 2) * D.targetDim ≤ n ∧
      ∀ i : Fin n, ∃ g ∈ t, y i ∈ D.normalizedPoincare g '' short := by
    let images : Set D.targetForms := ⋃ g ∈ t, D.normalizedPoincare g '' short
    have span_eq : span ℂ images = ⨆ g ∈ t, (D.normalizedPoincare g).range := by
      simp only [images, span_iUnion₂, span_image, h_short_span, Submodule.map_top]
    obtain ⟨y, hy_mem, -, h_indep⟩ := exists_fun_fin_finrank_span_eq ℂ images
    refine ⟨finrank ℂ (span ℂ images), y, h_indep, by rwa [span_eq], fun i ↦ ?_⟩
    simpa only [images, Set.mem_iUnion, exists_prop] using hy_mem i
  have hn_le : (n : ℝ) ≤ D.targetDim := by simpa using h_indep.fintype_card_le_finrank
  have h_covolume_upper : D.targetLattice.CovolumeLe y (n * logNormBound) := by
    refine TwistedLattice.covolumeLe_of_normSqAt_le fun i σ ↦ ?_
    obtain ⟨g, -, φ, ⟨-, hφ_short⟩, hφ_eq⟩ := h_image_short i
    rw [normSqAt_targetLattice, ← hφ_eq]
    exact hφ_short g σ
  have h_index_upper : D.targetLattice.IndexLe y (D.targetDim * indexBudgetPerDim) := by
    have h_errorUnit_nonneg : 0 ≤ D.errorUnit := (HasLogBound.pos D).le
    have hy_int (i : Fin n) : ∃ g ∈ t, y i ∈ D.normalizedPoincare g '' D.integralRamified := by
      obtain ⟨g, hg, φ, ⟨hφ_int, -⟩, hφ_eq⟩ := h_image_short i
      exact ⟨g, hg, φ, hφ_int, hφ_eq⟩
    have h_four : D.targetLattice.IndexLe y
        (#t * finrank ℂ D.ramifiedSourceForms * (4 * D.errorUnit)) :=
      (D.indexLe_normalizedPoincare t hy_int).mono (by gcongr; norm_num)
    refine h_four.mono ?_
    calc #t * finrank ℂ D.ramifiedSourceForms * (4 * D.errorUnit)
        ≤ 5 * D.targetDim * log (1 + 2 * D.b ^ 2) * (4 * D.errorUnit) := by grw [h_translate_budget]
      _ = D.targetDim * indexBudgetPerDim := by ring
  -- C: the joint Theorem C in place of `integral_forms_long`.
  have h_volume_index_lower :
      D.targetDim * (D.mainAmount - 3 * sizeError) ≤
        n * logNormBound + 2 * (D.targetDim * indexBudgetPerDim) :=
    integral_forms_long_of_partialTargetJoint hJ h_indep h_near_full_rank h_index_upper
      h_covolume_upper
  have h_loss_pos : 0 < sizeError := HasLogBound.pos D
  have h_main_comparison :
      n * (D.mainAmount + sizeError) ≤ D.targetDim * (D.mainAmount + sizeError) :=
    mul_le_mul_of_nonneg_right hn_le (add_nonneg D.mainAmount_nonneg h_loss_pos.le)
  let totalErrorPerDim : ℝ := 4 * sizeError + 2 * indexBudgetPerDim
  have h_main_cancelled : n * (D.m * D.totalRemainder) ≤ D.targetDim * totalErrorPerDim := by
    simp only [logNormBound, totalErrorPerDim] at h_volume_index_lower ⊢
    linarith only [h_volume_index_lower, h_main_comparison]
  have h_half_dimension : (D.targetDim : ℝ) ≤ n * 2 := by
    have h_share : 4 / D.b ^ 2 ≤ 2⁻¹ := D.le_of_hasLogBound
    calc (D.targetDim : ℝ) = (1 - 2⁻¹) * D.targetDim * 2 := by ring
      _ ≤ (1 - 4 / D.b ^ 2) * D.targetDim * 2 := by grw [h_share]
      _ ≤ n * 2 := by grw [h_near_full_rank]
  have hn_pos : (0 : ℝ) < n :=
    pos_of_mul_pos_left ((Nat.cast_pos.2 h_dim_pos).trans_le h_half_dimension) zero_le_two
  have h_error_budget : |2 * totalErrorPerDim| ≤ D.f * D.a * D.logB ^ 5 := D.le_of_hasLogBound
  refine le_of_mul_le_mul_left ?_ hn_pos
  calc n * (D.m * D.totalRemainder) ≤ D.targetDim * |totalErrorPerDim| := by
        grw [h_main_cancelled, ← le_abs_self]
    _ ≤ n * 2 * |totalErrorPerDim| := by grw [h_half_dimension]
    _ = n * |2 * totalErrorPerDim| := by rw [abs_mul, Nat.abs_ofNat, mul_assoc]
    _ ≤ n * (D.f * D.a * D.logB ^ 5) := by grw [h_error_budget]

/-- The main inequality holds at every datum of the profile of RH, once joint partial targets exist. -/
lemma ExponentProfile.hasMainInequality_rh_of_partialTargetJointExist
    (hJ : PartialTargetJointExist) : ExponentProfile.rh.HasMainInequality := fun D hD ↦
  haveI : Fact (D.profile ≠ .strip56 ∧ D.profile ≠ .strip45) :=
    ⟨hD ▸ ⟨ExponentProfile.rh_ne_strip56, ExponentProfile.rh_ne_strip45⟩⟩
  haveI : D.profile.IsFullScale := hD ▸ ExponentProfile.isFullScale_rh
  star_inequality_of_partialTargetJoint D (hJ _ D)

/-- **GRH, half-plane form, from joint partial targets.** As `New.grh_of_liftHeightsExist`, with
the joint determinant clause (CCdet) in place of the `m` single-lift heights. -/
theorem grh_of_partialTargetJointExist (hJ : PartialTargetJointExist) :
    DirichletLNonvanishingRightOfHalf := by
  intro N _ χ s hs h_pole
  have h_edge : (1 : ℝ) - 1 / (ExponentProfile.rh.mDen : ℝ) = 1 / 2 := by
    norm_num [ExponentProfile.rh]
  exact ExponentProfile.HasMainInequality.dirichletL_ne_zero
    (ExponentProfile.hasMainInequality_rh_of_partialTargetJointExist hJ)
    ExponentProfile.isStandard_rh N χ s (by rw [h_edge]; exact hs) h_pole

end New
