import Comparison.New.Reduction.Lattices.TwistForEachPrime
import Galois.Interface.New.OneLift.LiftVolumeHeight

/-!
# The period-lift Gram: one lift needs no `ClearsProjection`

This file is not part of the proof: nothing in the proof imports it. It records an observation about
the closing step of this proof (Levent Alpöge's proof of GRH, with Claude), made while comparing it
with the closing of OpenAI's proof of ERH, which uses different integral changes of basis at
different places (`ProductFormulaAt`). Below, the single-lift result is called P1.

For one lift `Θ_ϑ = D.goodLift ϑ j` the proof bounds two numbers separately at a place `ι`:
the Gram determinant `Gram_ϑ(w) = det ⟨Θ_ϑ w_i, Θ_ϑ w_k⟩` of an integral family (it is integral),
and `det (pr U_ϑ)`, the determinant of the comparison operator `U_ϑ = comparisonOp j ϑ` compressed
to the lifts (`liftCompression`). The second bound is the Gram clause G1: it needs
`ClearsProjection` (`IsComparisonOperator.norm_padic_det_liftCompression_le`, and the `gram` field
of `GoodTwistAt` in (H)). Their product is `det ⟨Θ_ϑ w_i, U_ϑ Θ_ϑ w_k⟩`
(`normDet_sq_mul_det_compression`), and that product is integral outright, up to `n_Aut`: `U_ϑ`
keeps integrality and `n_Aut ⟨φ, φ'⟩` is integral. By the seesaw
`c′_ϑ glue_ϑ* ∘ Θ_ϑ = Θ° = periodLift j` the product is also
`(n_Aut hk² / |c′_ϑ|²) ^ d · det ⟨Θ° w_i, Θ° w_k⟩`, and the period-lift Gram
`X(w) = det ⟨Θ° w_i, Θ° w_k⟩` does not depend on the twist.

## Main results

The abstract statement, for any twisted lattice with a twist-covariant comparison family:
* `New.TwistedLattice.comparisonGram`: the matrix `⟨Θ_ξ v_i, U_ξ Θ_ξ v_k⟩`.
* `New.TwistedLattice.norm_pow_mul_det_comparisonGram_le`,
  `New.TwistedLattice.heightLe_pow_mul_det_comparisonGram`: its determinant is integral at `ι`
  up to the index loss, with no bound on any projection.
* `New.TwistedLattice.covolume_add_index_nonneg_of_seesaw`: **P1**. The variant of
  `New.TwistedLattice.covolume_add_index_nonneg` in which the hypothesis `hZ` (the height of
  `Z(1) / Z(ξ_ι)`) is replaced by the height of `ρ(ξ_ι)⁻¹`, the scalar of the seesaw, plus an
  archimedean bound `h_U` on the comparison operator at the trivial twist.

The single lift (`New.Data`), with `U = comparisonOp j` or any `IsComparisonOperator`:
* `New.Data.IsComparisonOperator.inner_goodLift_eq_ratio_mul`: the seesaw in the form used above,
  `⟨Θ_ϑ y', U_ϑ Θ_ϑ y⟩ = ρ_ϑ ⟨Θ_1 y', U_1 Θ_1 y⟩`, with `ρ_ϑ = hVP(ϑ) / hVP(1)` abelian.
* `New.Data.det_liftComparisonGram_comparisonOp`: the product is
  `(n_Aut hk² / |c′_ϑ|²) ^ d · X(w)`, with `X(w)` the period-lift Gram.
* `New.Data.IsComparisonOperator.norm_pow_mul_det_liftComparisonGram_le_one`: P1's local
  certificate. If the `Θ_ϑ w_i` are integral at `ι` and at `ῑ` and `l ∤ Nm Q(ϑ)`, then
  `n_Aut ^ d det ⟨Θ_ϑ w_i, U_ϑ Θ_ϑ w_k⟩` is integral at `ι`. No `ClearsProjection`.
* `New.Data.norm_padic_pow_mul_det_gram_periodLift_le`: the twist-free period-lift Gram is bounded
  at `ι` by the abelian factor `|c′_ϑ|^(2d)` alone.
* `New.Data.IsComparisonOperator.det_gram_goodLift_mul_det_liftCompression`,
  `New.Data.IsComparisonOperator.norm_pow_mul_det_gram_mul_det_liftCompression_le_one`,
  `New.Data.IsComparisonOperator.norm_det_liftCompression_mul_le_one`: what replaces G1. For an
  integral basis `w`, `Gram_ϑ(w) · det (pr U_ϑ)` is integral up to `n_Aut ^ d`, so
  `|det (pr U_ϑ)|_ι ≤ (|n_Aut|_ι ^ d |Gram_ϑ(w)|_ι)⁻¹`: the denominator of `det (pr U_ϑ)` is
  paid by the Gram of the integral basis, not by a budget `β`.

## Scope

* These are statements for **one** lift. They hold wherever single-lift integrality of the family
  (`Θ_ϑ w_i` integral at `ι` and `ῑ`) is available. The proof certifies integrality only for the
  chain of lifts (`normalizedPoincare_mem_integralVectors`); a chain version needs a chain seesaw
  `c_ξ G_ξ ∘ Θ_ξ = Θ°_ch` that is not in Lean and is open. Nothing here is a chain statement.
* What P1 removes is the rank-`d` clause G1 (`ClearsProjection`, the `gram` clause of (H)). The
  main-pair clause G2 and the small-ratio clause G3 are untouched: the height of `ρ_ϑ⁻¹`, which
  `covolume_add_index_nonneg_of_seesaw` takes as a hypothesis, is what they pay for.
* The abstract theorem works in `New.TwistedLattice`, whose products of integral vectors are
  integral without a factor. For the single-lift forms that factor is `n_Aut`
  (`norm_nsmul_inner_le_one`); the concrete lemmas carry it explicitly.
-/

open Finset Matrix Module Real Submodule InnerProductSpace ComplexOrder
open New

noncomputable section

namespace New

/-- Let `A` be an operator on a complex inner product space `H`, `φ : S → H` a finite family, and
`ι : ℂ → F` a ring map to an ultrametric normed field. If every product
`⟨∑ u'_ac φ_c, A (∑ u_bc φ_c)⟩` is integral at `ι`, then
`‖ι (conj det u')‖ ‖ι det ⟨φ_i, A φ_k⟩‖ ‖ι det u‖ ≤ 1`. For `A = 1` this is
`norm_det_mul_det_gram_mul_det_le_one`. -/
lemma norm_det_mul_det_pairing_mul_det_le_one {F : Type} [NormedField F] [IsUltrametricDist F]
    (ι : ℂ →+* F) {S H : Type} [Fintype S] [DecidableEq S] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : H →ₗ[ℂ] H) {φ : S → H} {u u' : Matrix S S ℂ}
    (h_inner : ∀ a b : S, ‖ι ⟪∑ c : S, u' a c • φ c, A (∑ c : S, u b c • φ c)⟫_ℂ‖ ≤ 1) :
    ‖ι (starRingEnd ℂ u'.det)‖ * ‖ι (Matrix.of fun i k ↦ ⟪φ i, A (φ k)⟫_ℂ).det‖ * ‖ι u.det‖ ≤
      1 := by
  set M : Matrix S S ℂ := Matrix.of fun i k ↦ ⟪φ i, A (φ k)⟫_ℂ
  have h_entry (a b : S) :
      (u'ᴴᵀ * (M * uᵀ)) a b = ⟪∑ c : S, u' a c • φ c, A (∑ c : S, u b c • φ c)⟫_ℂ := by
    simp only [Matrix.mul_apply, M, Matrix.of_apply, Matrix.transpose_apply,
      Matrix.conjTranspose_apply, map_sum, map_smul, inner_sum, sum_inner, inner_smul_left,
      inner_smul_right, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [starRingEnd_apply]
    ring
  have h_det : ‖(ι.mapMatrix (u'ᴴᵀ * (M * uᵀ))).det‖ ≤ 1 :=
    Matrix.abv_det_le_one_of_isNonarchimedean (abv := NormedField.toAbsoluteValue F)
      IsUltrametricDist.isNonarchimedean_norm fun a b ↦ by
        simpa only [NormedField.toAbsoluteValue_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
          h_entry] using h_inner a b
  rw [← ι.map_det] at h_det
  simpa [mul_assoc] using h_det

/-- For a basis `b` of a complex inner product space and an operator `A`, the determinant of the
products `⟨b_i, A b_k⟩` is `det (gram b) · det A`. -/
lemma det_inner_basis_apply {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {S : Type}
    [Fintype S] [DecidableEq S] (b : Basis S ℂ E) (A : E →ₗ[ℂ] E) :
    (Matrix.of fun i k ↦ ⟪b i, A (b k)⟫_ℂ).det = (gram ℂ b).det * A.det := by
  have h_mat : (Matrix.of fun i k ↦ ⟪b i, A (b k)⟫_ℂ) = gram ℂ b * LinearMap.toMatrix b b A := by
    ext i k
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.gram_apply, LinearMap.toMatrix_apply]
    conv_lhs => rw [← b.sum_repr (A (b k))]
    simp only [inner_sum, inner_smul_right]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [h_mat, det_mul, LinearMap.det_toMatrix]

namespace TwistedLattice

variable {V T : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [One T]
  {L : TwistedLattice V T}

variable (L) in
/-- Let `L` be a twisted lattice with maps `Θ_ξ = L.lift ξ`, and `U_ξ` an operator on the space of
the twist `ξ` for each `ξ`. The comparison Gram matrix of a family `v` at `ξ` is the matrix of the
products `⟨Θ_ξ v_i, U_ξ Θ_ξ v_k⟩`. For `U = 1` it is the Gram matrix of `Θ_ξ ∘ v`. -/
def comparisonGram (U : ∀ ξ : T, L.Space ξ →ₗ[ℂ] L.Space ξ) (ξ : T) {S : Type} (v : S → V) :
    Matrix S S ℂ :=
  Matrix.of fun i k ↦ ⟪L.lift ξ (v i), U ξ (L.lift ξ (v k))⟫_ℂ

/-- **Seesaw.** If `⟨Θ_ξ v, U_ξ Θ_ξ v'⟩ = ρ(ξ) ⟨Θ_1 v, U_1 Θ_1 v'⟩` for all `v, v'`, then the
comparison Gram determinant at `ξ` is `ρ(ξ) ^ |S|` times the one at the trivial twist. -/
lemma det_comparisonGram_eq_pow_mul {U : ∀ ξ : T, L.Space ξ →ₗ[ℂ] L.Space ξ} {ρ : T → ℂ}
    (h_seesaw : ∀ (ξ : T) (v v' : V),
      ⟪L.lift ξ v, U ξ (L.lift ξ v')⟫_ℂ = ρ ξ * ⟪L.lift 1 v, U 1 (L.lift 1 v')⟫_ℂ)
    (ξ : T) {S : Type} [Fintype S] [DecidableEq S] (w : S → V) :
    (L.comparisonGram U ξ w).det = ρ ξ ^ Fintype.card S * (L.comparisonGram U 1 w).det := by
  have h_mat : L.comparisonGram U ξ w = ρ ξ • L.comparisonGram U 1 w := by
    ext i k
    simp only [comparisonGram, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    exact h_seesaw ξ (w i) (w k)
  rw [h_mat, Matrix.det_smul]

/-- **Comparison Gram determinants, valuations.** Let `ξ` be allowed at the prime `l` of `ι`, and
let `U_ξ` keep the vectors integral at `ι`. Let `u` and `u'` carry `y` into the vectors integral at
`ι` and at `ῑ` with loss `a`, and let `γ Θ_ξ z_i` be integral at `ι` and at `ῑ`. Then
`‖ι (|γ| ^ (2 n') det ⟨Θ_ξ v_i, U_ξ Θ_ξ v_k⟩)‖ ≤ l ^ (2 a)` for `v = (y, z)`. This is
`norm_pow_mul_det_gram_le` with `U_ξ` inserted; it needs no bound on a projection. -/
lemma norm_pow_mul_det_comparisonGram_le {U : ∀ ξ : T, L.Space ξ →ₗ[ℂ] L.Space ξ}
    {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V} {ι : PrimePadicIso} {ξ : T}
    (hξ : L.IsAllowed ι.prime ξ) (hU : ∀ φ ∈ L.lattice ξ ι, U ξ φ ∈ L.lattice ξ ι) {a : ℝ}
    {u : Matrix (Fin n) (Fin n) ι.valuationSubring}
    {u' : Matrix (Fin n) (Fin n) ι.bar.valuationSubring}
    (hu : ι.Carries u y (L.integralVectors ι) a)
    (hu' : ι.bar.Carries u' y (L.integralVectors ι.bar) a) {γ : ℂ}
    (hz : ∀ i : Fin n', γ • L.lift ξ (z i) ∈ L.lattice ξ ι)
    (hz' : ∀ i : Fin n', γ • L.lift ξ (z i) ∈ L.lattice ξ ι.bar) :
    ‖ι.iso (((‖γ‖ : ℂ) ^ 2) ^ n' * (L.comparisonGram U ξ (Sum.elim y z)).det)‖ ≤
      exp (2 * (a * log ι.prime)) := by
  obtain ⟨v, hv_det, hv_mem⟩ := exists_matrix_elim_mem_lattice hξ hu.sum_smul_mem hz
  obtain ⟨v', hv'_det, hv'_mem⟩ :=
    exists_matrix_elim_mem_lattice (ι := ι.bar) hξ hu'.sum_smul_mem hz'
  set Gram : ℂ := (L.comparisonGram U ξ (Sum.elim y z)).det
  -- The products `⟨v'-combination, U (v-combination)⟩` are integral: `U` keeps the lattice at `ι`.
  have h_integral_gram : ‖ι.bar.iso v'.det‖ * ‖ι.iso Gram‖ * ‖ι.iso v.det‖ ≤ 1 := by
    rw [ι.bar_snd_apply]
    exact norm_det_mul_det_pairing_mul_det_le_one ι.iso.toRingHom (U ξ)
      (φ := L.lift ξ ∘ Sum.elim y z) fun a b ↦
        L.norm_inner_le_one ι hξ _ (by simpa using hv'_mem a) _
          (hU _ (by simpa using hv_mem b))
  set β : ℝ := a * log ι.prime with hβ
  have h_exp_loss : exp (-β) = ((ι.prime : ℕ) : ℝ) ^ (-a) := by
    rw [rpow_def_of_pos (mod_cast ι.fact_prime.out.pos), mul_neg, mul_comm, hβ]
  have h_det_lower : exp (-β) ≤ ‖ι.iso (u.det : ℂ)‖ := h_exp_loss.trans_le hu.le_norm_det
  have hu'_det : exp (-β) ≤ ‖ι.bar.iso (u'.det : ℂ)‖ := h_exp_loss.trans_le hu'.le_norm_det
  calc ‖ι.iso (((‖γ‖ : ℂ) ^ 2) ^ n' * Gram)‖
      = ‖ι.bar.iso γ‖ ^ n' * ‖ι.iso Gram‖ * ‖ι.iso γ‖ ^ n' := by
        simp [← Complex.conj_mul', mul_pow, mul_right_comm]
    _ = exp (2 * β) *
          (exp (-β) * ‖ι.bar.iso γ‖ ^ n' * ‖ι.iso Gram‖ * (exp (-β) * ‖ι.iso γ‖ ^ n')) := by
        rw [two_mul, Real.exp_add, Real.exp_neg]
        field_simp
    _ ≤ exp (2 * β) * (‖ι.bar.iso v'.det‖ * ‖ι.iso Gram‖ * ‖ι.iso v.det‖) := by
        simp only [hv_det, hv'_det, map_mul, map_pow, norm_mul, norm_pow]
        gcongr
    _ ≤ exp (2 * β) := mul_le_of_le_one_right (exp_nonneg _) h_integral_gram

/-- Let `y` have index at most `δ`, let `ξ_ι = θ ι` be allowed at the prime of `ι`, let each `U_ξ`
keep the vectors integral at every `ι` at which `ξ` is allowed, and let `γ_ι Θ_{ξ_ι} z_i` be integral
at `ι` and at `ῑ`. Then `|γ_ι| ^ (2 n') det ⟨Θ_{ξ_ι} v_i, U_{ξ_ι} Θ_{ξ_ι} v_k⟩`, `v = (y, z)`, has
height at most `2 δ`. -/
lemma heightLe_pow_mul_det_comparisonGram {U : ∀ ξ : T, L.Space ξ →ₗ[ℂ] L.Space ξ}
    (hU : ∀ (ι : PrimePadicIso) (ξ : T), L.IsAllowed ι.prime ξ →
      ∀ φ ∈ L.lattice ξ ι, U ξ φ ∈ L.lattice ξ ι)
    {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V} {δ : ℝ}
    (hδ : L.IndexLe y δ) {θ : PrimePadicIso → T}
    (hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι)) {γ : PrimePadicIso → ℂ}
    (hz : ∀ (ι : PrimePadicIso) (i : Fin n'), γ ι • L.lift (θ ι) (z i) ∈ L.lattice (θ ι) ι)
    (hz' : ∀ (ι : PrimePadicIso) (i : Fin n'), γ ι • L.lift (θ ι) (z i) ∈ L.lattice (θ ι) ι.bar) :
    HeightLe (fun ι : PrimePadicIso ↦
      ((‖γ ι‖ : ℂ) ^ 2) ^ n' * (L.comparisonGram U (θ ι) (Sum.elim y z)).det) (2 * δ) := by
  obtain ⟨e, -, he_sum, h_carries⟩ := hδ
  refine .of_le (e := fun l ↦ 2 * (e l * log l)) (fun S hS ↦ ?_) fun ι ↦ ?_
  · simpa [← mul_sum] using he_sum S hS
  · obtain ⟨⟨u, hu⟩, ⟨u', hu'⟩⟩ := h_carries ι, h_carries ι.bar
    exact norm_pow_mul_det_comparisonGram_le (hθ ι) (hU ι _ (hθ ι)) hu hu' (hz ι) (hz' ι)

/-- **P1: a twist for each prime, through a seesaw.** Let `L` be a twisted lattice with maps
`Θ_ξ = L.lift ξ`, and let `U_ξ` be operators on the spaces of the twists such that
* `U_ξ` keeps the vectors integral at `ι` whenever `ξ` is allowed at the prime of `ι`;
* (seesaw) `⟨Θ_ξ v, U_ξ Θ_ξ v'⟩ = ρ(ξ) ⟨Θ_1 v, U_1 Θ_1 v'⟩` for a scalar `ρ(ξ)`.

Let `y_1, …, y_n, z_1, …, z_n'` be vectors of `V`, `ξ_ι = θ ι` allowed at the prime of `ι`, and
suppose, as in `covolume_add_index_nonneg`, that `y` has covolume at most `c` and index at most
`δ`, that `γ_ι Θ_{ξ_ι} z_i` is integral at `ι` and `ῑ`, that `‖Θ_1 z_i‖_σ² ≤ exp b_short` and that
`|γ_ι| ^ (-2)` has height at most `b_denom`. Suppose moreover that the comparison Gram at the
trivial twist is nonzero, that its conjugates exceed those of the Gram determinant by at most
`exp h_U`, and that `ρ(ξ_ι)⁻¹` (nonzero) has height at most `b_ratio`. Then

  `0 ≤ c + 2 δ + n' (b_short + b_denom) + h_U + (n + n') b_ratio`.

Compared with `covolume_add_index_nonneg`, the hypothesis `hZ` on `Z(1) / Z(ξ_ι)` is replaced by
the height of the seesaw scalar `ρ(ξ_ι)⁻¹`, and nothing bounds the denominator of a projection: the
comparison Gram at `ξ_ι` is integral by itself. For one lift of the proof, `ρ` is the abelian ratio
`hVP(ϑ) / hVP(1)` of Hecke values (`IsComparisonOperator.inner_goodLift_eq_ratio_mul`), so this
removes the Gram clause G1 (`ClearsProjection`) for that lift. -/
theorem covolume_add_index_nonneg_of_seesaw {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V}
    {θ : PrimePadicIso → T} (hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι))
    {U : ∀ ξ : T, L.Space ξ →ₗ[ℂ] L.Space ξ}
    (hU : ∀ (ι : PrimePadicIso) (ξ : T), L.IsAllowed ι.prime ξ →
      ∀ φ ∈ L.lattice ξ ι, U ξ φ ∈ L.lattice ξ ι)
    {ρ : T → ℂ}
    (h_seesaw : ∀ (ξ : T) (v v' : V),
      ⟪L.lift ξ v, U ξ (L.lift ξ v')⟫_ℂ = ρ ξ * ⟪L.lift 1 v, U 1 (L.lift 1 v')⟫_ℂ)
    (hG_ne : (L.comparisonGram U 1 (Sum.elim y z)).det ≠ 0)
    (hρ_ne : ∀ ι : PrimePadicIso, ρ (θ ι) ≠ 0)
    {c δ b_short b_denom h_U b_ratio : ℝ} (hc : L.CovolumeLe y c) (hδ : L.IndexLe y δ)
    {γ : PrimePadicIso → ℂ} (hγ_ne : ∀ ι, γ ι ≠ 0)
    (hz_int : ∀ (ι : PrimePadicIso) (i : Fin n'), γ ι • L.lift (θ ι) (z i) ∈ L.lattice (θ ι) ι)
    (hz_conj : ∀ (ι : PrimePadicIso) (i : Fin n'),
      γ ι • L.lift (θ ι) (z i) ∈ L.lattice (θ ι) ι.bar)
    (hz_short : ∀ (i : Fin n') (σ : ℂ ≃+* ℂ), L.normSqAt (z i) σ ≤ exp b_short)
    (hγ : HeightLe (fun ι : PrimePadicIso ↦ ((‖γ ι‖ : ℂ) ^ 2)⁻¹) b_denom)
    (hU_short : ∀ σ : ℂ ≃+* ℂ, ‖σ (L.comparisonGram U 1 (Sum.elim y z)).det‖ ≤
      exp h_U * ‖σ (gram ℂ (L.lift 1 ∘ Sum.elim y z)).det‖)
    (hρ : HeightLe (fun ι : PrimePadicIso ↦ (ρ (θ ι))⁻¹) b_ratio) :
    0 ≤ c + 2 * δ + n' * (b_short + b_denom) + h_U + (n + n') * b_ratio := by
  set G : ℂ := (L.comparisonGram U 1 (Sum.elim y z)).det
  -- Archimedean side: the comparison Gram at the trivial twist, from the covolume and `h_U`.
  have h_arch (σ : ℂ ≃+* ℂ) : ‖σ G‖ ≤ exp (h_U + (c + n' * b_short)) := by
    rw [Real.exp_add]
    exact (hU_short σ).trans (mul_le_mul_of_nonneg_left
      ((hc.sumElim (covolumeLe_of_normSqAt_le hz_short)).norm_map_det_gram_le σ) (exp_nonneg _))
  have h_inv : HeightLe (fun _ ↦ G⁻¹) (h_U + (c + n' * b_short)) := .inv_const h_arch
  -- Finite places: the twisted comparison Gram is integral up to the index loss.
  have h_fin := heightLe_pow_mul_det_comparisonGram hU hδ hθ hz_int hz_conj
  -- The seesaw makes the product of the four families equal to one.
  have h_one : HeightLe 1
      (2 * δ + n' * b_denom + ((n + n' : ℕ) : ℝ) * b_ratio + (h_U + (c + n' * b_short))) := by
    convert ((h_fin.mul (hγ.pow n')).mul (hρ.pow (n + n'))).mul h_inv using 1
    funext ι
    have h_det := det_comparisonGram_eq_pow_mul h_seesaw (θ ι) (Sum.elim y z)
    simp only [Fintype.card_sum, Fintype.card_fin] at h_det
    rw [show (L.comparisonGram U 1 (Sum.elim y z)).det = G from rfl] at h_det
    have h_norm : (‖γ ι‖ : ℂ) ≠ 0 := by simpa using hγ_ne ι
    have hρι : ρ (θ ι) ≠ 0 := hρ_ne ι
    simp only [Pi.one_apply, Pi.mul_apply, Pi.pow_apply, h_det, inv_pow]
    field_simp
  have := h_one.nonneg_of_one
  push_cast at this
  linarith

end TwistedLattice

namespace Data

open NumberField LevelPlaces.LevelForm Rows DescentPair

variable {P : Parameters} {D : Data P} [D.profile.IsFullScale] {j : D.LiftIndex}

/-- The comparison Gram matrix of one lift: for operators `U_ϑ` on the forms on `V_j` and good
forms `w_i` on `W_j`, the matrix of the products `⟨Θ_ϑ w_i, U_ϑ Θ_ϑ w_k⟩`, where
`Θ_ϑ = D.goodLift ϑ j`. -/
def liftComparisonGram (U : ∀ ϑ : D.Twist, End ℂ (D.descentPair ϑ j).FormV) (ϑ : D.Twist)
    {S : Type} (w : S → D.goodForms (D.spaceW j)) : Matrix S S ℂ :=
  Matrix.of fun i k ↦ inner ℂ (D.goodLift ϑ j (w i)) (U ϑ (D.goodLift ϑ j (w k)))

variable {U : ∀ ϑ : D.Twist, End ℂ (D.descentPair ϑ j).FormV}

/-- **The seesaw, ratio form.** For a comparison operator `U`,
`⟨Θ_ϑ y', U_ϑ Θ_ϑ y⟩ = ρ_ϑ ⟨Θ_1 y', U_1 Θ_1 y⟩` with `ρ_ϑ = hVP(ϑ) / hVP(1)`, the ratio of the
products of Hecke values (`heckeValueProd`), an abelian quantity. -/
lemma IsComparisonOperator.inner_goodLift_eq_ratio_mul (hU : IsComparisonOperator j U)
    (ϑ : D.Twist) (y' y : D.goodForms (D.spaceW j)) :
    inner ℂ (D.goodLift ϑ j y') (U ϑ (D.goodLift ϑ j y)) =
      heckeValueProd j ϑ / heckeValueProd j 1 *
        inner ℂ (D.goodLift (1 : D.Twist) j y') (U 1 (D.goodLift (1 : D.Twist) j y)) := by
  obtain ⟨U₀, -, h_inner⟩ := hU.exists_inner_eq
  have h_one : heckeValueProd j (1 : D.Twist) / heckeValueProd j 1 = 1 :=
    div_self (div_ne_zero_iff.1 (heckeValueProd_div_ne_zero j 1)).2
  rw [h_inner, h_inner 1, h_one, one_mul]

/-- The comparison Gram determinant of one lift at `ϑ` is `ρ_ϑ ^ |S|` times the one at the
trivial twist, with `ρ_ϑ = hVP(ϑ) / hVP(1)`. -/
lemma IsComparisonOperator.det_liftComparisonGram_eq (hU : IsComparisonOperator j U)
    (ϑ : D.Twist) {S : Type} [Fintype S] [DecidableEq S] (w : S → D.goodForms (D.spaceW j)) :
    (liftComparisonGram U ϑ w).det =
      (heckeValueProd j ϑ / heckeValueProd j 1) ^ Fintype.card S *
        (liftComparisonGram U 1 w).det := by
  have h_mat : liftComparisonGram U ϑ w =
      (heckeValueProd j ϑ / heckeValueProd j 1) • liftComparisonGram U 1 w := by
    ext i k
    simp only [liftComparisonGram, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    exact hU.inner_goodLift_eq_ratio_mul ϑ (w i) (w k)
  rw [h_mat, Matrix.det_smul]

/-- **The period-lift Gram.** For `U = comparisonOp j = n_Aut hk² glue_ϑ glue_ϑ*`, the comparison
Gram determinant of one lift is `(n_Aut hk² / |c′_ϑ|²) ^ |S|` times the Gram determinant of the
family `Θ° w_i`, where `Θ° = periodLift j` does not depend on the twist (the seesaw
`c′_ϑ glue_ϑ* ∘ Θ_ϑ = Θ°`). -/
lemma det_liftComparisonGram_comparisonOp (ϑ : D.Twist) {S : Type} [Fintype S] [DecidableEq S]
    (w : S → D.goodForms (D.spaceW j)) :
    (liftComparisonGram (comparisonOp j) ϑ w).det =
      (D.chosenGroupOrder * hookNumberMinus j ^ 2 / ‖Rows.twistFactor j ϑ‖ ^ 2 : ℂ) ^
          Fintype.card S * (gram ℂ (periodLift j ∘ w)).det := by
  have h_mat : liftComparisonGram (comparisonOp j) ϑ w =
      (D.chosenGroupOrder * hookNumberMinus j ^ 2 / ‖Rows.twistFactor j ϑ‖ ^ 2 : ℂ) •
        gram ℂ (periodLift j ∘ w) := by
    ext i k
    simp only [liftComparisonGram, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.gram_apply, Function.comp_apply]
    exact inner_goodLift_comparisonOp j ϑ (w i) (w k)
  rw [h_mat, Matrix.det_smul]

/-- **P1, local certificate.** Let `U` be a comparison operator, `ϑ` a twist, `l` a prime not
dividing `ϑ.normQ`, and `ι : ℂ → ℂ_l` an `l`-adic place. If the lifts `Θ_ϑ w_i` are integral at `ι`
and at `ι ∘ conj`, then `n_Aut ^ |S| det ⟨Θ_ϑ w_i, U_ϑ Θ_ϑ w_k⟩` is integral at `ι`, with
`n_Aut = D.chosenGroupOrder`.

This needs no `ClearsProjection`: `U_ϑ` keeps integrality (`IsComparisonOperator.mem_integralForms`)
and `n_Aut ⟨φ, φ'⟩` is integral (`norm_nsmul_inner_le_one`). -/
lemma IsComparisonOperator.norm_pow_mul_det_liftComparisonGram_le_one
    (hU : IsComparisonOperator j U) {ϑ : D.Twist} {l : ℕ} [Fact l.Prime] (ι : PadicPlace l)
    (hl : l.Coprime ϑ.normQ) {S : Type} [Fintype S] [DecidableEq S]
    {w : S → D.goodForms (D.spaceW j)}
    (hw : ∀ i, D.goodLift ϑ j (w i) ∈ integralForms ι)
    (hw_conj : ∀ i, D.goodLift ϑ j (w i) ∈ integralForms ι.conj) :
    ‖ι.ιₚ ((D.chosenGroupOrder : ℂ) ^ Fintype.card S * (liftComparisonGram U ϑ w).det)‖ ≤ 1 := by
  have h_entry (i k : S) : ‖ι.ιₚ (D.chosenGroupOrder •
      inner ℂ (D.goodLift ϑ j (w i)) (U ϑ (D.goodLift ϑ j (w k))))‖ ≤ 1 :=
    (D.goodLift ϑ j (w i)).norm_nsmul_inner_le_one _ ι
      (D.card_classAut_dvd_chosenGroupOrder (card_rowIndex_sum_fin_le_two_mul_n D)
        levelOf_le_stdLevel) (hw_conj i) (hU.mem_integralForms ϑ l ι hl _ (hw k))
  rw [← Matrix.det_smul, RingHom.map_det]
  refine Matrix.abv_det_le_one_of_isNonarchimedean (abv := NormedField.toAbsoluteValue ℂ_[l])
    IsUltrametricDist.isNonarchimedean_norm fun i k ↦ ?_
  simpa [liftComparisonGram, nsmul_eq_mul, RingHom.mapMatrix_apply, Matrix.map_apply]
    using h_entry i k

/-- **P1, the twist-free object.** Let `X(w) = det ⟨Θ° w_i, Θ° w_k⟩` be the Gram determinant of the
period lifts `Θ° w_i`, `Θ° = periodLift j`; it does not depend on any twist. If for one twist `ϑ`
with `l ∤ ϑ.normQ` the lifts `Θ_ϑ w_i` are integral at `ι` and at `ι ∘ conj`, then
`‖ι ((n_Aut² hk²) ^ |S| X(w))‖ ≤ ‖ι |c′_ϑ|²‖ ^ |S|`, with `c′_ϑ = twistFactor j ϑ`: the twist
enters only through the abelian scalar `|c′_ϑ|²` (and `|c′_ϑ|² / |c′_1|² = hVP(1) / hVP(ϑ)`,
`heckeValueProd_div_eq`). -/
lemma norm_padic_pow_mul_det_gram_periodLift_le {ϑ : D.Twist} {l : ℕ} [Fact l.Prime]
    (ι : PadicPlace l) (hl : l.Coprime ϑ.normQ) {S : Type} [Fintype S] [DecidableEq S]
    {w : S → D.goodForms (D.spaceW j)}
    (hw : ∀ i, D.goodLift ϑ j (w i) ∈ integralForms ι)
    (hw_conj : ∀ i, D.goodLift ϑ j (w i) ∈ integralForms ι.conj) :
    ‖ι.ιₚ (((D.chosenGroupOrder : ℂ) ^ 2 * hookNumberMinus j ^ 2) ^ Fintype.card S *
        (gram ℂ (periodLift j ∘ w)).det)‖ ≤
      ‖ι.ιₚ ((‖Rows.twistFactor j ϑ‖ : ℂ) ^ 2)‖ ^ Fintype.card S := by
  have h_int := (isComparisonOperator_comparisonOp j).norm_pow_mul_det_liftComparisonGram_le_one
    ι hl hw hw_conj
  rw [det_liftComparisonGram_comparisonOp] at h_int
  have hc1 : (‖Rows.twistFactor j ϑ‖ : ℂ) ≠ 0 := by simp [twistFactor_ne_zero]
  have h_eq : ((D.chosenGroupOrder : ℂ) ^ 2 * hookNumberMinus j ^ 2) ^ Fintype.card S *
        (gram ℂ (periodLift j ∘ w)).det =
      (D.chosenGroupOrder : ℂ) ^ Fintype.card S *
          ((D.chosenGroupOrder * hookNumberMinus j ^ 2 / ‖Rows.twistFactor j ϑ‖ ^ 2 : ℂ) ^
            Fintype.card S * (gram ℂ (periodLift j ∘ w)).det) *
        ((‖Rows.twistFactor j ϑ‖ : ℂ) ^ 2) ^ Fintype.card S := by
    have hc2 : (‖Rows.twistFactor j ϑ‖ : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ hc1
    generalize (‖Rows.twistFactor j ϑ‖ : ℂ) ^ 2 = c at hc2 ⊢
    generalize (D.chosenGroupOrder : ℂ) = a
    generalize ((hookNumberMinus j : ℂ) ^ 2) = b
    rw [show a ^ Fintype.card S * ((a * b / c) ^ Fintype.card S *
        (gram ℂ (periodLift j ∘ w)).det) * c ^ Fintype.card S =
        a ^ Fintype.card S * ((a * b / c) ^ Fintype.card S * c ^ Fintype.card S) *
          (gram ℂ (periodLift j ∘ w)).det by ring,
      ← mul_pow (a * b / c) c, div_mul_cancel₀ _ hc2]
    ring
  rw [h_eq, map_mul, norm_mul, map_pow, norm_pow]
  exact mul_le_of_le_one_left (by positivity) h_int

omit [D.profile.IsFullScale] in
/-- For a basis `b` of the good forms, the Gram determinant of the lifts `Θ_ϑ b_i` times
`det (pr U_ϑ)` (`liftCompression`) is the comparison Gram determinant
`det ⟨Θ_ϑ b_i, U_ϑ Θ_ϑ b_k⟩`. The proof bounds the two factors of the left side separately; their
product is the object of P1. -/
lemma det_gram_goodLift_mul_det_liftCompression (ϑ : D.Twist) {S : Type} [Fintype S]
    [DecidableEq S] (b : Basis S ℂ (D.goodForms (D.spaceW j))) :
    (gram ℂ (D.goodLift ϑ j ∘ b)).det * (liftCompression U ϑ).det =
      (liftComparisonGram U ϑ b).det := by
  have h_inj : Function.Injective (D.goodLift ϑ j) := by simp [singleLift_injective]
  have h_comp := normDet_sq_mul_det_compression (U ϑ) h_inj
  have h_gram := det_gram_comp (D.goodLift ϑ j) b (Module.finrank_eq_card_basis b)
  have h_pair : (liftComparisonGram U ϑ b).det =
      (gram ℂ b).det * ((D.goodLift ϑ j).adjoint ∘ₗ U ϑ ∘ₗ D.goodLift ϑ j).det := by
    rw [← det_inner_basis_apply]
    congr 1
    ext i k
    simp [liftComparisonGram, LinearMap.adjoint_inner_right]
  rw [h_gram, h_pair, ← h_comp, liftCompression]
  ring

/-- **What replaces G1 for one lift.** Let `b` be a basis of the good forms on `W_j` whose lifts
`Θ_ϑ b_i` are integral at `ι` and at `ι ∘ conj`, with `l ∤ ϑ.normQ`. Then
`n_Aut ^ d · Gram_ϑ(b) · det (pr U_ϑ)` is integral at `ι`, `d = |S|`, with no `ClearsProjection`.
The proof instead bounds `Gram_ϑ(b)` (integral) and `det (pr U_ϑ)` (by `exp (d r β)`, from
`ClearsProjection`, in `IsComparisonOperator.norm_padic_det_liftCompression_le`) separately. -/
lemma IsComparisonOperator.norm_pow_mul_det_gram_mul_det_liftCompression_le_one
    (hU : IsComparisonOperator j U) {ϑ : D.Twist} {l : ℕ} [Fact l.Prime] (ι : PadicPlace l)
    (hl : l.Coprime ϑ.normQ) {S : Type} [Fintype S] [DecidableEq S]
    (b : Basis S ℂ (D.goodForms (D.spaceW j)))
    (hb : ∀ i, D.goodLift ϑ j (b i) ∈ integralForms ι)
    (hb_conj : ∀ i, D.goodLift ϑ j (b i) ∈ integralForms ι.conj) :
    ‖ι.ιₚ ((D.chosenGroupOrder : ℂ) ^ Fintype.card S *
        ((gram ℂ (D.goodLift ϑ j ∘ b)).det * (liftCompression U ϑ).det))‖ ≤ 1 := by
  rw [det_gram_goodLift_mul_det_liftCompression]
  exact hU.norm_pow_mul_det_liftComparisonGram_le_one ι hl hb hb_conj

/-- **The denominator of `det (pr U_ϑ)`, without `ClearsProjection`.** In the setting of
`IsComparisonOperator.norm_padic_det_liftCompression_le` (`ι : ℂ ≃ ℚ̄_l`, `l ∤ ϑ.normQ`), suppose
instead of `ClearsProjection` that some basis `b` of the good forms has lifts `Θ_ϑ b_i` integral at
`ι` and at `ῑ`. Then
`‖ι det (pr U_ϑ)‖ · ‖ι n_Aut‖ ^ d · ‖ι Gram_ϑ(b)‖ ≤ 1`, `d = dim` of the good forms:
the denominator of `det (pr U_ϑ)` is at most that of `n_Aut ^ d Gram_ϑ(b)`, the discriminant of the
integral lattice spanned by the lifts. No budget `β` enters. -/
lemma IsComparisonOperator.norm_det_liftCompression_mul_le_one
    (hU : IsComparisonOperator j U) {ϑ : D.Twist} (ι : PrimePadicIso)
    (hι : (ι.prime : ℕ).Coprime ϑ.normQ) {S : Type} [Fintype S] [DecidableEq S]
    (b : Basis S ℂ (D.goodForms (D.spaceW j)))
    (hb : ∀ i, D.goodLift ϑ j (b i) ∈ integralForms ι.place)
    (hb_conj : ∀ i, D.goodLift ϑ j (b i) ∈ integralForms ι.place.conj) :
    ‖ι.iso (liftCompression U ϑ).det‖ *
        (‖ι.iso (D.chosenGroupOrder : ℂ)‖ ^ finrank ℂ (D.goodForms (D.spaceW j)) *
          ‖ι.iso (gram ℂ (D.goodLift ϑ j ∘ b)).det‖) ≤ 1 := by
  have h := hU.norm_pow_mul_det_gram_mul_det_liftCompression_le_one ι.place hι b hb hb_conj
  rw [Module.finrank_eq_card_basis b]
  simp only [map_mul, map_pow, norm_mul, norm_pow, ι.norm_place] at h
  convert h using 1
  ring

end Data

end New
