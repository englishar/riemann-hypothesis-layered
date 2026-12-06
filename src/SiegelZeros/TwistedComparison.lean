import Comparison.New.Reduction.Lattices.TwistForEachPrime

/-!
# A determinant divisible at many primes, as a twisted comparison

Let `A` be a square matrix of algebraic integers with `det A ≠ 0`, and let `Ps` be a finite set of
primes. Suppose that at each `p ∈ Ps` some change of rows `L_p` with `det L_p = 1` makes row `i`
of `A` divisible by `p ^ k_p(i)`: `L_p A = diag(p ^ k_p) Y_p` with `Y_p` integral. If
`|σ(det A)| ≤ e^b` for every automorphism `σ` of `ℂ`, then `∑_p (∑_i k_p(i)) log p ≤ b`.

We prove this with the comparison theorem of the strips and of GRH,
`New.TwistedLattice.covolume_add_index_nonneg` (a twist for each prime). The columns of `A` form a
family in `ℂ^S`. Sizes are read untwisted. At `p` the valuations are read through the twist
`Θ_p = diag(p ^ -k_p) L_p`, under which the columns become those of `Y_p`, still integral. So the
family has index `0`, covolume `2b`, and the volume ratio `Z(1) / Z(Θ_p) = p ^ (2 ∑ k_p)` has height
`-2 ∑ k_p log p`.

This is the GRH workbook's §7.4, "The Siegel determinant as a twisted comparison". There is one
twist per prime and no multiplicity. S1 (`New.Data.covolume_add_index_nonneg_one`) is the untwisted
case of the same argument, proved directly without calling the twisted comparison; Theorem C
(`New.Data.integral_forms_long`) calls it with `m`-fold twists.

## Main results

* `SiegelZeros.rowChangeLattice`: the twisted lattice on `ℂ^S` with one twist per prime of `Ps`.
* `SiegelZeros.sum_mul_log_le_of_rowChange`: the bound above.
-/

noncomputable section

open Finset Real Matrix TauCeti New
open scoped InnerProductSpace ComplexOrder

namespace SiegelZeros

/-- The twists of `SiegelZeros.rowChangeLattice`: the trivial twist, and one twist at each prime. -/
inductive PrimeTwist
  | trivial
  | atPrime (p : ℕ)

instance : One PrimeTwist := ⟨.trivial⟩

section Integral

variable (ι : PrimePadicIso)

/-- A complex number is in the valuation ring of `ι` if and only if its image under `ι` has norm at
most `1`. -/
lemma mem_valuationSubring_iff {x : ℂ} : x ∈ ι.valuationSubring ↔ ‖ι.iso x‖ ≤ 1 := by
  rw [← ι.norm_place]
  simp [Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe]

variable (S : Type) [Fintype S]

/-- The vectors of `ℂ^S` whose coordinates are integral at `ι`. -/
def integralCoords : Submodule ι.valuationSubring (EuclideanSpace ℂ S) where
  carrier := {v | ∀ i, v.ofLp i ∈ ι.valuationSubring}
  add_mem' ha hb i := by simpa using add_mem (ha i) (hb i)
  zero_mem' i := by simp
  smul_mem' c v hv i := by
    show (c • v).ofLp i ∈ ι.valuationSubring
    rw [show (c • v).ofLp i = (c : ℂ) * v.ofLp i from rfl]
    exact mul_mem c.2 (hv i)

variable {ι S}

/-- The product of a vector integral at `ι.bar` with one integral at `ι` is integral at `ι`. -/
lemma norm_iso_inner_le_one {φ φ' : EuclideanSpace ℂ S} (hφ : φ ∈ integralCoords ι.bar S)
    (hφ' : φ' ∈ integralCoords ι S) : ‖ι.iso ⟪φ, φ'⟫_ℂ‖ ≤ 1 := by
  rw [← mem_valuationSubring_iff, PiLp.inner_apply]
  refine sum_mem fun i _ ↦ ?_
  have h_bar : starRingEnd ℂ (φ.ofLp i) ∈ ι.valuationSubring := by
    rw [mem_valuationSubring_iff, ← PrimePadicIso.bar_snd_apply, ← mem_valuationSubring_iff]
    exact hφ i
  simpa [mul_comm] using mul_mem h_bar (hφ' i)

end Integral

variable {S : Type} [Fintype S] [DecidableEq S]

/-- The twist at `p`: the change of rows `L p`, then division of row `i` by `p ^ k p i`. -/
def twistMap (k : ℕ → S → ℕ) (L : ℕ → Matrix S S ℂ) (p : ℕ) :
    EuclideanSpace ℂ S →ₗ[ℂ] EuclideanSpace ℂ S :=
  Matrix.toEuclideanLin (diagonal (fun i ↦ ((p : ℂ) ^ k p i)⁻¹) * L p)

/-- The twisted lattice on `ℂ^S` with the trivial twist, allowed at every prime, and one twist
`twistMap k L p` for each `p ∈ Ps`, allowed only at `p`. Every lattice consists of the vectors with
integral coordinates, and the inner product is the standard one. -/
def rowChangeLattice (Ps : Finset ℕ) (k : ℕ → S → ℕ) (L : ℕ → Matrix S S ℂ) :
    TwistedLattice (EuclideanSpace ℂ S) PrimeTwist where
  Space _ := EuclideanSpace ℂ S
  lift
    | .trivial => LinearMap.id
    | .atPrime p => twistMap k L p
  IsAllowed l
    | .trivial => True
    | .atPrime p => p = l ∧ p ∈ Ps
  lattice _ ι := integralCoords ι S
  norm_inner_le_one ι _ _ hφ _ hφ' := norm_iso_inner_le_one hφ hφ'
  Coord := S
  coord := (WithLp.linearEquiv 2 ℂ (S → ℂ)).toLinearMap
  gramMatrix := 1
  posDef_gramMatrix := by simpa using PosDef.one
  inner_eq φ φ' := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

section Comparison

variable {Ps : Finset ℕ} {k : ℕ → S → ℕ} {L : ℕ → Matrix S S ℂ}

/-- The determinant of the twist at `p` is `p ^ (-∑ k p)`, since `det L p = 1`. -/
lemma det_twistMap {p : ℕ} (hL : (L p).det = 1) :
    LinearMap.det (twistMap k L p) = ((p : ℂ) ^ ∑ i, k p i)⁻¹ := by
  rw [twistMap, toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin, det_mul, det_diagonal,
    hL, mul_one, prod_inv_distrib, prod_pow_eq_pow_sum]

lemma volume_one : (rowChangeLattice Ps k L).volume 1 = 1 := by
  show (((LinearMap.id : EuclideanSpace ℂ S →ₗ[ℂ] EuclideanSpace ℂ S).normDet : ℂ)) ^ 2 = 1
  simp [LinearMap.normDet_id]

lemma volume_atPrime {p : ℕ} (hL : (L p).det = 1) :
    (rowChangeLattice Ps k L).volume (.atPrime p) = (((p : ℂ) ^ ∑ i, k p i) ^ 2)⁻¹ := by
  show (((twistMap k L p).normDet : ℝ) : ℂ) ^ 2 = _
  rw [LinearMap.normDet_eq_norm_det, det_twistMap hL, norm_inv, norm_pow, Complex.norm_natCast]
  push_cast
  rw [inv_pow]

/-- The columns of `A`, as vectors of `ℂ^S` indexed by `Fin (card S)`. -/
def columns (A : Matrix S S ℂ) : Fin (Fintype.card S) → EuclideanSpace ℂ S :=
  fun a ↦ WithLp.toLp 2 (fun i ↦ A i ((Fintype.equivFin S).symm a))

/-- The twist at `p` takes the columns of `A` to those of `Y`, when `L A = diag(p ^ k p) Y`. -/
lemma twistMap_columns {A Y : Matrix S S ℂ} {p : ℕ} (hp : p ≠ 0)
    (hLA : L p * A = of fun i j ↦ (p : ℂ) ^ k p i * Y i j) (a : Fin (Fintype.card S)) :
    twistMap k L p (columns A a) = WithLp.toLp 2 (fun i ↦ Y i ((Fintype.equivFin S).symm a)) := by
  rw [twistMap, columns, toLpLin_toLp]
  refine congrArg (WithLp.toLp 2) (funext fun i ↦ ?_)
  have h_col : (((diagonal fun i ↦ ((p : ℂ) ^ k p i)⁻¹) * L p) *ᵥ
      fun j ↦ A j ((Fintype.equivFin S).symm a)) i =
        ((diagonal fun i ↦ ((p : ℂ) ^ k p i)⁻¹) * (L p * A)) i ((Fintype.equivFin S).symm a) := by
    rw [← Matrix.mul_assoc]
    rfl
  simp only [Matrix.toLin'_apply]
  rw [h_col, hLA, diagonal_mul, of_apply, ← mul_assoc, inv_mul_cancel₀ (by simp [hp]), one_mul]

end Comparison

section Main

variable {Ps : Finset ℕ} {k : ℕ → S → ℕ} {L : ℕ → Matrix S S ℂ}

/-- The columns of a matrix with nonzero determinant are linearly independent. -/
lemma linearIndependent_columns {A : Matrix S S ℂ} (hA : A.det ≠ 0) :
    LinearIndependent ℂ (columns A) := by
  have h := (linearIndependent_cols_of_det_ne_zero hA).comp _
    (Fintype.equivFin S).symm.injective
  exact h.map' (WithLp.linearEquiv 2 ℂ (S → ℂ)).symm.toLinearMap (LinearEquiv.ker _)

/-- The covolume of the columns of `A` is at most `2 b` if every conjugate of `det A` is at most
`e^b`: their Gram determinant at `σ` is `|σ(det A)|²`. -/
lemma covolumeLe_columns {A : Matrix S S ℂ} {b : ℝ} (hsize : ∀ σ : ℂ ≃+* ℂ, ‖σ A.det‖ ≤ exp b) :
    (rowChangeLattice Ps k L).CovolumeLe (columns A) (2 * b) := by
  intro σ
  set e := (Fintype.equivFin S).symm
  -- `σ(A)`, with rows and columns indexed by `Fin (card S)`
  let B : Matrix (Fin (Fintype.card S)) (Fin (Fintype.card S)) ℂ := (A.map σ).submatrix e e
  have h_gram : formGram ((rowChangeLattice Ps k L).gramMatrix.map (↑))
      ((rowChangeLattice Ps k L).conjCoord σ ∘ columns A) = Bᴴ * B := by
    have h_one : (1 : Matrix S S ℚ).map ((↑) : ℚ → ℂ) = 1 :=
      Matrix.map_one _ Rat.cast_zero Rat.cast_one
    ext a c
    have h_entry : (Bᴴ * B) a c = ∑ i, star (σ (A i (e a))) * σ (A i (e c)) := by
      rw [Matrix.mul_apply, ← e.sum_comp]
      rfl
    rw [h_entry]
    simp only [formGram, TwistedLattice.conjCoord, rowChangeLattice, columns, dotProduct, h_one,
      of_apply, Function.comp_apply]
    refine sum_congr rfl fun i _ ↦ ?_
    erw [Matrix.one_mulVec]
    rfl
  have h_det : B.det = σ A.det := by
    rw [det_submatrix_equiv_self, ← RingEquiv.coe_toRingHom, RingHom.map_det]
    rfl
  rw [h_gram, det_mul, det_conjTranspose, h_det, norm_mul, norm_star, two_mul, exp_add]
  exact mul_le_mul (hsize σ) (hsize σ) (norm_nonneg _) (exp_nonneg _)

/-- The columns of `A` have index `0`: they are integral under the trivial twist, and under the
twist at `p ∈ Ps` they become the columns of `Y p`. -/
lemma indexLe_columns {R : Subring ℂ} (hR : ∀ ι : PrimePadicIso, ∀ x ∈ R, ‖ι.iso x‖ ≤ 1)
    {A : Matrix S S ℂ} (hAR : ∀ i j, A i j ∈ R) {Y : ℕ → Matrix S S ℂ}
    (hPs : ∀ p ∈ Ps, p ≠ 0) (hY : ∀ p ∈ Ps, ∀ i j, Y p i j ∈ R)
    (hLA : ∀ p ∈ Ps, L p * A = of fun i j ↦ (p : ℂ) ^ k p i * Y p i j) :
    (rowChangeLattice Ps k L).IndexLe (columns A) 0 := by
  refine ⟨0, fun _ ↦ le_rfl, fun U _ ↦ by simp, fun ι ↦ ⟨1, ⟨by simp, fun a ↦ ?_⟩⟩⟩
  have h_one : ∑ c, (1 : Matrix _ _ ι.valuationSubring) a c • columns A c = columns A a := by
    simp [Matrix.one_apply]
  rw [h_one, TwistedLattice.mem_integralVectors]
  rintro (_ | p) hξ i
  · exact (mem_valuationSubring_iff ι).2 (hR ι _ (hAR _ _))
  · obtain ⟨rfl, hp⟩ := hξ
    show (twistMap k L ι.prime (columns A a)).ofLp i ∈ ι.valuationSubring
    rw [twistMap_columns (hPs _ hp) (hLA _ hp)]
    exact (mem_valuationSubring_iff ι).2 (hR ι _ (hY _ hp _ _))

/-- The family that is `p ^ E` at the pairs above `p` and `1` elsewhere has height at most
`-E log p`. -/
lemma heightLe_pow_of_prime_eq {p : ℕ} (hp : p.Prime) (E : ℕ) :
    HeightLe (fun ι ↦ if ι.prime = p then (p : ℂ) ^ E else 1) (-(E * log p)) := by
  have hp0 : (p : ℂ) ^ E ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  refine ⟨((p : ℂ) ^ E)⁻¹, inv_ne_zero hp0, -(E * log p), 0, fun _ _ ↦ le_rfl, fun σ ↦ ?_,
    fun ι ↦ ?_, fun _ _ ↦ by simp⟩
  · have h_exp : exp (E * log p) = (p : ℝ) ^ E := by
      rw [← Real.log_pow, Real.exp_log (by exact_mod_cast pow_pos hp.pos E)]
    rw [map_inv₀, map_pow, map_natCast, norm_inv, norm_pow, Complex.norm_natCast, exp_neg, h_exp]
  · dsimp only
    split_ifs with h
    · simp [hp0]
    · have h_cop : ι.prime.Coprime (p ^ E) :=
        ((Nat.coprime_primes ι.fact_prime.out hp).2 h).pow_right E
      rw [mul_one, map_inv₀, norm_inv, ← Nat.cast_pow, PrimePadicIso.norm_natCast_eq_one ι h_cop]
      simp

/-- The twist chosen at `ι`: the twist at its prime if that is in `Ps`, and the trivial twist
otherwise. -/
def twistAt (Ps : Finset ℕ) (ι : PrimePadicIso) : PrimeTwist :=
  if ι.prime ∈ Ps then .atPrime ι.prime else 1

/-- The volume ratio `Z(1) / Z(Θ_ι)` is `p ^ (2 ∑ k p)` at the pairs above `p ∈ Ps` and `1`
elsewhere, so it has height at most `-∑_p 2 (∑ k p) log p`. -/
lemma heightLe_volume_div (hPs : ∀ p ∈ Ps, p.Prime) (hL : ∀ p ∈ Ps, (L p).det = 1) :
    HeightLe (fun ι ↦ (rowChangeLattice Ps k L).volume 1 /
        (rowChangeLattice Ps k L).volume (twistAt Ps ι))
      (∑ p ∈ Ps, -(((2 * ∑ i, k p i : ℕ) : ℝ) * log p)) := by
  have h := PrimePadicIso.HeightLe.prod (s := Ps) fun p hp ↦
    heightLe_pow_of_prime_eq (hPs p hp) (2 * ∑ i, k p i)
  convert h using 1
  funext ι
  rw [Finset.prod_apply, prod_ite_eq, volume_one, twistAt]
  split_ifs with hι
  · rw [volume_atPrime (hL _ hι), one_div, inv_inv, ← pow_mul, mul_comm (∑ i, k ι.prime i) 2]
  · rw [volume_one, div_one]

/-- **A determinant divisible at many primes, as a twisted comparison.** Let `R ⊆ ℂ` be a ring of
numbers integral at every pair `ι`, and let `A` be a square matrix over `R` with `det A ≠ 0`. For
each prime `p` of a finite set `Ps`, let `L_p A = diag(p ^ k_p) Y_p` with `det L_p = 1` and `Y_p`
over `R`. If `|σ(det A)| ≤ e^b` for every automorphism `σ` of `ℂ`, then
`∑_{p ∈ Ps} (∑_i k_p(i)) log p ≤ b`. The proof is `New.TwistedLattice.covolume_add_index_nonneg`
for `rowChangeLattice`. -/
theorem sum_mul_log_le_of_rowChange {R : Subring ℂ}
    (hR : ∀ ι : PrimePadicIso, ∀ x ∈ R, ‖ι.iso x‖ ≤ 1) {A : Matrix S S ℂ} (hA : A.det ≠ 0)
    (hAR : ∀ i j, A i j ∈ R) (hPs : ∀ p ∈ Ps, p.Prime) {Y : ℕ → Matrix S S ℂ}
    (hL : ∀ p ∈ Ps, (L p).det = 1) (hY : ∀ p ∈ Ps, ∀ i j, Y p i j ∈ R)
    (hLA : ∀ p ∈ Ps, L p * A = of fun i j ↦ (p : ℂ) ^ k p i * Y p i j) {b : ℝ}
    (hsize : ∀ σ : ℂ ≃+* ℂ, ‖σ A.det‖ ≤ exp b) :
    ∑ p ∈ Ps, ((∑ i, k p i : ℕ) : ℝ) * log p ≤ b := by
  have h_indep : LinearIndependent ℂ (Sum.elim (columns A) (Fin.elim0 : Fin 0 → _)) := by
    have h_elim : Sum.elim (columns A) (Fin.elim0 : Fin 0 → EuclideanSpace ℂ S) =
        columns A ∘ Equiv.sumEmpty _ _ := by
      funext x
      rcases x with a | a
      · rfl
      · exact a.elim0
    rw [h_elim]
    exact (linearIndependent_equiv _).2 (linearIndependent_columns hA)
  have h := TwistedLattice.covolume_add_index_nonneg (L := rowChangeLattice Ps k L)
    (fun _ _ h ↦ h) h_indep (by simp) (θ := twistAt Ps)
    (fun ι ↦ by
      unfold twistAt
      split_ifs with hι
      exacts [⟨rfl, hι⟩, trivial])
    (fun ι ↦ by
      unfold twistAt
      split_ifs with hι
      · rw [volume_atPrime (hL _ hι)]
        simp [(hPs _ hι).ne_zero]
      · rw [volume_one]
        exact one_ne_zero)
    (covolumeLe_columns hsize) (indexLe_columns hR hAR (fun p hp ↦ (hPs p hp).ne_zero) hY hLA)
    (γ := fun _ ↦ 1) (fun _ ↦ one_ne_zero) (fun _ i ↦ i.elim0) (fun _ i ↦ i.elim0)
    (b_short := 0) (fun i ↦ i.elim0) (b_denom := 0) (by
      convert PrimePadicIso.heightLe_one using 1
      funext ι
      simp)
    (heightLe_volume_div hPs hL)
  simp only [mul_zero, add_zero, CharP.cast_eq_zero, sum_neg_distrib, Nat.cast_mul,
    Nat.cast_ofNat] at h
  rw [← sub_nonneg]
  have h_sum : ∑ p ∈ Ps, 2 * ((∑ i, k p i : ℕ) : ℝ) * log p =
      2 * ∑ p ∈ Ps, ((∑ i, k p i : ℕ) : ℝ) * log p := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  linarith

end Main

end SiegelZeros
