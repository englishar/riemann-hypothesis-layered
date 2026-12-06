module

import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Topology.Separation.CompletelyRegular
public import Strip.Lib.Adelic.Witt.WittTheorem
import Strip.Lib.Analytic.ThetaTori.AppellHumbertData
public import Strip.Lib.DiscreteSeries.Bessel.Basic
import Strip.Lib.DiscreteSeries.Bruhat.ComplexPlace
public import Strip.Lib.DiscreteSeries.Haar.GramFibre
public import Strip.Lib.DiscreteSeries.Haar.TotalMass
import Strip.Lib.General.Algebra.BezoutFlat
import TauCeti.FieldTheory.Galois.Complex
import TauCeti.MeasureTheory.Constructions.Polish.Units
public import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
public import TauCeti.MeasureTheory.Measure.Lebesgue.HalfSqRadius
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.MetricSpace.Polish.Matrix

set_option autoImplicit false

/-!
# The Gram-fibre bound for the volume of norm balls in `U(J)`

Let `J` be a hermitian involution of size `N` with a negative frame `E` (`q` columns,
`Eᴴ J E = -1`) and a positive frame `F` (`p = N - q` columns, `Fᴴ J F = 1`), together orthonormal.
The Haar measure `volume` of `U(J)` (normalised so that `U(N)` has mass one) satisfies

  `volume {g | ‖g‖ ≤ R} ≤ (2 q N) ^ (2 q²) · R ^ (2 N q)`   for `N ≥ 55`.

Proof: the law of `g ↦ g` is below the
fibre measure of the Gram map (`New.leGramFiber_haar`); test it against the indicator of
`‖Y E‖ < R'`. The Lebesgue volume of `{Y : ‖Y E‖ < R', gram Y ∈ S}` is computed by integrating out
the positive columns exactly (Lemma 4.3, by Witt's theorem and the Gram density of `U(p)`), and the
negative columns are bounded by averaging over `h` near `1` in `GL_q` (Lemma 4.5).
-/

@[expose] public section

noncomputable section

namespace New.BallVolume

open Matrix MeasureTheory Measure Complex Fintype ENNReal Norms.L2Operator Filter Topology Set

variable {ι 𝔞 𝔟 : Type} [Fintype ι] [Fintype 𝔞] [Fintype 𝔟] [DecidableEq ι] [DecidableEq 𝔞]
  [DecidableEq 𝔟] {J : Matrix ι ι ℂ} [IsHermitianInvolution J]

/-- A negative frame `E` and a positive frame `F` of a hermitian involution `J`, together forming an
orthonormal basis. -/
structure IsSplitFrame (J : Matrix ι ι ℂ) (E : Matrix ι 𝔞 ℂ) (F : Matrix ι 𝔟 ℂ) : Prop where
  EE : Eᴴ * E = 1
  FF : Fᴴ * F = 1
  EF : Eᴴ * F = 0
  card : card 𝔞 + card 𝔟 = card ι
  JE : Eᴴ * J * E = -1
  JF : Fᴴ * J * F = 1
  JEF : Eᴴ * J * F = 0

omit [DecidableEq ι] in
theorem gramCoords_sub (J : Matrix ι ι ℂ) (Y : Matrix ι 𝔟 ℂ) (A : Matrix 𝔞 𝔟 ℂ)
    (X : Matrix 𝔟 𝔟 ℂ)
    (h : Yᴴ * J * Y = Xᴴ * X - Aᴴ * A) : gramCoords J Y = gramCoords 1 X - gramCoords 1 A := by
  simp [gramCoords, h, smul_sub]

omit [DecidableEq ι] [Fintype 𝔟] in
theorem gramCoords_one_neg (A : Matrix 𝔞 𝔟 ℂ) : gramCoords 1 (-A) = gramCoords 1 A := by
  simp [gramCoords]

/-! ### Lemma 4.3: integrating out the positive columns -/

/-- **Lemma 4.3.** Let `Z₁` have Gram matrix `-(hᴴ h)` with `h` invertible, and let the Gram map of
size `p` have density `c` on `W`. For `G ≥ 0` on pairs `(τ₁₂, τ₂₂)` with
`τ₂₂ + gramCoords 1 (h⁻ᴴ τ₁₂) ∈ W` on its support,
`|det h| ^ (2p) ∫ G (Z₁ᴴ J Z₂, gram Z₂) dZ₂ = c ∫ G`. -/
theorem lintegral_cond {E : Matrix ι 𝔞 ℂ} {F : Matrix ι 𝔟 ℂ} (hEF : IsSplitFrame J E F)
    {W : Set (Matrix 𝔟 𝔟 ℝ)} {c : ℝ≥0∞} (hW : HasGramDensity W c)
    {Z₁ : Matrix ι 𝔞 ℂ} {h : Matrix 𝔞 𝔞 ℂ} (hh : h.det ≠ 0) (hZ : Z₁ᴴ * J * Z₁ = -(hᴴ * h))
    {G : Matrix 𝔞 𝔟 ℂ × Matrix 𝔟 𝔟 ℝ → ℝ≥0∞} (hG : Measurable G)
    (h_supp : ∀ p ∈ G.support, p.2 + gramCoords 1 ((h⁻¹)ᴴ * p.1) ∈ W) :
    ‖h.det‖ₑ ^ (2 * card 𝔟) * ∫⁻ Z₂ : Matrix ι 𝔟 ℂ, G (Z₁ᴴ * J * Z₂, gramCoords J Z₂) =
      c * ∫⁻ p, G p := by
  have hJh : Jᴴ = J := IsHermitianInvolution.isHermitian.eq
  have hu : IsUnit h := (isUnit_iff_isUnit_det h).2 (Ne.isUnit hh)
  have h_inv : h * h⁻¹ = 1 := mul_nonsing_inv h ((isUnit_iff_isUnit_det h).1 hu)
  have h_inv' : h⁻¹ * h = 1 := nonsing_inv_mul h ((isUnit_iff_isUnit_det h).1 hu)
  -- Witt: `Z₁ h⁻¹` and `E` have the same Gram matrix `-1`.
  have h_gram : Eᴴ * J * E = (Z₁ * h⁻¹)ᴴ * J * (Z₁ * h⁻¹) := by
    rw [hEF.JE, conjTranspose_mul]
    calc (-1 : Matrix 𝔞 𝔞 ℂ) = -((h * h⁻¹)ᴴ * (h * h⁻¹)) := by simp [h_inv]
      _ = (h⁻¹)ᴴ * (Z₁ᴴ * J * Z₁) * h⁻¹ := by
          rw [hZ, conjTranspose_mul]; simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hX : HasLeftInv E := HasLeftInv.of_isUnit_gram (J := J) (by rw [hEF.JE]; exact isUnit_one.neg)
  have hY : HasLeftInv (Z₁ * h⁻¹) :=
    HasLeftInv.of_isUnit_gram (J := J) (by rw [← h_gram, hEF.JE]; exact isUnit_one.neg)
  obtain ⟨g, hg⟩ := witt ⟨I, by simp [I_ne_zero]⟩ hJh IsHermitianInvolution.isUnit
    hX hY h_gram
  have hZ₁ : Z₁ = (g : Matrix ι ι ℂ) * E * h := by
    rw [hg, Matrix.mul_assoc, h_inv', Matrix.mul_one]
  -- Move by `g`, then split `Z₂ = E A + F X`.
  have hJE : Fᴴ * J * E = 0 := by
    simpa [conjTranspose_mul, hJh, Matrix.mul_assoc] using congrArg conjTranspose hEF.JEF
  have h_move (Z₂ : Matrix ι 𝔟 ℂ) :
      Z₁ᴴ * J * ((g : Matrix ι ι ℂ) * Z₂) = hᴴ * (Eᴴ * J * Z₂) := by
    have := U.gram_invariant g (E * h) Z₂
    rw [hZ₁, Matrix.mul_assoc _ E h, this, conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have h_split (A : Matrix 𝔞 𝔟 ℂ) (X : Matrix 𝔟 𝔟 ℂ) :
      Eᴴ * J * (E * A + F * X) = -A ∧
        gramCoords J (E * A + F * X) = gramCoords 1 X - gramCoords 1 A := by
    constructor
    · rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hEF.JE, hEF.JEF]; simp
    · have e1 : Aᴴ * Eᴴ * J * (E * A) = -(Aᴴ * A) := by
        rw [show Aᴴ * Eᴴ * J * (E * A) = Aᴴ * (Eᴴ * J * E) * A by simp only [Matrix.mul_assoc],
          hEF.JE]; simp
      have e2 : Aᴴ * Eᴴ * J * (F * X) = 0 := by
        rw [show Aᴴ * Eᴴ * J * (F * X) = Aᴴ * (Eᴴ * J * F) * X by simp only [Matrix.mul_assoc],
          hEF.JEF]; simp
      have e3 : Xᴴ * Fᴴ * J * (E * A) = 0 := by
        rw [show Xᴴ * Fᴴ * J * (E * A) = Xᴴ * (Fᴴ * J * E) * A by simp only [Matrix.mul_assoc],
          hJE]; simp
      have e4 : Xᴴ * Fᴴ * J * (F * X) = Xᴴ * X := by
        rw [show Xᴴ * Fᴴ * J * (F * X) = Xᴴ * (Fᴴ * J * F) * X by simp only [Matrix.mul_assoc],
          hEF.JF]; simp
      have hgr : (E * A + F * X)ᴴ * J * (E * A + F * X) = Xᴴ * X - Aᴴ * A := by
        simp only [conjTranspose_add, conjTranspose_mul, Matrix.add_mul, Matrix.mul_add]
        rw [e1, e2, e3, e4]; abel
      exact gramCoords_sub J _ A X hgr
  have h_mp := measurePreserving_mul_add_mul (n := 𝔟) hEF.EE hEF.FF hEF.EF hEF.card
  have hG' : Measurable fun Z₂ : Matrix ι 𝔟 ℂ ↦ G (Z₁ᴴ * J * Z₂, gramCoords J Z₂) :=
    hG.comp (by fun_prop)
  have step1 : ∫⁻ Z₂ : Matrix ι 𝔟 ℂ, G (Z₁ᴴ * J * Z₂, gramCoords J Z₂) =
      ∫⁻ p : Matrix 𝔞 𝔟 ℂ × Matrix 𝔟 𝔟 ℂ, G (-(hᴴ * p.1), gramCoords 1 p.2 - gramCoords 1 p.1) := by
    rw [← (measurePreserving_U_mul (n := 𝔟) g).lintegral_comp hG', ← h_mp.lintegral_comp]
    · refine lintegral_congr fun p ↦ ?_
      simp only [h_move, gramCoords_U_mul, (h_split p.1 p.2).1, (h_split p.1 p.2).2, Matrix.mul_neg]
    · exact hG'.comp (by fun_prop)
  -- The inner integral over `X`, by the Gram density and translation invariance.
  let Φ : Matrix 𝔞 𝔟 ℂ → ℝ≥0∞ := fun τ ↦ ∫⁻ t : Matrix 𝔟 𝔟 ℝ, G (τ, t)
  have hΦ : Measurable Φ := hG.lintegral_prod_right'
  have step2 (A : Matrix 𝔞 𝔟 ℂ) :
      ∫⁻ X : Matrix 𝔟 𝔟 ℂ, G (-(hᴴ * A), gramCoords 1 X - gramCoords 1 A) = c * Φ (-(hᴴ * A)) := by
    have hm : Measurable fun t : Matrix 𝔟 𝔟 ℝ ↦ G (-(hᴴ * A), t - gramCoords 1 A) := by fun_prop
    rw [hW _ hm ?_]
    · congr 1
      exact lintegral_sub_right_eq_self (fun t ↦ G (-(hᴴ * A), t)) (gramCoords 1 A)
    · intro t ht
      have := h_supp _ ht
      have hA : (h⁻¹)ᴴ * -(hᴴ * A) = -A := by
        rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← conjTranspose_mul, h_inv]; simp
      simpa [hA, gramCoords_one_neg, sub_add_cancel] using this
  have step3 : ∫⁻ p : Matrix 𝔞 𝔟 ℂ × Matrix 𝔟 𝔟 ℂ,
      G (-(hᴴ * p.1), gramCoords 1 p.2 - gramCoords 1 p.1) =
        c * ∫⁻ A : Matrix 𝔞 𝔟 ℂ, Φ (-(hᴴ * A)) := by
    rw [volume_eq_prod, lintegral_prod _ (by fun_prop : Measurable _).aemeasurable]
    simp only [step2]
    exact lintegral_const_mul _ (hΦ.comp (by fun_prop))
  -- The Jacobian of `A ↦ -hᴴ A`.
  have hdet : (-hᴴ).det ≠ 0 := by simp [det_neg, det_conjTranspose, hh]
  have step4 := lintegral_eq_det_mul_comp_mul_mul (P := -hᴴ) (Q := (1 : Matrix 𝔟 𝔟 ℂ)) (K := Φ) hdet
    (by simp)
  have hnorm : ‖(-hᴴ).det‖ₑ = ‖h.det‖ₑ := by
    simp [det_neg, det_conjTranspose, eNorm_mul, eNorm_pow]
  rw [hnorm] at step4
  simp only [det_one, eNorm_one, one_pow, mul_one, Matrix.mul_one, Matrix.neg_mul] at step4
  rw [step1, step3, ← mul_assoc, mul_comm _ c, mul_assoc, ← step4, volume_eq_prod,
    lintegral_prod _ hG.aemeasurable]

/-! ### Norm estimates for matrices -/

omit [DecidableEq ι] in
/-- The operator norm is at most the Frobenius norm. -/
theorem opNorm_le_sqrt_sum (X : Matrix ι 𝔞 ℂ) : ‖X‖ ≤ √(∑ i, ∑ j, ‖X i j‖ ^ 2) := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_sq (norm_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h_app : ((toEuclideanLin.trans LinearMap.toContinuousLinearMap X) v) i =
      ∑ j, X i j * v j := by
    change (X *ᵥ v.ofLp) i = _
    simp [mulVec, dotProduct]
  rw [h_app]
  calc ‖∑ j, X i j * v j‖ ^ 2 ≤ (∑ j, ‖X i j‖ * ‖v j‖) ^ 2 := by
        gcongr; exact (norm_sum_le _ _).trans (by simp)
    _ ≤ (∑ j, ‖X i j‖ ^ 2) * ∑ j, ‖v j‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

omit [DecidableEq ι] in
/-- A column of a matrix has Euclidean norm at most the operator norm. -/
theorem sum_norm_sq_col_le (Z : Matrix ι 𝔞 ℂ) (a : 𝔞) : ∑ i, ‖Z i a‖ ^ 2 ≤ ‖Z‖ ^ 2 := by
  set x : EuclideanSpace ℂ 𝔞 := WithLp.toLp 2 (Pi.single a 1)
  have hx : ‖x‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [x, hb]) (by simp)]
    simp [x]
  have h := l2_opNorm_mulVec Z x
  rw [hx, mul_one] at h
  have h_eq : ‖(EuclideanSpace.equiv ι ℂ).symm (Z *ᵥ x)‖ ^ 2 = ∑ i, ‖Z i a‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    congr 1; ext i
    simp [x]
  rw [← h_eq]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- The determinant is at most the operator norm to the power of the size. -/
theorem norm_det_le (h : Matrix 𝔞 𝔞 ℂ) : ‖h.det‖ ≤ ‖h‖ ^ card 𝔞 := by
  have := ContinuousLinearMap.norm_det_le_opNorm_pow (toEuclideanCLM (n := 𝔞) (𝕜 := ℂ) h)
  rwa [finrank_euclideanSpace, ← cstar_norm_def, ContinuousLinearMap.det,
    show ((toEuclideanCLM (n := 𝔞) (𝕜 := ℂ) h : EuclideanSpace ℂ 𝔞 →L[ℂ] EuclideanSpace ℂ 𝔞) :
      EuclideanSpace ℂ 𝔞 →ₗ[ℂ] EuclideanSpace ℂ 𝔞) = toEuclideanLin h from rfl,
    toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin] at this

/-- Near the identity: `‖h - 1‖ ≤ η < 1` makes `h` invertible with `|det h| ≤ (1 + η) ^ q`. -/
theorem det_ne_zero_of_norm_sub_one {h : Matrix 𝔞 𝔞 ℂ} {η : ℝ} (hη1 : η < 1)
    (hh : ‖h - 1‖ ≤ η) : h.det ≠ 0 := by
  have hlt : ‖1 - h‖ < 1 := by rw [norm_sub_rev]; linarith
  have hu : IsUnit h := by simpa using (Units.oneSub (1 - h) hlt).isUnit
  exact ((isUnit_iff_isUnit_det h).1 hu).ne_zero

theorem norm_det_le_of_norm_sub_one {h : Matrix 𝔞 𝔞 ℂ} {η : ℝ} (hh : ‖h - 1‖ ≤ η) :
    ‖h.det‖ ≤ (1 + η) ^ card 𝔞 := by
  refine (norm_det_le h).trans (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
  calc ‖h‖ = ‖(h - 1) + 1‖ := by simp
    _ ≤ ‖h - 1‖ + ‖(1 : Matrix 𝔞 𝔞 ℂ)‖ := norm_add_le _ _
    _ ≤ η + 1 := by
        gcongr
        rw [← diagonal_one, l2_opNorm_diagonal]
        exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ by simp
    _ = 1 + η := add_comm _ _

omit [DecidableEq ι] in
theorem norm_lt_of_norm_mul_lt {Z : Matrix ι 𝔞 ℂ} {h : Matrix 𝔞 𝔞 ℂ} {η R : ℝ} (hη1 : η < 1)
    (hh : ‖h - 1‖ ≤ η) (hZ : ‖Z * h‖ < R) : ‖Z‖ < R / (1 - η) := by
  rw [lt_div_iff₀ (by linarith)]
  have h1 : ‖Z‖ ≤ ‖Z * h‖ + ‖Z‖ * η := by
    calc ‖Z‖ = ‖Z * h - Z * (h - 1)‖ := by simp [Matrix.mul_sub]
      _ ≤ ‖Z * h‖ + ‖Z * (h - 1)‖ := norm_sub_le _ _
      _ ≤ ‖Z * h‖ + ‖Z‖ * η := by
          gcongr; exact (l2_opNorm_mul _ _).trans (by gcongr)
  nlinarith [norm_nonneg Z]

/-! ### Lemma 4.5: the slab bound, by averaging over `GL_q` near `1` -/

omit [DecidableEq ι] in
theorem lintegral_neg_indicator (S : Set (Matrix 𝔞 𝔞 ℝ)) (hS : MeasurableSet S) :
    ∫⁻ t : Matrix 𝔞 𝔞 ℝ, S.indicator 1 (-t) = volume S := by
  set T : Matrix 𝔞 𝔞 ℝ →ₗ[ℝ] Matrix 𝔞 𝔞 ℝ := (-1 : ℝ) • LinearMap.id
  have h_det : |T.det| = 1 := by
    rw [show T = (-1 : ℝ) • LinearMap.id from rfl, LinearMap.det_smul, LinearMap.det_id]
    simp
  have h_ne : T.det ≠ 0 := by intro h0; rw [h0, abs_zero] at h_det; exact zero_ne_one h_det
  have := lintegral_eq_abs_det_mul_comp volume h_ne (S.indicator 1)
  rw [lintegral_indicator_one hS, h_det, ENNReal.ofReal_one, one_mul] at this
  rw [this]
  simp [T]

/-- **Lemma 4.5.** Let `U` be a set of coordinates of negative definite `q × q` hermitian matrices
`-σ(t)ᴴσ(t)` with `|det σ(t)|² > θ`, and `-U ⊆ W`, where the Gram map of size `q` has density
`c` on `W`. For open `S ⊆ U` and `0 < η < 1`, with `A` the operator-norm ball of radius `η` about
`1`, `vol(A) · vol{Z : ‖Z‖ < R, gram Z ∈ S} ≤ (1+η)^{2Nq} (1+η)^{2q²} θ^{-q} c vol(S)
vol{‖Z‖ < R / (1 - η)}`. -/
theorem slab_le {W : Set (Matrix 𝔞 𝔞 ℝ)} {c : ℝ≥0∞} (hW : HasGramDensity W c)
    {U : Set (Matrix 𝔞 𝔞 ℝ)} {σ : Matrix 𝔞 𝔞 ℝ → Matrix 𝔞 𝔞 ℂ} {θ : ℝ} (hθ : 0 < θ)
    (hσ : ∀ t ∈ U, (σ t)ᴴ * σ t = -hermOfReal t) (hdet : ∀ t ∈ U, θ ≤ ‖(σ t).det‖ ^ 2)
    (hneg : ∀ t ∈ U, -t ∈ W) {η : ℝ} (hη : 0 < η) (hη1 : η < 1) (R : ℝ)
    {S : Set (Matrix 𝔞 𝔞 ℝ)} (hS : IsOpen S) (hSU : S ⊆ U) :
    volume {h : Matrix 𝔞 𝔞 ℂ | ‖h - 1‖ ≤ η} *
        volume {Z : Matrix ι 𝔞 ℂ | ‖Z‖ < R ∧ gramCoords J Z ∈ S} ≤
      ENNReal.ofReal ((1 + η) ^ (2 * card ι * card 𝔞) *
          ((1 + η) ^ (2 * card 𝔞 ^ 2) / θ ^ card 𝔞)) * c * volume S *
        volume {Z : Matrix ι 𝔞 ℂ | ‖Z‖ < R / (1 - η)} := by
  set A := {h : Matrix 𝔞 𝔞 ℂ | ‖h - 1‖ ≤ η}
  set ρ := R / (1 - η)
  set K₀ : ℝ := (1 + η) ^ (2 * card ι * card 𝔞)
  set K₁ : ℝ := (1 + η) ^ (2 * card 𝔞 ^ 2) / θ ^ card 𝔞
  have hJ : J.IsHermitian := IsHermitianInvolution.isHermitian
  have hA : MeasurableSet A :=
    (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet
  have hball : MeasurableSet {Z : Matrix ι 𝔞 ℂ | ‖Z‖ < ρ} :=
    (isOpen_lt continuous_norm continuous_const).measurableSet
  -- The integrand after the substitution `Z ↦ Z h`.
  let f : Matrix 𝔞 𝔞 ℂ × Matrix ι 𝔞 ℂ → ℝ≥0∞ := fun p ↦
    {Z : Matrix ι 𝔞 ℂ | ‖Z‖ < ρ}.indicator 1 p.2 * S.indicator 1 (gramCoords J (p.2 * p.1))
  have hf : Measurable f :=
    ((measurable_one.indicator hball).comp measurable_snd).mul
      ((measurable_one.indicator hS.measurableSet).comp (by fun_prop))
  have hset : MeasurableSet {Z : Matrix ι 𝔞 ℂ | ‖Z‖ < R ∧ gramCoords J Z ∈ S} :=
    ((isOpen_lt continuous_norm continuous_const).inter
      (hS.preimage (continuous_gramCoords J))).measurableSet
  -- Step 1: for `h ∈ A`, substitute `Z ↦ Z h`.
  have step1 (h : Matrix 𝔞 𝔞 ℂ) (hh : h ∈ A) :
      volume {Z : Matrix ι 𝔞 ℂ | ‖Z‖ < R ∧ gramCoords J Z ∈ S} ≤
        ENNReal.ofReal K₀ * ∫⁻ Z, f (h, Z) := by
    have hdet0 := det_ne_zero_of_norm_sub_one hη1 hh
    rw [← lintegral_indicator_one hset, lintegral_eq_det_mul_comp_mul_mul (P := 1) (Q := h)
      (by simp) hdet0]
    simp only [det_one, eNorm_one, one_pow, one_mul, Matrix.one_mul]
    gcongr ?_ * ?_
    · rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖h.det‖ ^ (2 * card ι) ≤ ((1 + η) ^ card 𝔞) ^ (2 * card ι) :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_det_le_of_norm_sub_one hh) _
        _ = K₀ := by rw [← pow_mul]; simp only [K₀]; ring_nf
    · refine lintegral_mono fun Z ↦ ?_
      by_cases hZ : ‖Z * h‖ < R ∧ gramCoords J (Z * h) ∈ S
      · rw [Set.indicator_of_mem (show Z * h ∈ {Z : Matrix ι 𝔞 ℂ | ‖Z‖ < R ∧
          gramCoords J Z ∈ S} from hZ)]
        simp [f, Set.indicator_of_mem hZ.2, Set.indicator_of_mem (show Z ∈ {Z : Matrix ι 𝔞 ℂ |
          ‖Z‖ < ρ} from norm_lt_of_norm_mul_lt hη1 hh hZ.1)]
      · rw [Set.indicator_of_notMem (show Z * h ∉ {Z : Matrix ι 𝔞 ℂ | ‖Z‖ < R ∧
          gramCoords J Z ∈ S} from hZ)]
        simp
  -- Step 3: the inner volume over `h`.
  have inner (Z : Matrix ι 𝔞 ℂ) :
      ∫⁻ h in A, S.indicator 1 (gramCoords J (Z * h)) ≤ ENNReal.ofReal K₁ * c * volume S := by
    by_cases hex : ∃ h₀ ∈ A, gramCoords J (Z * h₀) ∈ S
    swap
    · push Not at hex
      rw [setLIntegral_congr_fun hA fun h hh ↦ (show S.indicator 1 (gramCoords J (Z * h)) =
        (0 : ℝ≥0∞) by simp [Set.indicator_of_notMem (hex h hh)])]
      simp
    obtain ⟨h₀, hh₀, hS₀⟩ := hex
    set τ₀ := gramCoords J (Z * h₀)
    have hτ₀ : τ₀ ∈ U := hSU hS₀
    set M := σ τ₀
    have hh₀det := det_ne_zero_of_norm_sub_one hη1 hh₀
    have hh₀u : IsUnit h₀.det := Ne.isUnit hh₀det
    set L := M * h₀⁻¹
    have hherm : hermOfReal τ₀ = h₀ᴴ * (Zᴴ * J * Z) * h₀ := by
      rw [hermOfReal_gramCoords hJ, conjTranspose_mul]; simp only [Matrix.mul_assoc]
    have hT : Zᴴ * J * Z = -(Lᴴ * L) := by
      have hM : Mᴴ * M = -hermOfReal τ₀ := hσ τ₀ hτ₀
      have : Lᴴ * L = (h₀⁻¹)ᴴ * (Mᴴ * M) * h₀⁻¹ := by
        simp only [L, conjTranspose_mul, Matrix.mul_assoc]
      rw [this, hM, hherm]
      have e : (h₀⁻¹)ᴴ * h₀ᴴ = 1 := by
        rw [← conjTranspose_mul, mul_nonsing_inv h₀ hh₀u, conjTranspose_one]
      have e' : h₀ * h₀⁻¹ = 1 := mul_nonsing_inv h₀ hh₀u
      calc Zᴴ * J * Z = ((h₀⁻¹)ᴴ * h₀ᴴ) * (Zᴴ * J * Z) * (h₀ * h₀⁻¹) := by
            rw [e, e', Matrix.one_mul, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    have hgram (h : Matrix 𝔞 𝔞 ℂ) : gramCoords J (Z * h) = -gramCoords 1 (L * h) := by
      have : (Z * h)ᴴ * J * (Z * h) = -((L * h)ᴴ * 1 * (L * h)) := by
        rw [conjTranspose_mul, conjTranspose_mul]
        calc hᴴ * Zᴴ * J * (Z * h) = hᴴ * (Zᴴ * J * Z) * h := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hT]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one,
            Matrix.mul_assoc]
      simp only [gramCoords]
      rw [this]; simp [smul_neg]
    have hMdet : θ ≤ ‖M.det‖ ^ 2 := hdet τ₀ hτ₀
    have hLdet : L.det ≠ 0 := by
      have hM0 : M.det ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hMdet; nlinarith
      simp [L, det_nonsing_inv, hM0, hh₀det]
    -- The Jacobian of `h ↦ L h` and the Gram density.
    let G : Matrix 𝔞 𝔞 ℝ → ℝ≥0∞ := fun t ↦ S.indicator 1 (-t)
    have hG : Measurable G := (measurable_one.indicator hS.measurableSet).comp measurable_neg
    have hG_supp : G.support ⊆ W := by
      intro t ht
      have : -t ∈ S := by
        by_contra hn; exact ht (by simp [G, Set.indicator_of_notMem hn])
      simpa using hneg _ (hSU this)
    have h_jac := lintegral_eq_det_mul_comp_mul_mul (P := L) (Q := (1 : Matrix 𝔞 𝔞 ℂ))
      (K := G ∘ gramCoords 1) hLdet
      (by simp)
    simp only [Function.comp_apply, det_one, eNorm_one, one_pow, mul_one] at h_jac
    rw [hW G hG hG_supp, lintegral_neg_indicator S hS.measurableSet] at h_jac
    have h_eq : ∫⁻ h : Matrix 𝔞 𝔞 ℂ, S.indicator 1 (gramCoords J (Z * h)) =
        ∫⁻ h, G (gramCoords 1 (L * h)) := by
      refine lintegral_congr fun h ↦ ?_
      simp [G, hgram]
    -- `1 ≤ K₁ |det L| ^ (2q)`.
    have hK : 1 ≤ ENNReal.ofReal K₁ * ‖L.det‖ₑ ^ (2 * card 𝔞) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      rw [ENNReal.one_le_ofReal]
      have hL2 : ‖L.det‖ ^ 2 * ‖h₀.det‖ ^ 2 = ‖M.det‖ ^ 2 := by
        simp only [L, det_mul, det_nonsing_inv, norm_mul, norm_inv, Ring.inverse_eq_inv']
        field_simp
      have hh₀n : ‖h₀.det‖ ≤ (1 + η) ^ card 𝔞 := norm_det_le_of_norm_sub_one hh₀
      have hh₀p : 0 < ‖h₀.det‖ := norm_pos_iff.2 hh₀det
      -- `θ ≤ |det L|² (1 + η) ^ (2q)`
      have h1 : θ ≤ ‖L.det‖ ^ 2 * (1 + η) ^ (2 * card 𝔞) := by
        calc θ ≤ ‖M.det‖ ^ 2 := hMdet
          _ = ‖L.det‖ ^ 2 * ‖h₀.det‖ ^ 2 := hL2.symm
          _ ≤ ‖L.det‖ ^ 2 * ((1 + η) ^ card 𝔞) ^ 2 := by gcongr
          _ = _ := by rw [← pow_mul, mul_comm (card 𝔞)]
      have h2 : θ ^ card 𝔞 ≤ ‖L.det‖ ^ (2 * card 𝔞) * (1 + η) ^ (2 * card 𝔞 ^ 2) := by
        calc θ ^ card 𝔞 ≤ (‖L.det‖ ^ 2 * (1 + η) ^ (2 * card 𝔞)) ^ card 𝔞 :=
              pow_le_pow_left₀ hθ.le h1 _
          _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul]; ring_nf
      simp only [K₁]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    calc ∫⁻ h in A, S.indicator 1 (gramCoords J (Z * h))
        ≤ ∫⁻ h, S.indicator 1 (gramCoords J (Z * h)) := setLIntegral_le_lintegral _ _
      _ = 1 * ∫⁻ h, G (gramCoords 1 (L * h)) := by rw [h_eq, one_mul]
      _ ≤ (ENNReal.ofReal K₁ * ‖L.det‖ₑ ^ (2 * card 𝔞)) * ∫⁻ h, G (gramCoords 1 (L * h)) := by
          gcongr
      _ = ENNReal.ofReal K₁ * c * volume S := by rw [mul_assoc, ← h_jac, mul_assoc]
  -- Step 2: average over `A` and swap.
  calc volume A * volume {Z : Matrix ι 𝔞 ℂ | ‖Z‖ < R ∧ gramCoords J Z ∈ S}
      = ∫⁻ _ in A, volume {Z : Matrix ι 𝔞 ℂ | ‖Z‖ < R ∧ gramCoords J Z ∈ S} := by
        rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ h in A, ENNReal.ofReal K₀ * ∫⁻ Z, f (h, Z) := setLIntegral_mono' hA step1
    _ = ENNReal.ofReal K₀ * ∫⁻ Z, ∫⁻ h in A, f (h, Z) := by
        rw [lintegral_const_mul _ (hf.lintegral_prod_right'), lintegral_lintegral_swap
          (hf.aemeasurable)]
    _ ≤ ENNReal.ofReal K₀ * ∫⁻ Z, {Z : Matrix ι 𝔞 ℂ | ‖Z‖ < ρ}.indicator
          (fun _ ↦ ENNReal.ofReal K₁ * c * volume S) Z := by
        gcongr with Z
        by_cases hZ : ‖Z‖ < ρ
        · simp only [f, Set.indicator_of_mem (show Z ∈ {Z : Matrix ι 𝔞 ℂ | ‖Z‖ < ρ} from hZ),
            Pi.one_apply, one_mul]
          exact inner Z
        · simp [f, Set.indicator_of_notMem (show Z ∉ {Z : Matrix ι 𝔞 ℂ | ‖Z‖ < ρ} from hZ)]
    _ = _ := by
        rw [lintegral_indicator_const hball, ENNReal.ofReal_mul (by positivity)]
        ring

/-! ### Volumes of the sets of Lemma 4.5 -/

/-- The matrices of operator norm `< ρ` lie in the product of the balls of radius `ρ` for the
columns, of volume `π ^ N ρ ^ (2N) / N!` each. -/
theorem volume_norm_lt_le [Nonempty ι] {ρ : ℝ} (_hρ : 0 ≤ ρ) :
    volume {Z : Matrix ι 𝔞 ℂ | ‖Z‖ < ρ} ≤
      ENNReal.ofReal ((ρ ^ 2) ^ card ι * (Real.pi ^ card ι / (card ι).factorial)) ^ card 𝔞 := by
  have hsub : {Z : Matrix ι 𝔞 ℂ | ‖Z‖ < ρ} ⊆ (fun Z : Matrix ι 𝔞 ℂ ↦ Zᴴ) ⁻¹'
      (Set.univ.pi fun _ : 𝔞 ↦ {ω : ι → ℂ | ∑ i, ‖ω i‖ ^ 2 < ρ ^ 2}) := by
    intro Z hZ a _
    simp only [Set.mem_ofPred_eq, conjTranspose_apply, norm_star]
    exact (sum_norm_sq_col_le Z a).trans_lt (pow_lt_pow_left₀ hZ (norm_nonneg _) two_ne_zero)
  have hmeas : MeasurableSet (Set.univ.pi fun _ : 𝔞 ↦ {ω : ι → ℂ | ∑ i, ‖ω i‖ ^ 2 < ρ ^ 2}) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_lt (by fun_prop) measurable_const
  refine (measure_mono hsub).trans ?_
  rw [measurePreserving_conjTranspose.measure_preimage hmeas.nullMeasurableSet,
    New.volume_matrix_eq_pi]
  have := volume_pi_pi (fun _ : 𝔞 ↦ {ω : ι → ℂ | ∑ i, ‖ω i‖ ^ 2 < ρ ^ 2})
  refine (le_of_eq this).trans ?_
  rw [Finset.prod_const, Finset.card_univ, TauCeti.volume_sum_norm_sq_lt (sq_nonneg ρ)]

/-- A closed disc in `ℂ` of radius `r ≥ 0` has area `π r²`. -/
theorem volume_closedBall_complex (a : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall a r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_coe_nnreal,
    NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity), mul_comm]

omit [Fintype 𝔞] in
theorem polydisc_eq (η : ℝ) :
    (Set.univ.pi fun i : 𝔞 ↦ Set.univ.pi fun j : 𝔞 ↦
        Metric.closedBall ((1 : Matrix 𝔞 𝔞 ℂ) i j) η) =
      {h : Matrix 𝔞 𝔞 ℂ | ∀ i j, ‖h i j - (1 : Matrix 𝔞 𝔞 ℂ) i j‖ ≤ η} := by
  ext h
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_closedBall, dist_eq_norm]
  rfl

theorem volume_polydisc {η : ℝ} (hη : 0 ≤ η) :
    volume {h : Matrix 𝔞 𝔞 ℂ | ∀ i j, ‖h i j - (1 : Matrix 𝔞 𝔞 ℂ) i j‖ ≤ η} =
      ENNReal.ofReal ((Real.pi * η ^ 2) ^ (card 𝔞 ^ 2)) := by
  rw [← polydisc_eq, New.volume_matrix_eq_pi]
  have h1 := volume_pi_pi (fun i : 𝔞 ↦ Set.univ.pi fun j : 𝔞 ↦
    Metric.closedBall ((1 : Matrix 𝔞 𝔞 ℂ) i j) η)
  refine h1.trans ?_
  simp only [volume_pi_pi, volume_closedBall_complex _ hη, Finset.prod_const, Finset.card_univ]
  rw [← pow_mul, ← sq, ENNReal.ofReal_pow (by positivity)]

/-- The operator-norm ball `‖h - 1‖ ≤ η` contains the polydisc of radius `η / q`. -/
theorem volume_ball_one_ge [Nonempty 𝔞] {η : ℝ} (hη : 0 ≤ η) :
    ENNReal.ofReal ((Real.pi * (η / card 𝔞) ^ 2) ^ (card 𝔞 ^ 2)) ≤
      volume {h : Matrix 𝔞 𝔞 ℂ | ‖h - 1‖ ≤ η} := by
  have hq : (0 : ℝ) < card 𝔞 := by exact_mod_cast card_pos
  rw [← volume_polydisc (by positivity)]
  refine measure_mono fun h hh ↦ ?_
  simp only [Set.mem_ofPred_eq] at hh ⊢
  refine (opNorm_le_sqrt_sum _).trans ?_
  calc √(∑ i, ∑ j, ‖(h - 1) i j‖ ^ 2) ≤ √(∑ _i : 𝔞, ∑ _j : 𝔞, (η / card 𝔞) ^ 2) := by
        gcongr with i _ j _
        rw [Matrix.sub_apply]; exact hh i j
    _ = η := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← mul_assoc, div_pow, mul_div_assoc', show (card 𝔞 : ℝ) * card 𝔞 = card 𝔞 ^ 2 by ring,
          mul_div_cancel_left₀ _ (by positivity), Real.sqrt_sq hη]

/-- The operator-norm ball `‖h - 1‖ ≤ η` has finite volume. -/
theorem volume_ball_one_ne_top {η : ℝ} (hη : 0 ≤ η) :
    volume {h : Matrix 𝔞 𝔞 ℂ | ‖h - 1‖ ≤ η} ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := volume {h : Matrix 𝔞 𝔞 ℂ |
    ∀ i j, ‖h i j - (1 : Matrix 𝔞 𝔞 ℂ) i j‖ ≤ η}) (by rw [volume_polydisc hη]; simp)
    (measure_mono fun h hh i j ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hh
  have := (Finset.single_le_sum (f := fun i' ↦ ‖(h - 1) i' j‖ ^ 2) (fun _ _ ↦ by positivity)
    (Finset.mem_univ i)).trans (sum_norm_sq_col_le (h - 1) j)
  rw [← Matrix.sub_apply]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this |>.trans hh

/-! ### Slicing the Gram fibre: the positive columns first -/

/-- The integral over `(Z₁, Z₂)` of `1{‖Z₁‖ < R} 1_{S'}(gram Z₁, Z₁ᴴ J Z₂, gram Z₂)`: Lemma 4.3 for
the inner integral over `Z₂`, then the slab bound for each slice in the variable `gram Z₁`. -/
theorem lintegral_slices_le {E : Matrix ι 𝔞 ℂ} {F : Matrix ι 𝔟 ℂ} (hEF : IsSplitFrame J E F)
    {Wp : Set (Matrix 𝔟 𝔟 ℝ)} {cp : ℝ≥0∞} (hWp : HasGramDensity Wp cp)
    {U : Set (Matrix 𝔞 𝔞 ℝ)} {σ : Matrix 𝔞 𝔞 ℝ → Matrix 𝔞 𝔞 ℂ} {θ : ℝ} (hθ : 0 < θ)
    (hσ : ∀ t ∈ U, (σ t)ᴴ * σ t = -hermOfReal t) (hdet : ∀ t ∈ U, θ ≤ ‖(σ t).det‖ ^ 2)
    {R : ℝ} {C₁ : ℝ≥0∞}
    (hslab : ∀ S : Set (Matrix 𝔞 𝔞 ℝ), IsOpen S → S ⊆ U →
      volume {Z : Matrix ι 𝔞 ℂ | ‖Z‖ < R ∧ gramCoords J Z ∈ S} ≤ C₁ * volume S)
    {S' : Set (Matrix 𝔞 𝔞 ℝ × Matrix 𝔞 𝔟 ℂ × Matrix 𝔟 𝔟 ℝ)} (hS' : IsOpen S')
    (hS'U : ∀ x ∈ S', x.1 ∈ U ∧ x.2.2 + gramCoords 1 (((σ x.1)⁻¹)ᴴ * x.2.1) ∈ Wp) :
    ∫⁻ Z₁ : Matrix ι 𝔞 ℂ, ∫⁻ Z₂ : Matrix ι 𝔟 ℂ, {Z : Matrix ι 𝔞 ℂ | ‖Z‖ < R}.indicator 1 Z₁ *
        S'.indicator 1 (gramCoords J Z₁, Z₁ᴴ * J * Z₂, gramCoords J Z₂) ≤
      cp * (ENNReal.ofReal (θ ^ card 𝔟))⁻¹ * C₁ * volume S' := by
  have hJ : J.IsHermitian := IsHermitianInvolution.isHermitian
  set B := {Z : Matrix ι 𝔞 ℂ | ‖Z‖ < R}
  have hB : MeasurableSet B := (isOpen_lt continuous_norm continuous_const).measurableSet
  set K : ℝ≥0∞ := cp * (ENNReal.ofReal (θ ^ card 𝔟))⁻¹
  let slice (t : Matrix 𝔞 𝔞 ℝ) : Set (Matrix 𝔞 𝔟 ℂ × Matrix 𝔟 𝔟 ℝ) := {τ | (t, τ) ∈ S'}
  have h_slice_open (t : Matrix 𝔞 𝔞 ℝ) : IsOpen (slice t) :=
    hS'.preimage (Continuous.prodMk_right t)
  -- The inner integral, by Lemma 4.3.
  have inner (Z₁ : Matrix ι 𝔞 ℂ) : ∫⁻ Z₂ : Matrix ι 𝔟 ℂ,
      S'.indicator 1 (gramCoords J Z₁, Z₁ᴴ * J * Z₂, gramCoords J Z₂) ≤
        K * volume (slice (gramCoords J Z₁)) := by
    set t := gramCoords J Z₁
    by_cases ht : t ∈ U
    swap
    · refine le_of_eq_of_le (lintegral_eq_zero_of_ae_eq_zero ?_) zero_le
      refine .of_forall fun Z₂ ↦ ?_
      simp only [Pi.zero_apply]
      exact Set.indicator_of_notMem (fun hx ↦ ht (hS'U _ hx).1) _
    set h := σ t
    have hZ : Z₁ᴴ * J * Z₁ = -(hᴴ * h) := by
      rw [hσ t ht, neg_neg, hermOfReal_gramCoords hJ]
    have hθh : θ ≤ ‖h.det‖ ^ 2 := hdet t ht
    have hh : h.det ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hθh; nlinarith
    let G : Matrix 𝔞 𝔟 ℂ × Matrix 𝔟 𝔟 ℝ → ℝ≥0∞ := (slice t).indicator 1
    have hG : Measurable G := measurable_one.indicator (h_slice_open t).measurableSet
    have h_supp : ∀ p ∈ G.support, p.2 + gramCoords 1 ((h⁻¹)ᴴ * p.1) ∈ Wp := by
      intro p hp
      have hp' : (t, p) ∈ S' := by
        by_contra hn; exact hp (Set.indicator_of_notMem (show p ∉ slice t from hn) _)
      exact (hS'U _ hp').2
    have key := lintegral_cond hEF hWp hh hZ hG h_supp
    rw [lintegral_indicator_one (h_slice_open t).measurableSet] at key
    have hpos : ENNReal.ofReal (θ ^ card 𝔟) ≤ ‖h.det‖ₑ ^ (2 * card 𝔟) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), pow_mul]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hθ.le hθh _)
    have hθ0 : ENNReal.ofReal (θ ^ card 𝔟) ≠ 0 := by simp [hθ]
    have hcalc : ENNReal.ofReal (θ ^ card 𝔟) * ∫⁻ Z₂ : Matrix ι 𝔟 ℂ,
          S'.indicator 1 (t, Z₁ᴴ * J * Z₂, gramCoords J Z₂) ≤ cp * volume (slice t) :=
      calc ENNReal.ofReal (θ ^ card 𝔟) * ∫⁻ Z₂ : Matrix ι 𝔟 ℂ,
            S'.indicator 1 (t, Z₁ᴴ * J * Z₂, gramCoords J Z₂)
          ≤ ‖h.det‖ₑ ^ (2 * card 𝔟) *
              ∫⁻ Z₂ : Matrix ι 𝔟 ℂ, G (Z₁ᴴ * J * Z₂, gramCoords J Z₂) := by
            gcongr; rfl
        _ = cp * volume (slice t) := key
    refine ((ENNReal.mul_le_iff_le_inv hθ0 ENNReal.ofReal_ne_top).1 hcalc).trans_eq ?_
    simp only [K]; ring
  have hmeas2 : Measurable fun p : Matrix ι 𝔞 ℂ × (Matrix 𝔞 𝔟 ℂ × Matrix 𝔟 𝔟 ℝ) ↦
      (B.indicator 1 p.1 : ℝ≥0∞) * S'.indicator 1 (gramCoords J p.1, p.2) := by
    have h1 : Measurable fun p : Matrix ι 𝔞 ℂ × (Matrix 𝔞 𝔟 ℂ × Matrix 𝔟 𝔟 ℝ) ↦
        B.indicator (1 : Matrix ι 𝔞 ℂ → ℝ≥0∞) p.1 :=
      (measurable_one.indicator hB).comp measurable_fst
    have h2 : Measurable fun p : Matrix ι 𝔞 ℂ × (Matrix 𝔞 𝔟 ℂ × Matrix 𝔟 𝔟 ℝ) ↦
        S'.indicator (1 : Matrix 𝔞 𝔞 ℝ × Matrix 𝔞 𝔟 ℂ × Matrix 𝔟 𝔟 ℝ → ℝ≥0∞) (gramCoords J p.1, p.2) :=
      (measurable_one.indicator hS'.measurableSet).comp
        (((continuous_gramCoords J).comp continuous_fst).prodMk continuous_snd).measurable
    exact h1.mul h2
  calc ∫⁻ Z₁ : Matrix ι 𝔞 ℂ, ∫⁻ Z₂ : Matrix ι 𝔟 ℂ, B.indicator 1 Z₁ *
        S'.indicator 1 (gramCoords J Z₁, Z₁ᴴ * J * Z₂, gramCoords J Z₂)
      ≤ ∫⁻ Z₁ : Matrix ι 𝔞 ℂ, B.indicator 1 Z₁ * (K * volume (slice (gramCoords J Z₁))) := by
        gcongr with Z₁
        rw [lintegral_const_mul' _ _ (by by_cases h : Z₁ ∈ B <;> simp [h])]
        gcongr
        exact inner Z₁
    _ = K * ∫⁻ Z₁ : Matrix ι 𝔞 ℂ, ∫⁻ τ : Matrix 𝔞 𝔟 ℂ × Matrix 𝔟 𝔟 ℝ,
          B.indicator 1 Z₁ * S'.indicator 1 (gramCoords J Z₁, τ) := by
        rw [← lintegral_const_mul K hmeas2.lintegral_prod_right']
        refine lintegral_congr fun Z₁ ↦ ?_
        have hsl : ∀ y, S'.indicator (1 : Matrix 𝔞 𝔞 ℝ × Matrix 𝔞 𝔟 ℂ × Matrix 𝔟 𝔟 ℝ → ℝ≥0∞)
            (gramCoords J Z₁, y) =
            (slice (gramCoords J Z₁)).indicator 1 y := fun y ↦ rfl
        simp only [hsl]
        rw [lintegral_const_mul _ (measurable_one.indicator (h_slice_open _).measurableSet),
          lintegral_indicator_one (h_slice_open _).measurableSet, mul_left_comm]
    _ = K * ∫⁻ τ : Matrix 𝔞 𝔟 ℂ × Matrix 𝔟 𝔟 ℝ,
          volume {Z : Matrix ι 𝔞 ℂ | ‖Z‖ < R ∧ gramCoords J Z ∈ {t | (t, τ) ∈ S'}} := by
        rw [lintegral_lintegral_swap hmeas2.aemeasurable]
        congr 1
        refine lintegral_congr fun τ ↦ ?_
        have hset : MeasurableSet {Z : Matrix ι 𝔞 ℂ | ‖Z‖ < R ∧
            gramCoords J Z ∈ {t | (t, τ) ∈ S'}} :=
          ((isOpen_lt continuous_norm continuous_const).inter
            ((hS'.preimage (Continuous.prodMk_left τ)).preimage
              (continuous_gramCoords J))).measurableSet
        rw [← lintegral_indicator_one hset]
        refine lintegral_congr fun Z ↦ ?_
        by_cases h1 : ‖Z‖ < R <;> by_cases h2 : (gramCoords J Z, τ) ∈ S' <;>
          simp [B, Set.indicator, h1, h2]
    _ ≤ K * ∫⁻ τ : Matrix 𝔞 𝔟 ℂ × Matrix 𝔟 𝔟 ℝ, C₁ * volume {t | (t, τ) ∈ S'} := by
        gcongr with τ
        exact hslab _ (hS'.preimage (Continuous.prodMk_left τ)) fun t ht ↦ (hS'U _ ht).1
    _ = cp * (ENNReal.ofReal (θ ^ card 𝔟))⁻¹ * C₁ * volume S' := by
        have hvol : volume S' = ∫⁻ τ : Matrix 𝔞 𝔟 ℂ × Matrix 𝔟 𝔟 ℝ, volume {t | (t, τ) ∈ S'} := by
          rw [volume_eq_prod (α := Matrix 𝔞 𝔞 ℝ) (β := Matrix 𝔞 𝔟 ℂ × Matrix 𝔟 𝔟 ℝ),
            Measure.prod_apply_symm hS'.measurableSet]
          rfl
        rw [hvol, lintegral_const_mul C₁ (f := fun τ ↦ volume {t | (t, τ) ∈ S'})
          (measurable_measure_prodMk_right hS'.measurableSet)]
        simp only [K, mul_assoc]

/-! ### The frame `P = (E | F)` and the change of variables `Y = (Z₁ | Z₂) Pᴴ` -/

omit [Fintype ι] in
theorem hermOfReal_skewCoords {X : Matrix ι ι ℂ} (hX : Xᴴ = X) :
    hermOfReal (skewCoords (I • X)) = X := by
  have h_skew : (I • X)ᴴ = -(I • X) := by simp [conjTranspose_smul, hX]
  simp [hermOfReal, skewOfReal_skewCoords h_skew, smul_smul]

instance instIsHermitianInvolutionNegOne : IsHermitianInvolution (-1 : Matrix 𝔞 𝔞 ℂ) where
  isHermitian := isHermitian_one.neg
  mul_self := by simp

omit [IsHermitianInvolution J] in
/-- The columns of `E` and `F` form a unitary matrix. -/
theorem conjTranspose_joinCols_mul_self {E : Matrix ι 𝔞 ℂ} {F : Matrix ι 𝔟 ℂ}
    (hEF : IsSplitFrame J E F) (e : 𝔞 ⊕ 𝔟 ≃ ι) :
    (joinCols e (E, F))ᴴ * joinCols e (E, F) = 1 := by
  have hFE : Fᴴ * E = 0 := by simpa using congrArg conjTranspose hEF.EF
  ext k l
  obtain ⟨x, rfl⟩ := e.surjective k
  obtain ⟨y, rfl⟩ := e.surjective l
  rcases x with a | b <;> rcases y with a' | b'
  · simpa [joinCols, Matrix.mul_apply, Matrix.one_apply] using congrFun₂ hEF.EE a a'
  · simpa [joinCols, Matrix.mul_apply, Matrix.one_apply] using congrFun₂ hEF.EF a b'
  · simpa [joinCols, Matrix.mul_apply, Matrix.one_apply] using congrFun₂ hFE b a'
  · simpa [joinCols, Matrix.mul_apply, Matrix.one_apply] using congrFun₂ hEF.FF b b'

omit [Fintype 𝔞] [Fintype 𝔟] in
/-- The blocks of the Gram matrix of `(Z₁ | Z₂)`. -/
theorem hermBlocks_gramCoords (e : 𝔞 ⊕ 𝔟 ≃ ι)
    {φ : Matrix ι ι ℝ ≃ₜ Matrix 𝔞 𝔞 ℝ × Matrix 𝔞 𝔟 ℂ × Matrix 𝔟 𝔟 ℝ}
    (φ_apply : ∀ t : Matrix ι ι ℝ, φ t = (t.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl),
      (hermOfReal t).submatrix (e ∘ Sum.inl) (e ∘ Sum.inr),
      t.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)))
    (Z₁ : Matrix ι 𝔞 ℂ) (Z₂ : Matrix ι 𝔟 ℂ) :
    φ (gramCoords J (joinCols e (Z₁, Z₂))) =
      (gramCoords J Z₁, Z₁ᴴ * J * Z₂, gramCoords J Z₂) := by
  rw [φ_apply, hermOfReal_gramCoords IsHermitianInvolution.isHermitian]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [joinCols, gramCoords, skewCoords, Matrix.mul_apply, ← ext_iff]
  · simp [joinCols, Matrix.mul_apply, ← ext_iff]
  · simp [joinCols, gramCoords, skewCoords, Matrix.mul_apply, ← ext_iff]

/-! ### Theorem 4.1, before choosing the parameters -/

/-- **Theorem 4.1 (core).** For a split frame `(E, F)` of `J`, parameters `0 < θ < 1`,
`0 < η < 1`, and `R`, the Haar measure of `{g : ‖g E‖ < R}` satisfies
`c_N μ ≤ c_p θ^{-p} · (1+η)^{2Nq} (1+η)^{2q²} θ^{-q} c_q vol{‖Z‖ < R/(1-η)} / vol{‖h - 1‖ ≤ η}`,
where `c_m = volU m / 2 ^ m`. -/
theorem haar_norm_mul_lt_le [Nonempty 𝔞] {E : Matrix ι 𝔞 ℂ} {F : Matrix ι 𝔟 ℂ}
    (hEF : IsSplitFrame J E F) {θ η : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hη : 0 < η) (hη1 : η < 1)
    (R : ℝ) :
    ENNReal.ofReal (volU (card ι) / 2 ^ card ι) *
        volume {g : U J | ‖(g : Matrix ι ι ℂ) * E‖ < R} ≤
      ENNReal.ofReal (volU (card 𝔟) / 2 ^ card 𝔟) * (ENNReal.ofReal (θ ^ card 𝔟))⁻¹ *
        (ENNReal.ofReal ((1 + η) ^ (2 * card ι * card 𝔞) *
            ((1 + η) ^ (2 * card 𝔞 ^ 2) / θ ^ card 𝔞)) *
          ENNReal.ofReal (volU (card 𝔞) / 2 ^ card 𝔞) *
          volume {Z : Matrix ι 𝔞 ℂ | ‖Z‖ < R / (1 - η)} /
          volume {h : Matrix 𝔞 𝔞 ℂ | ‖h - 1‖ ≤ η}) := by
  have hJ : J.IsHermitian := IsHermitianInvolution.isHermitian
  let e : 𝔞 ⊕ 𝔟 ≃ ι := Fintype.equivOfCardEq (by simp [hEF.card])
  set P := joinCols e (E, F) with hPdef
  have hP : Pᴴ * P = 1 := conjTranspose_joinCols_mul_self hEF e
  have hP' : P * Pᴴ = 1 := mul_eq_one_comm.1 hP
  have hPnorm : ‖Pᴴ.det‖ₑ = 1 := by
    have h := congrArg det hP
    rw [det_mul, det_one] at h
    have h2 : ‖Pᴴ.det‖ * ‖P.det‖ = 1 := by rw [← norm_mul, h, norm_one]
    have h3 : ‖Pᴴ.det‖ = ‖P.det‖ := by rw [det_conjTranspose, norm_star]
    rw [h3] at h2
    have h4 : ‖P.det‖ = 1 := by nlinarith [norm_nonneg P.det]
    rw [← ofReal_norm, h3, h4, ENNReal.ofReal_one]
  have hPdet : Pᴴ.det ≠ 0 := by
    intro h0; rw [h0, eNorm_zero] at hPnorm; exact zero_ne_one hPnorm
  -- The densities and the section for `J = -1`.
  obtain ⟨Wq, hWq_open, hWq_one, hWq⟩ := exists_hasGramDensity (n := 𝔞)
  obtain ⟨Wp, hWp_open, hWp_one, hWp⟩ := exists_hasGramDensity (n := 𝔟)
  obtain ⟨V, σ, hσ, hV, hσ1⟩ := exists_isGramSection (-1 : Matrix 𝔞 𝔞 ℂ)
  set b₁ := gramCoords (-1 : Matrix 𝔞 𝔞 ℂ) (1 : Matrix 𝔞 𝔞 ℂ)
  set U₁ := V ∩ (fun t ↦ (‖(σ t).det‖ ^ 2, -t)) ⁻¹' (Set.Ioi θ ×ˢ Wq)
  have hU₁_open : IsOpen U₁ := by
    refine ContinuousOn.isOpen_inter_preimage (fun t ht ↦ ?_) hσ.isOpen
      (isOpen_Ioi.prod hWq_open)
    have hc : ContinuousAt σ t := (hσ.differentiableAt ht).continuousAt
    exact ((((continuous_id.matrix_det.norm.pow 2).continuousAt).comp hc).prodMk
      continuous_neg.continuousAt).continuousWithinAt
  have hb₁ : b₁ ∈ U₁ := by
    refine ⟨hV, ?_, ?_⟩
    · simp [hσ1, hθ1]
    · simpa [b₁, gramCoords, smul_neg] using hWq_one
  have hσU : ∀ t ∈ U₁, (σ t)ᴴ * σ t = -hermOfReal t := by
    intro t ht
    have h := hermOfReal_gramCoords (J := (-1 : Matrix 𝔞 𝔞 ℂ)) isHermitian_one.neg (σ t)
    rw [hσ.gramCoords_eq ht.1] at h
    rw [h]; simp
  have hdetU : ∀ t ∈ U₁, θ ≤ ‖(σ t).det‖ ^ 2 := fun t ht ↦ (show θ < _ from ht.2.1).le
  have hnegU : ∀ t ∈ U₁, -t ∈ Wq := fun t ht ↦ ht.2.2
  -- The slab bound in the form needed.
  set A := {h : Matrix 𝔞 𝔞 ℂ | ‖h - 1‖ ≤ η}
  set ball := {Z : Matrix ι 𝔞 ℂ | ‖Z‖ < R / (1 - η)}
  set X : ℝ≥0∞ := ENNReal.ofReal ((1 + η) ^ (2 * card ι * card 𝔞) *
    ((1 + η) ^ (2 * card 𝔞 ^ 2) / θ ^ card 𝔞)) * ENNReal.ofReal (volU (card 𝔞) / 2 ^ card 𝔞)
  set C₁ := X * volume ball / volume A
  have hA0 : volume A ≠ 0 := by
    refine (lt_of_lt_of_le ?_ (volume_ball_one_ge hη.le)).ne'
    have hq : (0 : ℝ) < card 𝔞 := by exact_mod_cast card_pos
    simp only [ENNReal.ofReal_pos]; positivity
  have hAtop : volume A ≠ ⊤ := volume_ball_one_ne_top hη.le
  have hslab : ∀ S : Set (Matrix 𝔞 𝔞 ℝ), IsOpen S → S ⊆ U₁ →
      volume {Z : Matrix ι 𝔞 ℂ | ‖Z‖ < R ∧ gramCoords J Z ∈ S} ≤ C₁ * volume S := by
    intro S hS hSU
    have h := slab_le (J := J) hWq hθ hσU hdetU hnegU hη hη1 R hS hSU
    rw [← ENNReal.mul_div_right_comm, ENNReal.le_div_iff_mul_le (Or.inl hA0) (Or.inl hAtop)]
    calc _ = volume A * volume {Z : Matrix ι 𝔞 ℂ | ‖Z‖ < R ∧ gramCoords J Z ∈ S} := mul_comm _ _
      _ ≤ _ := h
      _ = _ := by simp only [X, ball]; ring
  -- The congruence by `P` and the block coordinates.
  let κ : Matrix ι ι ℝ → Matrix ι ι ℝ := fun t ↦ skewCoords (I • (P * hermOfReal t * Pᴴ))
  let κinv : Matrix ι ι ℝ → Matrix ι ι ℝ := fun s ↦ skewCoords (I • (Pᴴ * hermOfReal s * P))
  have hκ_cont : Continuous κ := skewCoords.continuous_of_finiteDimensional.comp (by fun_prop)
  have hκinv_cont : Continuous κinv :=
    skewCoords.continuous_of_finiteDimensional.comp (by fun_prop)
  have hκκ (t : Matrix ι ι ℝ) : κinv (κ t) = t := by
    have hh : (P * hermOfReal t * Pᴴ)ᴴ = P * hermOfReal t * Pᴴ := by
      simp [conjTranspose_mul, Matrix.mul_assoc]
    simp only [κinv, κ, hermOfReal_skewCoords hh]
    rw [show Pᴴ * (P * hermOfReal t * Pᴴ) * P = (Pᴴ * P) * hermOfReal t * (Pᴴ * P) by
      simp only [Matrix.mul_assoc], hP, Matrix.one_mul, Matrix.mul_one,
      skewCoords_I_smul_hermOfReal]
  have hgramY (Zj : Matrix ι ι ℂ) : gramCoords J (Zj * Pᴴ) = κ (gramCoords J Zj) := by
    have h1 : κ (gramCoords J Zj) = skewCoords (I • (P * (Zjᴴ * J * Zj) * Pᴴ)) := by
      simp only [κ, hermOfReal_gramCoords hJ]
    rw [h1, gramCoords]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hPE : Pᴴ * E = (1 : Matrix ι ι ℂ).submatrix id (e ∘ Sum.inl) := by
    have h1 : (joinCols e).symm (Pᴴ * P) = (Pᴴ * E, Pᴴ * F) := by
      rw [hPdef, mul_joinCols, LinearEquiv.symm_apply_apply]
    rw [hP] at h1
    exact (congrArg Prod.fst h1).symm
  have hYE (Z₁ : Matrix ι 𝔞 ℂ) (Z₂ : Matrix ι 𝔟 ℂ) : joinCols e (Z₁, Z₂) * Pᴴ * E = Z₁ := by
    rw [Matrix.mul_assoc, hPE]
    ext i a
    simp [joinCols, Matrix.mul_apply, Matrix.one_apply]
  obtain ⟨φ, φ_vol, φ_apply⟩ := exists_measurePreserving_hermBlocks (n := ι) e
  have hφ := hermBlocks_gramCoords (J := J) e φ_apply
  set Ublock : Set (Matrix 𝔞 𝔞 ℝ × Matrix 𝔞 𝔟 ℂ × Matrix 𝔟 𝔟 ℝ) :=
    Prod.fst ⁻¹' U₁ ∩ {x | x.2.2 + gramCoords 1 (((σ x.1)⁻¹)ᴴ * x.2.1) ∈ Wp}
  have hbase : φ (κinv (gramCoords J 1)) = (b₁, 0, gramCoords 1 (1 : Matrix 𝔟 𝔟 ℂ)) := by
    have h1 : κinv (gramCoords J 1) = gramCoords J P := by
      simp only [κinv, hermOfReal_gramCoords hJ, conjTranspose_one, Matrix.one_mul,
        Matrix.mul_one]
      rfl
    rw [h1, hPdef, hφ]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [b₁, gramCoords, hEF.JE]
    · exact hEF.JEF
    · simp [gramCoords, hEF.JF]
  have hUblock : Ublock ∈ 𝓝 (b₁, (0 : Matrix 𝔞 𝔟 ℂ), gramCoords 1 (1 : Matrix 𝔟 𝔟 ℂ)) := by
    refine Filter.inter_mem ((hU₁_open.preimage continuous_fst).mem_nhds
      (show (b₁, (0 : Matrix 𝔞 𝔟 ℂ), gramCoords 1 (1 : Matrix 𝔟 𝔟 ℂ)) ∈ Prod.fst ⁻¹' U₁
        from hb₁)) ?_
    have hσc : ContinuousAt σ b₁ := (hσ.differentiableAt hV).continuousAt
    have hinv : ContinuousAt (fun x : Matrix 𝔞 𝔞 ℝ × Matrix 𝔞 𝔟 ℂ × Matrix 𝔟 𝔟 ℝ ↦ (σ x.1)⁻¹)
        (b₁, (0 : Matrix 𝔞 𝔟 ℂ), gramCoords 1 (1 : Matrix 𝔟 𝔟 ℂ)) :=
      (ContinuousAt.comp (f := Prod.fst) hσc continuousAt_fst).matrix_inv (by simp [hσ1])
    have hΦ : Continuous fun q : Matrix 𝔞 𝔞 ℂ × (Matrix 𝔞 𝔞 ℝ × Matrix 𝔞 𝔟 ℂ × Matrix 𝔟 𝔟 ℝ) ↦
        q.2.2.2 + gramCoords 1 (q.1ᴴ * q.2.2.1) := by fun_prop
    have hg := hΦ.continuousAt.comp (hinv.prodMk continuousAt_id)
    refine hg.preimage_mem_nhds (hWp_open.mem_nhds ?_)
    simpa [hσ1, gramCoords] using hWp_one
  have hN₀ : (fun s ↦ φ (κinv s)) ⁻¹' Ublock ∈ 𝓝 (gramCoords J (1 : Matrix ι ι ℂ)) := by
    refine (φ.continuous.comp hκinv_cont).continuousAt.preimage_mem_nhds ?_
    simp only [Function.comp_apply]
    rw [hbase]; exact hUblock
  -- Test the fibre bound of `leGramFiber_haar` against the indicator of `‖Y E‖ < R`.
  set K : Matrix ι ι ℂ → ℝ≥0∞ := {Y : Matrix ι ι ℂ | ‖Y * E‖ < R}.indicator 1
  have hKopen : IsOpen {Y : Matrix ι ι ℂ | ‖Y * E‖ < R} :=
    isOpen_lt (continuous_norm.comp (continuous_id.matrix_mul continuous_const)) continuous_const
  have hK : LowerSemicontinuous K := hKopen.lowerSemicontinuous_indicator zero_le_one
  have hfib := TauCeti.IsLeFiberMeasure.lintegral_le (leGramFiber_haar (J := J)) hK
    (C := ENNReal.ofReal (volU (card 𝔟) / 2 ^ card 𝔟) * (ENNReal.ofReal (θ ^ card 𝔟))⁻¹ * C₁) ?_
  · rw [lintegral_map (measurable_one.indicator hKopen.measurableSet) (by fun_prop),
      lintegral_smul_measure] at hfib
    have hset : MeasurableSet {g : U J | ‖(g : Matrix ι ι ℂ) * E‖ < R} :=
      measurableSet_lt (by fun_prop) measurable_const
    have h_eq : ∫⁻ g : U J, K (g.val.val * 1) = volume {g : U J | ‖(g : Matrix ι ι ℂ) * E‖ < R} := by
      rw [← lintegral_indicator_one hset]
      refine lintegral_congr fun g ↦ ?_
      simp [K, Set.indicator]
    rw [h_eq] at hfib
    simpa only [smul_eq_mul, mul_assoc] using hfib
  filter_upwards [eventually_smallSets_subset.2 hN₀] with S hSN hS_open
  have hSmeas : MeasurableSet (gramCoords J ⁻¹' S) :=
    (hS_open.preimage (continuous_gramCoords J)).measurableSet
  let f : Matrix ι ι ℂ → ℝ≥0∞ := (gramCoords J ⁻¹' S).indicator K
  have hf : Measurable f := (measurable_one.indicator hKopen.measurableSet).indicator hSmeas
  rw [← lintegral_indicator hSmeas]
  -- Substitute `Y = (Z₁ | Z₂) Pᴴ`.
  have hjac := lintegral_eq_det_mul_comp_mul_mul (P := (1 : Matrix ι ι ℂ)) (Q := Pᴴ) (K := f) (by simp)
    hPdet
  simp only [det_one, eNorm_one, one_pow, one_mul, hPnorm] at hjac
  rw [hjac]
  have hf' : Measurable fun Y : Matrix ι ι ℂ ↦ f (Y * Pᴴ) :=
    hf.comp (continuous_id.matrix_mul continuous_const).measurable
  have hf'' : Measurable fun a : Matrix ι 𝔞 ℂ × Matrix ι 𝔟 ℂ ↦ f (joinCols e a * Pᴴ) :=
    hf'.comp (continuous_joinCols e).measurable
  rw [← (measurePreserving_joinCols (ι := ι) e).lintegral_comp hf', volume_eq_prod]
  rw [lintegral_prod (fun a : Matrix ι 𝔞 ℂ × Matrix ι 𝔟 ℂ ↦ f (joinCols e a * Pᴴ))
    hf''.aemeasurable]
  set S' : Set (Matrix 𝔞 𝔞 ℝ × Matrix 𝔞 𝔟 ℂ × Matrix 𝔟 𝔟 ℝ) := {x | κ (φ.symm x) ∈ S}
  have hS'open : IsOpen S' := hS_open.preimage (hκ_cont.comp φ.symm.continuous)
  have hpt (Z₁ : Matrix ι 𝔞 ℂ) (Z₂ : Matrix ι 𝔟 ℂ) :
      f (joinCols e (Z₁, Z₂) * Pᴴ) = {Z : Matrix ι 𝔞 ℂ | ‖Z‖ < R}.indicator 1 Z₁ *
        S'.indicator 1 (gramCoords J Z₁, Z₁ᴴ * J * Z₂, gramCoords J Z₂) := by
    have h1 : (gramCoords J Z₁, Z₁ᴴ * J * Z₂, gramCoords J Z₂) ∈ S' ↔
        gramCoords J (joinCols e (Z₁, Z₂) * Pᴴ) ∈ S := by
      rw [← hφ, hgramY]; simp [S']
    have h2 : ‖joinCols e (Z₁, Z₂) * Pᴴ * E‖ = ‖Z₁‖ := by rw [hYE]
    by_cases ha : ‖Z₁‖ < R <;> by_cases hb : gramCoords J (joinCols e (Z₁, Z₂) * Pᴴ) ∈ S <;>
      simp [f, K, Set.indicator, ha, hb, h1, h2]
  simp only [hpt]
  have hS'U : ∀ x ∈ S', x.1 ∈ U₁ ∧ x.2.2 + gramCoords 1 (((σ x.1)⁻¹)ᴴ * x.2.1) ∈ Wp := by
    intro x hx
    have h := hSN hx
    simp only [Set.mem_preimage, hκκ, Homeomorph.apply_symm_apply] at h
    exact ⟨h.1, h.2⟩
  refine (lintegral_slices_le hEF hWp hθ hσU hdetU hslab hS'open hS'U).trans (le_of_eq ?_)
  have hκS : MeasurableSet (κ ⁻¹' S) := (hS_open.preimage hκ_cont).measurableSet
  have hvol : volume S' = volume S := by
    have h1 : volume S' = volume (κ ⁻¹' S) :=
      (φ_vol.symm φ.toMeasurableEquiv).measure_preimage hκS.nullMeasurableSet
    have h2 := lintegral_eq_det_mul_comp_congruence (C := Pᴴ)
      (G := fun M : Matrix ι ι ℂ ↦ S.indicator (1 : Matrix ι ι ℝ → ℝ≥0∞) (skewCoords (I • M)))
      hPdet
    simp only [skewCoords_I_smul_hermOfReal, conjTranspose_conjTranspose, hPnorm, one_pow,
      one_mul] at h2
    rw [lintegral_indicator_one hS_open.measurableSet] at h2
    rw [h1, h2, ← lintegral_indicator_one hκS]
    rfl
  rw [hvol]

/-! ### The constant: Corollary 4.2 -/

section Constant

open Real Finset

/-- The volumes of the unitary groups: `c_p c_q / c_N = ∏_{j<q} (p+j)!/(j! N!) · π^{q²} /
(π^N/N!)^q`, where `c_m = volU m / 2 ^ m` and `N = p + q`. -/
theorem volU_ratio (p q : ℕ) :
    volU p / 2 ^ p * (volU q / 2 ^ q) / (volU (p + q) / 2 ^ (p + q)) =
      (∏ j ∈ range q, ((p + j).factorial : ℝ) / (j.factorial * (p + q).factorial)) *
        π ^ (q ^ 2) / (π ^ (p + q) / (p + q).factorial) ^ q := by
  have h1 : volU (p + q) = volU p * ∏ j ∈ range q, sphereDensity (p + j + 1) 1 := by
    rw [volU, volU, Finset.prod_range_add]
  have hterm (j : ℕ) : sphereDensity (j + 1) 1 = sphereDensity (p + j + 1) 1 *
      (((p + j).factorial : ℝ) / (j.factorial * (p + q).factorial)) * π ^ q /
        (π ^ (p + q) / (p + q).factorial) := by
    simp only [sphereDensity, Nat.add_sub_cancel, one_pow, mul_one]
    field_simp
    ring
  have h2 : volU q = (∏ j ∈ range q, sphereDensity (p + j + 1) 1) *
      (∏ j ∈ range q, ((p + j).factorial : ℝ) / (j.factorial * (p + q).factorial)) *
        π ^ (q ^ 2) / (π ^ (p + q) / (p + q).factorial) ^ q := by
    rw [volU, Finset.prod_congr rfl fun j _ ↦ hterm j, Finset.prod_div_distrib,
      Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_range, sq, pow_mul]
  have hp : 0 < volU p := volU_pos p
  have hs : 0 < ∏ j ∈ range q, sphereDensity (p + j + 1) 1 :=
    Finset.prod_pos fun j _ ↦ by simp only [sphereDensity]; positivity
  rw [h1, h2]
  generalize (∏ j ∈ range q, ((p + j).factorial : ℝ) / (j.factorial * (p + q).factorial)) = PP
  generalize (∏ j ∈ range q, sphereDensity (p + j + 1) 1) = SS at hs ⊢
  field_simp
  ring

theorem prod_factorial_le (p q : ℕ) :
    ∏ j ∈ range q, ((p + j).factorial : ℝ) / (j.factorial * (p + q).factorial) ≤
      ((p + q : ℝ)⁻¹) ^ q := by
  refine (Finset.prod_le_prod₀ (g := fun _ ↦ ((p + q : ℝ)⁻¹)) (fun _ _ ↦ by positivity)
    fun j hj ↦ ?_).trans_eq (by simp)
  rw [Finset.mem_range] at hj
  have hN : 0 < p + q := by lia
  have hnat : (p + j).factorial * (p + q) ≤ j.factorial * (p + q).factorial := by
    calc (p + j).factorial * (p + q) ≤ (p + q - 1).factorial * (p + q) :=
          Nat.mul_le_mul_right _ (Nat.factorial_le (by lia))
      _ = (p + q).factorial := by rw [mul_comm, Nat.mul_factorial_pred hN.ne']
      _ ≤ j.factorial * (p + q).factorial := Nat.le_mul_of_pos_left _ (Nat.factorial_pos j)
  have hcast : ((p + j).factorial : ℝ) * (p + q) ≤ j.factorial * (p + q).factorial := by
    exact_mod_cast hnat
  have hN' : (0 : ℝ) < p + q := by exact_mod_cast hN
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hN']
  linarith

/-- `(1 - x)⁻¹ ≤ Real.exp (x + 2 x²)` for `0 ≤ x ≤ 1/2`. -/
theorem inv_one_sub_le_exp {x : ℝ} (_hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    (1 - x)⁻¹ ≤ Real.exp (x + 2 * x ^ 2) := by
  have h1 : (1 - x)⁻¹ ≤ 1 + (x + 2 * x ^ 2) := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith [mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ 1 - 2 * x)]
  exact h1.trans (by linarith [Real.add_one_le_exp (x + 2 * x ^ 2)])

theorem pow_le_exp_mul {a x : ℝ} (ha : 0 ≤ a) (hax : a ≤ Real.exp x) (n : ℕ) :
    a ^ n ≤ Real.exp (n * x) := by
  rw [Real.exp_natCast_mul]; exact pow_le_pow_left₀ ha hax n

/-- The factors coming from `η = 1/(2N)`, `θ = 1 - η/2`, `R' = R (1 + η/(4q))`: their product is
at most `e^{4q} ≤ N^q` for `N ≥ 55`. -/
theorem xi_le {N q : ℕ} (hq : 1 ≤ q) (hqN : q ≤ N) (hN : 55 ≤ N) :
    ((1 - 1 / (2 * N : ℝ) / 2) ^ N)⁻¹ * ((1 + 1 / (2 * N : ℝ)) ^ (2 * N * q) *
        (1 + 1 / (2 * N : ℝ)) ^ (2 * q ^ 2)) * ((1 - 1 / (2 * N : ℝ)) ^ (2 * N * q))⁻¹ *
      (1 + 1 / (2 * N : ℝ) / (4 * q)) ^ (2 * N * q) ≤ (N : ℝ) ^ q := by
  have hN0 : (55 : ℝ) ≤ N := by exact_mod_cast hN
  have hq0 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqN0 : (q : ℝ) ≤ N := by exact_mod_cast hqN
  set η : ℝ := 1 / (2 * N)
  have hη0 : 0 < η := by positivity
  have hηN : η * N = 1 / 2 := by simp only [η]; field_simp
  have hη : η ≤ 1 / 110 := by
    simp only [η]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have e1 : (1 + η) ^ (2 * N * q) ≤ Real.exp q := by
    refine (pow_le_exp_mul (x := η) (by positivity) (by linarith [Real.add_one_le_exp η]) _).trans_eq ?_
    congr 1; push_cast; nlinarith
  have e2 : (1 + η) ^ (2 * q ^ 2) ≤ Real.exp q := by
    refine (pow_le_exp_mul (x := η) (by positivity) (by linarith [Real.add_one_le_exp η]) _).trans ?_
    refine Real.exp_le_exp.2 ?_
    push_cast
    have : (2 * q ^ 2 : ℝ) * η = q * (q / N) := by simp only [η]; field_simp
    rw [this]
    nlinarith [div_le_one_of_le₀ hqN0 (by positivity : (0 : ℝ) ≤ N)]
  have e3 : ((1 - η) ^ (2 * N * q))⁻¹ ≤ Real.exp (q + q / N) := by
    rw [← inv_pow]
    refine (pow_le_exp_mul (inv_nonneg.2 (by linarith)) (inv_one_sub_le_exp hη0.le (by linarith)) _).trans_eq ?_
    congr 1; simp only [η]; push_cast; field_simp
  have e4 : ((1 - η / 2) ^ N)⁻¹ ≤ Real.exp (1 / 4 + 1 / (8 * N)) := by
    rw [← inv_pow]
    refine (pow_le_exp_mul (inv_nonneg.2 (by linarith)) (inv_one_sub_le_exp (by positivity)
      (by linarith)) _).trans_eq ?_
    congr 1; simp only [η]; field_simp; ring
  have e5 : (1 + η / (4 * q)) ^ (2 * N * q) ≤ Real.exp (1 / 4) := by
    refine (pow_le_exp_mul (x := η / (4 * q)) (by positivity)
      (by linarith [Real.add_one_le_exp (η / (4 * q))]) _).trans_eq
      ?_
    congr 1; simp only [η]; push_cast; field_simp
  have hsum : (1 / 4 + 1 / (8 * N) : ℝ) + (q + q) + (q + q / N) + 1 / 4 ≤ 4 * q := by
    have h1 : (q : ℝ) / N ≤ q / 55 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hN0
    have h2 : (1 : ℝ) / (8 * N) ≤ 1 / 440 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hexp4 : Real.exp 4 ≤ 55 := by
    have h := Real.exp_one_lt_d9
    have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [this]
    nlinarith [Real.exp_pos 1, pow_le_pow_left₀ (Real.exp_pos 1).le h.le 4]
  calc ((1 - η / 2) ^ N)⁻¹ * ((1 + η) ^ (2 * N * q) * (1 + η) ^ (2 * q ^ 2)) *
        ((1 - η) ^ (2 * N * q))⁻¹ * (1 + η / (4 * q)) ^ (2 * N * q)
      ≤ Real.exp (1 / 4 + 1 / (8 * N)) * (Real.exp q * Real.exp q) * Real.exp (q + q / N) * Real.exp (1 / 4) := by
        gcongr
        exact inv_nonneg.2 (pow_nonneg (by linarith) _)
    _ = Real.exp ((1 / 4 + 1 / (8 * N)) + (q + q) + (q + q / N) + 1 / 4) := by
        simp only [Real.exp_add]
    _ ≤ Real.exp (4 * q) := Real.exp_le_exp.2 hsum
    _ = Real.exp 4 ^ q := by rw [← Real.exp_natCast_mul]; ring_nf
    _ ≤ 55 ^ q := pow_le_pow_left₀ (Real.exp_pos _).le hexp4 q
    _ ≤ (N : ℝ) ^ q := pow_le_pow_left₀ (by norm_num) hN0 q

/-- The real inequality behind Corollary 4.2, for `N = p + q ≥ 55`, `q ≥ 1`, `η = 1/(2N)`,
`θ = 1 - η/2`, `λ = 1 + η/(4q)` and `R' = R λ`. -/
theorem const_le (p q : ℕ) (hq : 1 ≤ q) (hN : 55 ≤ p + q) {R η θ l R' : ℝ} (hR : 0 < R)
    (hη : η = 1 / (2 * (p + q : ℕ))) (hθ : θ = 1 - η / 2) (hl : l = 1 + η / (4 * q))
    (hR' : R' = R * l) :
    volU p / 2 ^ p * (θ ^ p)⁻¹ *
        ((1 + η) ^ (2 * (p + q) * q) * ((1 + η) ^ (2 * q ^ 2) / θ ^ q) * (volU q / 2 ^ q) *
          (((R' / (1 - η)) ^ 2) ^ (p + q) * (Real.pi ^ (p + q) / (p + q).factorial)) ^ q /
          (Real.pi * (η / q) ^ 2) ^ (q ^ 2)) / (volU (p + q) / 2 ^ (p + q)) ≤
      (2 * q * (p + q : ℕ) : ℝ) ^ (2 * q ^ 2) * R ^ (2 * (p + q) * q) := by
  set N : ℕ := p + q with hNdef
  have hN0 : (55 : ℝ) ≤ N := by exact_mod_cast hN
  have hq0 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hηpos : 0 < η := by rw [hη]; positivity
  have hη1 : η < 1 := by
    rw [hη, div_lt_one (by positivity)]; linarith
  have hθpos : 0 < θ := by rw [hθ]; linarith
  have hlpos : 0 < l := by rw [hl]; positivity
  have hπ : 0 < Real.pi := Real.pi_pos
  have hratio := volU_ratio p q
  set PP := ∏ j ∈ range q, ((p + j).factorial : ℝ) / (j.factorial * (p + q).factorial)
  set M : ℝ := Real.pi ^ N / N.factorial
  have hM : 0 < M := by positivity
  set Ξ : ℝ := (θ ^ N)⁻¹ * ((1 + η) ^ (2 * N * q) * (1 + η) ^ (2 * q ^ 2)) *
    ((1 - η) ^ (2 * N * q))⁻¹ * l ^ (2 * N * q)
  have hΞ : Ξ ≤ (N : ℝ) ^ q := by
    have h := xi_le (N := N) (q := q) hq (by lia) hN
    rw [← hη, ← hθ, ← hl] at h
    exact h
  have hΞ0 : 0 ≤ Ξ := by
    have : 0 < 1 - η := by linarith
    simp only [Ξ]; positivity
  have hPP : PP ≤ ((N : ℝ)⁻¹) ^ q := (prod_factorial_le p q).trans_eq (by simp [hNdef])
  have hqη : (q : ℝ) / η = 2 * q * N := by rw [hη]; field_simp
  -- The identity.
  have hid : volU p / 2 ^ p * (θ ^ p)⁻¹ *
        ((1 + η) ^ (2 * N * q) * ((1 + η) ^ (2 * q ^ 2) / θ ^ q) * (volU q / 2 ^ q) *
          (((R' / (1 - η)) ^ 2) ^ N * M) ^ q / (Real.pi * (η / q) ^ 2) ^ (q ^ 2)) /
          (volU N / 2 ^ N) =
      (volU p / 2 ^ p * (volU q / 2 ^ q) / (volU N / 2 ^ N)) * M ^ q / Real.pi ^ (q ^ 2) *
        Ξ * ((q : ℝ) / η) ^ (2 * q ^ 2) * R ^ (2 * N * q) := by
    have h1 : 1 - η ≠ 0 := by linarith
    have hθ' : θ = 1 - η / 2 := hθ
    simp only [Ξ, hR']
    have hvN : volU N ≠ 0 := (volU_pos N).ne'
    have hvp : volU p ≠ 0 := (volU_pos p).ne'
    have hvq : volU q ≠ 0 := (volU_pos q).ne'
    have hqne : (q : ℝ) ≠ 0 := by positivity
    have hηne : η ≠ 0 := hηpos.ne'
    rw [show θ ^ N = θ ^ p * θ ^ q by rw [hNdef, pow_add],
      show ((R * l / (1 - η)) ^ 2) ^ N = (R * l) ^ (2 * N) / (1 - η) ^ (2 * N) by
        rw [div_pow, div_pow, ← pow_mul, ← pow_mul],
      show (Real.pi * (η / q) ^ 2) ^ (q ^ 2) = Real.pi ^ (q ^ 2) * (η ^ (2 * q ^ 2) /
        (q : ℝ) ^ (2 * q ^ 2)) by rw [mul_pow, ← pow_mul, div_pow],
      div_pow (q : ℝ) η,
      show ((1 - η) ^ (2 * N * q))⁻¹ = (((1 - η) ^ (2 * N)) ^ q)⁻¹ by rw [← pow_mul]]
    rw [← inv_pow ((1 - η) ^ (2 * N)) q, div_eq_mul_inv ((R * l) ^ (2 * N))]
    generalize ((1 - η) ^ (2 * N))⁻¹ = D
    field_simp
    ring
  have hN' : N = p + q := rfl
  rw [hN'] at hid
  calc _ = (volU p / 2 ^ p * (volU q / 2 ^ q) / (volU (p + q) / 2 ^ (p + q))) * M ^ q /
          Real.pi ^ (q ^ 2) * Ξ * ((q : ℝ) / η) ^ (2 * q ^ 2) * R ^ (2 * N * q) := by
        rw [← hid]
    _ = PP * Ξ * ((q : ℝ) / η) ^ (2 * q ^ 2) * R ^ (2 * N * q) := by
        rw [hratio]; field_simp
    _ ≤ ((N : ℝ)⁻¹) ^ q * (N : ℝ) ^ q * ((q : ℝ) / η) ^ (2 * q ^ 2) * R ^ (2 * N * q) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
          (by positivity)
        exact mul_le_mul hPP hΞ hΞ0 (by positivity)
    _ = _ := by
        rw [hqη, ← mul_pow, inv_mul_cancel₀ (by positivity), one_pow, one_mul]


end Constant

omit [DecidableEq ι] in
theorem norm_one_le : ‖(1 : Matrix 𝔞 𝔞 ℂ)‖ ≤ 1 := by
  rw [← diagonal_one, l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ by simp

omit [DecidableEq ι] in
theorem norm_le_one_of_conjTranspose_mul_self {E : Matrix ι 𝔞 ℂ} (h : Eᴴ * E = 1) : ‖E‖ ≤ 1 := by
  have h1 := l2_opNorm_conjTranspose_mul_self E
  rw [h] at h1
  nlinarith [norm_one_le (𝔞 := 𝔞), norm_nonneg E]

/-- **The Gram-fibre ball bound** (Theorem 4.1 with Corollary 4.2 of
the paper argument). Let `J` be a hermitian involution of size `N ≥ 55` with a split frame
`(E, F)`: `E` has `q ≥ 1` orthonormal columns with `Eᴴ J E = -1`, and `F` completes it to an
orthonormal basis with `Fᴴ J F = 1`, `Eᴴ J F = 0`, so that `U(J) ≅ U(N - q, q)`. Then the Haar
measure of `U(J)` (normalised by `U(N)` of mass one) of the operator-norm ball of radius `R` is at
most `(2 q N) ^ (2 q²) R ^ (2 N q)`. -/
theorem volume_norm_le_le [Nonempty 𝔞] {E : Matrix ι 𝔞 ℂ} {F : Matrix ι 𝔟 ℂ}
    (hEF : IsSplitFrame J E F) (hN : 55 ≤ card ι) (R : ℝ) :
    volume {g : U J | ‖(g : Matrix ι ι ℂ)‖ ≤ R} ≤
      ENNReal.ofReal ((2 * card 𝔞 * card ι : ℝ) ^ (2 * card 𝔞 ^ 2) *
        R ^ (2 * card ι * card 𝔞)) := by
  have : Nonempty ι := card_pos_iff.1 (by lia)
  rcases le_or_gt R 0 with hR | hR
  · have hempty : {g : U J | ‖(g : Matrix ι ι ℂ)‖ ≤ R} = ∅ := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      refine lt_of_le_of_lt hR (norm_pos_iff.2 fun h0 ↦ ?_)
      have hu : IsUnit (g : Matrix ι ι ℂ) := g.val.isUnit
      rw [h0] at hu
      exact not_isUnit_zero hu
    rw [hempty, measure_empty]; exact zero_le
  have hNpq : card ι = card 𝔟 + card 𝔞 := by have := hEF.card; lia
  have hq : 1 ≤ card 𝔞 := card_pos
  set η : ℝ := 1 / (2 * (card 𝔟 + card 𝔞 : ℕ)) with hηdef
  set θ : ℝ := 1 - η / 2 with hθdef
  set l : ℝ := 1 + η / (4 * card 𝔞) with hldef
  set R' : ℝ := R * l with hR'def
  have hN0 : (55 : ℝ) ≤ (card 𝔟 + card 𝔞 : ℕ) := by rw [← hNpq]; exact_mod_cast hN
  have hη : 0 < η := by rw [hηdef]; positivity
  have hη1 : η < 1 := by rw [hηdef, div_lt_one (by positivity)]; linarith
  have hθ : 0 < θ := by rw [hθdef]; linarith
  have hθ1 : θ < 1 := by rw [hθdef]; linarith
  have hl : 1 < l := by rw [hldef]; have : (0 : ℝ) < card 𝔞 := by exact_mod_cast hq
                        have : 0 < η / (4 * card 𝔞) := by positivity
                        linarith
  have hR' : 0 < R' := by rw [hR'def]; nlinarith
  -- `‖g‖ ≤ R` implies `‖g E‖ < R'`.
  have hsub : {g : U J | ‖(g : Matrix ι ι ℂ)‖ ≤ R} ⊆
      {g : U J | ‖(g : Matrix ι ι ℂ) * E‖ < R'} := by
    intro g hg
    simp only [Set.mem_ofPred_eq] at hg ⊢
    calc ‖(g : Matrix ι ι ℂ) * E‖ ≤ ‖(g : Matrix ι ι ℂ)‖ * ‖E‖ := l2_opNorm_mul _ _
      _ ≤ R * 1 := mul_le_mul hg (norm_le_one_of_conjTranspose_mul_self hEF.EE) (norm_nonneg _)
          hR.le
      _ < R' := by rw [hR'def]; nlinarith
  have hcore := haar_norm_mul_lt_le hEF hθ hθ1 hη hη1 R'
  have hball := volume_norm_lt_le (ι := ι) (𝔞 := 𝔞) (ρ := R' / (1 - η))
    (div_nonneg hR'.le (by linarith))
  have hA := volume_ball_one_ge (𝔞 := 𝔞) hη.le
  set K : ℝ := (1 + η) ^ (2 * card ι * card 𝔞) * ((1 + η) ^ (2 * card 𝔞 ^ 2) / θ ^ card 𝔞)
  set B : ℝ := ((R' / (1 - η)) ^ 2) ^ card ι * (Real.pi ^ card ι / (card ι).factorial)
  set Av : ℝ := (Real.pi * (η / card 𝔞) ^ 2) ^ (card 𝔞 ^ 2)
  have hAv : 0 < Av := by have : (0 : ℝ) < card 𝔞 := by exact_mod_cast hq
                          positivity
  set X : ℝ := volU (card 𝔟) / 2 ^ card 𝔟 * (θ ^ card 𝔟)⁻¹ *
    (K * (volU (card 𝔞) / 2 ^ card 𝔞) * B ^ card 𝔞 / Av)
  have hXe : ENNReal.ofReal (volU (card 𝔟) / 2 ^ card 𝔟) * (ENNReal.ofReal (θ ^ card 𝔟))⁻¹ *
      (ENNReal.ofReal K * ENNReal.ofReal (volU (card 𝔞) / 2 ^ card 𝔞) *
        ENNReal.ofReal B ^ card 𝔞 / ENNReal.ofReal Av) = ENNReal.ofReal X := by
    have ha : 0 ≤ volU (card 𝔟) / 2 ^ card 𝔟 := by have := volU_pos (card 𝔟); positivity
    have hc : 0 ≤ volU (card 𝔞) / 2 ^ card 𝔞 := by have := volU_pos (card 𝔞); positivity
    have hθp : 0 < θ ^ card 𝔟 := pow_pos hθ _
    have h1η : 0 ≤ 1 + η := by linarith
    have hK : 0 ≤ K := mul_nonneg (pow_nonneg h1η _)
      (div_nonneg (pow_nonneg h1η _) (pow_pos hθ _).le)
    have hB : 0 ≤ B := mul_nonneg (pow_nonneg (sq_nonneg _) _) (by positivity)
    symm
    rw [ENNReal.ofReal_mul (mul_nonneg ha (inv_nonneg.2 hθp.le)), ENNReal.ofReal_mul ha,
      ENNReal.ofReal_inv_of_pos hθp, ENNReal.ofReal_div_of_pos hAv,
      ENNReal.ofReal_mul (mul_nonneg hK hc), ENNReal.ofReal_mul hK, ENNReal.ofReal_pow hB]
  have hmain : ENNReal.ofReal (volU (card ι) / 2 ^ card ι) *
      volume {g : U J | ‖(g : Matrix ι ι ℂ) * E‖ < R'} ≤ ENNReal.ofReal X := by
    refine hcore.trans (le_of_le_of_eq ?_ hXe)
    gcongr
  have hcN : 0 < volU (card ι) / 2 ^ card ι := by have := volU_pos (card ι); positivity
  have hμ : volume {g : U J | ‖(g : Matrix ι ι ℂ) * E‖ < R'} ≤
      ENNReal.ofReal (X / (volU (card ι) / 2 ^ card ι)) := by
    rw [ENNReal.ofReal_div_of_pos hcN, ENNReal.le_div_iff_mul_le (Or.inl (by simp [hcN]))
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hmain
  refine (measure_mono hsub).trans (hμ.trans (ENNReal.ofReal_le_ofReal ?_))
  have := const_le (card 𝔟) (card 𝔞) hq (by rw [← hNpq]; exact hN) hR hηdef hθdef hldef hR'def
  simp only [X, K, B, Av]
  rw [hNpq]
  push_cast at this ⊢
  convert this using 2

/-! ### The real group `G₁ = U(J₁)` of a Bessel shape: `U(r - n, n)` -/

namespace G1

open Shape

variable (𝔰 : Shape)

/-- The number `1 / √2`. -/
def c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

@[simp] theorem c_mul_c : c * c = 2⁻¹ := by
  rw [c, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; push_cast; ring

@[simp] theorem c_sq : c ^ 2 = 2⁻¹ := by rw [sq, c_mul_c]

@[simp] theorem star_c : (starRingEnd ℂ) c = c := Complex.conj_ofReal _

/-- The negative frame of `J₁`: the vectors `(e_a - e*_a)/√2` and `z`. -/
def frameE : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ ⊕ Unit) ℂ := of fun i j ↦ match i, j with
  | .inl b, .inl a => if b = a then c else 0
  | .inr (.inr b), .inl a => if b = a then -c else 0
  | .inr (.inl (.inr ())), .inr () => 1
  | _, _ => 0

/-- The positive frame of `J₁`: the vectors `(e_a + e*_a)/√2` and `x_k`. -/
def frameF : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ ⊕ 𝔰.κ) ℂ := of fun i j ↦ match i, j with
  | .inl b, .inl a => if b = a then c else 0
  | .inr (.inr b), .inl a => if b = a then c else 0
  | .inr (.inl (.inl k)), .inr l => if k = l then 1 else 0
  | _, _ => 0

-- The case splits below are uniform over the `ext` cases; some cases need fewer steps.
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
theorem isSplitFrame : IsSplitFrame 𝔰.J₁ (frameE 𝔰) (frameF 𝔰) where
  EE := by
    ext (a | ⟨⟩) (b | ⟨⟩) <;>
      simp [frameE, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
        Finset.sum_ite_eq'] <;> (try split_ifs) <;> simp_all <;> norm_num
  FF := by
    ext (a | k) (b | l) <;>
      simp [frameF, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
        Finset.sum_ite_eq'] <;> (try split_ifs) <;> simp_all <;> norm_num
  EF := by
    ext (a | ⟨⟩) (b | l) <;>
      simp [frameE, frameF, Matrix.mul_apply, Fintype.sum_sum_type,
        Finset.sum_ite_eq'] <;> (try split_ifs) <;> simp_all <;> norm_num
  card := by simp [Shape.BesselIndex, SplitIndex, Shape.MiddleIndex]; ring
  JE := by
    ext (a | ⟨⟩) (b | ⟨⟩) <;>
      simp [frameE, Shape.J₁, Shape.Form.splitGram, Shape.middleGram, Matrix.mul_apply,
        Fintype.sum_sum_type, Matrix.one_apply, Finset.sum_ite_eq',
        ] <;> (try split_ifs) <;> simp_all <;> (try ring_nf) <;> (try norm_num)
  JF := by
    ext (a | k) (b | l) <;>
      simp [frameF, Shape.J₁, Shape.Form.splitGram, Shape.middleGram, Matrix.mul_apply,
        Fintype.sum_sum_type, Matrix.one_apply, Finset.sum_ite_eq',
        ] <;> (try split_ifs) <;> simp_all <;> (try ring_nf) <;> (try norm_num)
  JEF := by
    ext (a | ⟨⟩) (b | l) <;>
      simp [frameE, frameF, Shape.J₁, Shape.Form.splitGram, Shape.middleGram, Matrix.mul_apply,
        Fintype.sum_sum_type, Matrix.one_apply, Finset.sum_ite_eq',
        ] <;> (try split_ifs) <;> simp_all <;> (try ring_nf) <;> (try norm_num)

end G1

/-- **The Gram-fibre ball bound for `G₁ = U(r - n, n)`** (`haar_normBall_le`): for `r ≥ 55`, the Haar measure of the operator-norm ball of
radius `R` in the archimedean group `G₁` of a Bessel shape is at most `(2nr)^{2n²} R^{2nr}`. -/
theorem haar_normBall_le (𝔰 : Shape) (hr : 55 ≤ 𝔰.r) (R : ℝ) :
    volume {y : 𝔰.G₁ | ‖(y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ R} ≤
      ENNReal.ofReal ((2 * 𝔰.n * 𝔰.r : ℝ) ^ (2 * 𝔰.n ^ 2) * R ^ (2 * 𝔰.n * 𝔰.r)) := by
  have h := volume_norm_le_le (G1.isSplitFrame 𝔰) hr R
  have hq : card (Fin 𝔰.ϱ ⊕ Unit) = 𝔰.n := by simp
  rw [hq] at h
  refine h.trans_eq (congrArg ENNReal.ofReal ?_)
  push_cast; ring

end New.BallVolume
