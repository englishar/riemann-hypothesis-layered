module

import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Topology.Sheaves.Presheaf
import Strip.Lib.Analytic.ThetaTori.AppellHumbertData
import Strip.Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure
import Strip.Lib.DiscreteSeries.Bruhat.ComplexPlace
import Strip.Lib.General.Algebra.BezoutFlat
import Strip.Lib.General.Analysis.GaussianIntegral
import Strip.New.Spanning.Bessel.MeanValue
public import Strip.New.Strip.Lift
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.FieldTheory.Galois.Complex
import TauCeti.Topology.Algebra.Group.Basic

set_option autoImplicit false

/-!
# The chart wiring of stage 1 of the 3/4 port

the chart `Y x = Z (1 + E x)` on a box of real
coordinates, (C1)–(C4) (`Q₀ ⊆ openCell` with `𝗀 ≥ 𝗀(Z)/2`), the radii
`R_{ab} = a_b / (7 n a_a)` for `Z = diag(a) κ`, and (H-box) for the lift `σ x = γ_{Y x}`.
-/

@[expose] public section

noncomputable section

namespace New.RealPlace

open Matrix MeasureTheory Measure Shape ENNReal Fin Fintype Norms.L2Operator Complex

variable {𝔰 : Shape}

/-! ## Perturbation of `1` -/

section Perturb

/-- The `ℓ²` operator norm is at most the sum of the norms of the entries. -/
lemma l2_opNorm_le_sum_norm {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) :
    ‖A‖ ≤ ∑ i, ∑ j, ‖A i j‖ := by
  calc ‖A‖ = ‖∑ i, ∑ j, single i j (A i j)‖ := by rw [← A.matrix_eq_sum_single]
    _ ≤ ∑ i, ‖∑ j, single i j (A i j)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, ‖single i j (A i j)‖ := Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
    _ = _ := by simp only [New.l2_opNorm_single]

lemma isUnit_det_one_add {E : 𝔰.FrameMatrix} (hE : ‖E‖ < 1) : IsUnit (1 + E).det := by
  have h : ‖-E‖ < 1 := by rwa [norm_neg]
  have := (Units.oneSub (-E) h).isUnit
  rw [Units.val_oneSub, sub_neg_eq_add] at this
  exact (isUnit_iff_isUnit_det _).1 this

/-- (C1): `‖(1 + E)⁻¹‖ ≤ (1 - δ)⁻¹` for `‖E‖ ≤ δ < 1`. -/
lemma norm_inv_one_add_le {E : 𝔰.FrameMatrix} {δ : ℝ} (hE : ‖E‖ ≤ δ) (hδ : δ < 1) :
    ‖(1 + E)⁻¹‖ ≤ (1 - δ)⁻¹ := by
  have hdet := isUnit_det_one_add (hE.trans_lt hδ)
  set X := (1 + E)⁻¹ with hX_def
  have hX : X = 1 - E * X := by
    have h : (1 + E) * X = 1 := mul_nonsing_inv _ hdet
    rw [Matrix.add_mul, Matrix.one_mul] at h
    exact eq_sub_of_add_eq h
  have h1 : ‖X‖ ≤ 1 + δ * ‖X‖ := by
    calc ‖X‖ = ‖1 - E * X‖ := by rw [← hX]
      _ ≤ ‖(1 : 𝔰.FrameMatrix)‖ + ‖E * X‖ := norm_sub_le _ _
      _ ≤ 1 + δ * ‖X‖ := by
          rw [norm_one]
          grw [norm_mul_le, hE]
  rw [inv_eq_one_div, le_div_iff₀ (sub_pos.2 hδ)]
  nlinarith [norm_nonneg X]

/-- (C2) in general form: `(1 - δ) ^ n ≤ |det (1 + E)|` for `‖E‖ ≤ δ < 1`. -/
lemma pow_le_norm_det_one_add {E : 𝔰.FrameMatrix} {δ : ℝ} (hE : ‖E‖ ≤ δ) (hδ : δ < 1) :
    (1 - δ) ^ (𝔰.ϱ + 1) ≤ ‖(1 + E).det‖ := by
  have hdet := isUnit_det_one_add (hE.trans_lt hδ)
  have h1 : ‖((1 + E)⁻¹).det‖ * ‖(1 + E).det‖ = 1 := by
    rw [← norm_mul, ← det_mul, nonsing_inv_mul _ hdet, det_one, norm_one]
  have h2 : ‖((1 + E)⁻¹).det‖ ≤ (1 - δ)⁻¹ ^ (𝔰.ϱ + 1) := by
    grw [norm_det_le_norm_pow, Fintype.card_fin, norm_inv_one_add_le hE hδ]
  have hpos : 0 ≤ (1 - δ) ^ (𝔰.ϱ + 1) := pow_nonneg (sub_pos.2 hδ).le _
  calc (1 - δ) ^ (𝔰.ϱ + 1) = (1 - δ) ^ (𝔰.ϱ + 1) * (‖((1 + E)⁻¹).det‖ * ‖(1 + E).det‖) := by
        rw [h1, mul_one]
    _ ≤ (1 - δ) ^ (𝔰.ϱ + 1) * ((1 - δ)⁻¹ ^ (𝔰.ϱ + 1) * ‖(1 + E).det‖) := by
        gcongr
    _ = ‖(1 + E).det‖ := by
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (sub_pos.2 hδ).ne', one_pow, one_mul]

/-- (C3): only the last row of `E` moves the corner `ξ = (Y⁻¹)_{nn}`:
`|ξ(Z (1 + E)) - ξ(Z)| ≤ (Σ_b |E_{nb}|) ‖(1 + E)⁻¹‖ ‖Z⁻¹‖`. -/
lemma norm_invCorner_mul_one_add_sub_le {Z E : 𝔰.FrameMatrix} (hu : IsUnit (1 + E).det) :
    ‖invCorner (Z * (1 + E)) - invCorner Z‖ ≤
      (∑ b, ‖E 𝔰.top b‖) * (‖(1 + E)⁻¹‖ * ‖Z⁻¹‖) := by
  have h_inv : (Z * (1 + E))⁻¹ = (1 + E)⁻¹ * Z⁻¹ := Matrix.mul_inv_rev _ _
  have hX : (1 + E)⁻¹ - 1 = -(E * (1 + E)⁻¹) := by
    have h : (1 + E)⁻¹ + E * (1 + E)⁻¹ = 1 := by
      have := mul_nonsing_inv (1 + E) hu
      rwa [Matrix.add_mul, Matrix.one_mul] at this
    calc (1 + E)⁻¹ - 1 = (1 + E)⁻¹ - ((1 + E)⁻¹ + E * (1 + E)⁻¹) := by rw [h]
      _ = _ := sub_add_cancel_left _ _
  have h_sub : (1 + E)⁻¹ * Z⁻¹ - Z⁻¹ = -(E * ((1 + E)⁻¹ * Z⁻¹)) := by
    rw [← Matrix.mul_assoc, ← Matrix.neg_mul, ← hX, Matrix.sub_mul, Matrix.one_mul]
  have h_eq : invCorner (Z * (1 + E)) - invCorner Z =
      (-(E * ((1 + E)⁻¹ * Z⁻¹))) 𝔰.top 𝔰.top := by
    simp only [invCorner, h_inv]
    rw [← h_sub, Matrix.sub_apply]
  rw [h_eq, Matrix.neg_apply, norm_neg, Matrix.mul_apply]
  calc _ ≤ ∑ j, ‖E 𝔰.top j * ((1 + E)⁻¹ * Z⁻¹) j 𝔰.top‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖E 𝔰.top j‖ * (‖(1 + E)⁻¹‖ * ‖Z⁻¹‖) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_mul]
        gcongr
        exact (norm_apply_le_l2_opNorm _ _ _).trans (norm_mul_le _ _)
    _ = _ := by rw [Finset.sum_mul]

/-- **(C2) + (C4)**: if `Z ∈ openCell`, `‖E‖ ≤ δ` with
`16 n δ ≤ 1`, and the corner moves by at most `ν(Z)² / 12`, then `Z (1 + E) ∈ openCell` and
`𝗀(Z (1 + E)) ≥ 𝗀(Z) / 2`. -/
theorem mem_openCell_and_gramDiscReal_le_of_one_add {Z E : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell)
    {δ : ℝ} (hE : ‖E‖ ≤ δ) (hδ : 16 * ((𝔰.ϱ : ℝ) + 1) * δ ≤ 1)
    (hη : ‖invCorner (Z * (1 + E)) - invCorner Z‖ ≤ oneSubNormSqInvCorner Z / 12) :
    Z * (1 + E) ∈ 𝔰.openCell ∧ gramDiscReal Z / 2 ≤ gramDiscReal (Z * (1 + E)) := by
  have hZdet := (mem_openCell.1 hZ).1
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hE
  have hϱ : (0 : ℝ) ≤ 𝔰.ϱ := Nat.cast_nonneg _
  have hδ16 : 16 * δ ≤ 1 := by nlinarith
  have hδ1 : δ < 1 := by linarith
  have hu := isUnit_det_one_add (hE.trans_lt hδ1)
  have h_det1 : 7 / 8 ≤ ‖(1 + E).det‖ ^ 2 := by
    have h := pow_le_norm_det_one_add hE hδ1
    have hb : 1 + ((2 * (𝔰.ϱ + 1) : ℕ) : ℝ) * (-δ) ≤ (1 + -δ) ^ (2 * (𝔰.ϱ + 1)) :=
      one_add_mul_le_pow (by linarith) _
    rw [← sub_eq_add_neg] at hb
    push_cast at hb
    calc (7 / 8 : ℝ) ≤ (1 - δ) ^ (2 * (𝔰.ϱ + 1)) := by nlinarith [hb]
      _ = ((1 - δ) ^ (𝔰.ϱ + 1)) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (pow_nonneg (by linarith) _) h 2
  have hYdet : (Z * (1 + E)).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hZdet hu.ne_zero
  have ha := (mem_openCell.1 hZ).2
  have hb := norm_le_insert' (invCorner (Z * (1 + E))) (invCorner Z)
  have hν : 3 / 4 * oneSubNormSqInvCorner Z ≤ oneSubNormSqInvCorner (Z * (1 + E)) := by
    simp only [oneSubNormSqInvCorner] at hη ⊢
    set η := ‖invCorner (Z * (1 + E)) - invCorner Z‖
    set a := ‖invCorner Z‖
    set b := ‖invCorner (Z * (1 + E))‖
    have h0 : 0 ≤ η := norm_nonneg _
    have hb0 : 0 ≤ b := norm_nonneg _
    have ha0 : 0 ≤ a := norm_nonneg _
    have ha2 : a ^ 2 < 1 := by nlinarith
    have hη1 : η ≤ 1 / 12 := by nlinarith
    have hbb : b ^ 2 ≤ (a + η) ^ 2 := pow_le_pow_left₀ hb0 hb 2
    nlinarith [mul_nonneg h0 (show 0 ≤ 3 - 2 * a - η by nlinarith)]
  have hνZ := oneSubNormSqInvCorner_pos hZ
  have hg : gramDiscReal Z / 2 ≤ gramDiscReal (Z * (1 + E)) := by
    rw [gramDiscReal_eq_norm_det_sq_mul hZdet, gramDiscReal_eq_norm_det_sq_mul hYdet, det_mul,
      norm_mul, mul_pow]
    have hd0 := sq_nonneg ‖Z.det‖
    have key := mul_le_mul_of_nonneg_left
      (mul_le_mul h_det1 hν (by positivity) (sq_nonneg _)) hd0
    nlinarith [mul_nonneg hd0 hνZ.le]
  refine ⟨mem_openCell_iff.2 (lt_of_lt_of_le ?_ hg), hg⟩
  have := mem_openCell_iff.1 hZ
  positivity

end Perturb

/-! ## The standard real coordinates and the box -/

section Box

/-- The standard real coordinates `E_{ab} = x(0,a,b) + i x(1,a,b)` of complex `n × n` matrices. -/
def frameCoordEquiv (𝔰 : Shape) : (𝔰.FrameCoord → ℝ) ≃L[ℝ] 𝔰.FrameMatrix :=
  (basisOneI.smulTower (A := 𝔰.FrameMatrix)
    (stdBasis ℂ (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)))).equivFun.symm.toContinuousLinearEquiv

lemma frameCoordEquiv_apply (x : 𝔰.FrameCoord → ℝ) (a b : Fin (𝔰.ϱ + 1)) :
    frameCoordEquiv 𝔰 x a b = x (0, a, b) + x (1, a, b) * I := by
  simp [frameCoordEquiv, ite_and, Fintype.sum_prod_type, stdBasis_eq_single, Matrix.sum_apply,
    single_apply]

lemma measurePreserving_frameCoordEquiv : MeasurePreserving (frameCoordEquiv 𝔰) :=
  HasGaussianIntegral.measurePreserving (frameCoordEquiv 𝔰).toLinearEquiv fun x ↦
    show ∑ a, ∑ b, ‖frameCoordEquiv 𝔰 x a b‖ ^ 2 = ∑ i, x i ^ 2 by
      simp [frameCoordEquiv_apply, Fintype.sum_prod_type, ← sq, RCLike.norm_sq_eq_def,
        Finset.sum_add_distrib]

lemma norm_frameCoordEquiv_apply_le {ε x : 𝔰.FrameCoord → ℝ} (hx : x ∈ Set.Icc 0 ε)
    (a b : Fin (𝔰.ϱ + 1)) : ‖frameCoordEquiv 𝔰 x a b‖ ≤ ε (0, a, b) + ε (1, a, b) := by
  have h0 := hx.1 (0, a, b)
  have h1 := hx.1 (1, a, b)
  have h0' := hx.2 (0, a, b)
  have h1' := hx.2 (1, a, b)
  simp only [Pi.zero_apply] at h0 h1
  rw [frameCoordEquiv_apply]
  grw [norm_add_le, norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_of_nonneg h0,
    Real.norm_of_nonneg h1, h0', h1']

lemma norm_frameCoordEquiv_le {ε x : 𝔰.FrameCoord → ℝ} (hx : x ∈ Set.Icc 0 ε) :
    ‖frameCoordEquiv 𝔰 x‖ ≤ ∑ d, ε d := by
  grw [l2_opNorm_le_sum_norm]
  calc ∑ a, ∑ b, ‖frameCoordEquiv 𝔰 x a b‖ ≤ ∑ a, ∑ b, (ε (0, a, b) + ε (1, a, b)) :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
          norm_frameCoordEquiv_apply_le hx a b
    _ = ∑ d, ε d := by
        rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_prod_type,
          Fintype.sum_prod_type, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_add_distrib

/-- **(C1)–(C4)** on the box. Sides `ε ≥ 0` with
`16 n Σ_d ε_d ≤ 1` (this gives (C1) `‖E‖ ≤ 1/(16n)`; the note's per-coordinate side `1/(32n²)` gives
only `‖E‖ ≤ √2/32` through the crude `ℓ²`-vs-entries bound, so the condition is stated on the sum)
and, for the `2n` coordinates of the last row, `(Σ_b ε(·, n, b)) (16/15) ‖Z⁻¹‖ ≤ ν(Z)²/12` (C3).
Then every point of the chart image `Q₀` lies in `openCell` with `𝗀 ≥ 𝗀(Z)/2`. -/
theorem chart_mem_openCell {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) {ε : 𝔰.FrameCoord → ℝ}
    (h_all : 16 * ((𝔰.ϱ : ℝ) + 1) * ∑ d, ε d ≤ 1)
    (h_last : (∑ b, (ε (0, 𝔰.top, b) + ε (1, 𝔰.top, b))) * (16 / 15 * ‖Z⁻¹‖) ≤
      oneSubNormSqInvCorner Z / 12)
    {x : 𝔰.FrameCoord → ℝ} (hx : x ∈ Set.Icc 0 ε) :
    Z * (1 + frameCoordEquiv 𝔰 x) ∈ 𝔰.openCell ∧
      gramDiscReal Z / 2 ≤ gramDiscReal (Z * (1 + frameCoordEquiv 𝔰 x)) := by
  set E := frameCoordEquiv 𝔰 x
  have hE := norm_frameCoordEquiv_le hx
  have hϱ : (0 : ℝ) ≤ 𝔰.ϱ := Nat.cast_nonneg _
  have hδ0 : 0 ≤ ∑ d, ε d := (norm_nonneg _).trans hE
  have hδ16 : 16 * ∑ d, ε d ≤ 1 := by nlinarith
  have hδ1 : ∑ d, ε d < 1 := by linarith
  refine mem_openCell_and_gramDiscReal_le_of_one_add hZ hE h_all ?_
  have hu := isUnit_det_one_add (hE.trans_lt hδ1)
  have h_inv : ‖(1 + E)⁻¹‖ ≤ 16 / 15 := by
    grw [norm_inv_one_add_le hE hδ1]
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  grw [norm_invCorner_mul_one_add_sub_le hu, h_inv]
  refine le_trans ?_ h_last
  gcongr
  exact norm_frameCoordEquiv_apply_le hx _ _

end Box

/-! ## The radii `R_{ab} = a_b / (7 n a_a)` (after the reduction `L_Z = 1`) -/

section Radii

lemma inv_diagonal_mul_unitary {a : Fin (𝔰.ϱ + 1) → ℝ} (ha : ∀ i, 0 < a i) {κ : 𝔰.FrameMatrix}
    (hκ : κ * κᴴ = 1) :
    (diagonal (fun i ↦ (a i : ℂ)) * κ)⁻¹ = κᴴ * diagonal (fun i ↦ ((a i)⁻¹ : ℂ)) := by
  have hκ' : κᴴ * κ = 1 := mul_eq_one_comm.1 hκ
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
  have : (fun i ↦ ((a i)⁻¹ : ℂ) * (a i : ℂ)) = 1 := by
    ext i; exact inv_mul_cancel₀ (by exact_mod_cast (ha i).ne')
  rw [this]
  erw [diagonal_one]
  rw [Matrix.one_mul, hκ']

lemma norm_unitary_le {κ : 𝔰.FrameMatrix} (hκ : κ * κᴴ = 1) : ‖κ‖ ≤ 1 := by
  have hκ' : κᴴ * κ = 1 := mul_eq_one_comm.1 hκ
  have h : ‖κ‖ * ‖κ‖ = ‖(1 : 𝔰.FrameMatrix)‖ := by
    rw [← hκ', l2_opNorm_conjTranspose_mul_self]
  rw [norm_one] at h
  nlinarith [norm_nonneg κ]

/-- **The radii** : for `Z = diag(a) κ` (`a > 0`, `κ` unitary), `‖E‖, ‖E'‖ ≤ δ` with
`16 n δ ≤ 1`, and `Z (1 + E) = Mᴴ Z (1 + E')`, every off-diagonal entry satisfies
`|M_{ij}| ≤ a_j / (7 n a_i)`. -/
theorem norm_frameMatrix_entry_le {a : Fin (𝔰.ϱ + 1) → ℝ} (ha : ∀ i, 0 < a i)
    {κ : 𝔰.FrameMatrix} (hκ : κ * κᴴ = 1) {E E' M : 𝔰.FrameMatrix} {δ : ℝ} (hE : ‖E‖ ≤ δ)
    (hE' : ‖E'‖ ≤ δ) (hδ : 16 * ((𝔰.ϱ : ℝ) + 1) * δ ≤ 1)
    (hM : diagonal (fun i ↦ (a i : ℂ)) * κ * (1 + E) =
      Mᴴ * (diagonal (fun i ↦ (a i : ℂ)) * κ * (1 + E')))
    {i j : Fin (𝔰.ϱ + 1)} (hij : i ≠ j) :
    ‖M i j‖ ≤ a j / (7 * ((𝔰.ϱ : ℝ) + 1) * a i) := by
  set D := diagonal (fun i ↦ (a i : ℂ)) with hD
  set Dinv := diagonal (fun i ↦ ((a i)⁻¹ : ℂ)) with hDinv
  have hϱ : (0 : ℝ) ≤ 𝔰.ϱ := Nat.cast_nonneg _
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hE
  have hδ1 : δ < 1 := by nlinarith
  have hu' := isUnit_det_one_add (hE'.trans_lt hδ1)
  have hZinv : (D * κ)⁻¹ = κᴴ * Dinv := inv_diagonal_mul_unitary ha hκ
  have hκdet : κ.det ≠ 0 := fun h ↦ by
    have := congrArg det hκ
    rw [det_mul, h, zero_mul, det_one] at this
    exact zero_ne_one this
  have hZdet : (D * κ).det ≠ 0 := by
    rw [det_mul, hD, det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ ↦ by exact_mod_cast (ha i).ne') hκdet
  have hY'det : (D * κ * (1 + E')).det ≠ 0 := by
    rw [det_mul]; exact mul_ne_zero hZdet hu'.ne_zero
  have hMH : Mᴴ = D * κ * (1 + E) * (D * κ * (1 + E'))⁻¹ := by
    rw [hM, Matrix.mul_assoc Mᴴ, mul_nonsing_inv _ hY'det.isUnit, Matrix.mul_one]
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : 𝔰.FrameMatrix, Δ = (E - E') * (1 + E')⁻¹ := ⟨_, rfl⟩
  have hΔ' : (1 + E) * (1 + E')⁻¹ = 1 + Δ := by
    have h1 : (1 + E') * (1 + E')⁻¹ = 1 := mul_nonsing_inv _ hu'
    calc (1 + E) * (1 + E')⁻¹ = (1 + E') * (1 + E')⁻¹ + (E - E') * (1 + E')⁻¹ := by
          rw [← Matrix.add_mul]; congr 1; abel
      _ = 1 + Δ := by rw [h1, hΔ]
  have hMH' : Mᴴ - 1 = D * (κ * Δ * κᴴ) * Dinv := by
    have h1 : D * κ * κᴴ * Dinv = 1 := by
      have : D * κ * κᴴ * Dinv = (D * κ) * (D * κ)⁻¹ := by
        rw [hZinv]; simp only [Matrix.mul_assoc]
      rw [this, mul_nonsing_inv _ hZdet.isUnit]
    rw [hMH, Matrix.mul_inv_rev, hZinv]
    calc D * κ * (1 + E) * ((1 + E')⁻¹ * (κᴴ * Dinv)) - 1
        = D * κ * ((1 + E) * (1 + E')⁻¹) * κᴴ * Dinv - 1 := by simp only [Matrix.mul_assoc]
      _ = D * κ * κᴴ * Dinv + D * (κ * Δ * κᴴ) * Dinv - 1 := by
          rw [hΔ']; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by rw [h1]; abel
  have h_entry : ‖M i j‖ = a j * ‖(κ * Δ * κᴴ) j i‖ * (a i)⁻¹ := by
    have h1 : M i j = star (Mᴴ j i) := by rw [conjTranspose_apply, star_star]
    have h2 : Mᴴ j i = (Mᴴ - 1) j i := by
      rw [Matrix.sub_apply, Matrix.one_apply_ne (Ne.symm hij), sub_zero]
    rw [h1, norm_star, h2, hMH', hD, hDinv, mul_diagonal, diagonal_mul]
    simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha j),
      abs_of_pos (ha i)]
  have hN : ‖(κ * Δ * κᴴ) j i‖ ≤ 2 * δ * (1 - δ)⁻¹ := by
    have hΔn : ‖Δ‖ ≤ 2 * δ * (1 - δ)⁻¹ := by
      rw [hΔ]
      grw [norm_mul_le, norm_sub_le, hE, hE', norm_inv_one_add_le hE' hδ1]
      exact le_of_eq (by ring)
    have hκn := norm_unitary_le hκ
    calc ‖(κ * Δ * κᴴ) j i‖ ≤ ‖κ * Δ * κᴴ‖ := norm_apply_le_l2_opNorm _ _ _
      _ ≤ ‖κ‖ * ‖Δ‖ * ‖κᴴ‖ := by grw [norm_mul_le, norm_mul_le]
      _ ≤ 1 * ‖Δ‖ * 1 := by
          rw [l2_opNorm_conjTranspose]
          gcongr
      _ ≤ _ := by rw [mul_one, one_mul]; exact hΔn
  have hfin : 2 * δ * (1 - δ)⁻¹ ≤ (7 * ((𝔰.ϱ : ℝ) + 1))⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (sub_pos.2 hδ1), ← div_eq_inv_mul,
      le_div_iff₀ (by positivity)]
    nlinarith
  rw [h_entry, div_eq_mul_inv, mul_inv (7 * ((𝔰.ϱ : ℝ) + 1)), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hN.trans hfin) (ha j).le)
    (inv_pos.2 (ha i)).le

end Radii

/-! ## (H-box) for any lift with the right frame Gram matrix (Lemma A1, both sides) -/

section AnyLift

open Floors FloorGroups

/-- `fixerHaar` is invariant under inversion. -/
theorem lintegral_fixerHaar_inv {φ : 𝔰.G₁ → ENNReal} (hφ : Measurable φ) :
    ∫⁻ s, φ s⁻¹ ∂fixerHaar 𝔰 = ∫⁻ s, φ s ∂fixerHaar 𝔰 := by
  rw [lintegral_fixerHaar_eq_inv hφ]
  exact lintegral_fixerHaar (φ := fun s ↦ φ s⁻¹) (hφ.comp (by fun_prop))

/-- **Lemma A1, left version**: `fixerHaar` is invariant under left multiplication by the fixer. -/
theorem lintegral_fixerHaar_mul_left {φ : 𝔰.G₁ → ENNReal} (hφ : Measurable φ) {f : 𝔰.G₁}
    (hf : f ∈ besselFixer) :
    ∫⁻ s, φ (f * s) ∂fixerHaar 𝔰 = ∫⁻ s, φ s ∂fixerHaar 𝔰 := by
  have h1 : Measurable fun s : 𝔰.G₁ ↦ φ (f * s⁻¹) := hφ.comp (by fun_prop)
  calc ∫⁻ s, φ (f * s) ∂fixerHaar 𝔰 = ∫⁻ s, φ (f * s⁻¹) ∂fixerHaar 𝔰 := by
        rw [← lintegral_fixerHaar_inv h1]; simp only [inv_inv]
    _ = ∫⁻ s, (fun t ↦ φ t⁻¹) (s * f⁻¹) ∂fixerHaar 𝔰 := by simp only [_root_.mul_inv_rev, inv_inv]
    _ = ∫⁻ s, φ s⁻¹ ∂fixerHaar 𝔰 :=
        lintegral_fixerHaar_mul_right (φ := fun t ↦ φ t⁻¹) (hφ.comp (by fun_prop)) (inv_mem hf)
    _ = _ := lintegral_fixerHaar_inv hφ

/-- The integral over `fixerMeasure c` of a function of `k_ω` is a multiple of the `fixerHaar`
integral. -/
theorem lintegral_fixerMeasure_fixerShift {φ : 𝔰.G₁ → ENNReal} (hφ : Measurable φ) (c : ℝ) :
    ∫⁻ ω, φ (𝔰.fixerShift ω) ∂𝔰.fixerMeasure c =
      ENNReal.ofReal (𝔰.openCellConst * c ^ (𝔰.k - 1)) * ∫⁻ s, φ s ∂fixerHaar 𝔰 := by
  rw [Shape.fixerMeasure, lintegral_smul_measure, smul_eq_mul,
    lintegral_fixerHaar_eq_inv hφ]
  congr 1
  exact lintegral_prod (fun ω ↦ φ (𝔰.fixerShift ω))
    (hφ.comp 𝔰.measurable_fixerShift).aemeasurable

/-- **The fibre integral does not depend on the lift**
(Lemma A1): if `Z(σ) = Y ∈ openCell`, then for `w` left `besselS`-invariant
`∫ w(σ k_ω) dμ_c = ∫ w(γ_Y k_ω) dμ_c`. -/
theorem lintegral_fixerMeasure_of_realFrameGram_eq {Y : 𝔰.FrameMatrix} (hY : Y ∈ 𝔰.openCell)
    {σ : 𝔰.G₁} (hσ : realFrameGram σ = Y) (c : ℝ) {w : 𝔰.G₁ → ENNReal} (hw : Measurable w)
    (hw_inv : besselS.FixesLeft w) :
    ∫⁻ ω, w (σ * 𝔰.fixerShift ω) ∂𝔰.fixerMeasure c =
      ∫⁻ ω, w (gramSection Y * 𝔰.fixerShift ω) ∂𝔰.fixerMeasure c := by
  obtain ⟨q, k, r, l, rfl⟩ := exists_eq_mul_gramSection_mul hY hσ
  have hf₁ : unipotentOf q * embedH k ∈ besselS :=
    mem_besselS_of_mem_besselFixer (mul_embedH_mem_besselFixer (unipotentOf_mem_besselU0 q) k)
  have hf₂ : (unipotentOf r * embedH l)⁻¹ ∈ besselFixer :=
    inv_mem (mul_embedH_mem_besselFixer (unipotentOf_mem_besselU0 r) l)
  have h_eq : ∀ ω, w (unipotentOf q * embedH k * gramSection Y * (unipotentOf r * embedH l)⁻¹ *
      𝔰.fixerShift ω) = w (gramSection Y * ((unipotentOf r * embedH l)⁻¹ * 𝔰.fixerShift ω)) := by
    intro ω
    rw [mul_assoc, mul_assoc, hw_inv _ hf₁]
  simp_rw [h_eq]
  rw [lintegral_fixerMeasure_fixerShift (φ := fun s ↦ w (gramSection Y * ((unipotentOf r *
      embedH l)⁻¹ * s))) (hw.comp (by fun_prop)),
    lintegral_fixerMeasure_fixerShift (φ := fun s ↦ w (gramSection Y * s)) (hw.comp (by fun_prop)),
    lintegral_fixerHaar_mul_left (φ := fun s ↦ w (gramSection Y * s)) (hw.comp (by fun_prop)) hf₂]

/-- **(H-box) for any lift along a chart**: `hBox_of_chart` for a lift `σ` with
`realFrameGram (σ x) = Y x` on the box (not only `σ x = γ_{Y x}`). -/
theorem hBox_of_lift {c : ℝ} (hc : 0 < c) {Q : Set 𝔰.FrameMatrix}
    (hQ : MeasurableSet Q) (hQ_cell : Q ⊆ 𝔰.openCell) (h_disc : ∀ Z ∈ Q, c ≤ gramDiscReal Z)
    {R : Fin (𝔰.ϱ + 1) → Fin (𝔰.ϱ + 1) → ℝ} (hR0 : ∀ a b, 0 ≤ R a b)
    (hR : ∀ Y ∈ Q, ∀ Y' ∈ Q, ∀ M : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) ℂ,
      (∀ a b, b ≤ a → M a b = (1 : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) ℂ) a b) →
      Y = Mᴴ * Y' → ∀ a b, a < b → ‖M a b‖ ≤ R a b)
    {box : Set (𝔰.FrameCoord → ℝ)} (hbox : MeasurableSet box)
    {Y : (𝔰.FrameCoord → ℝ) → 𝔰.FrameMatrix} (hY : Measurable Y)
    (hYQ : ∀ x ∈ box, Y x ∈ Q)
    {J : ENNReal} (h_map : (volume.restrict box).map Y ≤ J • volume.restrict Q)
    {σ : (𝔰.FrameCoord → ℝ) → 𝔰.G₁} (hσ : ∀ x ∈ box, realFrameGram (σ x) = Y x)
    (𝔅 : Set 𝔰.FixerFactors) (w : 𝔰.G₁ → ENNReal) (hw : Measurable w)
    (hw_inv : besselS.FixesLeft w) :
    ∫⁻ x in box, ∫⁻ ω in 𝔅, w (σ x * 𝔰.fixerShift ω) ∂𝔰.fixerMeasure c ≤
      J * ENNReal.ofReal (∏ p : {p : Fin (𝔰.ϱ + 1) × Fin (𝔰.ϱ + 1) // p.1 < p.2},
        Real.pi * R p.1.1 p.1.2 ^ 2) * ∫⁻ γ : 𝔰.G₁, w γ ∂besselQuotMeasure := by
  calc _ ≤ ∫⁻ x in box, ∫⁻ ω, w (σ x * 𝔰.fixerShift ω) ∂𝔰.fixerMeasure c :=
        lintegral_mono fun x ↦ setLIntegral_le_lintegral _ _
    _ = ∫⁻ x in box, ∫⁻ ω in Set.univ, w (gramSection (Y x) * 𝔰.fixerShift ω)
          ∂𝔰.fixerMeasure c := by
        refine setLIntegral_congr_fun hbox fun x hx ↦ ?_
        rw [Measure.restrict_univ]
        exact lintegral_fixerMeasure_of_realFrameGram_eq (hQ_cell (hYQ x hx)) (hσ x hx) c hw
          hw_inv
    _ ≤ _ := hBox_of_chart hc hQ hQ_cell h_disc hR0 hR hY h_map w hw hw_inv

end AnyLift

/-! ## The parabolic lift `m(α, β) = n(β) ℓ(α)` -/

section Parab

open Floors FloorGroups

lemma realFrameGram_mul_of_mul_frameCols {m : 𝔰.G₁} {M : 𝔰.FrameMatrix}
    (hm : m.val.val * 𝔰.frameCols = 𝔰.frameCols * M) (γ : 𝔰.G₁) :
    realFrameGram (γ * m) = realFrameGram γ * M := by
  rw [realFrameGram_eq_conjTranspose_mul, realFrameGram_eq_conjTranspose_mul]
  simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc, hm]

def leviFrame (α : GL (Fin 𝔰.ϱ) ℂ) : 𝔰.FrameMatrix :=
  1 + inclMatrix ℂ (castSucc : Fin 𝔰.ϱ → Fin (𝔰.ϱ + 1)) * ((α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) - 1) *
    (inclMatrix ℂ (castSucc : Fin 𝔰.ϱ → Fin (𝔰.ϱ + 1)))ᴴ

lemma leviMatrix_mul_frameCols (α : GL (Fin 𝔰.ϱ) ℂ) :
    leviMatrix α * 𝔰.frameCols = 𝔰.frameCols * leviFrame α := by
  ext i c
  rcases i with a | k | a <;> cases c using lastCases <;>
    simp [leviMatrix, leviFrame, Matrix.mul_apply, Matrix.add_apply, inclMatrix, Matrix.one_apply,
      Shape.besselFrame, Matrix.sub_apply, Fin.sum_univ_castSucc, (castSucc_ne_last _).symm, castSucc_ne_last]

lemma liftUnitriangular_mul_frameCols (x : UpperEntries 𝔰.n) :
    (liftUnitriangular x).val.val * 𝔰.frameCols = 𝔰.frameCols * unitriangularMatrix x := by
  ext i c
  rcases i with a | k | a <;> cases c using lastCases <;>
    try simp [liftUnitriangular, Matrix.mul_apply, Matrix.add_apply, inclMatrix, Matrix.one_apply,
      Shape.besselFrame, Matrix.sub_apply, Fin.sum_univ_castSucc, (castSucc_ne_last _).symm,
      castSucc_ne_last]
  all_goals
    try intro h
    simp [unitriangularMatrix, Fin.not_lt.2 (Fin.le_last _), (castSucc_ne_last _).symm]

/-- The entries of `n(β)`: `β` in the last column above the diagonal. -/
def colEntries (β : Fin 𝔰.ϱ → ℂ) : UpperEntries 𝔰.n :=
  fun p ↦ if p.1.2 = last 𝔰.ϱ then Fin.snoc (α := fun _ ↦ ℂ) β 0 p.1.1 else 0

/-- `n(β)`: `z ↦ z + e β`. -/
def liftColumn (β : Fin 𝔰.ϱ → ℂ) : 𝔰.G₁ := liftUnitriangular (colEntries β)

/-- The frame matrix of `m(α, β) = n(β) ℓ(α)`: `[[α, β], [0, 1]]`. -/
def parabFrame (α : GL (Fin 𝔰.ϱ) ℂ) (β : Fin 𝔰.ϱ → ℂ) : 𝔰.FrameMatrix :=
  unitriangularMatrix (colEntries β) * leviFrame α

lemma realFrameGram_mul_liftColumn_mul_leviElement (γ : 𝔰.G₁) (α : GL (Fin 𝔰.ϱ) ℂ)
    (β : Fin 𝔰.ϱ → ℂ) :
    realFrameGram (γ * liftColumn β * leviElement α) = realFrameGram γ * parabFrame α β := by
  rw [realFrameGram_mul_of_mul_frameCols (by rw [val_leviElement]; exact leviMatrix_mul_frameCols α),
    liftColumn, realFrameGram_mul_of_mul_frameCols (liftUnitriangular_mul_frameCols _), parabFrame,
    Matrix.mul_assoc]

lemma leviFrame_mul (α α₂ : GL (Fin 𝔰.ϱ) ℂ) : leviFrame α * leviFrame α₂ = leviFrame (α * α₂) := by
  have hJ : (inclMatrix ℂ (castSucc : Fin 𝔰.ϱ → Fin (𝔰.ϱ + 1)))ᴴ *
      inclMatrix ℂ (castSucc : Fin 𝔰.ϱ → Fin (𝔰.ϱ + 1)) = 1 :=
    inclMatrix_gram_eq_one fun i j h ↦ castSucc_injective _ h
  set J := inclMatrix ℂ (castSucc : Fin 𝔰.ϱ → Fin (𝔰.ϱ + 1))
  have hJJ : ∀ X Y : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ,
      J * X * Jᴴ * (J * Y * Jᴴ) = J * (X * Y) * Jᴴ := by
    intro X Y
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul]
  simp only [leviFrame, Units.val_mul]
  set A := (α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)
  set B := (α₂ : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, hJJ, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul]
  have : A * B - 1 = (A - 1) + (B - 1) + (A - 1) * (B - 1) := by noncomm_ring
  rw [this]
  simp only [Matrix.mul_add, Matrix.add_mul]
  abel

lemma det_leviFrame_ne_zero (α : GL (Fin 𝔰.ϱ) ℂ) : (leviFrame α).det ≠ 0 := by
  intro h
  have := congrArg det (leviFrame_mul α α⁻¹)
  rw [det_mul, h, zero_mul, mul_inv_cancel] at this
  simp [leviFrame] at this

lemma det_parabFrame_ne_zero (α : GL (Fin 𝔰.ϱ) ℂ) (β : Fin 𝔰.ϱ → ℂ) :
    (parabFrame α β).det ≠ 0 := by
  rw [parabFrame, det_mul, det_of_upperTriangular]
  · simpa [unitriangularMatrix] using det_leviFrame_ne_zero α
  · intro i j hji
    simp only [id] at hji
    simp [unitriangularMatrix, not_lt.2 hji.le, hji.ne']

lemma parabFrame_last (α : GL (Fin 𝔰.ϱ) ℂ) (β : Fin 𝔰.ϱ → ℂ) (j : Fin (𝔰.ϱ + 1)) :
    parabFrame α β (last 𝔰.ϱ) j = if j = last 𝔰.ϱ then 1 else 0 := by
  cases j using lastCases <;>
    simp [parabFrame, leviFrame, unitriangularMatrix, Matrix.mul_apply, Fin.sum_univ_castSucc,
      inclMatrix, Matrix.one_apply, (castSucc_ne_last _).symm, castSucc_ne_last,
      Fin.not_lt.2 (Fin.le_last _)]

lemma mul_inv_mem_openCell {Y M : 𝔰.FrameMatrix} (hY : Y ∈ 𝔰.openCell) (hM : M.det ≠ 0)
    (h_last : ∀ j, M (last 𝔰.ϱ) j = if j = last 𝔰.ϱ then 1 else 0) : Y * M⁻¹ ∈ 𝔰.openCell := by
  have hYd := (mem_openCell.1 hY).1
  refine mem_openCell.2 ⟨?_, ?_⟩
  · rw [det_mul]
    exact mul_ne_zero hYd (isUnit_nonsing_inv_det M hM.isUnit).ne_zero
  · have h : invCorner (Y * M⁻¹) = invCorner Y := by
      simp only [invCorner]
      rw [Matrix.mul_inv_rev, nonsing_inv_nonsing_inv M hM.isUnit, Matrix.mul_apply]
      simp [Shape.top, h_last]
    rw [h]
    exact (mem_openCell.1 hY).2

/-- The lift `σ x = γ_{Y x M(x)⁻¹} n(β x) ℓ(α x)`, `M = [[α, β], [0, 1]]`, has frame Gram matrix
`Y x` (with `α, β` the blocks of `1 + E`, `Y M⁻¹ = Z (1 + E_⊥)`). -/
lemma realFrameGram_parabLift {Y : 𝔰.FrameMatrix} (hY : Y ∈ 𝔰.openCell) (α : GL (Fin 𝔰.ϱ) ℂ)
    (β : Fin 𝔰.ϱ → ℂ) :
    realFrameGram (gramSection (Y * (parabFrame α β)⁻¹) * liftColumn β * leviElement α) = Y := by
  rw [realFrameGram_mul_liftColumn_mul_leviElement, realFrameGram_gramSection
    (mul_inv_mem_openCell hY (det_parabFrame_ne_zero α β) (parabFrame_last α β)),
    nonsing_inv_mul_cancel_right _ _ (det_parabFrame_ne_zero α β).isUnit]

end Parab

/-! ## (H-box) for the chart lift -/

section HBox

/-- `hBox_chart` for any lift `σ` with `realFrameGram (σ x) = Z (1 + E x)` on the box. -/
theorem hBox_chart_lift {a : Fin (𝔰.ϱ + 1) → ℝ} (ha : ∀ i, 0 < a i) {κ : 𝔰.FrameMatrix}
    (hκ : κ * κᴴ = 1) (hZ : diagonal (fun i ↦ (a i : ℂ)) * κ ∈ 𝔰.openCell)
    {ε : 𝔰.FrameCoord → ℝ} (h_all : 16 * ((𝔰.ϱ : ℝ) + 1) * ∑ d, ε d ≤ 1)
    (h_last : (∑ b, (ε (0, 𝔰.top, b) + ε (1, 𝔰.top, b))) *
        (16 / 15 * ‖(diagonal (fun i ↦ (a i : ℂ)) * κ)⁻¹‖) ≤
      oneSubNormSqInvCorner (diagonal (fun i ↦ (a i : ℂ)) * κ) / 12)
    {σ : (𝔰.FrameCoord → ℝ) → 𝔰.G₁}
    (hσ : ∀ x ∈ Set.Icc 0 ε,
      realFrameGram (σ x) = diagonal (fun i ↦ (a i : ℂ)) * κ * (1 + frameCoordEquiv 𝔰 x))
    (𝔅 : Set 𝔰.FixerFactors) (w : 𝔰.G₁ → ENNReal) (hw : Measurable w)
    (hw_inv : besselS.FixesLeft w) :
    ∫⁻ x in Set.Icc 0 ε, ∫⁻ ω in 𝔅, w (σ x * 𝔰.fixerShift ω)
        ∂𝔰.fixerMeasure (gramDiscReal (diagonal (fun i ↦ (a i : ℂ)) * κ) / 2) ≤
      ENNReal.ofReal ((‖(diagonal (fun i ↦ (a i : ℂ)) * κ).det‖ ^ (2 * (𝔰.ϱ + 1)))⁻¹) *
        ENNReal.ofReal (∏ p : {p : Fin (𝔰.ϱ + 1) × Fin (𝔰.ϱ + 1) // p.1 < p.2},
          Real.pi * (a p.1.2 / (7 * ((𝔰.ϱ : ℝ) + 1) * a p.1.1)) ^ 2) *
        ∫⁻ γ : 𝔰.G₁, w γ ∂besselQuotMeasure := by
  set Z := diagonal (fun i ↦ (a i : ℂ)) * κ with hZ_def
  have hZdet := (mem_openCell.1 hZ).1
  have hc : 0 < gramDiscReal Z / 2 := by have := mem_openCell_iff.1 hZ; positivity
  have hYc : Continuous fun x : 𝔰.FrameCoord → ℝ ↦ Z * (1 + frameCoordEquiv 𝔰 x) :=
    continuous_const.mul (continuous_const.add (frameCoordEquiv 𝔰).continuous)
  refine hBox_of_lift hc ((isCompact_Icc.image hYc).measurableSet) ?_ ?_
    (R := fun i j ↦ a j / (7 * ((𝔰.ϱ : ℝ) + 1) * a i)) (fun i j ↦ by
      have := ha i; have := ha j; positivity) ?_ measurableSet_Icc hYc.measurable
    (fun x hx ↦ ⟨x, hx, rfl⟩)
    (map_restrict_chart Z hZdet (frameCoordEquiv 𝔰) measurePreserving_frameCoordEquiv _).le
    hσ 𝔅 w hw hw_inv
  · rintro _ ⟨x, hx, rfl⟩
    exact (chart_mem_openCell hZ h_all h_last hx).1
  · rintro _ ⟨x, hx, rfl⟩
    exact (chart_mem_openCell hZ h_all h_last hx).2
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ M - hM i j hij
    exact norm_frameMatrix_entry_le ha hκ (norm_frameCoordEquiv_le hx)
      (norm_frameCoordEquiv_le hx') h_all hM hij.ne

end HBox

end New.RealPlace
