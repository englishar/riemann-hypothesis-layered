module

import TauCeti.Analysis.Matrix.L2OpNorm
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Instances.Matrix
public import Strip.New.Spanning.Bessel.SobolevBound
import Strip.Lib.DiscreteSeries.Bessel.SchurBound
import Strip.Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure
import Strip.Lib.DiscreteSeries.Bruhat.ComplexPlace
import Strip.Lib.DiscreteSeries.Haar.TotalMass
import Strip.Lib.General.Analysis.GaussianIntegral
import Strip.New.Spanning.Bessel.MeanValue
import Strip.New.Spanning.Unfolding.Link

/-!
# Bounds near a point of Ω and the open cell bound for a Bessel system

Write Ω = `New.Shape.openCell`, 𝗀(Z) = |det Z|² − |D_ϱ|² and ν(Z)² = 1 − |ξ|², where ξ is the last
diagonal entry of Z⁻¹. At and near a point `Z` of Ω (so `0 < 𝗀(Z)`) the matrix, its inverse, 𝗀 and ν
obey explicit size bounds. Such bounds on a ball supply the hypothesis of
`New.RealPlace.lintegral_gramSection_integral_le`. For a Bessel system, a family of kernels is then
shown to be an `L²` contraction at each `γ` in `New.Shape.G₁` whose frame Gram matrix lies in Ω,
provided that some `y` and `γ⁻¹ y` both lie in a frame box of large enough size.

## Main definitions and results

* `New.RealPlace.isBoundedInCell_of_inv_le_gramDiscReal`: if `M⁻¹ ≤ 𝗀(Z)` and the entries of `Z` are
  at most `M ^ 2`, a power of `M` bounds the matrix, its inverse and `1 / ν`.
* `New.RealPlace.gramDiscReal_div_two_le_and_isBoundedInCell`: on a small ball about such a `Z` the
  matrix stays in Ω with these bounds, and 𝗀 drops by at most a factor two.
* `New.BesselSystem.exists_isOpenCellBound`: the family of shifted kernels is a contraction from
  `L²(ν)` to `L²(m)`, with `m` a probability measure and `ν` of total mass at most `pairingBoundSq`
  (`New.BesselSystem.IsOpenCellBound`).

Notions from other files:
* `New.RealPlace.gramDiscReal`: 𝗀(Z) = |det Z|² − |D_ϱ|² for a (ϱ+1)×(ϱ+1) complex matrix Z
  (`New.Shape.FrameMatrix`), where D_l (`New.leadingMinor`) is the leading principal minor of order
  l.
* `New.Shape.openCell`: The set of invertible (ϱ+1)×(ϱ+1) complex matrices whose inverse has last
  diagonal entry ξ of absolute value less than 1; `New.RealPlace.oneSubNormSqInvCorner` is
  ν² = 1 − |ξ|².
* `New.RealPlace.gramSection`: For Z in Ω, an element γ_Z of G₁ whose frame Gram matrix
  (`New.realFrameGram`) is Z.
* `New.frameBox`: The set of y in G₁ such that every vector y⁻¹f_a of the moved frame
  (`New.frameVector`) has Euclidean norm at most a given bound.
* `New.besselLength`: For y in G₁, the infimum of ‖sy‖ + 1 over s in the Bessel subgroup S
  (`New.Shape.Form.besselS`).
* `New.BesselSystem 𝔰 B f`: a Bessel function `besselFn .full` on G₁ with values in ℂ^I, its cut
  `besselFn .cut` and their bounds. The real `B ≥ 8 r` (r the rank of G₁) sets the scale of the
  bounds, the natural number `f` the rate of decay, and |I| / `deg` is the constant of Schur's
  bound.

## Relation to the literature

See `Strip.New.Spanning.Bessel.FillingData` for related work.
-/

@[expose] public section

/-!
## Sizes at and near a point of Ω

Norms of matrices are `L²` operator norms.
-/

namespace New.RealPlace

open Real Matrix Complex Fintype Metric Norms.L2Operator

variable {𝔰 : Shape} {Z : 𝔰.FrameMatrix}

/-- A complex matrix of size `l ≤ M` with entries of norm at most `M ^ 2` has operator norm at most
`M ^ 4`. -/
lemma l2_opNorm_le_pow_four {l : ℕ} {M : ℝ} (hl : l ≤ M) {A : Matrix (Fin l) (Fin l) ℂ}
    (hA : ∀ a b : Fin l, ‖A a b‖ ≤ M ^ 2) : ‖A‖ ≤ M ^ 4 := by
  have hM : 0 ≤ M := l.cast_nonneg.trans hl
  calc ‖A‖ ≤ l * l * M ^ 2 := by simpa using l2_opNorm_le_of_apply hA
    _ ≤ M ^ 4 := by rw [show M ^ 4 = M * M * M ^ 2 by ring]; gcongr

private lemma norm_det_le_of_entry_bound {l : ℕ} {M : ℝ} (hl : l ≤ M) {A : Matrix (Fin l) (Fin l) ℂ}
    (hA : ∀ a b, ‖A a b‖ ≤ M ^ 2) : ‖A.det‖ ≤ (M ^ 4) ^ l :=
  norm_det_le_norm_pow.trans <| by
    simpa using pow_le_pow_left₀ (norm_nonneg A) (l2_opNorm_le_pow_four hl hA) l

/-- The adjugate of a complex matrix of size `l + 1 ≤ M` with entries of norm at most `M ^ 2` has
operator norm at most `M ^ 2 * (M ^ 4) ^ l`: its entries are minors of size `l`, up to sign. -/
private lemma l2_opNorm_adjugate_le_of_entry_bound {l : ℕ} {M : ℝ} (hl : ((l + 1 : ℕ) : ℝ) ≤ M)
    {A : Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ} (hA : ∀ a b, ‖A a b‖ ≤ M ^ 2) :
    ‖A.adjugate‖ ≤ M ^ 2 * (M ^ 4) ^ l := by
  have hM : 0 ≤ M := (l + 1).cast_nonneg.trans hl
  have h_adj (a b : Fin (l + 1)) : ‖A.adjugate a b‖ ≤ (M ^ 4) ^ l := by
    simpa [adjugate_fin_succ_eq_det_submatrix] using norm_det_le_of_entry_bound
      (A := A.submatrix b.succAbove a.succAbove) ((Nat.cast_le.2 l.le_succ).trans hl) fun _ _ ↦ hA ..
  calc ‖A.adjugate‖ ≤ ((l + 1 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ) * (M ^ 4) ^ l := by
        simpa using l2_opNorm_le_of_apply h_adj
    _ ≤ M ^ 2 * (M ^ 4) ^ l := by rw [sq]; gcongr

variable (Z) in
lemma oneSubNormSqInvCorner_le_one : oneSubNormSqInvCorner Z ≤ 1 :=
  sub_le_self 1 (sq_nonneg _)


/-- Sizes at a point of Ω, with two scales. Let `Z` be a complex matrix of size `n = ϱ + 1 ≤ ρ`
with entries of norm at most `ρ ^ 2`, and let `1 ≤ G` with `G⁻¹ ≤ 𝗀(Z)`. Then `Z` lies in Ω, and
every `T ≥ G ρ ^ (4 n)` bounds `‖Z⁻¹‖`, `‖Z‖` and `1 / ν(Z)` (`IsBoundedInCell`). Unlike
`isBoundedInCell_of_inv_le_gramDiscReal`, the entry bound `ρ ^ 2` and the floor `G⁻¹` of 𝗀 are
separate, so Cramer's rule raises only the entry scale `ρ` to the power `n`. -/
lemma isBoundedInCell_of_inv_le_gramDiscReal_two_scale {𝔰 : Shape} {ρ G T : ℝ}
    {Z : 𝔰.FrameMatrix} (h_disc : G⁻¹ ≤ gramDiscReal Z) (hG : 1 ≤ G) (hρ : 𝔰.n ≤ ρ)
    (hZ : ∀ a b : Fin (𝔰.ϱ + 1), ‖Z a b‖ ≤ ρ ^ 2) (hT : G * ρ ^ (4 * 𝔰.n) ≤ T) :
    IsBoundedInCell Z T := by
  -- In `G⁻¹ ≤ 𝗀(Z) = |det Z|² ν(Z)²` each factor is bounded above, so each is bounded below.
  have hρ1 : 1 ≤ ρ := (Nat.one_le_cast.2 𝔰.ϱ.succ_pos).trans hρ
  have h_pow (k : ℕ) (hk : k ≤ 4 * 𝔰.n) : G * ρ ^ k ≤ T :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ1 hk) (by positivity)).trans hT
  have h_mem : Z ∈ 𝔰.openCell := mem_openCell_iff.2 (h_disc.trans_lt' (by positivity))
  have hd : 0 < ‖Z.det‖ := norm_pos_iff.2 h_mem.1
  have hν := oneSubNormSqInvCorner_pos h_mem
  have h_inv : (‖Z.det‖ * √(oneSubNormSqInvCorner Z))⁻¹ ≤ G := by
    refine inv_le_of_inv_le₀ (by positivity) (le_of_sq_le_sq ?_ (by positivity))
    rw [mul_pow, sq_sqrt hν.le, ← gramDiscReal_eq_norm_det_sq_mul h_mem.1]
    exact (pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ hG) two_ne_zero).trans h_disc
  refine ⟨h_mem, ?_, (l2_opNorm_le_pow_four hρ hZ).trans ((le_mul_of_one_le_left (by positivity)
    hG).trans (h_pow 4 (by dsimp only [Shape.n]; omega))), ?_⟩
  · -- Cramer's rule: the entries of the adjugate are minors of size `𝔰.ϱ`, up to sign
    have h_det_inv : ‖Z.det‖⁻¹ ≤ G := (inv_anti₀ (by positivity) (mul_le_of_le_one_right hd.le
      ((Real.sqrt_le_sqrt (oneSubNormSqInvCorner_le_one Z)).trans_eq Real.sqrt_one))).trans h_inv
    rw [Z.inv_def, Ring.inverse_eq_inv', norm_smul, norm_inv]
    calc _ ≤ G * (ρ ^ 2 * (ρ ^ 4) ^ 𝔰.ϱ) := mul_le_mul h_det_inv
          (l2_opNorm_adjugate_le_of_entry_bound hρ hZ) (norm_nonneg _) (by positivity)
      _ = G * ρ ^ (2 + 4 * 𝔰.ϱ) := by ring
      _ ≤ T := h_pow _ (by dsimp only [Shape.n]; omega)
  · rw [mul_inv, inv_mul_le_iff₀ hd] at h_inv
    calc _ ≤ (ρ ^ 4) ^ 𝔰.n * G := h_inv.trans (by gcongr; exact norm_det_le_of_entry_bound hρ hZ)
      _ = G * ρ ^ (4 * 𝔰.n) := by ring
      _ ≤ T := h_pow _ le_rfl

/-- Sizes near a point of Ω, with two scales. Let `Z` be a complex matrix of size `n = ϱ + 1`, let
`8 n ≤ ρ`, let the entries of `Z` have norm at most `ρ ^ 2`, and let `1 ≤ G` with `G⁻¹ ≤ 𝗀(Z)`;
let `P ≥ 2 G ρ ^ (4 n)`. Every `Z'` at operator distance less than `(P ^ 6)⁻¹` from `Z` has
`𝗀(Z) / 2 ≤ 𝗀(Z')` and satisfies `IsBoundedInCell Z' P`. -/
lemma gramDiscReal_div_two_le_and_isBoundedInCell_two_scale {𝔰 : Shape} {ρ G P : ℝ}
    {Z Z' : 𝔰.FrameMatrix} (h_disc : G⁻¹ ≤ gramDiscReal Z) (hG : 1 ≤ G)
    (hρ : 8 * (𝔰.ϱ + 1) ≤ ρ) (hZ : ∀ a b : Fin (𝔰.ϱ + 1), ‖Z a b‖ ≤ ρ ^ 2)
    (hP : 2 * (G * ρ ^ (4 * 𝔰.n)) ≤ P) (hZ' : Z' ∈ ball Z (P ^ 6)⁻¹) :
    gramDiscReal Z / 2 ≤ gramDiscReal Z' ∧ IsBoundedInCell Z' P := by
  -- The number `P / 2` bounds the sizes at `Z`, and `Z'` is a small perturbation of `Z`.
  have hϱ : (0 : ℝ) ≤ 𝔰.ϱ := Nat.cast_nonneg _
  have hnρ : 𝔰.n ≤ ρ := (Nat.cast_succ 𝔰.ϱ).trans_le (by linarith)
  have hρ_one : 1 ≤ ρ := by linarith
  have h_half : G * ρ ^ (4 * 𝔰.n) ≤ P / 2 := by linarith
  have hρ_half : ρ ≤ P / 2 :=
    ((le_self_pow₀ hρ_one (by dsimp only [Shape.n]; omega)).trans
      (le_mul_of_one_le_left (by positivity) hG)).trans h_half
  have h_cell : IsBoundedInCell Z (P / 2) :=
    isBoundedInCell_of_inv_le_gramDiscReal_two_scale h_disc hG hnρ hZ h_half
  have hP_pos : 0 < P := by linarith
  have h_near : Z' ∈ ball Z ((P / 2) ^ 6)⁻¹ :=
    ball_subset_ball (by gcongr; linarith) hZ'
  refine ⟨h_cell.gramDiscReal_div_two_le (by linarith) (hnρ.trans hρ_half) h_near, ?_⟩
  simpa only [mul_div_cancel₀ P two_ne_zero] using h_cell.of_mem_ball (by linarith) h_near

theorem euclidean_enorm_sq_eq_sum {I : Type*} [Fintype I] (u : EuclideanSpace ℂ I) :
    ‖u‖ₑ ^ 2 = ∑ i : I, ‖u i‖ₑ ^ 2 := by
  simp [eNorm_eq_nnNorm, u.nnNorm_eq, ← ENNReal.coe_pow]

end New.RealPlace

/-!
## The open cell bound for a Bessel system

Let `γ` in `New.Shape.G₁` have its frame Gram matrix in the open cell, and let `X` be a Bessel
system (`New.BesselSystem`). For shifts `t` in `besselFixer`, the products of the values of
`X.besselFn` at `γ t y` and at `t y` form a kernel, which is integrated against `φ y` over a compact
set. The mean of its squared norm over the shifts is at most `∫ ‖φ‖² dν` for a finite measure `ν` of
total mass at most `pairingBoundSq`. In this part the letter `Ω` in the code denotes a subset of
`besselU0`.
-/

section OpenCellBound

open Finset Fintype Subgroup Matrix New.RealPlace MeasureTheory Norms.L2Operator ProbabilityTheory
  ENNReal Metric IdemSemiring Measure ComplexConjugate Fin

variable {𝔰 : New.Shape} {Z : 𝔰.FrameMatrix} {B : ℝ} {f : ℕ} (X : New.BesselSystem 𝔰 B f)

private lemma mul_conjTranspose_inclMatrix_apply {l m n : Type*} [Fintype m] [DecidableEq n]
    (M : Matrix l m ℂ) (u : m → n) (x : l) (j : n) :
    (M * (New.inclMatrix ℂ u)ᴴ) x j = ∑ k : m, if j = u k then M x k else 0 := by
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [conjTranspose_apply, New.inclMatrix, submatrix_apply, id_eq, Matrix.one_apply,
    apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero]

private lemma mul_frameCols_conjTranspose_eStar {l : Type*}
    (M : Matrix l (Fin (𝔰.ϱ + 1)) ℂ) (x : l) (a : Fin 𝔰.ϱ) :
    (M * 𝔰.frameColsᴴ) x (New.eStar a) = 0 := by
  simp [mul_conjTranspose_inclMatrix_apply]

private lemma mul_dualFrameCols_conjTranspose_eStar {l : Type*}
    (M : Matrix l (Fin (𝔰.ϱ + 1)) ℂ) (x : l) (a : Fin 𝔰.ϱ) :
    (M * 𝔰.dualFrameColsᴴ) x (New.eStar a) = M x a.castSucc := by
  rw [mul_conjTranspose_inclMatrix_apply, sum_univ_castSucc]
  simp only [snoc_castSucc, snoc_last, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, add_zero,
    Finset.sum_ite_eq, mem_univ]

variable (Z) in
/-- In the columns before the last, the ordinary rows of `sectionCoeff Zᴴ Z` have coefficient
`-1/2` and its last row vanishes. -/
private lemma sectionCoeff_apply_castSucc
    (i : Fin (𝔰.ϱ + 1)) (a : Fin 𝔰.ϱ) :
    sectionCoeff Zᴴ Z i a.castSucc =
      -(snoc (α := fun _ ↦ ℂ) 1 0 i * (2⁻¹ * Z⁻¹ i 𝔰.top * Zᴴ⁻¹ 𝔰.top a.castSucc)) := by
  induction i using Fin.lastCases with
  | last =>
    simpa [castSucc_ne_last] using sectionCoeff_conjTranspose_top_apply Zᴴ a.castSucc
  | cast i =>
    have h_conj : starRingEnd ℂ (Zᴴ⁻¹ 𝔰.top i.castSucc) = Z⁻¹ i.castSucc 𝔰.top := by
      rw [← conjTranspose_nonsing_inv]
      simp
    simpa [castSucc_ne_last, h_conj, mul_neg, mul_assoc] using
      sectionCoeff_conjTranspose_castSucc_apply Zᴴ i a.castSucc

/-- Let `Z` lie in the open cell `𝔰.openCell`: `Z` is invertible and the last diagonal entry of
`Z⁻¹` has absolute value less than 1. Let `γ_Z = gramSection Z`, an element of the unitary group
`G₁` of the hermitian form `h`, whose frame Gram matrix (the matrix of the products
`h(f_j, γ_Z f_l)`) is `Z`. Let `w` be in `besselU`, the group of block upper unitriangular elements
of `G₁`. Let `Z' = realFrameGram (w γ_Z)`, the matrix of the products `h(f_j, w γ_Z f_l)`. For `z`
in `G₁`, the column of `z⁻¹` at the basis vector `e*_a` (dual to `f_a = e_a`) is a combination of
the moved frames at `w γ_Z z` and at `z`, with coefficients built from the entries of `Z'ᴴ⁻¹`, `Z⁻¹`
and `Zᴴ⁻¹`. Here `BesselIndex` indexes the basis `e_a`, `x_j` (`j` in `κ`), `z₀`, `e*_a`, the frame
is `(f_i) = (e₁, …, e_ϱ, z₀)`, and `frameVector y i = y⁻¹ f_i`. -/
lemma New.inv_apply_eStar_eq_sum_frameVector
    (hZ_mem : Z ∈ 𝔰.openCell) {w : 𝔰.G₁} (hw : w ∈ besselU) (z : 𝔰.G₁) (a : Fin 𝔰.ϱ) :
    (WithLp.toLp 2 fun x : 𝔰.BesselIndex ↦ z⁻¹.val x (eStar a)) =
      ∑ i : Fin (𝔰.ϱ + 1), (realFrameGram (w * gramSection Z))ᴴ⁻¹ i a.castSucc •
          frameVector (w * (gramSection Z * z)) i +
        ∑ i : Fin 𝔰.ϱ, (2⁻¹ * Z⁻¹ i.castSucc (.last 𝔰.ϱ) * Zᴴ⁻¹ (.last 𝔰.ϱ) a.castSucc) •
          frameVector z i.castSucc := by
  -- Read the column off the formula `sectionMatrix` for `γ_Z` (`h_sec`), using that `w` acts on
  -- the frame by `frameMatrix w`, which cancels against the factor of `Z` (`h_frame`).
  set γ : 𝔰.G₁ := gramSection Z
  set Z' : 𝔰.FrameMatrix := realFrameGram (w * γ)
  have hZ : Z = (frameMatrix w)ᴴ * Z' :=
    (realFrameGram_gramSection hZ_mem).symm.trans (realFrameGram_eq_frameMatrix_mul _ hw)
  -- `V`, `N`, `L` are the matrices of `z⁻¹`, `(γ z)⁻¹`, `(w γ z)⁻¹`
  let V : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := z.val.val⁻¹
  let N : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := V * γ.val.val⁻¹
  let L : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := N * w.val.val⁻¹
  have hNγ : N * sectionMatrix Z Zᴴ = V := by simp [N, γ, ← coe_gramSection hZ_mem]
  have hLw : L * w.val.val = N := by simp [L]
  have h_sec : V = N + (V * 𝔰.frameCols - N * 𝔰.frameCols) * 𝔰.frameColsᴴ +
      ((N * 𝔰.frameCols * Zᴴ⁻¹ - V * 𝔰.frameCols * sectionCoeff Zᴴ Z) *
          diagLast (𝔰 := 𝔰) (1 - invCorner Z * invCorner Zᴴ).sqrt⁻¹ - N * 𝔰.dualFrameCols) *
        𝔰.dualFrameColsᴴ := by
    have h_cols : N * sectionFrame Z Zᴴ = V * 𝔰.frameCols := by
      rw [← sectionMatrix_mul_frameCols, ← Matrix.mul_assoc, hNγ]
    conv_lhs => rw [← hNγ, sectionMatrix]
    simp only [mul_add, mul_one, Matrix.mul_sub, ← Matrix.mul_assoc, h_cols]
  have h_frame : N * 𝔰.frameCols * Zᴴ⁻¹ = L * 𝔰.frameCols * Z'ᴴ⁻¹ := by
    have h_cancel : frameMatrix w * Zᴴ⁻¹ = Z'ᴴ⁻¹ := by
      rw [hZ, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_inv_rev]
      simp [det_eq_one_of_unitriangular (frameMatrix_unitriangular hw)]
    rw [← hLw, mul_inclMatrix, submatrix_mul_besselFrame hw, ← h_cancel, mul_inclMatrix,
      Matrix.mul_assoc]
  ext x
  have h_L_eq : L = (w * (γ * z))⁻¹.val.val := by
    dsimp only [L, N, V]
    rw [Subgroup.coe_inv, Matrix.coe_units_inv, Subgroup.coe_mul, Subgroup.coe_mul,
      Units.val_mul, Units.val_mul, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
  have h_V_eq : V = z⁻¹.val.val := by
    dsimp only [V]
    rw [Subgroup.coe_inv, Matrix.coe_units_inv]
  suffices h_main : V x (eStar a) = ∑ i, Z'ᴴ⁻¹ i a.castSucc * L x (𝔰.besselFrame i) +
      ∑ i : Fin 𝔰.ϱ, 2⁻¹ * Z⁻¹ i.castSucc (.last 𝔰.ϱ) * Zᴴ⁻¹ (.last 𝔰.ϱ) a.castSucc *
        V x (.inl i) by
    simp only [WithLp.ofLp_add, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, frameVector, ← h_L_eq, ← h_V_eq,
      Shape.besselFrame, snoc_castSucc]
    exact h_main
  -- the column of `𝔰.dualFrameColsᴴ` at `e*_a` selects the column `a`; that of `𝔰.frameColsᴴ` is 0
  have h_col : V x (eStar a) = (L * 𝔰.frameCols * Z'ᴴ⁻¹) x a.castSucc -
      (V * 𝔰.frameCols * sectionCoeff Zᴴ Z) x a.castSucc := by
    conv_lhs => rw [h_sec, h_frame]
    rw [Matrix.add_apply, Matrix.add_apply, mul_frameCols_conjTranspose_eStar, add_zero,
      mul_dualFrameCols_conjTranspose_eStar, Matrix.sub_apply, diagLast, Matrix.mul_diagonal]
    simp only [snoc_castSucc, Pi.one_apply, mul_one, Matrix.sub_apply, mul_inclMatrix,
      submatrix_apply, id_eq]
    ring
  rw [h_col, mul_inclMatrix, mul_inclMatrix, Matrix.mul_apply, Matrix.mul_apply, sub_eq_add_neg]
  congr 1
  · exact sum_congr rfl fun i _ ↦ by rw [submatrix_apply, id_eq, mul_comm]
  · rw [sum_univ_castSucc, sectionCoeff_apply_castSucc, snoc_last, zero_mul, neg_zero, mul_zero,
      add_zero, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [submatrix_apply, id_eq, Shape.besselFrame, snoc_castSucc, sectionCoeff_apply_castSucc,
      snoc_castSucc, Pi.one_apply, one_mul, mul_neg, neg_neg, mul_comm]


/-- Let `Z` lie in the open cell, `w ∈ besselU` and `8 * (ϱ + 1) ≤ R`, and let `Z⁻¹` and
`(realFrameGram (w * gramSection Z))⁻¹` have norm at most `R`. If the frame vectors at `z` and at
`w * (gramSection Z * z)` have norm at most `R`, then each column of `z⁻¹` at a dual vector
`eStar a` has norm at most `R ^ 4`. -/
private lemma New.norm_inv_apply_eStar_le {R : ℝ}
    {w z : 𝔰.G₁} (hZ_mem : Z ∈ 𝔰.openCell) (hw : w ∈ besselU)
    (hϱR : 8 * (𝔰.ϱ + 1) ≤ R) (hZ_inv : ‖Z⁻¹‖ ≤ R)
    (hZ'_norm : ‖(realFrameGram (w * gramSection Z))⁻¹‖ ≤ R)
    (hy : ∀ a : Fin (𝔰.ϱ + 1), ‖frameVector (w * (gramSection Z * z)) a‖ ≤ R)
    (hz : ∀ a : Fin (𝔰.ϱ + 1), ‖frameVector z a‖ ≤ R) (a : Fin 𝔰.ϱ) :
    ‖WithLp.toLp 2 fun x : 𝔰.BesselIndex ↦ z⁻¹.val x (eStar a)‖ ≤ R ^ 4 := by
  -- A column has norm at most `(ϱ + 1) R ^ 2 + ϱ R ^ 3 / 2 ≤ R ^ 4`.
  have hR : 1 ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) 𝔰.ϱ]
  have h_count : 𝔰.ϱ + 1 + 𝔰.ϱ * R / 2 ≤ R ^ 2 := by nlinarith only [hϱR, hR]
  have h_entry (A : 𝔰.FrameMatrix) (hA : ‖A‖ ≤ R) i j : ‖Aᴴ i j‖ ≤ R := by
    simpa using (norm_apply_le_l2_opNorm A j i).trans hA
  rw [inv_apply_eStar_eq_sum_frameVector hZ_mem hw, ← conjTranspose_nonsing_inv]
  calc _ ≤ ∑ i : Fin (𝔰.ϱ + 1), R * R + ∑ i : Fin 𝔰.ϱ, ‖(2⁻¹ : ℂ)‖ * R * R * R := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
          (sum_le_sum fun i _ ↦ ?_)) ((norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)))
        · rw [norm_smul]
          gcongr
          exacts [h_entry _ hZ'_norm _ _, hy i]
        · rw [← conjTranspose_nonsing_inv, norm_smul, norm_mul, norm_mul]
          gcongr
          exacts [(norm_apply_le_l2_opNorm _ _ _).trans hZ_inv, h_entry _ hZ_inv _ _, hz _]
    _ ≤ R ^ 4 := by simp; nlinarith [mul_le_mul_of_nonneg_left h_count (sq_nonneg R)]


/-- Two-scale version of `norm_inv_realFrameGram_mul_gramSection_le`. Let `w ∈ besselU`, let `Z` lie
in the open cell with `G⁻¹ ≤ gramDiscReal Z` and `1 ≤ G`, and let `𝔰.n ≤ ρ` and
`G ρ ^ (4 n) ≤ R`. If the frame vectors at `z` and at `w * (gramSection Z * z)` have norm at most
`ρ`, then `Z' = realFrameGram (w * gramSection Z)` satisfies `‖Z'⁻¹‖ ≤ R`. -/
private lemma New.norm_inv_realFrameGram_mul_gramSection_le_two_scale {𝔰 : Shape} {ρ G R : ℝ}
    {Z : 𝔰.FrameMatrix} {w z : 𝔰.G₁} (hZ_mem : Z ∈ 𝔰.openCell) (hw : w ∈ besselU)
    (h_disc : G⁻¹ ≤ gramDiscReal Z) (hG : 1 ≤ G) (hnρ : 𝔰.n ≤ ρ)
    (hR : G * ρ ^ (4 * 𝔰.n) ≤ R) (hz : z ∈ frameBox ρ)
    (hy : ∀ a : Fin (𝔰.ϱ + 1), ‖frameVector (w * (gramSection Z * z)) a‖ ≤ ρ) :
    ‖(realFrameGram (w * gramSection Z))⁻¹‖ ≤ R := by
  -- `Z'` has entries at most `ρ ^ 2` and the same `gramDiscReal` as `Z`; this bounds its inverse.
  have hρ : 1 ≤ ρ := (Nat.one_le_cast.2 𝔰.ϱ.succ_pos).trans hnρ
  set y : 𝔰.G₁ := w * (gramSection Z * z) with hy_def
  set Z' : 𝔰.FrameMatrix := realFrameGram (w * gramSection Z)
  have h_disc_eq : gramDiscReal Z' = gramDiscReal Z := by
    have h1 := Filling.frameDisc_frameGram_inv_mul_mul_of_mem_besselU
      (γ := w * gramSection Z) hw (one_mem _) 1
    rw [inv_mul_cancel_left, mul_one] at h1
    change frameDisc 1 (realFrameGram (gramSection Z)) = frameDisc 1 Z' at h1
    rw [realFrameGram_gramSection hZ_mem] at h1
    exact congrArg Complex.re h1.symm
  have h_entry (a b : Fin (𝔰.ϱ + 1)) : ‖Z' a b‖ ≤ ρ ^ 2 := by
    have hz_eq : (w * gramSection Z)⁻¹ * y = z := by
      rw [hy_def, ← mul_assoc w, inv_mul_cancel_left]
    refine (norm_realFrameGram_le_mul (w * gramSection Z) y a b).trans ?_
    rw [hz_eq, sq]
    exact mul_le_mul (hy a) (hz b) (norm_nonneg _) (zero_le_one.trans hρ)
  exact (isBoundedInCell_of_inv_le_gramDiscReal_two_scale (h_disc.trans_eq h_disc_eq.symm) hG hnρ
    h_entry hR).norm_inv_le

/-- A bound for `‖z‖` from the length of `γ_Z z`, with two scales. Let `n = 𝔰.n = ϱ + 1`,
`8 n ≤ ρ`, `1 ≤ G` and `G ρ ^ (4 n) ≤ R`. Let `G⁻¹ ≤ gramDiscReal Z`, so that `Z` lies in the open
cell, and let `‖Z⁻¹‖ ≤ R`. Suppose that the vectors `z⁻¹ f_a` of the moved frame have norm at most
`ρ` (`frameBox`) and that `besselLength (γ_Z z)` is at most `ρ`. Then the operator norm of `z` is at
most `R ^ 5`. -/
lemma New.norm_le_of_besselLength_gramSection_mul_le_two_scale {𝔰 : Shape} {ρ G R : ℝ}
    {Z : 𝔰.FrameMatrix} {z : 𝔰.G₁} (h_size_le : 8 * (𝔰.ϱ + 1) ≤ ρ) (hG : 1 ≤ G)
    (hR_le : G * ρ ^ (4 * 𝔰.n) ≤ R) (h_disc : G⁻¹ ≤ gramDiscReal Z) (hZ_inv : ‖Z⁻¹‖ ≤ R)
    (hz : z ∈ frameBox ρ) (h_length : besselLength (gramSection Z * z) ≤ ρ) :
    ‖(z : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ R ^ 5 := by
  have hρ : 1 ≤ ρ := by linarith
  have hnρ : 𝔰.n ≤ ρ := (Nat.cast_succ 𝔰.ϱ).trans_le (by linarith)
  have hρR : ρ ≤ R :=
    ((le_self_pow₀ hρ (by dsimp only [Shape.n]; omega)).trans
      (le_mul_of_one_le_left (by positivity) hG)).trans hR_le
  have hZ_mem : Z ∈ 𝔰.openCell := mem_openCell_iff.2 (h_disc.trans_lt' (by positivity))
  have hR : 1 ≤ R := hρ.trans hρR
  obtain ⟨w, hw, hw_le⟩ := exists_norm_le_of_besselLength_le h_length
  have hy (a : Fin (𝔰.ϱ + 1)) : ‖frameVector (w * (gramSection Z * z)) a‖ ≤ ρ :=
    (norm_frameVector_le a).trans hw_le
  -- `Z' = realFrameGram (w γ_Z)` has the same `gramDiscReal` as `Z`, so `‖Z'⁻¹‖ ≤ R`; hence each
  -- column of `z⁻¹` at a dual vector has norm at most `R ^ 4`
  have h_col := norm_inv_apply_eStar_le hZ_mem hw (h_size_le.trans hρR) hZ_inv
    (norm_inv_realFrameGram_mul_gramSection_le_two_scale hZ_mem hw h_disc hG hnρ hR_le hz hy)
    (fun i ↦ (hy i).trans hρR) (fun i ↦ (hz i).trans hρR)
  calc _ ≤ ‖(z : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ + 1 := by linarith
    _ ≤ 8 * (𝔰.ϱ + 1) * R ^ 4 := norm_add_one_le_of_mem_frameBox z
        (fun a ↦ (hz a).trans (hρR.trans (le_self_pow₀ hR four_ne_zero))) (one_le_pow₀ hR) h_col
    _ ≤ R ^ 5 := (mul_le_mul_of_nonneg_right (h_size_le.trans hρR) (by positivity)).trans_eq
        (pow_succ' R 4).symm

/-- Let `W` be a Bessel function on the unitary group `G₁` with values in `ℂ^I`. It is bounded and
measurable. Under left translation it transforms in two ways: by the character
`n ↦ wave (simpleRootSum n)` of the block unitriangular subgroup `besselU`, where `simpleRootSum n`
is the sum of the entries of `n` just above the diagonal on the frame; and by the unitary
representation `rep` of the unitary group `U(κ)` of the positive definite middle part. Let `ψ` be
integrable and let `s, t` lie in the Bessel subgroup `besselS`, which these two groups generate. The
squared Hilbert–Schmidt norm of the integral of `ψ y * W (s * g * y) ⊗ conj (W (t * y))` does not
depend on `s` and `t`. It equals the sum of the squared norms of the columns at `s = t = 1`. -/
lemma New.sum_enorm_sq_integral_mul_star {I : Type*} [Fintype I] [DecidableEq I]
    {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ} {W : 𝔰.G₁ → EuclideanSpace ℂ I}
    (hW : IsBesselFunction rep W) {ψ : 𝔰.G₁ → ℂ} (hψ : Integrable ψ) {s t : 𝔰.G₁}
    (hs : s ∈ besselS) (ht : t ∈ besselS) (g : 𝔰.G₁) :
    ∑ i : I × I, ‖∫ y : 𝔰.G₁, ψ y * (W (s * g * y) i.1 * star (W (t * y) i.2))‖ₑ ^ 2 =
      ∑ j : I, ‖∫ y : 𝔰.G₁, (ψ y * star (W y j)) • W (g * y)‖ₑ ^ 2 := by
  -- the norm of a mean of `W` is invariant under `besselS`; read this in coordinates
  have h_coord {β : 𝔰.G₁ → ℂ} (hβ : Integrable β) (b : 𝔰.G₁) :
      ‖∫ y, β y • W (b * y)‖ₑ ^ 2 = ∑ i, ‖∫ y, β y * W (b * y) i‖ₑ ^ 2 := by
    simp only [euclidean_enorm_sq_eq_sum, eval_integral_piLp (hW.integrable_smul hβ b).eval_piLp,
      PiLp.smul_apply, smul_eq_mul]
  have h_invariant {β : 𝔰.G₁ → ℂ} (hβ : Integrable β) {a : 𝔰.G₁} (ha : a ∈ besselS) (b : 𝔰.G₁) :
      ∑ i, ‖∫ y, β y * W (a * b * y) i‖ₑ ^ 2 = ∑ i, ‖∫ y, β y * W (b * y) i‖ₑ ^ 2 := by
    rw [← h_coord hβ, hW.enorm_integral_besselS_mul ha, h_coord hβ]
  -- each row: conjugate the integrals and remove `t`
  have h_row (i : I) : ∑ j, ‖∫ y, ψ y * (W (s * g * y) i * star (W (t * y) j))‖ₑ ^ 2 =
      ∑ j, ‖∫ y, ψ y * star (W y j) * W (s * g * y) i‖ₑ ^ 2 := by
    have h_int : Integrable fun y ↦ star (ψ y * W (s * g * y) i) :=
      Complex.conjCLE.integrable_comp_iff.mpr ((hW.integrable_smul hψ (s * g)).eval_piLp i)
    have h_conj : ∑ j, ‖∫ y, conj (star (ψ y * W (s * g * y) i) * W (t * 1 * y) j)‖ₑ ^ 2 =
        ∑ j, ‖∫ y, conj (star (ψ y * W (s * g * y) i) * W (1 * y) j)‖ₑ ^ 2 := by
      simp only [integral_conj, RCLike.eNorm_conj, h_invariant h_int ht 1]
    have row_mul (a b c : ℂ) : conj (star (a * b) * c) = a * (b * star c) := by
      rw [map_mul, Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_assoc]
    have row_swap (y : 𝔰.G₁) (j : I) :
        ψ y * star (W y j) * W (s * g * y) i = ψ y * (W (s * g * y) i * star (W y j)) := by
      rw [mul_right_comm, mul_assoc]
    simpa only [mul_one, one_mul, row_mul, row_swap] using h_conj
  -- each column: remove `s`
  have h_int (j : I) : Integrable fun y ↦ ψ y * star (W y j) :=
    hψ.mul_of_top_left (hW.memLp_top.eval_piLp j).star
  rw [sum_prod_type, sum_congr rfl fun i _ ↦ h_row i, Finset.sum_comm]
  exact sum_congr rfl fun j _ ↦ (h_invariant (h_int j) hs g).trans (h_coord (h_int j) g).symm

/-- Let `0 < 𝗀(Z)`, where 𝗀(Z) = |det Z|² − |D_ϱ|² is `gramDiscReal`, D_ϱ the leading principal
minor of order ϱ. If the entries of `Z` have norm at most `ρ ^ 2` and `n ≤ ρ`, where `n = ϱ + 1` is
the size of `Z`, then `𝗀(Z) ≤ ρ ^ (8 n)`. -/
lemma New.gramDiscReal_le_pow {ρ : ℝ} (hZ : 0 < gramDiscReal Z)
    (hρ_n : 𝔰.n ≤ ρ) (hZρ : ∀ a c : Fin (𝔰.ϱ + 1), ‖Z a c‖ ≤ ρ ^ 2) :
    gramDiscReal Z ≤ ρ ^ (8 * 𝔰.n) := by
  calc gramDiscReal Z = ‖Z.det‖ ^ 2 * oneSubNormSqInvCorner Z :=
         gramDiscReal_eq_norm_det_sq_mul (mem_openCell_iff.2 hZ).1
    _ ≤ ((ρ ^ 4) ^ 𝔰.n) ^ 2 * 1 :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_det_le_of_entry_bound hρ_n hZρ) 2)
          (oneSubNormSqInvCorner_le_one Z)
          (oneSubNormSqInvCorner_pos (mem_openCell_iff.2 hZ)).le (sq_nonneg _)
    _ = ρ ^ (8 * 𝔰.n) := by
        rw [mul_one, ← pow_mul, ← pow_mul, show 4 * (𝔰.n * 2) = 8 * 𝔰.n by omega]

/-- If `0 < 𝗀(Z)` and `1 ≤ ρ`, then `(ρ ^ N / 𝗀(Z))⁻¹ ≤ 𝗀(Z)`; here 𝗀(Z) is `gramDiscReal Z`, the
number |det Z|² − |D_ϱ|² with D_ϱ the leading principal minor of order ϱ. -/
lemma New.inv_pow_div_gramDiscReal_le {ρ : ℝ}
    (hZ : 0 < gramDiscReal Z) (hρ_one : 1 ≤ ρ) (N : ℕ) :
    (ρ ^ N / gramDiscReal Z)⁻¹ ≤ gramDiscReal Z :=
  (inv_div _ _).trans_le (div_le_self hZ.le (one_le_pow₀ hρ_one))


/-- Let `W = X.besselFn .full` be the Bessel function of a Bessel system `X` before its cut, with
values in `ℂ^I`, `I = X.Index`; the scale `B` and the rate of decay `f` of `X` do not enter the
bound. Let `A` be a measurable set of elements of operator norm at most `R`, `1 ≤ R`, in `G₁`, the
unitary group of the form with middle block `middleGram 1 = diag(1, …, 1, -1)`. Suppose that for
every `y` the set of `u` in the frame-fixing unipotent subgroup `besselU0` with `u y ∈ A` has Haar
measure (`besselHaar₀`) at most `K`. Then `∫_A ‖W‖ ^ 2 ≤ K (2 R²) ^ (2 n²) |I|`, where
`n = 𝔰.n = ϱ + 1`. -/
lemma New.BesselSystem.lintegral_indicator_mul_enorm_sq_le
    {A : Set 𝔰.G₁} {R : ℝ} {K : ℝ≥0∞} (hA : MeasurableSet A) (hR : 1 ≤ R)
    (hA_norm : ∀ y ∈ A, ‖(y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ R)
    (h_fibre : ∀ y : 𝔰.G₁, ∫⁻ u : besselU0 (T := 𝔰.middleGram (1 : ℂ)),
      A.indicator 1 (u * y) ∂𝔰.besselHaar₀ ≤ K) :
    ∫⁻ y : 𝔰.G₁, A.indicator 1 y * ‖X.besselFn .full y‖ₑ ^ 2 ≤
      K * .ofReal ((2 * (R * R)) ^ (2 * 𝔰.n ^ 2)) * card X.Index := by
  have hW : IsBesselFunction X.rep (X.besselFn .full) := X.isCutPair.isBesselFunction .full
  -- an `s` with `y` and `s * y` in `A` has norm at most `R * R`, so its entries lie in a disc
  have h_frame (y : 𝔰.G₁) (hy : A.indicator (1 : 𝔰.G₁ → ℝ≥0∞) y ≠ 0) (s : 𝔰.G₁) (_ : s ∈ besselU)
      (hsy : A.indicator (1 : 𝔰.G₁ → ℝ≥0∞) (s * y) ≠ 0) (a b : Fin (𝔰.ϱ + 1)) :
      ‖frameMatrix s a b‖ ≤ R * R :=
    (norm_apply_le_l2_opNorm _ (𝔰.besselFrame a) (𝔰.besselFrame b)).trans <| by
      simpa using norm_mul_le_of_le (hA_norm _ (Set.mem_of_indicator_ne_zero hsy))
        ((U.norm_inv y).trans_le (hA_norm y (Set.mem_of_indicator_ne_zero hy)))
  have h_invariant : besselS.FixesLeft fun y : 𝔰.G₁ ↦ ‖X.besselFn .full y‖ₑ ^ 2 :=
    fun s hs y ↦ by dsimp only; rw [hW.enorm_besselS_mul hs]
  -- unfold along `besselU0` (`h_fibre`), then along the frame entries, which lie in discs
  have h_le := lintegral_mul_le_of_frameMatrix_le (hW.stronglyMeasurable.eNorm.pow_const 2)
    (measurable_one.indicator hA) h_invariant h_fibre h_frame (one_le_mul_of_one_le_of_one_le hR hR)
  rwa [X.isCutPair.lintegral_sq_full_eq] at h_le

/-- Let `W` be a continuous Bessel function on the unitary group `G₁`. Let `A` be compact, `g`
measurable, and `s` and all `t x` in the Bessel subgroup `besselS`. Suppose that
`∫_S ‖∫ β y • W (g x * y)‖² dμ(x) ≤ K ∫ ‖β‖²` for all measurable integrable weights `β` that vanish
off `A`. Then the kernel `W (s * g x * y) ⊗ conj (W (t x * y))`, integrated against volume on `A`,
has operator norm at most one (`IsL2Contraction`) from `L²` of `(μ S)⁻¹ K` times the measure of
density `‖W‖²` on `A` to `L²` of `μ` conditioned on `S`. -/
lemma New.isL2Contraction_of_columns {I : Type*} [Fintype I] [DecidableEq I]
    {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ} {W : C(𝔰.G₁, EuclideanSpace ℂ I)}
    (hW : IsBesselFunction rep W) {A : Set 𝔰.G₁} (hA : IsCompact A)
    {T : Type*} [MeasurableSpace T] {μ : Measure T} {S : Set T} {s : 𝔰.G₁} {g t : T → 𝔰.G₁}
    (hs : s ∈ besselS) (ht : ∀ x : T, t x ∈ besselS) (hg : Measurable g) {K : ℝ≥0∞}
    (h_bound : ∀ β : 𝔰.G₁ → ℂ, Measurable β → Integrable β → Function.support β ⊆ A →
      ∫⁻ x : T in S, ‖∫ y : 𝔰.G₁, β y • W (g x * y)‖ₑ ^ 2 ∂μ ≤ K * ∫⁻ y : 𝔰.G₁, ‖β y‖ₑ ^ 2) :
    IsL2Contraction μ[|S] (volume.restrict A)
      (((μ S)⁻¹ * K) • volume.withDensity fun y : 𝔰.G₁ ↦ A.indicator 1 y * ‖W y‖ₑ ^ 2)
      fun (i : I × I) (x : T) (y : 𝔰.G₁) ↦ W (s * g x * y) i.1 * conj (W (t x * y) i.2) := by
  -- Apply `h_bound` column by column, to the weights `β j`.
  intro φ C hφ hC
  have hA_meas : MeasurableSet A := hA.measurableSet
  have hψ : Integrable (A.indicator φ) := (volume.integrableOn_of_bounded hA.measure_ne_top
    hφ.aestronglyMeasurable (.of_forall hC)).integrable_indicator hA_meas
  let β (j : I) (y : 𝔰.G₁) : ℂ := A.indicator φ y * star (W y j)
  have hβ_meas (j : I) : Measurable (β j) :=
    (hφ.indicator hA_meas).mul
      (continuous_star.comp ((PiLp.continuous_apply 2 _ j).comp W.continuous)).measurable
  have hβ (j : I) : Integrable (β j) := hψ.mul_of_top_left (hW.memLp_top.eval_piLp j).star
  have h_columns (x : T) :
      ∑ i : I × I, ‖∫ y in A, φ y * (W (s * g x * y) i.1 * star (W (t x * y) i.2))‖ₑ ^ 2 =
        ∑ j, ‖∫ y, β j y • W (g x * y)‖ₑ ^ 2 := by
    simp only [← integral_indicator hA_meas, Set.indicator_mul_left]
    exact sum_enorm_sq_integral_mul_star hW hψ hs (ht x) (g x)
  have h_column (j : I) :
      ∫⁻ x in S, ‖∫ y, β j y • W (g x * y)‖ₑ ^ 2 ∂μ ≤ K * ∫⁻ y, ‖β j y‖ₑ ^ 2 :=
    h_bound (β j) (hβ_meas j) (hβ j) fun y hy ↦
      Set.mem_of_indicator_ne_zero (left_ne_zero_of_mul hy)
  have h_dens_meas : Measurable fun y : 𝔰.G₁ ↦ A.indicator 1 y * ‖W y‖ₑ ^ 2 :=
    (measurable_one.indicator hA_meas).mul
      ((continuous_eNorm.comp W.continuous).measurable.pow_const 2)
  have h_weight : ∑ j, ∫⁻ y, ‖β j y‖ₑ ^ 2 =
      ∫⁻ y, ‖φ y‖ₑ ^ 2 ∂volume.withDensity fun y ↦ A.indicator 1 y * ‖W y‖ₑ ^ 2 := by
    rw [← lintegral_finsetSum' _ fun j _ ↦ (hβ j).aestronglyMeasurable.eNorm.pow_const 2,
      lintegral_withDensity_eq_lintegral_mul _ h_dens_meas (hφ.eNorm.pow_const 2)]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ A <;>
      simp [hy, β, euclidean_enorm_sq_eq_sum, mul_sum, mul_pow, mul_comm, Complex.star_def]
  have h_col_meas (j : I) : Measurable fun x : T ↦ ‖∫ y : 𝔰.G₁, β j y • W (g x * y)‖ₑ ^ 2 :=
    (continuous_eNorm.measurable.comp <| New.measurable_integral <|
      ((hβ_meas j).comp measurable_snd).smul <|
        W.continuous.measurable.comp
          ((hg.comp measurable_fst).mul measurable_snd)).pow_const 2
  calc ∫⁻ x, ∑ i : I × I, ‖∫ y in A, φ y * (W (s * g x * y) i.1 * star (W (t x * y) i.2))‖ₑ ^ 2
        ∂μ[|S]
      = (μ S)⁻¹ * ∑ j : I, ∫⁻ x in S, ‖∫ y, β j y • W (g x * y)‖ₑ ^ 2 ∂μ := by
        rw [lintegral_congr h_columns, ProbabilityTheory.cond, lintegral_smul_measure,
          smul_eq_mul, lintegral_finsetSum _ fun j _ ↦ h_col_meas j]
    _ ≤ (μ S)⁻¹ * ∑ j : I, (K * ∫⁻ y, ‖β j y‖ₑ ^ 2) :=
        mul_le_mul' le_rfl (sum_le_sum fun j _ ↦ h_column j)
    _ = ∫⁻ y, ‖φ y‖ₑ ^ 2 ∂(((μ S)⁻¹ * K) •
          volume.withDensity fun y : 𝔰.G₁ ↦ A.indicator 1 y * ‖W y‖ₑ ^ 2) := by
        rw [← mul_sum, h_weight, lintegral_smul_measure, smul_eq_mul, ← mul_assoc]

variable (𝔰) in
/-- The pairs `(h, v)` with `h` in the unitary group `U(κ)` of the positive definite middle part and
`v` in the frame-fixing unipotent subgroup `besselU0` of `G₁`. -/
abbrev New.Shape.FixerFactors : Type :=
  U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × (𝔰.middleGram (1 : ℂ)).besselU0

/-- Schur's bound at the section `γ_Z = gramSection Z`, in operator form, for the uncut function
`W = X.besselFn .full` of a Bessel system `X` with scale `B`. For `P ≥ B ^ 5` the field
`X.hasSchurBound` gives `HasSchurBound` with the two constants `P` and `D = |I| / X.deg`: `W` and
its right derivatives `V` of each order `l ≤ 2 n²` are Bessel functions, and `φ ↦ ∫ φ(y) V(g y) dy`
has squared norm at most `P ^ (2 l) D` as a map from `L²(G₁)` to functions of `g` in
`L²(besselU∖G₁)` (`SchurLe`). Here `n = ϱ + 1` and `I = X.Index`.

Let `8 r ≤ P` and `B ^ 5 ≤ P`, where `r` is the size of the matrices in `G₁`, and let `0 < c`. On
the ball of radius `(P ^ 6)⁻¹` about `Z`, let `c ≤ gramDiscReal Y` and `IsBoundedInCell Y P` hold.
Let `A` be a compact set of norm at most `P ^ 20` that contains a subset `Ω` of the frame-fixing
unipotent subgroup `besselU0`, and let `s` and all `t x` lie in the Bessel subgroup. Let `μ` be
`openCellConst · c ^ (|κ| - 1)` times Haar measure (`fixerMeasure`) on the pairs `x = (h, v)` in
`U(κ) × besselU0` (`FixerFactors`). Let `K = P ^ (2000 n²) D`.

For `x` drawn from `m`, which is `μ` conditioned on `v ∈ Ω`, put `k_(i,j)(x, y) = W_i (s γ_Z (v h)⁻¹
y) · conj (W_j (t x * y))`. Then `IsL2Contraction` says that, for bounded measurable `φ`, the mean
over `m` of `∑_(i,j) |∫_A φ(y) k_(i,j)(x, y) dy|²` is at most `∫ |φ|²` with respect to
`(μ (U(κ) × Ω))⁻¹ K` times the measure of density `‖W‖²` on `A`. -/
lemma New.BesselSystem.isL2Contraction_gramSection {P c : ℝ}
    (hP : 8 * 𝔰.r ≤ P) (hBP : B ^ 5 ≤ P) (hc : 0 < c)
    (h_ball : ∀ {Y : 𝔰.FrameMatrix},
      Y ∈ ball Z (P ^ 6)⁻¹ → c ≤ gramDiscReal Y ∧ IsBoundedInCell Y P)
    {A : Set 𝔰.G₁} (hA : IsCompact A)
    (hA_norm : ∀ y ∈ A, ‖(y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ P ^ 20)
    {Ω : Set (𝔰.middleGram (1 : ℂ)).besselU0} (hΩ : ∀ v ∈ Ω, (v : 𝔰.G₁) ∈ A) {s : 𝔰.G₁}
    (hs : s ∈ besselS) {t : 𝔰.FixerFactors → 𝔰.G₁} (ht : ∀ x : 𝔰.FixerFactors, t x ∈ besselS)
    {μ : Measure 𝔰.FixerFactors} (hμ : μ = 𝔰.fixerMeasure c)
    {K : ℝ≥0∞} (hK : K = .ofReal (P ^ (2000 * 𝔰.n ^ 2)) * (.ofReal X.deg⁻¹ * card X.Index)) :
    IsL2Contraction μ[|.univ ×ˢ Ω] (volume.restrict A)
      (((μ (.univ ×ˢ Ω))⁻¹ * K) •
        volume.withDensity fun y : 𝔰.G₁ ↦ A.indicator 1 y * ‖X.besselFn .full y‖ₑ ^ 2)
      fun (i : X.Index × X.Index) (x : 𝔰.FixerFactors) (y : 𝔰.G₁) ↦
        X.besselFn .full (s * (gramSection Z * (x.2 * embedH x.1)⁻¹) * y) i.1 *
          conj (X.besselFn .full (t x * y) i.2) := by
  let g₀ (x : 𝔰.FixerFactors) : 𝔰.G₁ := gramSection Z * (x.2 * embedH x.1)⁻¹
  have hg₀_meas : Measurable g₀ :=
    (continuous_const.fun_mul
      ((continuous_subtypeVal.comp continuous_snd).fun_mul
        (continuous_embedH.comp continuous_fst)).inv).measurable
  have hΩ_ball : .univ ×ˢ Ω ⊆ 𝔰.fixerBall (P ^ 20) :=
    fun x hx ↦ Shape.mem_fixerBall.2 (hA_norm x.2 (hΩ x.2 hx.2))
  have h_schur (β : 𝔰.G₁ → ℂ) (hβ_meas : Measurable β) (hβ_int : Integrable β)
      (hβ_supp : Function.support β ⊆ A) :
      ∫⁻ x in .univ ×ˢ Ω, ‖∫ y, β y • X.besselFn .full (g₀ x * y)‖ₑ ^ 2 ∂μ ≤
        K * ∫⁻ y, ‖β y‖ₑ ^ 2 := by
    refine (lintegral_mono_set hΩ_ball).trans ?_
    rw [hμ, hK]
    exact lintegral_gramSection_integral_le hP (X.hasSchurBound P hBP) hc
      (fun Y hY ↦ (h_ball hY).1) (fun Y hY ↦ (h_ball hY).2) hβ_meas hβ_int
      fun y hy ↦ hA_norm y (hβ_supp hy)
  exact isL2Contraction_of_columns (X.isCutPair.isBesselFunction .full) hA hs ht hg₀_meas h_schur


/-- Let `a, b, p ≥ 0` and `c, δ > 0` be real, `d` natural. If `m ≤ a ω b d` in `ℝ≥0∞` with `ω`
finite and nonzero, then `ω` cancels: `(c ω)⁻¹ · (p d / δ) · m ≤ p a b d² / (δ c)` as reals. -/
lemma New.toReal_inv_mul_mul_le {m ω : ℝ≥0∞} {a b c p δ : ℝ} {d : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 < c) (hp : 0 ≤ p) (hδ : 0 < δ) (hω_zero : ω ≠ 0) (hω_top : ω ≠ ∞)
    (hm : m ≤ .ofReal a * ω * .ofReal b * d) :
    ((.ofReal c * ω)⁻¹ * (.ofReal p * (.ofReal δ⁻¹ * d)) * m).toReal ≤
      p * (a * b) * (d ^ 2 / (δ * c)) := by
  have h_ne_top : .ofReal a * ω * .ofReal b * d ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ofReal_ne_top hω_top)
      ofReal_ne_top) (natCast_ne_top d)
  rw [ENNReal.toReal_mul]
  refine (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono h_ne_top hm)
    ENNReal.toReal_nonneg).trans_eq ?_
  have hω_pos : 0 < ω.toReal := toReal_pos hω_zero hω_top
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, toReal_ofReal ha, toReal_ofReal hb,
    toReal_ofReal hc.le, toReal_ofReal hp, toReal_ofReal (inv_nonneg.2 hδ.le), toReal_natCast]
  field_simp [hc.ne', hδ.ne', hω_pos.ne']


/-- Two-scale version of `norm_inv_mul_le_of_besselLength_le`: with `8 n ≤ ρ`, `1 ≤ G`,
`G ρ ^ (4 n) ≤ R`, `G⁻¹ ≤ gramDiscReal Z` and `‖Z⁻¹‖ ≤ R`, if `z ∈ frameBox ρ` and
`besselLength (s γ_Z (v h)⁻¹ z) ≤ ρ`, then the operator norm of `v⁻¹ z` is at most `R ^ 5`. -/
lemma New.norm_inv_mul_le_of_besselLength_le_two_scale {𝔰 : Shape} {ρ G R : ℝ}
    {Z : 𝔰.FrameMatrix} {s v z : 𝔰.G₁} {h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)}
    (h_size_le : 8 * (𝔰.ϱ + 1) ≤ ρ) (hG : 1 ≤ G) (hR_le : G * ρ ^ (4 * 𝔰.n) ≤ R)
    (h_disc : G⁻¹ ≤ gramDiscReal Z) (hZ_inv : ‖Z⁻¹‖ ≤ R)
    (hs : s ∈ besselS) (hv : v ∈ besselU0) (hz : z ∈ frameBox ρ)
    (h_length : besselLength (s * (gramSection Z * (v * embedH h)⁻¹) * z) ≤ ρ) :
    ‖((v⁻¹ * z : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ R ^ 5 := by
  have h_box : (v * embedH h)⁻¹ * z ∈ frameBox ρ := fun a ↦ by
    simpa only [frameVector_mul_of_mem_besselFixer (inv_mem (mul_embedH_mem_besselFixer hv h))]
      using hz a
  rw [mul_assoc, besselLength_besselS_mul hs, mul_assoc] at h_length
  rw [show v⁻¹ * z = embedH h * ((v * embedH h)⁻¹ * z) by
    rw [_root_.mul_inv_rev, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul], norm_embedH_mul]
  exact norm_le_of_besselLength_gramSection_mul_le_two_scale h_size_le hG hR_le h_disc hZ_inv
    h_box h_length

/-- Let `realFrameGram γ`, the matrix of the products `h(f_j, γ f_l)` of the frame
`(f_i) = (e₁, …, e_ϱ, z)` with its translate by `γ`, lie in the open cell `𝔰.openCell`. This means
it is invertible and its inverse has last diagonal entry of absolute value less than 1. Let
`γ_Z = gramSection (realFrameGram γ)` be its section. Then there are `s` in the Bessel subgroup
`besselS` and a measurable map `t`. The map `t` goes from `FixerFactors` (pairs `(h, v)` in
`U(κ) × besselU0`) into the fixer `besselFixer`, the elements fixing each frame vector. They satisfy
`γ t(h, v) = s γ_Z (v h)⁻¹` for all `h` and `v`. -/
lemma New.exists_mul_eq_mul_gramSection_mul {γ : 𝔰.G₁}
    (hγ : realFrameGram γ ∈ 𝔰.openCell) :
    ∃ s ∈ besselS, ∃ t : 𝔰.FixerFactors → 𝔰.G₁,
      Measurable t ∧
      (∀ x : 𝔰.FixerFactors, t x ∈ besselFixer) ∧
      ∀ x : 𝔰.FixerFactors,
        γ * t x = s * (gramSection (realFrameGram γ) * (x.2 * embedH x.1)⁻¹) := by
  -- Write `γ = u k γ_Z (u' k')⁻¹`, and take `s = u k` and `t(h, v) = u' k' h⁻¹ v⁻¹`.
  obtain ⟨u, k, u', k', hγ_eq⟩ := exists_eq_mul_gramSection_mul (Z := realFrameGram γ) hγ rfl
  have ht_meas : Measurable fun x : 𝔰.FixerFactors ↦
      unipotentOf u' * embedH (k' * x.1⁻¹) * (x.2⁻¹ : besselU0) :=
    ((continuous_const.fun_mul
      (continuous_embedH.comp (continuous_const.fun_mul continuous_fst.inv))).fun_mul
      (continuous_subtypeVal.comp continuous_snd).inv).measurable
  refine ⟨unipotentOf u * embedH k,
    mem_besselS_of_mem_besselFixer (mul_embedH_mem_besselFixer (unipotentOf_mem_besselU0 u) k),
    fun x ↦ unipotentOf u' * embedH (k' * x.1⁻¹) * (x.2⁻¹ : besselU0), ht_meas,
    fun (h, v) ↦ mul_mem (mul_embedH_mem_besselFixer (unipotentOf_mem_besselU0 u') _)
      (mem_besselFixer_of_mem_besselU0 v⁻¹.prop), ?_⟩
  generalize realFrameGram γ = Z at hγ_eq ⊢
  intro ⟨h, v⟩
  have hkh : embedH (k' * h⁻¹) = embedH k' * (embedH h)⁻¹ := by
    simp [embedH, map_mul, map_inv]
  simp [hγ_eq, hkh, mul_assoc]

/-- The conclusion of the open cell bound at `γ` in `G₁` and scale `ρ`, for the uncut function
`W = X.besselFn .full` of a Bessel system `X`. The shifts `t x`, with `x` drawn from `m`, fix the
frame, and the kernels `W (γ t z) ⊗ conj (W (t z))` on the set `A` are bounded on average by the
measure `ν`. Its mass is at most `pairingBoundSq`, the number
`(ρ ^ (12 n) / 𝗀) ^ (11000 n²) |I|² / (X.deg · openCellConst · (𝗀 / 2) ^ (k - 1))` with
`𝗀 = gramDiscReal (realFrameGram γ)`, `n = ϱ + 1`, `k = |κ|` and `I = X.Index`. -/
structure New.BesselSystem.IsOpenCellBound
    (γ : 𝔰.G₁) (ρ : ℝ) {T : Type*} [MeasurableSpace T] (A : Set 𝔰.G₁) (ν : Measure 𝔰.G₁)
    (m : Measure T) (t : T → 𝔰.G₁) : Prop where
  /-- The domain `A` is compact. -/
  isCompact : IsCompact A
  /-- The shift is a measurable map. -/
  measurable : Measurable t
  /-- Every shift lies in the fixer of the frame. -/
  mem_besselFixer (x : T) : t x ∈ besselFixer
  /-- The shifts are averaged by a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure m
  /-- The mean over `m` of the squared Hilbert–Schmidt norm of
  `∫_A φ z • W (γ t z) ⊗ conj (W (t z))` is at most `∫ ‖φ‖ ^ 2 dν`, for bounded measurable `φ`. -/
  isL2Contraction : IsL2Contraction m (volume.restrict A) ν
    fun (i : X.Index × X.Index) (x : T) (z : 𝔰.G₁) ↦
      X.besselFn .full (γ * t x * z) i.1 * conj (X.besselFn .full (t x * z) i.2)
  /-- The bounding measure is finite. -/
  isFiniteMeasure : IsFiniteMeasure ν
  /-- The total mass of the bounding measure is at most `pairingBoundSq`. -/
  measureReal_univ_le : ν.real .univ ≤ pairingBoundSq γ X.deg ρ (card X.Index)
  /-- For almost every shift, `A` contains every `z` in `frameBox ρ` such that `γ t z` has
  `besselLength` at most `ρ`. -/
  ae_mem_of_besselLength_le :
    ∀ᵐ x : T ∂m, ∀ z ∈ frameBox ρ, besselLength (γ * t x * z) ≤ ρ → z ∈ A

private lemma cast_frameRank_le_rank : (𝔰.n : ℝ) ≤ 𝔰.r :=
  Nat.cast_le.2 (by simpa only [Fintype.card_fin] using
    Fintype.card_le_of_injective 𝔰.besselFrame New.besselFrame_injective)


/-- For `1 ≤ ρ ≤ T`, `1 ≤ n` and `P = T ^ 5`, the product
`P ^ (2000 n²) · P · (ρ · P ^ 20 · P ^ 20) ^ (2 n²)` is at most `T ^ (10402 n² + 5)`, hence at most
`T ^ (11000 n²)`. -/
lemma New.scale_mul_le_pow_two_scale {ρ T P : ℝ} {n : ℕ} (hρ : 1 ≤ ρ) (hρT : ρ ≤ T) (hn : 1 ≤ n)
    (hP : P = T ^ 5) :
    P ^ (2000 * n ^ 2) * (P * (ρ * (P ^ 20 * P ^ 20)) ^ (2 * n ^ 2)) ≤ T ^ (11000 * n ^ 2) := by
  have hT : 1 ≤ T := hρ.trans hρT
  have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
  subst hP
  calc _ ≤ (T ^ 5) ^ (2000 * n ^ 2) * (T ^ 5 * (T * ((T ^ 5) ^ 20 * (T ^ 5) ^ 20)) ^ (2 * n ^ 2)) := by
        gcongr
    _ = T ^ (10402 * n ^ 2 + 5) := by ring
    _ ≤ T ^ (11000 * n ^ 2) := pow_le_pow_right₀ hT (by omega)

/-- The open cell bound, for the uncut function `W = X.besselFn .full` of a Bessel system `X` of
scale `B`. Let `Z = realFrameGram γ`, the matrix of products of the frame `f_a` with its translate
by `γ`, have `0 < gramDiscReal Z`. Let `B ≤ ρ`, and let some `y` have all `‖y⁻¹ f_a‖` and
`‖y⁻¹ γ f_a‖` at most `ρ` (`frameBox ρ`). There are (`IsOpenCellBound`) a compact set `A`, a
probability measure `m` on the pairs `FixerFactors`, a measurable map `t` from them into the fixer
`besselFixer` of the frame, and a finite measure `ν` of mass at most `pairingBoundSq`, such that the
mean over `m` of the squared Hilbert–Schmidt norm of `∫_A φ z • W (γ t z) ⊗ conj (W (t z))` is at
most `∫ ‖φ‖ ^ 2 dν` for all bounded measurable `φ`. Almost surely `A` contains every
`z ∈ frameBox ρ` with `besselLength (γ t z) ≤ ρ`. With `𝗀 = gramDiscReal Z`, `n = ϱ + 1`, `k = |κ|`
and `I = X.Index`, the number `pairingBoundSq` is `(ρ ^ (12 n) / 𝗀) ^ (11000 n²)
|I|² / (X.deg · openCellConst · (𝗀 / 2) ^ (k - 1))`. -/
lemma New.BesselSystem.exists_isOpenCellBound {ρ : ℝ} {γ y : 𝔰.G₁}
    (hγ : 0 < gramDiscReal (realFrameGram γ))
    (hy : y ∈ frameBox ρ) (hγy : γ⁻¹ * y ∈ frameBox ρ) (hρ : B ≤ ρ) :
    ∃ (A : Set 𝔰.G₁) (ν : Measure 𝔰.G₁) (m : Measure 𝔰.FixerFactors) (t : 𝔰.FixerFactors → 𝔰.G₁),
      X.IsOpenCellBound γ ρ A ν m t := by
  -- Reduce to the section: with `Z` the Gram matrix of the two frames, the shifts `t` satisfy
  -- `γ t(h, v) = s γ_Z (v h)⁻¹`. Use the two scales `ρ` (entries and radius) and
  -- `G = ρ ^ (8 n) / gramDiscReal Z` (the floor of 𝗀), so that `T = G ρ ^ (4 n) = ρ ^ (12 n) / 𝗀`;
  -- Cramer bounds the sizes near `Z` by `T`, and `P = T ^ 5`. Take for `A` a tube over a set
  -- `Ω ⊆ besselU0`, for `m` Haar measure on `U(κ) × besselU0` conditioned on `v ∈ Ω`, and for `ν` a
  -- multiple of `‖W‖²` on `A`; Schur's bound at the section gives the contraction, and the volume of
  -- `Ω` cancels in the mass of `ν`.
  have hB : 8 * 𝔰.r ≤ B := X.eight_mul_rank_le
  have hr := cast_frameRank_le_rank (𝔰 := 𝔰)
  have hρ_eight : 8 * (𝔰.ϱ + 1) ≤ ρ := by rw [← Nat.cast_succ]; linarith
  have hρ_n : 𝔰.n ≤ ρ := by linarith [Nat.cast_nonneg (α := ℝ) 𝔰.n]
  have hρ_two : 2 ≤ ρ := by linarith [Nat.cast_nonneg (α := ℝ) 𝔰.ϱ]
  have hρ_one : 1 ≤ ρ := by linarith
  have hZ (a c : Fin (𝔰.ϱ + 1)) : ‖realFrameGram γ a c‖ ≤ ρ ^ 2 :=
    (norm_realFrameGram_le_mul γ y a c).trans
      ((mul_le_mul (hy a) (hγy c) (norm_nonneg _) (by positivity)).trans_eq (sq ρ).symm)
  set Z : 𝔰.FrameMatrix := realFrameGram γ
  set G : ℝ := ρ ^ (8 * 𝔰.n) / gramDiscReal Z with hG_def
  have hG : 1 ≤ G := (one_le_div hγ).2 (gramDiscReal_le_pow hγ hρ_n hZ)
  have h_disc : G⁻¹ ≤ gramDiscReal Z := inv_pow_div_gramDiscReal_le hγ hρ_one _
  have h_half : 0 < gramDiscReal Z / 2 := half_pos hγ
  obtain ⟨s, hs, t, h_meas, h_fixer, h_shift⟩ :=
    exists_mul_eq_mul_gramSection_mul (mem_openCell_iff.2 hγ)
  set T : ℝ := G * ρ ^ (4 * 𝔰.n) with hT_def
  set P : ℝ := T ^ 5 with hP_def
  have hρT : ρ ≤ T := (le_self_pow₀ hρ_one (by dsimp only [Shape.n]; omega)).trans
    (le_mul_of_one_le_left (by positivity) hG)
  have hT_one : 1 ≤ T := hρ_one.trans hρT
  have hT_P : T ≤ P := le_self_pow₀ hT_one (by norm_num)
  have hP_one : 1 ≤ P := hT_one.trans hT_P
  have h_two_T : 2 * T ≤ P := by
    rw [hP_def, pow_succ]
    gcongr
    calc (2 : ℝ) ≤ 2 ^ 4 := by norm_num
      _ ≤ T ^ 4 := by gcongr; linarith
  have hP2 : 0 ≤ P ^ 20 * P ^ 20 := by positivity
  obtain ⟨A, Ω, h_tube⟩ := exists_tube (𝔰 := 𝔰) (T := P) (by linarith)
  have hA_norm (y) (hy : y ∈ A) : ‖(y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ P ^ 20 :=
    (h_tube.norm_le y hy).trans (pow_le_pow_right₀ hP_one (by norm_num))
  have h_mass : ∫⁻ y, A.indicator 1 y * ‖X.besselFn .full y‖ₑ ^ 2 ≤
      .ofReal P * 𝔰.besselHaar₀ Ω * .ofReal ((ρ * (P ^ 20 * P ^ 20)) ^ (2 * 𝔰.n ^ 2)) *
        card X.Index := by
    refine (X.lintegral_indicator_mul_enorm_sq_le h_tube.isCompact.measurableSet
      (one_le_pow₀ hP_one) hA_norm h_tube.lintegral_indicator_le).trans ?_
    gcongr ?_ * _ * ENNReal.ofReal ?_ * _
    · exact ofNat_le_ofReal.2 (by linarith)
    · gcongr
  -- `μ` is the measure and `K` the constant of Schur's bound
  set c : ℝ := 𝔰.openCellConst * (gramDiscReal Z / 2) ^ (𝔰.k - 1) with hc_def
  have hc : 0 < c := mul_pos 𝔰.openCellConst_pos (pow_pos h_half _)
  let μ : Measure 𝔰.FixerFactors := ENNReal.ofReal c • volume.prod 𝔰.besselHaar₀
  let K : ℝ≥0∞ := .ofReal (P ^ (2000 * 𝔰.n ^ 2)) * (.ofReal X.deg⁻¹ * card X.Index)
  have hμΩ : μ (.univ ×ˢ Ω) = .ofReal c * 𝔰.besselHaar₀ Ω := by
    rw [smul_apply, smul_eq_mul, Measure.prod_prod, measure_univ, one_mul]
  have hμ0 : μ (.univ ×ˢ Ω) ≠ 0 := by
    rw [hμΩ]; exact mul_ne_zero (ENNReal.ofReal_pos.2 hc).ne' h_tube.measure_ne_zero
  have hμ_top : μ (.univ ×ˢ Ω) ≠ ∞ := by
    rw [hμΩ]; exact ENNReal.mul_ne_top ofReal_ne_top h_tube.measure_ne_top
  let ν₀ : Measure 𝔰.G₁ := volume.withDensity fun y ↦ A.indicator 1 y * ‖X.besselFn .full y‖ₑ ^ 2
  refine ⟨A, ((μ (.univ ×ˢ Ω))⁻¹ * K) • ν₀, μ[|.univ ×ˢ Ω], t, h_tube.isCompact, h_meas, h_fixer,
    cond_isProbabilityMeasure_of_finite hμ0 hμ_top, ?_, ?_, ?_, ?_⟩
  · -- the contraction: the sizes stay bounded by `P` near `Z`, so Schur's bound applies
    have hΩA (v : besselU0) (hv : v ∈ Ω) : (v : 𝔰.G₁) ∈ A := by
      simpa only [mul_one] using h_tube.mul_mem v hv 1 (norm_one.trans_le hP_one)
    simp only [h_shift]
    exact X.isL2Contraction_gramSection (by linarith) (pow_le_pow_left₀
      ((by positivity : (0 : ℝ) ≤ 8 * 𝔰.r).trans hB) (hρ.trans hρT) 5) h_half
      (gramDiscReal_div_two_le_and_isBoundedInCell_two_scale h_disc hG hρ_eight hZ h_two_T)
      h_tube.isCompact hA_norm hΩA hs (fun x ↦ mem_besselS_of_mem_besselFixer (h_fixer x)) rfl rfl
  · have : IsFiniteMeasure ν₀ := isFiniteMeasure_withDensity (h_mass.trans_lt (mul_lt_top
      (mul_lt_top (mul_lt_top ofReal_lt_top h_tube.measure_ne_top.lt_top) ofReal_lt_top)
      (natCast_lt_top _))).ne
    exact smul_finite ν₀ (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hμ0)
      (by simp [K, ENNReal.mul_eq_top]))
  · -- in the mass of `ν` the volume of `Ω` cancels
    have h_scale : T = ρ ^ (12 * 𝔰.n) / gramDiscReal (realFrameGram γ) := by
      rw [hT_def, hG_def, div_mul_eq_mul_div, ← pow_add]
      congr 2
      ring
    rw [Measure.real_def, smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, hμΩ, pairingBoundSq, ← h_scale, mul_assoc X.deg, ← hc_def]
    refine (toReal_inv_mul_mul_le (by linarith) (pow_nonneg (mul_nonneg (by linarith) hP2) _) hc
      (pow_nonneg (by linarith) _) X.deg_pos h_tube.measure_ne_zero h_tube.measure_ne_top
      h_mass).trans ?_
    exact mul_le_mul_of_nonneg_right (scale_mul_le_pow_two_scale hρ_one hρT 𝔰.ϱ.succ_pos hP_def)
      (div_nonneg (sq_nonneg _) (mul_pos X.deg_pos hc).le)
  · -- since `z = v * (v⁻¹ * z)` and `‖v⁻¹ * z‖ ≤ T ^ 5 = P`, the tube property applies
    have h_cell : IsBoundedInCell Z T :=
      isBoundedInCell_of_inv_le_gramDiscReal_two_scale h_disc hG hρ_n hZ le_rfl
    filter_upwards [ae_cond_mem (.prod .univ h_tube.measurableSet)] with ⟨h, v⟩ ⟨_, hv⟩ z hz hgz
    rw [h_shift] at hgz
    have hmem := h_tube.mul_mem v hv ((v : 𝔰.G₁)⁻¹ * z)
      (norm_inv_mul_le_of_besselLength_le_two_scale hρ_eight hG le_rfl h_disc h_cell.norm_inv_le
        hs v.prop hz hgz)
    rwa [mul_inv_cancel_left] at hmem

end OpenCellBound
