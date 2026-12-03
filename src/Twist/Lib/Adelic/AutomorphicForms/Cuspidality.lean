module

import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.RingTheory.PicardGroup
import TauCeti.LinearAlgebra.Matrix.Rank
public import Strip.Lib.Adelic.AutomorphicForms.UnipotentRadical
public import Strip.Lib.Adelic.Unitary.CongruenceLevels
public import Strip.Lib.Adelic.Unitary.GramMatrix
public import Strip.Lib.DiscreteSeries.Haar.TotalMass
import Strip.Lib.Adelic.Adeles.SemilocalProducts
import Strip.Lib.Adelic.Reduction.DefiniteClassSums
import Strip.Lib.Adelic.Unitary.RationalPoints
import Strip.Lib.Adelic.Unitary.WeakApproximation
import Strip.Lib.DiscreteSeries.FlenstedJensen.PsiKTypes
import Strip.Lib.General.Analysis.GaussianIntegral
import Strip.Lib.General.Analysis.MeanValueAndTaylor
public import Strip.Lib.Adelic.AutomorphicForms.Cuspidality
import all Strip.Lib.Adelic.AutomorphicForms.Cuspidality

/-! # `Strip.Lib.Adelic.AutomorphicForms.Cuspidality`: `Twist` part

The `Twist`-layer declarations of `Strip.Lib.Adelic.AutomorphicForms.Cuspidality`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Adelic.AutomorphicForms.Cuspidality` for the overview. -/

@[expose] public section

/-! ## The cusp of a point with a short vector; cuspidal functions -/

namespace New

open NumberField MeasureTheory Matrix Norms.L2Operator Finset Fintype Submodule G

open Reduction (IsIntBounded radicalElem exists_radicalElem_mul_eq)

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {V : Space E n s} {F : G E s → ℂ} {B : ℕ} {e : GInf E s → ℂ}

/-- Some matrix `b` over `E` makes the columns of `1 - 2 b Xᴴ J` orthogonal to those of `X` for `J`:
take `2 b` to be a generalised inverse of `Xᴴ J`. -/
lemma exists_orthogonal_one_sub (J X : Matrix n n E) :
    ∃ b : Matrix n n E, Xᴴ * (J * (1 - 2 * b * (Xᴴ * J))) = 0 := by
  obtain ⟨σ, hσ⟩ := exists_generalized_inverse (Xᴴ * J).toLin'
  have h_inv : Xᴴ * J * (σ.toMatrix' * (Xᴴ * J)) = Xᴴ * J := ext_iff_mulVec.2 fun v ↦ by
    simpa only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, toLin'_apply] using hσ v
  have h_half : 2 * ((2⁻¹ : E) • σ.toMatrix') = σ.toMatrix' := by norm_num [two_mul, ← add_smul]
  exact ⟨(2⁻¹ : E) • σ.toMatrix', by rw [h_half, ← mul_assoc, mul_sub, mul_one, h_inv, sub_self]⟩

/-- Let `A` be a rational isotropic subspace of the hermitian space `W`, spanned by the columns of
`X`. The group `Γ ∩ N_A` of rational points is cocompact in the adelic unipotent radical `N_A`.

A case of the compactness of `N(F) \ N(𝔸)` for a unipotent group `N` over a number field `F`. -/
theorem Space.isCocompact_radical (W : Space E n s) {X : Matrix n n E} (hX : Xᴴ * (W.J * X) = 0) :
    (W.Γ.subgroupOf (W.radical X)).IsCocompact := by
  -- A point of the radical has two adelic matrices as parameters. A rational point of the radical
  -- moves both into a compact set `C`, because `E` is cocompact in its adeles. The parameters
  -- refer to `X` and to `Y = 1 - 2 b Xᴴ J`, whose columns span `A^⊥` when `2 b` is a generalised
  -- inverse of `Xᴴ J`.
  obtain ⟨b, hb⟩ := exists_orthogonal_one_sub W.J X
  let Y : Matrix n n E := 1 - 2 * b * (Xᴴ * W.J)
  have h_one : Y * 1 + algebraMap E (Matrix n n E) (2 * (1 : ℕ)) * b * (Xᴴ * W.J) = 1 := by
    rw [Nat.cast_one, mul_one, mul_one, map_ofNat, sub_add_cancel]
  let a : Matrix n n (𝔸 E) := W.adelicCoords X
  let y : Matrix n n (𝔸 E) := W.adelicCoords Y
  have a_iso : aᴴ * (stdForm E s * a) = 0 := Space.adelicCoords_gram_eq_zero hX
  have y_orth : aᴴ * (stdForm E s * y) = 0 := Space.adelicCoords_gram_eq_zero hb
  obtain ⟨C, hC, h_cover⟩ :=
    IsCovolOneLattice.exists_compact_cover_of_range (ratMatrices E n n) rfl
  have h_near (c : Matrix n n (𝔸 E)) : ∃ r : Matrix n n E, c - r.map toAdele ∈ C := by
    obtain ⟨r, hr⟩ := h_cover c
    exact ⟨-r, by simpa [Matrix.map_neg, add_comm] using hr⟩
  choose r hr using h_near
  -- The compact set is cut out by the image of `C × C` under the parametrisation `φ`.
  have h_orth (c d : Matrix n n (𝔸 E)) : aᴴ * (stdForm E s * (y * c - a * d)) = 0 := by
    simp [mul_sub, ← mul_assoc (stdForm E s), ← mul_assoc aᴴ _ c, ← mul_assoc aᴴ _ d, y_orth, a_iso]
  let φ (p : Matrix n n (𝔸 E) × Matrix n n (𝔸 E)) : G E s :=
    ofMatrix (radicalElem (stdForm E s) ((y * p.fst - a * p.snd) * aᴴ))
      (Reduction.gram_radicalElem (J := stdForm E s) conjTranspose_stdForm a_iso
        (h_orth p.fst p.snd))
  have hφ : Continuous φ := by
    simp only [G.continuous_iff, φ, adeleMatrix_ofMatrix, radicalElem]
    fun_prop
  refine ⟨Subtype.val ⁻¹' (φ '' C ×ˢ C), ((hC.prod hC).image hφ).preimage_val, fun u ↦ ?_⟩
  obtain ⟨c, d, γ, ⟨hγ_rat, hγ_rad⟩, hγu⟩ :=
    W.exists_mem_Gamma_adeleMatrix_mul_eq_radicalElem hX hb h_one r u.property
  have h_prod : φ (c - (r c).map toAdele, d - (r d).map toAdele) = γ * u :=
    ext_adeleMatrix (by rw [hγu, one_smul, adeleMatrix_ofMatrix])
  exact ⟨⟨γ, hγ_rad⟩, hγ_rat, _, ⟨hr c, hr d⟩, h_prod⟩

/-- A continuous function `F` on `Γ \ G`, with `Γ = V.Γ` the group of rational points, is cuspidal
if its constant terms vanish: the integral of `F (u g)` over `u ∈ (Γ ∩ N_A) \ N_A` is zero for every
point `g` and every rational isotropic subspace `A ≠ 0`, with unipotent radical `N_A`. -/
structure Space.IsCuspidal (V : Space E n s) (F : G E s → ℂ) : Prop where
  /-- `F` is continuous. -/
  continuous : Continuous F
  /-- `F` is left invariant under the rational points. -/
  rat_mul : V.Γ.FixesLeft F
  /-- The integral is written in the frame at `g`, over `v = g⁻¹ u g`, and `A` is spanned by the
  columns of `X`. It is taken against the quotient measure, which is finite because the quotient is
  compact (`New.Space.isCocompact_radical`). -/
  integral_eq_zero (g : G E s) (X : Matrix n n E) (hX_ne : X ≠ 0) (hX : Xᴴ * (V.J * X) = 0) :
    ∫ v : (V.move g).radical X, F (g * v)
      ∂((V.move g).Γ.subgroupOf ((V.move g).radical X)).quotMeasure .haar = 0

/-- A function that is left invariant under the rational points of `V`, read in the frame at `g`, is
left invariant under the rational points of `V.move g`. -/
lemma Space.fixesLeft_move (hF : V.Γ.FixesLeft F) (g : G E s) :
    (V.move g).Γ.FixesLeft fun x : G E s ↦ F (g * x) := by
  rintro _ ⟨ν, rfl⟩ x
  simpa only [V.ratEmbed_move g ν, mul_assoc, mul_inv_cancel_left] using hF _ ⟨ν, rfl⟩ (g * x)

/-- Let `e` be a cusp kernel of order `B` on `G_∞`: a minimal idempotent with ‖x‖^(B+1) e(x)
integrable, ‖x‖^B e(x) bounded, and α ∗ e = e for some continuous compactly supported α. Let `F` be
a form of type `e` for `V`, that is, a bounded automorphic function fixed by right convolution with
`e`. Then `F` is cuspidal: its constant terms along the unipotent radicals of nonzero rational
isotropic subspaces vanish. -/
theorem Space.IsForm.isCuspidal (hF : V.IsForm e F) (he : IsCuspKernel B e) : V.IsCuspidal F := by
  refine ⟨hF.continuous, hF.rat_mul, fun g X hX_ne hX ↦ ?_⟩
  obtain ⟨T, hT⟩ := hF.bounded
  have h_inv : ((V.move g).Γ ⊓ (V.move g).radical X).FixesLeft fun x : G E s ↦ F (g * x) :=
    fun γ hγ ↦ Space.fixesLeft_move hF.rat_mul g γ hγ.1
  have h_fin : IsFiniteMeasure
      (((V.move g).Γ.subgroupOf ((V.move g).radical X)).quotMeasure .haar) :=
    isFiniteMeasure_quotMeasure_of_cocompact .haar ((V.move g).isCocompact_radical hX)
  -- The constant term is the mean along the radical at the real point `1`.
  simpa only [Prod.mk_one_one, mul_one] using (V.move g).integral_unipotentRadical_eq_zero he
    (Space.adelicCoords_gram_eq_zero (W := V.move g) hX) (Space.adelicCoords_evalInf_ne_zero hX_ne)
    h_fin hF.continuous hT (hF.realConv_eq he.integrable) h_inv 1

/-- High in a cusp, a cuspidal function is bounded by its oscillation. Let `F` be a cuspidal
function of level `New.principalLevel n M` with `M ≠ 0`. Let `N ≠ 0` be a natural number in the
different of `E`, and let `0 < δ ≤ 1`. Suppose the first minimum of the lattice at `g` is less than
`(δ / (M κ²))ⁿ`, where `κ = New.cuspConst E n N`. If `‖F (g x) - F g‖ ≤ C` for every real `x` with
`dist x 1 ≤ δ`, then `‖F g‖ ≤ C`. -/
theorem Space.IsCuspidal.norm_le_of_firstMinimum_lt (hF : V.IsCuspidal F) {N : ℕ} [NeZero N]
    (hN_diff : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) {M : ℕ} (hM : M ≠ 0)
    (h_level : HasLevel F (principalLevel n M)) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    {g : G E s} {C : ℝ}
    (h_short : (V.move g).firstMinimum < (δ / (M * cuspConst E n N ^ 2)) ^ Fintype.card n)
    (hC : ∀ x : GInf E s, dist x 1 ≤ δ → ‖F (g * (x, 1)) - F g‖ ≤ C) : ‖F g‖ ≤ C := by
  -- `F g` is the mean of `F g - F (u g)` over the compact quotient of the radical of the cusp.
  obtain ⟨A, h_cover⟩ := (V.move g).exists_cuspFrame hN_diff hM hδ_pos hδ_le h_short
  have hJ : IsLevel (principalLevel n (M : 𝓞 E)) :=
    ⟨principalLevel_le_stdLevel, isOpen_principalLevel (Nat.cast_ne_zero.2 hM)⟩
  refine (V.move g).norm_le_of_integral_eq_zero ((isCompact_closedBall 1 δ).prod hJ.isCompact)
    h_cover (f := fun x ↦ F (g * x)) (hF.continuous.comp (continuous_const_mul g))
    (fun γ hγ ↦ fixesLeft_move hF.rat_mul g γ hγ.1)
    (hF.integral_eq_zero g A.isotropicCols A.ne_zero A.isotropic) ?_
  rintro ⟨z, k⟩ ⟨hz, hk⟩
  rw [apply_mul_pair_of_mem_level h_level g z hk, dist_eq_norm]
  exact hC z hz

/-- High in a cusp, a form is bounded by its oscillation. Let `F` be a form of type `e`, with `e` a
cusp kernel, and of principal level `M ≠ 0`. Let `N ≠ 0` lie in the different of `E`, and let
`0 < δ ≤ 1`. If the first minimum of the lattice at `g` is less than `(δ / (M κ²))ⁿ`, where
`κ = New.cuspConst E n N`, then `‖F g‖` is at most the oscillation `C` of `F` at `g` under real
right translations of size `δ`. -/
theorem Space.IsForm.norm_le_of_firstMinimum_lt (hF : V.IsForm e F) (he : IsCuspKernel B e) {N : ℕ}
    [NeZero N] (hN_diff : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) {M : ℕ} (hM : M ≠ 0)
    (h_level : HasLevel F (principalLevel n M)) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    {g : G E s} {C : ℝ}
    (h_short : (V.move g).firstMinimum < (δ / (M * cuspConst E n N ^ 2)) ^ Fintype.card n)
    (hC : ∀ x : GInf E s, dist x 1 ≤ δ → ‖F (g * (x, 1)) - F g‖ ≤ C) : ‖F g‖ ≤ C :=
  (hF.isCuspidal he).norm_le_of_firstMinimum_lt hN_diff hM h_level hδ_pos hδ_le h_short hC

end New

/-! ## Rapid decay, finite dimension at each level, and projection to type `e` -/

section FiniteDimension

open NumberField MeasureTheory Set Ideal Matrix Matrix.Norms.L2Operator

namespace New.Space

variable {E n : Type} {s : n → ℤˣ} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {V : Space E n s} {e : GInf E s → ℂ} {F : G E s → ℂ} {B : ℕ}

/-- For a fixed open subgroup, either the height is at most a uniform threshold `κ`, or there is
a cusp frame of size `0 < δ ≤ 1` with covered radical and `δ ^ card n * height = κ`. -/
theorem exists_height_le_or_cuspFrame [Nonempty n] (J : OpenSubgroup (Gf E n)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (V : Space E n s) (g : G E s), V.height g ≤ κ ∨
      ∃ δ ∈ Set.Ioc (0 : ℝ) 1, δ ^ Fintype.card n * V.height g = κ ∧
        ∃ A : (V.move g).CuspFrame δ, (V.move g).RadicalCovered A.isotropicCols δ J := by
  obtain ⟨κ, hκ, h_cusp⟩ := exists_cuspFrame_of_height (s := s) J
  refine ⟨κ, hκ, fun V g ↦ ?_⟩
  obtain ⟨δ, hδ, h_scale, h_frame⟩ := h_cusp V g
  rcases le_total 1 δ with h_large | h_small
  · exact .inl (h_scale ▸ le_mul_of_one_le_left (V.height_pos g).le (one_le_pow₀ h_large))
  · exact .inr ⟨δ, ⟨hδ, h_small⟩, h_scale, h_frame h_small⟩

end New.Space

end FiniteDimension
