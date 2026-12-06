module

import Mathlib.Data.Rat.Cast.OfScientific
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Tactic.Monotonicity.Lemmas
public import Strip.New.UpperBound.Objects.Rows
public import Strip.New.Spanning.Bessel.LargeFunction
public import Twist.New.Spanning.Frames.RealPlaceGauge
public import Strip.New.Spanning.Unfolding.Setup
import Strip.Lib.DiscreteSeries.Bessel.SchurBound
import Strip.Lib.DiscreteSeries.Character.FormalDegree
import Strip.Lib.DiscreteSeries.FlenstedJensen.PsiKTypes
import Strip.Lib.GLn.SchurModule.SchurNorm
import Strip.New.Spanning.Bessel.CutTailBound
import Strip.New.Spanning.Bessel.SchurBound
import Twist.New.Spanning.Frames.RealBandLimits
import Strip.New.Spanning.Unfolding.Climbing
import Strip.New.Determinant.AuxiliaryForms.DeepLevelPoincarePeriod
public import Strip.New.Spanning.Bessel.FillingData
import Twist.New.Determinant.AuxiliaryForms.DeepLevelPoincarePeriod
public import Twist.New.Spanning.Unfolding.Setup
public import Twist.New.Spanning.Bessel.Basic
import Twist.New.Spanning.Bessel.SchurBound
import Twist.New.Spanning.Bessel.CutTailBound

@[expose] public section

namespace New.Data

/-!
## Bessel systems at the real places

The Bessel function at each real place is built at a stationary point given by
`New.DiscreteSeries.IsSteep.exists_stationary_point`.
-/

section BesselSystemExists

open MeasureTheory Matrix Finset Fintype Filling RealPlace DiscreteSeries Norms.L2Operator CStarRing
  MatrixOrder ConjAct

variable {P : Parameters} (D : Data P)
  [D.profile.IsFullScale]

/-- If the parameter `D.paramW v` of the discrete series at the place `v` has entries of size at
most `3 a`, then Weyl's dimension polynomial at it is at most `b ^ (2 r ^ 2)`, where `a` and `b` are
the size parameters of D and `r` is the number of its row indices. -/
lemma weylDimensionPoly_paramW_le (v : D.Φ)
    (h_abs : ∀ i : D.RowIndex, |D.paramW v i| ≤ ↑(3 * D.a)) :
    weylDimensionPoly (D.paramW v) ≤ D.b ^ (2 * D.r ^ 2) := by
  -- Each of the at most `r ^ 2` halved differences is at most `3 a ≤ b ^ 2`, and the denominator is
  -- at least one.
  have hb : 1 ≤ D.b ^ 2 := one_le_pow₀ D.le_of_hasLogBound
  have h_factor (i j : D.RowIndex) : |(D.paramW v i - D.paramW v j : ℝ) / 2| ≤ D.b ^ 2 := by
    rify at h_abs
    grw [abs_div, abs_sub, h_abs, h_abs, abs_two, add_self_div_two]
    exact D.le_of_hasLogBound
  have h_denom : (1 : ℝ) ≤ ∏ i ∈ Finset.range (Fintype.card D.RowIndex), ↑i.factorial :=
    Finset.one_le_prod₀ fun i _ ↦ mod_cast i.factorial_pos
  calc weylDimensionPoly (D.paramW v)
      ≤ ∏ i, ∏ j with D.paramW v j < D.paramW v i, |(D.paramW v i - D.paramW v j : ℝ) / 2| := by
        grw [weylDimensionPoly, le_abs_self (∏ _, _), ← h_denom, div_one]
        simp only [abs_prod, le_refl]
    _ ≤ ∏ _ : D.RowIndex, (D.b ^ 2) ^ D.r := by
        gcongr with i
        grw [h_factor, prod_const, card_filter_le, card_univ, card_rowIndex]
    _ = D.b ^ (2 * D.r ^ 2) := by
        rw [prod_const, card_univ, card_rowIndex, ← pow_mul, ← pow_mul, ← sq]

/-- The quotient of the volumes of U(k) and U(r) is at most `(b ^ r) ^ r`, where `k` and `r` are the
rank of X₀ and the number of row indices of D, and `b` is its size parameter. -/
lemma volU_div_volU_le : volU D.k / volU D.r ≤ (D.b ^ D.r) ^ D.r := by
  -- The quotient is a product of `r - k` numbers `i! / (2 π ^ (i + 1)) ≤ b ^ r`.
  have h_factor (i : ℕ) (hi : i < D.r) : (sphereDensity (i + 1) 1)⁻¹ ≤ D.b ^ D.r := by
    calc (sphereDensity (i + 1) 1)⁻¹ = i.factorial / (2 * Real.pi ^ (i + 1)) := by
          simp [sphereDensity, div_eq_mul_inv]
      _ ≤ (D.r : ℝ) ^ D.r := by
          grw [← show 1 ≤ 2 * Real.pi ^ (i + 1) by bound [Real.two_le_pi], div_one,
            Nat.factorial_le hi.le, Nat.factorial_le_pow, Nat.cast_pow]
      _ ≤ D.b ^ D.r := pow_le_pow_left₀ D.r.cast_nonneg D.le_of_hasLogBound _
  calc volU D.k / volU D.r = ∏ i ∈ Ico D.k D.r, (sphereDensity (i + 1) 1)⁻¹ := by
        rw [volU.eq_1 D.r, ← prod_range_mul_prod_Ico _ D.k_le_r, ← volU, prod_inv_distrib,
          div_mul_cancel_left₀ (volU_pos _).ne']
    _ ≤ ∏ _ ∈ Ico D.k D.r, D.b ^ D.r := by
        gcongr with i hi
        exact h_factor i (mem_Ico.1 hi).2
    _ ≤ (D.b ^ D.r) ^ D.r := by
        grw [prod_const, Nat.card_Ico, tsub_le_self]
        exact one_le_pow₀ D.le_of_hasLogBound

/-- The constant `scaledVolumeRatio` of the local bounds for the shape of D is at most
`b ^ (2 r ^ 2)`, where `b` is the size parameter of D and `r` the number of its row indices. -/
lemma scaledVolumeRatio_le : D.shape.scaledVolumeRatio ≤ D.b ^ (2 * D.r ^ 2) := by
  have hb : 1 ≤ D.b := D.le_of_hasLogBound
  have h_pi : Real.pi ≤ D.b := D.le_of_hasLogBound
  have h_mul : (2 * D.shape.ϱ + 1) * D.k ≤ D.r ^ 2 := D.nat_le_of_hasLogBound
  grw [Shape.scaledVolumeRatio, show D.shape.k = D.k from D.card_X₀,
    show D.shape.r = D.r from D.card_rowIndex, D.volU_div_volU_le, h_pi, h_mul]
  exact le_of_eq (by ring)

/-- If every entry `D.paramW v i` has absolute value at most `3 * D.a`, then Weyl's dimension
polynomial at `D.paramW v`, times the constant `D.shape.scaledVolumeRatio` of the local bounds, is
at most `D.b ^ (4 r ^ 2)`, where `r = D.shape.r` is the rank of G₁. -/
lemma weylDimensionPoly_mul_scaledVolumeRatio_le (v : D.Φ)
    (h_abs : ∀ i : D.RowIndex, |D.paramW v i| ≤ ↑(3 * D.a)) :
    weylDimensionPoly (D.paramW v) * D.shape.scaledVolumeRatio ≤ D.b ^ (4 * D.shape.r ^ 2) := by
  have h_nonneg : 0 ≤ D.shape.scaledVolumeRatio :=
    mul_nonneg (div_pos (volU_pos _) (volU_pos _)).le (by positivity)
  grw [D.weylDimensionPoly_paramW_le v h_abs, D.scaledVolumeRatio_le,
    show D.shape.r = D.r from D.card_rowIndex, ← pow_add]
  exact le_of_eq (by ring)

/-- The size inequalities `Floors.RealPlaceSizes`, under which cut Bessel functions have local
bounds, hold for `D.shape` with box radius `b ^ (6 n + 2)`, exponent `k - (3 n + 6)` and base
`b = D.b`. Here `D.shape` describes the hermitian space Y₀, the sum of some hyperbolic planes, a
space X₀ and a line; `n = D.shape.n` is the number of planes plus one and `k = D.shape.k` is the
rank of X₀. -/
lemma realPlaceSizes : Floors.RealPlaceSizes D.shape (D.b ^ (6 * D.shape.n + 2))
    (D.shape.k - (3 * D.shape.n + 6)) D.b := by
  have h_card : D.shape.k = D.k := D.card_X₀
  have h_room : 10 ^ 9 * D.shape.n ^ 3 + (3 * D.shape.n + 6) < D.shape.k :=
    h_card.ge.trans_lt' (D.nat_lt_of_hasLogBound (h_exp := by
      obtain ⟨_, _, _⟩ := D.logM_logR_le_of_ne_strip34 ExponentProfile.IsFullScale.ne_strip34
      clear_aux_decl; scale_arith D))
  exact {
    rho_eq := rfl, k_eq := by omega, mul_cube_lt_s := by omega
    eight_mul_r_le_rho := D.le_of_hasLogBound.trans (le_self_pow₀ D.le_of_hasLogBound nofun)
    pow_seven_le_k := by
      have h16 : 16 * D.shape.n ^ 4 = D.m ^ 4 := by
        rw [← D.two_mul_varrho_add_two]; unfold Shape.n; ring
      have h_le := D.ten_pow_mul_m_pow_four_le_k
      simp only [Shape.dexp]
      omega
    ten_pow_le_varrho := D.nat_le_of_hasLogBound
    two_le_b := D.le_of_hasLogBound }

end BesselSystemExists

end New.Data


/-! # `Strip.New.Spanning.Bessel.FillingData`: `Twist` part

The `Twist`-layer declarations of `Strip.New.Spanning.Bessel.FillingData`, split out of it in the layered
refactor (stage 3). See `Strip.New.Spanning.Bessel.FillingData` for the overview. -/

@[expose] public section

namespace New.Data

/-!
## Bessel systems at the real places

The Bessel function at each real place is built at a stationary point given by
`New.DiscreteSeries.IsSteep.exists_stationary_point`.
-/

section FillingData

open Real Parameters Nat

variable {P : Parameters} (D : Data P)
  [D.profile.IsFullScale]

/-- The size hypothesis of the main term, `10¹⁷ (2ϱ + 2)⁶ ≤ k`, at the profiles of RH and of the
strip `Re s > 6/7` (every profile but `strip56`, `strip45` and `strip34`). -/
instance instHasMainScaleEFillingOfFactAndNeExponentProfileProfileStrip56Strip45 [h56 : Fact (D.profile ≠ .strip56 ∧ D.profile ≠ .strip45)] [D.profile.IsFullScale] : D.filling.HasMainScale where
  pow_six_le_k := by
    show 10 ^ 17 * (2 * D.shape.ϱ + 2) ^ 6 ≤ D.shape.k
    rw [D.two_mul_varrho_add_two]
    exact (D.ten_pow_mul_m_pow_six_le_k h56.out.1 h56.out.2
      ExponentProfile.IsFullScale.ne_strip34).trans D.card_X₀.ge

end FillingData

end New.Data

namespace New

open MeasureTheory Matrix DiscreteSeries

/-- Let `l` be a parameter of large gap, with coefficient `c_l` on G₁ and formal degree `deg`. If each
coordinate of a Bessel function `F` is fixed by right convolution with the kernel `l.dsKernel`,
carried over from `USign ε` by the frame, then `F` is fixed by convolution with `deg * c_l`. This is
the converse of `New.IsBesselFunction.integral_dsKernel_mul_eq_of_convolve_eq`. -/
lemma IsBesselFunction.convolve_eq_of_integral_dsKernel_mul {𝔰 : Shape}
    {ε : 𝔰.BesselIndex → ℤˣ} [SignFrame 𝔰.J₁ ε] {I : Type}
    [Fintype I] [DecidableEq I] {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ}
    {F : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : IsBesselFunction rep F) {l : HCParam ε} {A : ℕ}
    (h_gap : l.HasLargeGap A)
    (h_fix : ∀ (y : 𝔰.G₁) (j : I), ∫ g : USign ε, l.dsKernel g * F (y * frameEquiv.symm g) j = F y j) :
    convolve F (fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) = F := by
  have h_ker : IsIdempotentKernel fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g :=
    isIdempotentKernel_dsCoeffInFrame h_gap
  have h_inv (g : 𝔰.G₁) :
      l.formalDegree * l.dsCoeffInFrame g⁻¹ = l.dsKernel (frameEquiv g) :=
    (h_ker.apply_inv g).trans (by simp [HCParam.dsKernel, HCParam.dsCoeffInFrame])
  funext y
  ext j
  calc convolve F (fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) y j
      = ∫ g : 𝔰.G₁, ((l.formalDegree * l.dsCoeffInFrame g⁻¹) • F (y * g)) j :=
        eval_integral_piLp (hF.integrable_smul h_ker.integrable.comp_inv y).eval_piLp j
    _ = ∫ g : USign ε, l.dsKernel g * F (y * frameEquiv.symm g) j := by
        simp [← integral_comp_frameEquiv (J := 𝔰.J₁), h_inv]
    _ = F y j := h_fix y j

namespace Data

open MeasureTheory Matrix Finset Fintype Filling RealPlace DiscreteSeries Norms.L2Operator CStarRing
  MatrixOrder ConjAct

variable {P : Parameters} (D : Data P)
  [D.profile.IsFullScale]

/-- **Local bounds at a real place.** The Bessel system of `D.filling` at the infinite place `v` has
local bounds. Its type (`New.Data.isDiscreteSeriesBessel_filling_besselSystem`) makes its full
function a Bessel function of large gap fixed by the kernel of `D.paramW v`. The L² norm of its
matrix coefficient and the volume of balls then give the local bounds of its cut
(`New.Floors.exists_hasLocalBounds_of_isCutBessel`). -/
noncomputable instance localBounds_filling_besselSystem (v : D.Φ) : (D.filling.besselSystem v).LocalBounds := by
  have : IsHermitianInvolution D.shape.J₁ := isHermitianInvolution_J₁
  let ε : D.shape.BesselIndex → ℤˣ := (D.signsY 0 ·)
  let frame : SignFrame D.shape.J₁ ε := D.unitarySignFrameY.toSignFrame
  let l : HCParam ε := toHCParam ε (D.paramW v)
  have h_abs : ∀ i : D.RowIndex, |D.paramW v i| ≤ ↑(3 * D.a) := D.abs_paramW_le v
  have h_gap : l.HasLargeGap (D.r ^ 7) := (D.hasGap_signsY_paramW v).mono D.nat_le_of_hasLogBound
  have h_deg : l.formalDegree = weylDimensionPoly (D.paramW v) :=
    (Orbital.harish_chandra_degree_and_orbital (h_gap.mono D.nat_le_of_hasLogBound)).1
  set B := D.filling.besselSystem v
  have hB := D.isDiscreteSeriesBessel_filling_besselSystem v
  have h_degB : B.deg = l.formalDegree := hB.deg_eq.trans h_deg.symm
  have h_tail : IsCutPair D.b D.f B.rep (FullOrCut.select (B.besselFn .full) (B.besselFn .cut)) := by
    have h_sel : FullOrCut.select (B.besselFn .full) (B.besselFn .cut) = B.besselFn :=
      funext fun t ↦ by cases t <;> rfl
    rw [h_sel]
    exact B.isCutPair
  have hF : IsBesselFunction B.rep (B.besselFn .full) := B.isCutPair.isBesselFunction .full
  have hF_fix := hF.convolve_eq_of_integral_dsKernel_mul h_gap hB.integral_dsKernel_mul
  have h_coeff : ∫⁻ g : D.shape.G₁, ‖Floors.quotientPairing (B.besselFn .full) (B.besselFn .full) g‖ₑ ^ 2 =
      .ofReal l.formalDegree⁻¹ * card B.Index ^ 2 := by
    rw [← B.isCutPair.lintegral_sq_full_eq]
    exact hF.lintegral_enorm_sq_integral_inner_translate h_gap (h_tail.integrable .full) hF_fix
  have h_const : l.formalDegree * D.shape.scaledVolumeRatio ≤ D.b ^ (4 * D.shape.r ^ 2) := by
    grw [h_deg, D.weylDimensionPoly_mul_scaledVolumeRatio_le v h_abs]
  obtain ⟨J, hJ⟩ := Floors.exists_hasLocalBounds_of_isCutBessel ⟨h_tail, D.realPlaceSizes, B.irreducible⟩
    (formalDegree_pos h_gap) h_coeff.le h_const (fun _ ↦ formalDegree_mul_volume_ball_le h_gap h_abs
      D.le_of_hasLogBound D.le_of_hasLogBound) D.nat_le_of_hasLogBound
  exact ⟨J, h_degB ▸ hJ⟩

end Data

end New
