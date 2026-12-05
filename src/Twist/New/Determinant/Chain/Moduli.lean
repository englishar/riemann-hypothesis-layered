module

import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Data.Rat.Cast.OfScientific
public import Strip.Lib.SiegelWeil.Tower.FiniteTateIntegral
public import Twist.New.Determinant.Norms.AdjointThetaLift
public import Strip.Lib.Weil.DualPair.GaloisLaw
public import Twist.Lib.Adelic.AutomorphicForms.HeckeEigenforms
public import Twist.Lib.Weil.DualPair.KernelLaws
public import Comparison.New.Reduction.Lattices.Heights
public import Strip.New.Determinant.Chain.Moduli
public import Twist.New.Determinant.Twist.FitTwists

/-! # `Strip.New.Determinant.Chain.Moduli`: `Twist` part

The `Twist`-layer declarations of `Strip.New.Determinant.Chain.Moduli`, split out of it in the layered
refactor (stage 3). See `Strip.New.Determinant.Chain.Moduli` for the overview. -/

@[expose] public section

noncomputable section

namespace New.Data

open Finset Fintype Exchange Rows Modulus MulChar

variable {P : Parameters} {D : Data P} {c c' : D.MFoldTwist → ℂ}

section Moduli

variable {f f' : D.MFoldTwist → ℝ}

lemma lRatioProd_nonneg (ν : AutChar D.E) (s : ℕ) (ϑ : D.TameChar) : 0 ≤ D.lRatioProd ν s ϑ :=
  prod_nonneg fun _ _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- At the powers of the trivial twist the product of the ratios of Hecke values is `1`. -/
lemma CriticalPair.lRatioProd_one_pow (p : D.CriticalPair) (n : ℕ) :
    D.lRatioProd p.character p.z ((1 : D.MFoldTwist).pow n) = 1 := by
  refine prod_eq_one fun z hz ↦ ?_
  -- the ratio at the trivial twist is `L / L`, and it is not zero
  have h_ne : p.character⁻¹.L {w : FinPlace D.E | D.IsChosen w} z ≠ 0 := by
    simpa [CriticalPair.ratio, CriticalPair.lowerPoint, mem_Icc.1 hz, TameChar.pow,
      toAutChar_one_and_toTwist_one_and_Q_one]
      using (p.lowerPoint z).ratio_ne_zero ((1 : D.MFoldTwist).pow n) 1
  simp [TameChar.pow, toAutChar_one_and_toTwist_one_and_Q_one, h_ne]

/-- If each `γ a` has absolute value `F a` up to a norm power, then the product of the `γ a` has as
absolute value up to a norm power the product of the `F a`. -/
lemma HasAbsUpToNormPower.prod {A : Type} {s : Finset A} {γ : A → D.MFoldTwist → ℂ}
    {F : A → D.MFoldTwist → ℝ} (h : ∀ a ∈ s, D.HasAbsUpToNormPower (γ a) (F a)) :
    D.HasAbsUpToNormPower (∏ a ∈ s, γ a) (∏ a ∈ s, F a) := by
  induction s using Finset.cons_induction with
  | empty => simpa using HasAbsUpToNormPower.one
  | cons a s ha ih =>
    simpa only [prod_cons] using
      (h a (mem_cons_self a s)).mul (ih fun b hb ↦ h b (mem_cons_of_mem hb))

/-- Let `c` and `f` be a complex and a real function of the `m`-fold twist `ϑ`, and write
`N(Q) = ϑ.normQ` for the norm of the modulus `Q` of `ϑ`. Suppose `c` has absolute value `f` up to a
norm power, that is `‖c ϑ‖² = C N(Q)ᵏ (f ϑ)²` with `C` and `k` independent of `ϑ`, and that `f ≥ 0`,
`f 1 = 1` and `c 1 ≠ 0` at the trivial twist `1`. Then there is an integer `e` with
`‖c ϑ / c 1‖ = N(Q) ^ (e / 2) * f ϑ` for all `ϑ`. -/
lemma HasAbsUpToNormPower.exists_norm_div_eq {c : D.MFoldTwist → ℂ} {f : D.MFoldTwist → ℝ}
    (h_abs : D.HasAbsUpToNormPower c f) (hf_one : f 1 = 1) (hf : ∀ ϑ : D.MFoldTwist, 0 ≤ f ϑ)
    (hc : c 1 ≠ 0) :
    ∃ e : ℤ, ∀ ϑ : D.MFoldTwist, ‖c ϑ / c 1‖ = (ϑ.normQ : ℝ) ^ (e / 2 : ℝ) * f ϑ := by
  obtain ⟨C, k, h_norm⟩ := h_abs
  have hC : ‖c 1‖ ^ 2 = C := by simp [h_norm, hf_one, toAutChar_one_and_toTwist_one_and_Q_one]
  refine ⟨k, fun ϑ ↦ ?_⟩
  have h_sq : ((ϑ.normQ : ℝ) ^ (k / 2 : ℝ)) ^ 2 = (ϑ.normQ : ℝ) ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_ofNat,
      div_mul_cancel₀ _ two_ne_zero, Real.rpow_intCast]
  refine (pow_left_inj₀ (norm_nonneg _) (mul_nonneg (by positivity) (hf ϑ)) two_ne_zero).1 ?_
  rw [norm_div, div_pow, div_eq_iff (pow_ne_zero 2 (norm_ne_zero_iff.2 hc)), h_norm ϑ, mul_pow,
    h_sq, hC]
  ring

variable (D) in
/-- `F` is the product of the ratios of Hecke values of a ramified pair at the `n`-th powers of the
twists, for some `1 ≤ n ≤ m`. -/
def IsRamifiedRatio (F : D.MFoldTwist → ℝ) : Prop :=
  ∃ (p : D.CriticalPair) (n : D.LiftIndex), p.IsRamified ∧
    ∀ ϑ : D.MFoldTwist, F ϑ = D.lRatioProd p.character p.z (ϑ.pow n)

/-- Let `θ ι` be twists with small ratios: their moduli have norm `N ι = (θ ι).normQ` prime to `ℓ`,
and the inverse ratios of L-values of ramified pairs at their powers have height at most the cut-off
`D.x₁`. For `a` in a finite set `s`, let `F a` be a ramified ratio: `F a ϑ` is the product
`lRatioProd` of the ratios of Hecke values of a ramified pair at `ϑⁿ`, for a fixed `1 ≤ n ≤ m`. Then
the family `((N ι) ^ (e / 2) ∏_{a ∈ s} F a (θ ι))⁻¹` has height at most `#s · t · x₁`. -/
theorem HasSmallRatios.heightLe_inv_rpow_mul_prod {A : Type} {s : Finset A}
    {F : A → D.MFoldTwist → ℝ} {θ : PrimePadicIso → D.MFoldTwist}
    (hθ : D.HasSmallRatios θ) (e : ℤ) (hF : ∀ a ∈ s, D.IsRamifiedRatio (F a)) :
    HeightLe (fun ι : PrimePadicIso ↦
      ((((θ ι).normQ : ℝ) ^ (e / 2 : ℝ) * ∏ a ∈ s, F a (θ ι) : ℝ) : ℂ)⁻¹) (#s * (D.t * D.x₁)) := by
  -- Each factor is a product of at most `t` ratios, whose inverses have height at most `x₁`.
  have h_factor (a : A) (ha : a ∈ s) :
      HeightLe (fun ι : PrimePadicIso ↦ ((F a (θ ι) : ℝ) : ℂ)⁻¹) (D.t * D.x₁) := by
    obtain ⟨p, n, hp, h_eq⟩ := hF a ha
    have h_ratios : HeightLe
        (∏ z ∈ Icc 1 p.z, fun ι : PrimePadicIso ↦ ((p.lowerPoint z).ratio ((θ ι).powTwist n) 1)⁻¹)
        (∑ _z ∈ Icc 1 p.z, D.x₁) :=
      .prod fun z _ ↦ hθ.height_le n (p.lowerPoint z) 1 hp
    refine h_ratios.mono ?_ fun ι ↦ le_of_eq ?_
    · rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      grw [p.z_mem.2]
    · rw [h_eq, p.ofReal_lRatioProd, Finset.prod_apply, prod_inv_distrib]
      rfl
  have h_prod : HeightLe (∏ a ∈ s, fun ι : PrimePadicIso ↦ ((F a (θ ι) : ℝ) : ℂ)⁻¹)
      (#s * (D.t * D.x₁)) :=
    (TauCeti.PrimePadicIso.HeightLe.prod h_factor).mono (by simp) fun _ ↦ le_rfl
  -- The norm of the modulus is prime to the prime of `ι`, so its power does not raise the height.
  refine (h_prod.rpow_mul _ (fun _ ↦ -(e / 2)) hθ.coprime).mono le_rfl fun ι ↦ le_of_eq ?_
  rw [Rat.cast_neg, Real.rpow_neg (Nat.cast_nonneg _), Complex.ofReal_inv, Finset.prod_apply,
    prod_inv_distrib, ← mul_inv, Complex.ofReal_mul, Complex.ofReal_prod]
  norm_cast

/-- A function `G` of the twist that is a ramified ratio (`IsRamifiedRatio`) is nonnegative at every
`m`-fold twist `ϑ`. -/
lemma IsRamifiedRatio.nonneg {G : D.MFoldTwist → ℝ} (h : D.IsRamifiedRatio G)
    (ϑ : D.MFoldTwist) : 0 ≤ G ϑ := by
  obtain ⟨p, n, -, h_eq⟩ := h
  simpa [h_eq] using lRatioProd_nonneg p.character p.z (ϑ.pow n)

lemma IsRamifiedRatio.apply_one {G : D.MFoldTwist → ℝ} (h : D.IsRamifiedRatio G) : G 1 = 1 := by
  obtain ⟨p, n, -, h_eq⟩ := h
  rw [h_eq, p.lRatioProd_one_pow]

/-- For `i < j ≤ m`, `D.quotientRatio i j` is a ramified ratio (`IsRamifiedRatio`), with
`n = j − i`. It is the product of the ratios of Hecke values of
`D.untwistedLiftChar j / D.untwistedLiftChar i` at the powers ϑ^(j − i). -/
lemma isRamifiedRatio_quotientRatio {i j : ℕ} (hij : i < j) (hj : j ≤ D.m) :
    D.IsRamifiedRatio (D.quotientRatio i j) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hij
  let dist : D.LiftIndex := ⟨n + 1, n.succ_pos, by omega⟩
  exact ⟨D.quotientPair dist, dist, isRamified_quotientPair dist,
    quotientRatio_add_eq_lRatioProd dist i⟩

end Moduli

end New.Data

end
