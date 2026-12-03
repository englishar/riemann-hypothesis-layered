/-
Provenance: ported from DrMurphyIsIn/qrh-debruijn-newman
(https://github.com/DrMurphyIsIn/qrh-debruijn-newman),
commit b96cb435c739ef83a541b92e5f9cb53793bb0db7, file lean/dbn/DBNHeatApprox.lean,
which copies it byte-identically from DrMurphyIsIn/Arda (https://github.com/DrMurphyIsIn/Arda),
commit 9d224adfad0b78708dbcc4ab67d451e4b4bda859, file telperion/examples/dbn/lean/DBNHeatApprox.lean.
Author: Peter W. Murphy.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0);
see LICENSE and NOTICE in this repository.

Modified in this repository (Apache-2.0, section 4(b)): import paths renamed; build options added;
the unused base-time-0 approximants `GδIntegrand`, `Gδ`, `G` and 30 further declarations about them
removed.
No statement of a kept declaration was changed. The original header below is kept verbatim; it may
mention declarations or files that this port does not include.
-/
/-
  DBNHeatApprox -- the de Bruijn approximants of the heat flow `H_t` (Route C / C3, obligations
  L2a-L2d of telperion/docs/DESIGN_RH_dbn_debruijn_real_zeros_2026-09-22.md, sections 2.2-2.4),
  plus the Hurwitz transfer of "zero-free off the real axis" from the approximants to `H_t`.

  The approximants (memo section 2.2):

    Gδ δ N z := ∫_0^∞ cosh(δu)^N Φ(u) cos(zu) du,          G t N := Gδ (√(2t/N)) N,

  i.e. the heat kernel `e^{tu²}` is replaced by `cosh(u √(2t/N))^N`.  This is the
  vertical-shift-average discretisation, NOT the `(1 + tu²/N)^N` (`1 − ε D²`) one, which only
  preserves a zero strip and does not contract it (memo section 2.3, recorded footgun).

  What IS proved here (axiom-clean, see AxiomGuardDBN.lean):
    * L2a: every `Gδ δ N` integrand is integrable (`integrableOn_GδIntegrand`); `Gδ δ N` is
      entire (`differentiable_Gδ`), even (`Gδ_neg`), real (`Gδ_conj`, `Gδ_ofReal_im`), with the
      growth bound `‖Gδ δ N z‖ ≤ ∫_0^∞ cosh(δu)^N |Φ(u)| e^{|Im z| u} du` (`norm_Gδ_le`), which for
      `G t N` is dominated uniformly in `N` by `∫_0^∞ e^{tu²} |Φ(u)| e^{|Im z| u} du`
      (`norm_G_le`, `t ≥ 0`), and the explicit order bound
      `‖Gδ δ N z‖ ≤ (ΦBoundConst/π) exp((2/3)((9 + N|δ| + ‖z‖)/2)^{3/2})`
      (`norm_Gδ_le_exp_rpow_norm`): every approximant has order `≤ 3/2 < 2`, the growth input
      the Hadamard factorisation (L3) needs;
    * L2b: the shift identity `Gδ δ (N+1) = T_δ (Gδ δ N)` (`Gδ_succ`, `T_δ = DBN.shiftAvg δ`)
      and hence `Gδ δ N = T_δ^N (H 0)` (`Gδ_eq_iterate`);
    * L2c: `1 + x²/2 ≤ cosh x`, `cosh(u√(2t/N))^N → e^{tu²}` (squeeze against
      `(1 + tu²/N)^N`), and `G t N → H t` uniformly on every horizontal strip
      `|Im z| ≤ R` (`tendstoUniformlyOn_G`), hence locally uniformly on `ℂ`
      (`tendstoLocallyUniformly_G`), for every `t ≥ 0`;
    * L2d: `Φ(u) > 0` for every real `u` (`Φ_pos`), so `H t 0 > 0` and `Gδ δ N 0 > 0`
      (`H_zero_re_pos`, `Gδ_zero_re_pos`): the heat flow and the approximants are not identically
      zero.  (This replaces the memo's Fourier-uniqueness route to `H_t ≢ 0`: positivity of `Φ`
      at the single point `z = 0` suffices and needs no zeta input.)
    * Hurwitz transfer (`H_ne_zero_of_approx`): for `t ≥ 0`, if eventually every `G t N` has no
      zero off the real axis, then neither has `H t` (via `DBNHurwitz.hurwitz_ne_zero_of_entire`).

  What is NOT here: that the approximants `G t N` have only real zeros (that needs the zero strip
  of `H_0`, obligation L1, and the Hadamard factorisation, obligation L3, fed into the step lemma of
  `DBNStep.lean`); de Bruijn's theorem itself (registry node `RH.dbn_debruijn_real_zeros`, NOT
  stated here).  Nothing here proves RH.  conjecture1_proved = False.
-/
import Corollaries.DBN.DBNDefs
import Corollaries.DBN.DBNStep
import Corollaries.DBN.DBNHurwitz

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

open Real MeasureTheory Set Filter Topology ComplexConjugate

namespace DBN

/-! ### Elementary bounds -/

/-- `‖cos w‖ ≤ exp |Im w|`. -/
lemma norm_cos_le_exp_abs_im (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  have h1 : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_sub]
    linarith [neg_abs_le w.im, le_abs_self w.im]
  have h2 : ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, mul_zero, Complex.neg_im,
      Complex.I_im, mul_one, zero_sub, neg_neg]
    linarith [neg_abs_le w.im, le_abs_self w.im]
  calc ‖Complex.cos w‖
      = ‖(Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)) / 2‖ := rfl
    _ = ‖Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)‖ / 2 := by
        rw [norm_div, Complex.norm_two]
    _ ≤ (Real.exp |w.im| + Real.exp |w.im|) / 2 := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = Real.exp |w.im| := by ring

/-- `‖cos(z u)‖ ≤ exp(|Im z| u)` for `u ≥ 0`. -/
lemma norm_cos_mul_le {u : ℝ} (hu : 0 ≤ u) (z : ℂ) :
    ‖Complex.cos (z * u)‖ ≤ Real.exp (|z.im| * u) := by
  refine (norm_cos_le_exp_abs_im _).trans (le_of_eq ?_)
  have him : (z * (u : ℂ)).im = z.im * u := by simp
  rw [him, abs_mul, abs_of_nonneg hu]

/-- `1 + x²/2 ≤ cosh x` (the first two terms of the cosh series). -/
lemma one_add_sq_div_two_le_cosh (x : ℝ) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  have h := sum_le_hasSum (Finset.range 2)
    (fun n _ ↦ div_nonneg (by rw [pow_mul]; positivity) (by positivity)) (Real.hasSum_cosh x)
  simpa [Finset.sum_range_succ] using h

/-- `cosh(δu)^N ≤ exp(N δ² u² / 2)` (from `cosh x ≤ exp(x²/2)`). -/
lemma cosh_pow_le_exp (δ u : ℝ) (N : ℕ) :
    Real.cosh (δ * u) ^ N ≤ Real.exp (N * δ ^ 2 / 2 * u ^ 2) := by
  calc Real.cosh (δ * u) ^ N ≤ Real.exp ((δ * u) ^ 2 / 2) ^ N :=
        pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq _) N
    _ = Real.exp (N * δ ^ 2 / 2 * u ^ 2) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

/-- Integrability of `exp(a u² + b u) |Φ(u)|` on `(0, ∞)` (the island's universal majorant). -/
lemma integrableOn_exp_mul_abs_Φ (a b : ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (a * u ^ 2 + b * u) * |Φ u|) (Ioi 0) := by
  have hg := (integrableOn_exp_quad_mul_exp_neg_exp a (b + 9)).const_mul ΦBoundConst
  have hcont : Continuous (fun u : ℝ ↦ Real.exp (a * u ^ 2 + b * u) * |Φ u|) := by fun_prop
  refine hg.mono' hcont.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun u hu ↦ ?_
  have hΦ := abs_Φ_le (le_of_lt hu)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc Real.exp (a * u ^ 2 + b * u) * |Φ u|
      ≤ Real.exp (a * u ^ 2 + b * u)
          * (ΦBoundConst * (Real.exp (9 * u) * Real.exp (-(π / 2) * Real.exp (4 * u)))) := by
        gcongr
    _ = ΦBoundConst * (Real.exp (a * u ^ 2 + (b + 9) * u)
          * Real.exp (-(π / 2) * Real.exp (4 * u))) := by
        have e : Real.exp (a * u ^ 2 + (b + 9) * u)
            = Real.exp (a * u ^ 2 + b * u) * Real.exp (9 * u) := by
          rw [← Real.exp_add]; ring_nf
        rw [e]
        ring

/-! ### L2a: the approximants `Gδ δ N` and `G t N` -/


/-! ### L2b: the shift identity `Gδ δ (N+1) = T_δ (Gδ δ N)` -/


/-! ### L2a: an explicit order bound (`≤ 3/2`) for the approximants -/

/-- `cosh x ≤ exp |x|`. -/
lemma cosh_le_exp_abs (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  rw [Real.cosh_eq]
  have h1 : Real.exp x ≤ Real.exp |x| := Real.exp_le_exp.mpr (le_abs_self x)
  have h2 : Real.exp (-x) ≤ Real.exp |x| := Real.exp_le_exp.mpr (neg_le_abs x)
  linarith

/-- Young's inequality in the form used for the order bound:
`A u ≤ (2/3) (A/2)^{3/2} + (8/3) u³` for `A, u ≥ 0`. -/
lemma mul_le_rpow_add_cube {A u : ℝ} (hA : 0 ≤ A) (hu : 0 ≤ u) :
    A * u ≤ 2 / 3 * (A / 2) ^ (3 / 2 : ℝ) + 8 / 3 * u ^ 3 := by
  have hpq : (3 / 2 : ℝ).HolderConjugate 3 :=
    (Real.holderConjugate_iff_eq_conjExponent (by norm_num)).mpr (by norm_num)
  have h := Real.young_inequality_of_nonneg (by positivity : 0 ≤ A / 2)
    (by positivity : 0 ≤ 2 * u) hpq
  have h3 : (2 * u) ^ (3 : ℝ) = (2 * u) ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h3] at h
  calc A * u = A / 2 * (2 * u) := by ring
    _ ≤ (A / 2) ^ (3 / 2 : ℝ) / (3 / 2) + (2 * u) ^ 3 / 3 := h
    _ = 2 / 3 * (A / 2) ^ (3 / 2 : ℝ) + 8 / 3 * u ^ 3 := by ring


/-! ### L2c: convergence of the kernels and of the approximants -/

/-- For `t ≥ 0`: `cosh(√(2t/N) u)^N ≤ exp(t u²)` (for every `N`, including `N = 0`). -/
lemma cosh_sqrt_pow_le {t : ℝ} (ht : 0 ≤ t) (N : ℕ) (u : ℝ) :
    Real.cosh (Real.sqrt (2 * t / N) * u) ^ N ≤ Real.exp (t * u ^ 2) := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp only [pow_zero]
    exact Real.one_le_exp (by positivity)
  · refine (cosh_pow_le_exp _ u N).trans (le_of_eq ?_)
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [Real.sq_sqrt (by positivity)]
    congr 1
    field_simp

/-- For `t ≥ 0`: `(1 + t u²/N)^N ≤ cosh(√(2t/N) u)^N` (from `1 + x²/2 ≤ cosh x`). -/
lemma one_add_div_pow_le_cosh_sqrt_pow {t : ℝ} (ht : 0 ≤ t) (N : ℕ) (u : ℝ) :
    (1 + t * u ^ 2 / N) ^ N ≤ Real.cosh (Real.sqrt (2 * t / N) * u) ^ N := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp
  · apply pow_le_pow_left₀ (by positivity)
    refine le_trans (le_of_eq ?_) (one_add_sq_div_two_le_cosh _)
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp

/-- **L2c: the kernels converge**: `cosh(√(2t/N) u)^N → e^{tu²}` for `t ≥ 0`. -/
theorem tendsto_cosh_sqrt_pow {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    Tendsto (fun N : ℕ ↦ Real.cosh (Real.sqrt (2 * t / N) * u) ^ N) atTop
      (𝓝 (Real.exp (t * u ^ 2))) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (Real.tendsto_one_add_div_pow_exp (t * u ^ 2))
    tendsto_const_nhds (fun N ↦ one_add_div_pow_le_cosh_sqrt_pow ht N u)
    (fun N ↦ cosh_sqrt_pow_le ht N u)


/-! ### L2d: positivity of `Φ`; `H t` and `Gδ δ N` are not identically zero -/

/-- The terms of the `Φ` series are positive for `u ≥ 0`
(`2π²n⁴e^{9u} − 3πn²e^{5u} = πn²e^{5u}(2πn²e^{4u} − 3)` and `2π > 3`). -/
lemma Φ_term_pos {u : ℝ} (hu : 0 ≤ u) (n : ℕ+) :
    0 < (2 * π ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u) - 3 * π * (n : ℝ) ^ 2 * Real.exp (5 * u))
      * Real.exp (-π * (n : ℝ) ^ 2 * Real.exp (4 * u)) := by
  apply mul_pos _ (Real.exp_pos _)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.pos
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have he : Real.exp (9 * u) = Real.exp (4 * u) * Real.exp (5 * u) := by
    rw [← Real.exp_add]; ring_nf
  have h4 : 1 ≤ Real.exp (4 * u) := Real.one_le_exp (by linarith)
  have hπ : 3 < π := Real.pi_gt_three
  have hprod : 1 ≤ (n : ℝ) ^ 2 * Real.exp (4 * u) := by nlinarith
  have key : 0 < 2 * π * ((n : ℝ) ^ 2 * Real.exp (4 * u)) - 3 := by nlinarith
  have hfac : 2 * π ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u) - 3 * π * (n : ℝ) ^ 2 * Real.exp (5 * u)
      = (π * (n : ℝ) ^ 2 * Real.exp (5 * u)) * (2 * π * ((n : ℝ) ^ 2 * Real.exp (4 * u)) - 3) := by
    rw [he]; ring
  rw [hfac]
  have : 0 < π * (n : ℝ) ^ 2 * Real.exp (5 * u) := by positivity
  positivity

/-- **`Φ` is positive** on all of `ℝ` (termwise for `u ≥ 0`, then by evenness). -/
theorem Φ_pos (u : ℝ) : 0 < Φ u := by
  wlog hu : 0 ≤ u generalizing u
  · rw [← Φ_neg]
    exact this (-u) (by linarith)
  unfold Φ
  exact (summable_Φ_term u).tsum_pos (fun n ↦ (Φ_term_pos hu n).le) 1 (Φ_term_pos hu 1)

/-- Positivity of a real weighted `Φ`-integral. -/
lemma setIntegral_weight_mul_Φ_pos {w : ℝ → ℝ} (hwpos : ∀ u, 0 < w u)
    (hint : IntegrableOn (fun u ↦ w u * Φ u) (Ioi 0)) :
    0 < ∫ u in Ioi (0 : ℝ), w u * Φ u := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun u ↦ (mul_pos (hwpos u) (Φ_pos u)).le) hint]
  have hsupp : Function.support (fun u ↦ w u * Φ u) = univ := by
    ext u
    simp only [Function.mem_support, mem_univ, iff_true]
    exact (mul_pos (hwpos u) (Φ_pos u)).ne'
  rw [hsupp, univ_inter, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- **L2d: `H t 0 > 0`**, so `H t` is not identically zero (every real `t`). -/
theorem H_zero_re_pos (t : ℝ) : 0 < (H t 0).re := by
  have h0 : H t 0 = ((∫ u in Ioi (0 : ℝ), Real.exp (t * u ^ 2) * Φ u : ℝ) : ℂ) := by
    have := H_ofReal t 0
    simp only [Complex.ofReal_zero, zero_mul, Real.cos_zero, mul_one] at this
    exact this
  rw [h0, Complex.ofReal_re]
  refine setIntegral_weight_mul_Φ_pos (fun u ↦ Real.exp_pos _) ?_
  refine (integrableOn_exp_mul_abs_Φ t 0).congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [abs_of_pos (Φ_pos u), zero_mul, add_zero]

theorem H_zero_ne_zero (t : ℝ) : H t 0 ≠ 0 := by
  intro h
  have := H_zero_re_pos t
  rw [h, Complex.zero_re] at this
  exact lt_irrefl _ this


/-! ### The Hurwitz transfer to `H t` -/


end DBN
