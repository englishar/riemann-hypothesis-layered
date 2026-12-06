module

public import Strip.New.Strip.KZG
public import Strip.New.Strip.KZYoung

set_option autoImplicit false

/-!
# Left convolution by an integrable kernel (KZ-G, steps 1–3)

On `G = U(diag ε)` with its Haar measure (left and right invariant),
`conv Z u x = ∫ Z(b) u(b⁻¹ x) db` (`New.KZ.Conv.conv`), which is `New.convolve Z u`
(`conv_eq_convolve`).

* Analysis: continuity and boundedness for `Z ∈ L¹`, `u` bounded continuous; Young's inequality
  `‖Z ⋆ q‖₂ ≤ ‖Z‖₁ ‖q‖₂` (`lintegral_enorm_conv_sq_le`, `norm_toLp_conv_le`); associativity
  (`conv_conv`).
* **Step 1** (`isDerivedAction_convMap`): for `Z ∈ L¹` continuous, `u ↦ Z ⋆ u` from `M(l)` to `L²`
  is a derived intertwiner. The difference quotients of `u` converge in `L²` (Lemma DA for `M(l)`),
  and Young carries them through `Z ⋆ ·`.
* **Step 2** (`conv_idem_of_fixed`): if `F ∈ L²` is bounded continuous and `π(e_l) F = F`, then
  `F ⋆ idem_l = F` with `idem_l = d_l c_l`; hence `Z ⋆ c_l = Z / d_l`.
* **Step 3** (`derived_unique`): two derived intertwiners on `M(l)` that agree on `c_l` are equal.
-/

@[expose] public section

noncomputable section

namespace New.KZ.Conv

open MeasureTheory ENNReal Matrix Norms.L2Operator Filter Topology ComplexConjugate Complex
  DiscreteSeries
open scoped InnerProductSpace

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}

/-- Left convolution `(Z ⋆ u)(x) = ∫ Z(b) u(b⁻¹ x) db` on `U(diag ε)`. -/
def conv (Z u : USign ε → ℂ) (x : USign ε) : ℂ := ∫ b, Z b * u (b⁻¹ * x)

/-- `conv` is `New.convolve` (left invariance of the Haar measure). -/
lemma convolve_eq_conv (Z u : USign ε → ℂ) (x : USign ε) :
    New.convolve Z u x = conv Z u x := by
  unfold New.convolve conv
  rw [← integral_mul_left_eq_self (fun b ↦ Z b * u (b⁻¹ * x)) x]
  refine integral_congr_ae (.of_forall fun a ↦ ?_)
  simp [mul_assoc, smul_eq_mul, mul_comm]

lemma conv_mul_right (Z u : USign ε → ℂ) (x h : USign ε) :
    conv Z u (x * h) = conv Z (fun y ↦ u (y * h)) x := by
  simp [conv, mul_assoc]

section Basic

variable {Z u v : USign ε → ℂ}

lemma ibm_sub (hu : IsBoundedMeasurable u) (hv : IsBoundedMeasurable v) :
    IsBoundedMeasurable (u - v) := by
  obtain ⟨C, hC⟩ := hu.2
  obtain ⟨D, hD⟩ := hv.2
  exact ⟨hu.1.sub hv.1, C + D, fun y ↦ (norm_sub_le _ _).trans (add_le_add (hC y) (hD y))⟩

lemma ibm_smul (c : ℂ) (hu : IsBoundedMeasurable u) : IsBoundedMeasurable (c • u) := by
  obtain ⟨C, hC⟩ := hu.2
  exact ⟨hu.1.const_smul c, ‖c‖ * C, fun y ↦ by
    rw [Pi.smul_apply, norm_smul]; exact mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _)⟩

lemma integrable_integrand (hZ : Integrable Z) (hu : IsBoundedMeasurable u) (x : USign ε) :
    Integrable fun b ↦ Z b * u (b⁻¹ * x) :=
  hu.integrable_mul_comp hZ (fun b ↦ b⁻¹ * x) (by fun_prop)

lemma norm_conv_le (hZ : Integrable Z) {C : ℝ} (hC : ∀ g, ‖u g‖ ≤ C) (x : USign ε) :
    ‖conv Z u x‖ ≤ (∫ b, ‖Z b‖) * C := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hZ.norm.mul_const C) (.of_forall fun b ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)

lemma continuous_conv (hZ : Integrable Z) (hu : Continuous u) {C : ℝ} (hC : ∀ g, ‖u g‖ ≤ C) :
    Continuous (conv Z u) := by
  refine continuous_of_dominated (bound := fun b ↦ ‖Z b‖ * C)
    (fun x ↦ hZ.1.mul (hu.comp (by fun_prop)).aestronglyMeasurable)
    (fun x ↦ .of_forall fun b ↦ ?_) (hZ.norm.mul_const C)
    (.of_forall fun b ↦ continuous_const.mul (hu.comp (by fun_prop)))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)

lemma isBoundedMeasurable_conv (hZ : Integrable Z) (hu : Continuous u) {C : ℝ}
    (hC : ∀ g, ‖u g‖ ≤ C) : IsBoundedMeasurable (conv Z u) :=
  .of_continuous ⟨_, norm_conv_le hZ hC⟩ (continuous_conv hZ hu hC)

lemma conv_add (hZ : Integrable Z) (hu : IsBoundedMeasurable u) (hv : IsBoundedMeasurable v) :
    conv Z (u + v) = conv Z u + conv Z v := by
  funext x
  simp only [conv, Pi.add_apply, mul_add]
  exact integral_add (integrable_integrand hZ hu x) (integrable_integrand hZ hv x)

lemma conv_sub (hZ : Integrable Z) (hu : IsBoundedMeasurable u) (hv : IsBoundedMeasurable v) :
    conv Z (u - v) = conv Z u - conv Z v := by
  funext x
  simp only [conv, Pi.sub_apply, mul_sub]
  exact integral_sub (integrable_integrand hZ hu x) (integrable_integrand hZ hv x)

lemma conv_smul (c : ℂ) : conv Z (c • u) = c • conv Z u := by
  funext x
  simp only [conv, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
  exact integral_const_mul c _

lemma conv_sum {ι : Type*} (s : Finset ι) (hZ : Integrable Z) {u : ι → USign ε → ℂ}
    (hu : ∀ i, IsBoundedMeasurable (u i)) :
    conv Z (∑ i ∈ s, u i) = ∑ i ∈ s, conv Z (u i) := by
  funext x
  simp only [conv, Finset.sum_apply, Finset.mul_sum]
  exact integral_finsetSum _ fun i _ ↦ integrable_integrand hZ (hu i) x

lemma smul_conv (c : ℂ) : conv (c • Z) u = c • conv Z u := by
  funext x
  simp only [conv, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

/-- Associativity: `(W ⋆ Z) ⋆ u = W ⋆ (Z ⋆ u)` for `W, Z ∈ L¹` and `u` bounded measurable. -/
lemma conv_conv {W : USign ε → ℂ} (hW : Integrable W) (hZ : Integrable Z)
    (hu : IsBoundedMeasurable u) : conv (conv W Z) u = conv W (conv Z u) := by
  funext y
  have hF : IsBoundedMeasurable fun m : USign ε ↦ u (m⁻¹ * y) := hu.comp (by fun_prop)
  have h := integral_smul_integral_eq_integral_conv_smul (μ := volume) (ν := volume)
    (𝕜 := ℂ) id hW hZ hF measurable_id
  simp only [id, smul_eq_mul, _root_.mul_inv_rev] at h
  simp only [conv]
  rw [← show ∫ x, W x * ∫ g, Z g * u (g⁻¹ * x⁻¹ * y) =
      ∫ g, (∫ x, W x * Z (x⁻¹ * g)) * u (g⁻¹ * y) from h]
  refine integral_congr_ae (.of_forall fun b ↦ ?_)
  simp [mul_assoc]

end Basic

/-! ### Young's inequality `L¹ ⋆ L² → L²` -/

section Young

variable {Z q : USign ε → ℂ}

/-- **Young** for `conv`: `∫⁻ ‖Z ⋆ q‖² ≤ (∫⁻ ‖Z‖)² ∫⁻ ‖q‖²`. -/
theorem lintegral_enorm_conv_sq_le (hZ : Continuous Z) (hq : Continuous q) :
    ∫⁻ x, ‖conv Z q x‖ₑ ^ 2 ≤ (∫⁻ b, ‖Z b‖ₑ) ^ 2 * ∫⁻ x, ‖q x‖ₑ ^ 2 := by
  have hX : Measurable fun b : USign ε ↦ ‖Z b‖ₑ := hZ.measurable.eNorm
  have pt : ∀ x : USign ε, ‖conv Z q x‖ₑ ^ 2 ≤
      (∫⁻ b, ‖Z b‖ₑ) * ∫⁻ b, ‖Z b‖ₑ * ‖q (b⁻¹ * x)‖ₑ ^ 2 := by
    intro x
    calc ‖conv Z q x‖ₑ ^ 2 ≤ (∫⁻ b, ‖Z b * q (b⁻¹ * x)‖ₑ) ^ 2 := by
          gcongr; exact eNorm_integral_le_lintegral_eNorm _
      _ = (∫⁻ b, ‖Z b‖ₑ * ‖q (b⁻¹ * x)‖ₑ) ^ 2 := by simp_rw [eNorm_mul]
      _ ≤ _ := Young.lintegral_mul_sq_le volume hX.aemeasurable
          (hq.comp (by fun_prop : Continuous fun b : USign ε ↦ b⁻¹ * x)).measurable.eNorm.aemeasurable
  have hprod : Measurable fun p : USign ε × USign ε ↦ ‖Z p.2‖ₑ * ‖q (p.2⁻¹ * p.1)‖ₑ ^ 2 :=
    (hX.comp measurable_snd).mul
      ((hq.comp (by fun_prop : Continuous fun p : USign ε × USign ε ↦ p.2⁻¹ * p.1)).measurable.eNorm.pow_const 2)
  calc ∫⁻ x, ‖conv Z q x‖ₑ ^ 2
      ≤ ∫⁻ x, (∫⁻ b, ‖Z b‖ₑ) * ∫⁻ b, ‖Z b‖ₑ * ‖q (b⁻¹ * x)‖ₑ ^ 2 := lintegral_mono pt
    _ = (∫⁻ b, ‖Z b‖ₑ) * ∫⁻ x, ∫⁻ b, ‖Z b‖ₑ * ‖q (b⁻¹ * x)‖ₑ ^ 2 :=
        lintegral_const_mul _ hprod.lintegral_prod_right'
    _ = (∫⁻ b, ‖Z b‖ₑ) * ∫⁻ b, ∫⁻ x, ‖Z b‖ₑ * ‖q (b⁻¹ * x)‖ₑ ^ 2 := by
        rw [lintegral_lintegral_swap hprod.aemeasurable]
    _ = (∫⁻ b, ‖Z b‖ₑ) * ∫⁻ b, ‖Z b‖ₑ * ∫⁻ x, ‖q x‖ₑ ^ 2 := by
        congr 1; refine lintegral_congr fun b ↦ ?_
        have hm : Measurable fun x ↦ ‖q (b⁻¹ * x)‖ₑ ^ 2 :=
          (hq.comp (by fun_prop : Continuous fun x : USign ε ↦ b⁻¹ * x)).measurable.eNorm.pow_const 2
        rw [lintegral_const_mul _ hm, lintegral_mul_left_eq_self (fun x ↦ ‖q x‖ₑ ^ 2) b⁻¹]
    _ = _ := by rw [lintegral_mul_const _ hX, ← mul_assoc, sq]

lemma aestronglyMeasurable_conv (hZ : Continuous Z) (hq : Continuous q) :
    AEStronglyMeasurable (conv Z q) := by
  have : StronglyMeasurable fun p : USign ε × USign ε ↦ Z p.2 * q (p.2⁻¹ * p.1) :=
    (by fun_prop : Continuous fun p : USign ε × USign ε ↦ Z p.2 * q (p.2⁻¹ * p.1)).stronglyMeasurable
  exact this.integral_prod_right'.aestronglyMeasurable

lemma eLpNorm_two_eq {f : USign ε → ℂ} (hf : AEStronglyMeasurable f) :
    eLpNorm f 2 volume = (∫⁻ x, ‖f x‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
  simp

lemma eLpNorm_conv_le (hZ : Continuous Z) (hq : Continuous q) :
    eLpNorm (conv Z q) 2 volume ≤ (∫⁻ b, ‖Z b‖ₑ) * eLpNorm q 2 volume := by
  rw [eLpNorm_two_eq (aestronglyMeasurable_conv hZ hq), eLpNorm_two_eq hq.aestronglyMeasurable]
  calc (∫⁻ x, ‖conv Z q x‖ₑ ^ 2) ^ (1 / 2 : ℝ)
      ≤ ((∫⁻ b, ‖Z b‖ₑ) ^ 2 * ∫⁻ x, ‖q x‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
        gcongr; exact lintegral_enorm_conv_sq_le hZ hq
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
          ← ENNReal.rpow_mul]
        norm_num

lemma memLp_conv (hZ : Integrable Z) (hZc : Continuous Z) (hq : MemLp q 2) (hqc : Continuous q) :
    MemLp (conv Z q) 2 :=
  memLp_iff.2 ((eLpNorm_conv_le hZc hqc).trans_lt (ENNReal.mul_lt_top hZ.2 (memLp_iff.1 hq)))

lemma norm_toLp_conv_le (hZ : Integrable Z) (hZc : Continuous Z) (hq : MemLp q 2)
    (hqc : Continuous q) :
    ‖(memLp_conv hZ hZc hq hqc).toLp‖ ≤ (∫ b, ‖Z b‖) * ‖hq.toLp‖ := by
  rw [Lp.norm_toLp, Lp.norm_toLp, integral_norm_eq_lintegral_eNorm hZ.1, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hZ.2.ne (memLp_iff.1 hq).ne) (eLpNorm_conv_le hZc hqc)

end Young

/-! ### Right translation of `toLp` -/

lemma rightRegularL2_toLp {F : USign ε → ℂ} (hF : MemLp F 2) (h : USign ε) :
    rightRegularL2 h hF.toLp =
      (hF.comp_measurePreserving (measurePreserving_mul_right volume h)).toLp
        (fun y ↦ F (y * h)) := by
  refine Lp.ext ?_
  have h1 := DomMulAct.smul_Lp_ae_eq (DomMulAct.mk (MulOpposite.op h)) hF.toLp
  have h2 := (measurePreserving_mul_right (volume : Measure (USign ε)) h).quasiMeasurePreserving.ae_eq_comp
    hF.coeFn_toLp
  have h3 := (hF.comp_measurePreserving (measurePreserving_mul_right volume h)).coeFn_toLp
  change ⇑(DomMulAct.mk (MulOpposite.op h) • hF.toLp) =ᵐ[volume] _
  filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
  rw [hy1]
  have hyh : DomMulAct.mk.symm (DomMulAct.mk (MulOpposite.op h)) • y = y * h := by
    simp [MulOpposite.smul_eq_mul_unop]
  rw [hyh]
  exact hy2.trans hy3.symm

lemma toLp_sub_sub_smul {a b c : USign ε → ℂ} (ha : MemLp a 2 volume) (hb : MemLp b 2 volume)
    (hc : MemLp c 2 volume) (t : ℝ) : ha.toLp - hb.toLp - t • hc.toLp =
      ((ha.sub hb).sub (hc.const_smul (t : ℂ))).toLp (a - b - (t : ℂ) • c) := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), ← MemLp.toLp_const_smul, ← MemLp.toLp_sub,
    ← MemLp.toLp_sub]
  rfl

/-! ### Step 1: `u ↦ Z ⋆ u` is a derived intertwiner -/

section Step1

variable [Nonempty n] {A : ℕ} {l : HCParam ε} (hg : l.HasLargeGap A)
include hg

lemma exists_bound_ds (u : l.DsModule) : ∃ C : ℝ, ∀ g, ‖u.val.val g‖ ≤ C := by
  obtain ⟨K, hK⟩ := hg.exists_decay_bound u 0 (Nat.zero_le _)
  exact ⟨K, fun g ↦ by simpa using hK g⟩

lemma isBoundedMeasurable_ds (u : l.DsModule) : IsBoundedMeasurable u.val.val :=
  .of_continuous (exists_bound_ds hg u) (by fun_prop)

/-- The `L²` difference quotients of `u ∈ M(l)` converge (Lemma DA for `M(l)` itself, without the
factor `√d` of `toL2`). -/
lemma hasDerivAt_toLp (Y : unitaryLie (signMatrix ε)) (v : l.DsModule) :
    HasDerivAt (fun t : ℝ ↦ rightRegularL2 (expU (t • Y)) (hg.memLp v).toLp)
      (hg.memLp (l.dsAction (Y : Matrix n n ℂ) v)).toLp 0 := by
  have hd : √l.formalDegree ≠ 0 := (Real.sqrt_pos.2 (formalDegree_pos hg)).ne'
  have key (w : l.DsModule) : hg.toL2 w = √l.formalDegree • (hg.memLp w).toLp := rfl
  have h := (hg.isDerivedAction_toL2 Y v).const_smul (√l.formalDegree)⁻¹
  simp only [key, ContinuousLinearMap.map_smul_of_tower, smul_smul, inv_mul_cancel₀ hd,
    one_smul] at h
  convert h using 1
  ext1 t
  simp [smul_smul, inv_mul_cancel₀ hd]

variable {Z : USign ε → ℂ} (hZ : Integrable Z) (hZc : Continuous Z)

/-- **`u ↦ Z ⋆ u`** from `M(l)` to `L²`, for `Z ∈ L¹` continuous. -/
def convMap : l.DsModule →ₗ[ℂ] (USign ε →₂[volume] ℂ) where
  toFun u := (memLp_conv hZ hZc (hg.memLp u) (by fun_prop)).toLp
  map_add' u v := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (.of_forall fun x ↦ ?_)
    have := congrFun (conv_add hZ (isBoundedMeasurable_ds hg u) (isBoundedMeasurable_ds hg v)) x
    simpa using this
  map_smul' c u := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (.of_forall fun x ↦ ?_)
    have := congrFun (conv_smul (Z := Z) (u := u.val.val) c) x
    simpa using this

lemma convMap_apply (u : l.DsModule) :
    convMap hg hZ hZc u = (memLp_conv hZ hZc (hg.memLp u) (by fun_prop)).toLp := rfl

/-- **Step 1.** `u ↦ Z ⋆ u` is a derived intertwiner `M(l) → L²`: right translation commutes with
`Z ⋆ ·`, and Young carries the `L²` difference quotients of `u` through it. -/
theorem isDerivedAction_convMap :
    IsDerivedAction rightRegularL2 (convMap hg hZ hZc) l.dsAction := by
  intro Y v
  have hD := hasDerivAt_toLp hg Y v
  rw [hasDerivAt_iff_isLittleO] at hD
  apply hasDerivAt_iff_isLittleO.2
  refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound (∫ b, ‖Z b‖) (.of_forall fun t ↦ ?_)) hD
  set e : USign ε := expU (t • Y)
  set w : USign ε → ℂ := (l.dsAction (Y : Matrix n n ℂ) v).val.val
  have hv := hg.memLp v
  have hw := hg.memLp (l.dsAction (Y : Matrix n n ℂ) v)
  have hve : MemLp (fun y ↦ v.val.val (y * e)) 2 :=
    hv.comp_measurePreserving (measurePreserving_mul_right volume e)
  have hbv := isBoundedMeasurable_ds hg v
  have hbw := isBoundedMeasurable_ds hg (l.dsAction (Y : Matrix n n ℂ) v)
  have hbve : IsBoundedMeasurable fun y ↦ v.val.val (y * e) := hbv.comp (by fun_prop)
  set q : USign ε → ℂ := (fun y ↦ v.val.val (y * e)) - v.val.val - (t : ℂ) • w
  have hq : MemLp q 2 := (hve.sub hv).sub (hw.const_smul (t : ℂ))
  have hqc : Continuous q := by
    have : Continuous w := by fun_prop
    have : Continuous fun y : USign ε ↦ v.val.val (y * e) := by fun_prop
    simp only [q]; fun_prop
  have h0 : expU ((0 : ℝ) • Y) = 1 := by rw [zero_smul]; exact expU_zero
  have hR : rightRegularL2 e (hg.memLp v).toLp - rightRegularL2 (expU ((0 : ℝ) • Y))
      (hg.memLp v).toLp - (t - 0) • hw.toLp = hq.toLp := by
    rw [h0, map_one, one_apply_eq_self, sub_zero, rightRegularL2_toLp,
      toLp_sub_sub_smul]
  have hconv_e : MemLp (fun y ↦ conv Z v.val.val (y * e)) 2 :=
    (memLp_conv hZ hZc hv (by fun_prop)).comp_measurePreserving (measurePreserving_mul_right volume e)
  have hL : rightRegularL2 e (convMap hg hZ hZc v) - rightRegularL2 (expU ((0 : ℝ) • Y))
      (convMap hg hZ hZc v) - (t - 0) • convMap hg hZ hZc (l.dsAction (Y : Matrix n n ℂ) v) =
      (memLp_conv hZ hZc hq hqc).toLp := by
    rw [h0, map_one, one_apply_eq_self, sub_zero, convMap_apply, convMap_apply,
      rightRegularL2_toLp, toLp_sub_sub_smul]
    refine MemLp.toLp_congr _ _ (.of_forall fun x ↦ ?_)
    simp only [q]
    rw [conv_sub hZ (ibm_sub hbve hbv) (ibm_smul (t : ℂ) hbw), conv_sub hZ hbve hbv,
      conv_smul]
    simp [conv_mul_right]
  rw [hL, hR]
  exact norm_toLp_conv_le hZ hZc hq hqc

end Step1

/-! ### Step 3: uniqueness of derived intertwiners on `M(l)` -/

section Step3

variable {l : HCParam ε} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {π : USign ε →* X →L[ℂ] X}

/-- **Step 3.** Two derived intertwiners `M(l) → X` that agree on `c_l` are equal: their
equalizer contains `c_l` and is stable under `𝔤 = 𝔲 ⊕ i𝔲`, and `M(l) = U(𝔤) c_l`. -/
theorem derived_unique {Φ Ψ : l.DsModule →ₗ[ℂ] X} (hΦ : IsDerivedAction π Φ l.dsAction)
    (hΨ : IsDerivedAction π Ψ l.dsAction) (h : Φ l.dsGenerator = Ψ l.dsGenerator) : Φ = Ψ := by
  let S : Submodule ℂ l.DsModule := LinearMap.ker (Φ - Ψ)
  have memS (v : l.DsModule) : v ∈ S ↔ Φ v = Ψ v := by
    simp [S, sub_eq_zero]
  have hS (v : l.DsModule) (hv : v ∈ S) (Y : unitaryLie (signMatrix ε)) :
      l.dsAction (Y : Matrix n n ℂ) v ∈ S := by
    rw [memS] at hv ⊢
    have h1 := hΦ Y v
    rw [hv] at h1
    exact h1.unique (hΨ Y v)
  have hS' (v : l.DsModule) (hv : v ∈ S) (M : Matrix n n ℂ) : l.dsAction M v ∈ S := by
    have hM := eq_unitaryLiePart_add_I_smul ε M
    have : l.dsAction M v = l.dsAction (unitaryLiePart ε M : Matrix n n ℂ) v +
        I • l.dsAction (unitaryLiePart ε (-I • M) : Matrix n n ℂ) v := by
      conv_lhs => rw [hM]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    rw [this]
    exact S.add_mem (hS v hv _) (S.smul_mem _ (hS v hv _))
  let S' : Submodule ℂ (SmoothU ε ℂ) := S.map l.DsModule.subtype
  have hgen : l.dsCoeffSmooth ∈ S' := ⟨l.dsGenerator, (memS _).2 h, rfl⟩
  have hle : l.DsModule ≤ S' := by
    refine sInf_le ⟨hgen, fun a b _ ↦ ?_⟩
    rw [Module.End.mem_invtSubmodule]
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨l.dsAction.E a b v, hS' v hv _, rfl⟩
  ext v
  obtain ⟨v', hv', hvv⟩ := hle v.property
  have : v' = v := Subtype.ext hvv
  subst this
  exact (memS _).1 hv'

end Step3

/-! ### Step 2: a vector fixed by `π(e_l)` is fixed by `· ⋆ idem_l` -/

section Step2

/-- `idem_l = d_l c_l`. -/
def idem (l : HCParam ε) : USign ε → ℂ := fun g ↦ (l.formalDegree : ℂ) * l.dsCoeff g

variable [Nonempty n] {A : ℕ} {l : HCParam ε} (hg : l.HasLargeGap A)
include hg

lemma integrable_dsKernel : Integrable l.dsKernel := by
  simpa using hg.integrable_dsKernel_mul_norm_pow 0 (Nat.zero_le _)

lemma conv_idem_eq (F : USign ε → ℂ) (x : USign ε) :
    conv F (idem l) x = ∫ a, l.dsKernel a * F (x * a) := by
  rw [← convolve_eq_conv]
  unfold New.convolve idem
  refine integral_congr_ae (.of_forall fun a ↦ ?_)
  simp only [smul_eq_mul]
  rw [dsCoeff_inv hg, dsKernel]

/-- `π(e_l)` acts coordinatewise on `(L²)ⁿ`. -/
lemma integratedRep_piRep_apply {κ : Type} [Fintype κ] (X : κ → USign ε →₂[volume] ℂ) (m : κ) :
    integratedRep (piRep (κ := κ) rightRegularL2) l.dsKernel X m =
      integratedRep rightRegularL2 l.dsKernel (X m) := by
  have he : Integrable fun g : USign ε ↦ l.dsKernel g * ‖g.val.val‖ ^ 0 := by
    simpa using integrable_dsKernel hg
  have h1 := map_integratedRep (isUnitaryRep_piRep (κ := κ) isUnitaryRep_rightRegularL2) he
    (ContinuousLinearMap.proj m) X
  have h2 := map_integratedRep isUnitaryRep_rightRegularL2 he (ContinuousLinearMap.id ℂ _) (X m)
  simp only [ContinuousLinearMap.proj_apply, piRep_apply, ContinuousLinearMap.id_apply] at h1 h2
  rw [h1, h2]

/-- **Step 2.** If `F ∈ L²` is bounded and continuous and `π(e_l) F = F`, then `F ⋆ idem_l = F`. -/
theorem conv_idem_of_fixed {F : USign ε → ℂ} (hF : MemLp F 2) (hFc : Continuous F) {C : ℝ}
    (hFb : ∀ g, ‖F g‖ ≤ C)
    (hfix : integratedRep rightRegularL2 l.dsKernel hF.toLp = hF.toLp) :
    conv F (idem l) = F := by
  set G : USign ε → ℂ := fun x ↦ ∫ a, l.dsKernel a * F (x * a)
  have he := integrable_dsKernel hg
  have hGc : Continuous G :=
    continuous_of_dominated (bound := fun a ↦ ‖l.dsKernel a‖ * C)
      (fun x ↦ he.1.mul (hFc.comp (by fun_prop)).aestronglyMeasurable)
      (fun x ↦ .of_forall fun a ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hFb _) (norm_nonneg _))
      (he.norm.mul_const C) (.of_forall fun a ↦ continuous_const.mul (hFc.comp (by fun_prop)))
  have hGb (x : USign ε) : ‖G x‖ ≤ (∫ a, ‖l.dsKernel a‖) * C := by
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le (he.norm.mul_const C) (.of_forall fun a ↦ ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hFb _) (norm_nonneg _)
  suffices hae : G =ᵐ[volume] F by
    funext x
    rw [conv_idem_eq hg]
    exact congrFun ((Continuous.ae_eq_iff_eq volume hGc hFc).1 hae) x
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s hs hμs ↦ Measure.integrableOn_of_bounded hμs.ne hGc.aestronglyMeasurable
      (.of_forall hGb))
    (fun s hs hμs ↦ Measure.integrableOn_of_bounded hμs.ne hFc.aestronglyMeasurable
      (.of_forall hFb)) fun s hs hμs ↦ ?_
  set w : USign ε → ℂ := s.indicator 1
  have hw : MemLp w 2 := memLp_indicator_const 2 hs.nullMeasurableSet (1 : ℂ) (Or.inr hμs.ne)
  have hwi : Integrable w := (integrable_indicator_iff hs).2 (integrableOn_const hμs.ne)
  have hconj (g : USign ε) : conj (w g) = w g := by
    by_cases hgs : g ∈ s <;> simp [w, hgs]
  have hind (H : USign ε → ℂ) : (fun g ↦ w g * H g) = s.indicator H := by
    funext g; by_cases hgs : g ∈ s <;> simp [w, hgs]
  have he0 : Integrable fun g : USign ε ↦ l.dsKernel g * ‖g.val.val‖ ^ 0 := by simpa using he
  have h1 := map_integratedRep isUnitaryRep_rightRegularL2 he0 (innerSL ℂ hw.toLp) hF.toLp
  rw [hfix] at h1
  simp only [innerSL_apply_apply, inner_toLp_rightRegularL2_toLp hw hF, hconj] at h1
  have h0 := inner_toLp_rightRegularL2_toLp hw hF 1
  simp only [map_one, one_apply_eq_self, mul_one, hconj] at h0
  rw [h0] at h1
  have hFm : IsBoundedMeasurable F := .of_continuous ⟨C, hFb⟩ hFc
  have hsw := integral_smul_integral_swap (μ := volume) (ν := volume) (𝕜 := ℂ) id hwi he hFm
    measurable_id
  simp only [id, smul_eq_mul] at hsw
  have hL : ∫ x in s, G x = ∫ g, w g * G g := by
    rw [hind, integral_indicator hs]
  have hR : ∫ x in s, F x = ∫ g, w g * F g := by
    rw [hind, integral_indicator hs]
  rw [hL, hR]
  calc ∫ g, w g * G g = ∫ g, w g * ∫ a, l.dsKernel a * F (g * a) := rfl
    _ = ∫ a, l.dsKernel a * ∫ g, w g * F (g * a) := hsw
    _ = ∫ a, l.dsKernel a * ∫ g, F (g * a) * w g := by simp_rw [mul_comm (w _)]
    _ = ∫ g, F g * w g := h1.symm
    _ = ∫ g, w g * F g := by simp_rw [mul_comm (F _)]

end Step2

end New.KZ.Conv
