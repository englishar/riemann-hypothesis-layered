module

public import Strip.New.Strip.KZConv

set_option autoImplicit false

/-!
# KZ-G, step 4: the convolution form of Theorem OS in degree one

* Kernels with polynomial weights: `New.KZ.Conv.WInt k Z` (`∫⁻ ‖g‖ᵏ |Z g| < ∞`), stable under
  products with entries of `g` or `g⁻¹` (losing one power) and under `conv` (`WInt.conv`).
* `New.KZ.Conv.KerOK l k Z`: `Z` continuous, bounded, of weight `k`, and `Z ⋆ idem_l = Z`.
* **Step 4** (`degreeOne`, `degreeOneDual`): for `x ∈ M(l)` with `OSGap l` and gap `500 N³ + A`,
  `g_{bj} x(g) = ∑_{c ∈ Reg⁺(l)} (Z_{c,b} ⋆ u_c)(g)` with `u_c ∈ M(l + 2e_c)` and `Z_{c,b}` good for
  `l + 2e_c` of weight `A`; and `(g⁻¹)_{jb} x(g) = ∑_{c ∈ Reg⁻(l)} (Z_{c,b} ⋆ u_c)(g)` with
  `u_c ∈ M(l − 2e_c)`.

The kernel is `Z_{c,b} = d_{l_c} · (ι z_c)_b`, `ι = daMap` (or `daMapDual`): both
`u ↦ (ι φ_c u)_b` and `u ↦ Z_{c,b} ⋆ u` are derived intertwiners `M(l_c) → L²` that agree on
`c_{l_c}` (steps 1–3), so they are equal.
-/

@[expose] public section

noncomputable section

namespace New.KZ.Conv

open MeasureTheory ENNReal Matrix Norms.L2Operator Filter Topology ComplexConjugate Complex
  DiscreteSeries New.KZ.OS
open scoped InnerProductSpace

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}

/-! ### Kernels with polynomial weights -/

section Weights

/-- The weight `‖g‖ᵏ` in `ℝ≥0∞`. -/
abbrev wt (k : ℕ) (g : USign ε) : ℝ≥0∞ := (‖g.val.val‖₊ : ℝ≥0∞) ^ k

/-- `Z` is integrable against `‖g‖ᵏ`. -/
def WInt (k : ℕ) (Z : USign ε → ℂ) : Prop := ∫⁻ g, wt k g * ‖Z g‖ₑ < ∞

lemma measurable_wt (k : ℕ) : Measurable (wt (ε := ε) k) := by
  have : Continuous fun g : USign ε ↦ ‖g.val.val‖₊ := by fun_prop
  exact (measurable_coe_nnreal_ennreal.comp this.measurable).pow_const k

lemma one_le_nnnorm [Nonempty n] (g : USign ε) : (1 : ℝ≥0∞) ≤ (‖g.val.val‖₊ : ℝ≥0∞) := by
  have h := U.one_le_norm (g := g)
  exact ENNReal.one_le_coe_iff.2 (by rw [← NNReal.coe_le_coe]; simpa using h)

lemma wt_mono [Nonempty n] {k k' : ℕ} (hk : k' ≤ k) (g : USign ε) : wt k' g ≤ wt k g :=
  pow_le_pow_right₀ (one_le_nnnorm g) hk

lemma wt_mul_le (k : ℕ) (b g : USign ε) : wt k g ≤ wt k b * wt k (b⁻¹ * g) := by
  rw [wt, wt, wt, ← mul_pow]
  gcongr
  have : g.val.val = b.val.val * (b⁻¹ * g).val.val := by simp [← mul_assoc]
  rw [this, ← ENNReal.coe_mul]
  exact ENNReal.coe_le_coe.2 (nnNorm_mul_le _ _)

variable {k : ℕ} {Z W : USign ε → ℂ}

lemma WInt.mono [Nonempty n] (h : WInt k Z) {k' : ℕ} (hk : k' ≤ k) : WInt k' Z :=
  lt_of_le_of_lt (lintegral_mono fun g ↦ by gcongr; exact wt_mono hk g) h

lemma WInt.integrable [Nonempty n] (h : WInt k Z) (hc : Continuous Z) : Integrable Z :=
  ⟨hc.aestronglyMeasurable, by
    have := h.mono (Nat.zero_le k)
    simpa [WInt, wt, HasFiniteIntegral] using this⟩

lemma WInt.smul (c : ℂ) (h : WInt k Z) : WInt k (c • Z) := by
  unfold WInt at *
  simp only [Pi.smul_apply, smul_eq_mul, eNorm_mul]
  calc ∫⁻ g, wt k g * (‖c‖ₑ * ‖Z g‖ₑ) = ‖c‖ₑ * ∫⁻ g, wt k g * ‖Z g‖ₑ := by
        rw [← lintegral_const_mul' _ _ eNorm_ne_top]; congr 1; funext g; ring
    _ < ∞ := ENNReal.mul_lt_top eNorm_lt_top h

lemma WInt.of_norm_mul_le (h : WInt (k + 1) Z) (f : USign ε → ℂ)
    (hf : ∀ g, ‖f g‖ ≤ ‖g.val.val‖) : WInt k fun g ↦ f g * Z g := by
  refine lt_of_le_of_lt (lintegral_mono fun g ↦ ?_) h
  rw [eNorm_mul, wt, wt, pow_succ, mul_assoc]
  gcongr
  exact eNorm_le_iff_norm_le.2 (hf g)

lemma WInt.entry (h : WInt (k + 1) Z) (i j : n) : WInt k fun g ↦ g.val.val i j * Z g :=
  h.of_norm_mul_le _ fun g ↦ norm_apply_le_l2_opNorm _ _ _

lemma WInt.invEntry (h : WInt (k + 1) Z) (i j : n) : WInt k fun g ↦ (g⁻¹).val.val i j * Z g :=
  h.of_norm_mul_le _ fun g ↦ by
    rw [← U.norm_inv (g := g)]; exact norm_apply_le_l2_opNorm _ _ _

/-- The weight is submultiplicative, so `conv` preserves `WInt k`. -/
lemma WInt.conv (hW : WInt k W) (hZ : WInt k Z) (hWc : Continuous W) (hZc : Continuous Z) :
    WInt k (Conv.conv W Z) := by
  unfold WInt at *
  have hWm : Measurable fun b ↦ wt k b * ‖W b‖ₑ := (measurable_wt k).mul hWc.measurable.eNorm
  have hprod : Measurable fun p : USign ε × USign ε ↦
      wt k p.2 * ‖W p.2‖ₑ * (wt k (p.2⁻¹ * p.1) * ‖Z (p.2⁻¹ * p.1)‖ₑ) :=
    (hWm.comp measurable_snd).mul (((measurable_wt k).mul hZc.measurable.eNorm).comp
      (by fun_prop : Continuous fun p : USign ε × USign ε ↦ p.2⁻¹ * p.1).measurable)
  have pt (g : USign ε) : wt k g * ‖Conv.conv W Z g‖ₑ ≤
      ∫⁻ b, wt k b * ‖W b‖ₑ * (wt k (b⁻¹ * g) * ‖Z (b⁻¹ * g)‖ₑ) := by
    calc wt k g * ‖Conv.conv W Z g‖ₑ ≤ wt k g * ∫⁻ b, ‖W b‖ₑ * ‖Z (b⁻¹ * g)‖ₑ := by
          gcongr
          refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
          simp_rw [eNorm_mul]
      _ = ∫⁻ b, wt k g * (‖W b‖ₑ * ‖Z (b⁻¹ * g)‖ₑ) := by
          rw [lintegral_const_mul' _ _ (by simp [wt])]
      _ ≤ _ := lintegral_mono fun b ↦ by
          calc wt k g * (‖W b‖ₑ * ‖Z (b⁻¹ * g)‖ₑ)
              ≤ wt k b * wt k (b⁻¹ * g) * (‖W b‖ₑ * ‖Z (b⁻¹ * g)‖ₑ) := by
                gcongr; exact wt_mul_le k b g
            _ = _ := by ring
  calc ∫⁻ g, wt k g * ‖Conv.conv W Z g‖ₑ
      ≤ ∫⁻ g, ∫⁻ b, wt k b * ‖W b‖ₑ * (wt k (b⁻¹ * g) * ‖Z (b⁻¹ * g)‖ₑ) := lintegral_mono pt
    _ = ∫⁻ b, ∫⁻ g, wt k b * ‖W b‖ₑ * (wt k (b⁻¹ * g) * ‖Z (b⁻¹ * g)‖ₑ) :=
        lintegral_lintegral_swap hprod.aemeasurable
    _ = ∫⁻ b, wt k b * ‖W b‖ₑ * ∫⁻ g, wt k g * ‖Z g‖ₑ := by
        refine lintegral_congr fun b ↦ ?_
        have hm : Measurable fun g ↦ wt k (b⁻¹ * g) * ‖Z (b⁻¹ * g)‖ₑ :=
          ((measurable_wt k).mul hZc.measurable.eNorm).comp (measurable_const_mul b⁻¹)
        rw [lintegral_const_mul _ hm, lintegral_mul_left_eq_self
          (fun g ↦ wt k g * ‖Z g‖ₑ) b⁻¹]
    _ = (∫⁻ b, wt k b * ‖W b‖ₑ) * ∫⁻ g, wt k g * ‖Z g‖ₑ := lintegral_mul_const _ hWm
    _ < ∞ := ENNReal.mul_lt_top hW hZ

lemma wint_of_integrable_mul_norm_pow {f : USign ε → ℂ}
    (h : Integrable fun g : USign ε ↦ f g * (‖g.val.val‖ : ℂ) ^ k) : WInt k f := by
  refine lt_of_le_of_lt (le_of_eq ?_) h.2
  refine lintegral_congr fun g ↦ ?_
  rw [eNorm_mul, eNorm_pow, mul_comm]
  congr 1
  rw [← ofReal_norm, Complex.norm_real, norm_norm, ofReal_norm]
  rfl

end Weights

/-- A good kernel for `l`, of weight `k`: continuous, bounded, `WInt k`, and `Z ⋆ idem_l = Z`. -/
structure KerOK (l : HCParam ε) (k : ℕ) (Z : USign ε → ℂ) : Prop where
  continuous : Continuous Z
  bounded : ∃ C : ℝ, ∀ g, ‖Z g‖ ≤ C
  wint : WInt k Z
  idem : conv Z (idem l) = Z

/-! ### Intertwiners for all of `gl n`, and the range of the GNS map -/

section Intertwine

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

lemma intertwine_all {ρ : GlModule n M} {σ : GlModule n N} (φ : M →ₗ[ℂ] N)
    (hE : ∀ (a b : n) (v : M), φ (ρ.E a b v) = σ.E a b (φ v)) (X : Matrix n n ℂ) (v : M) :
    φ (ρ X v) = σ X (φ v) := by
  have hX : X = ∑ a, ∑ b, X a b • Matrix.single a b (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    simp [Matrix.smul_single]
  rw [hX]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [hE]

lemma filtration_le_range {σ : GlModule n N} {ρ : GlModule n M} (φ : M →ₗ[ℂ] N) {x : M}
    (hE : ∀ (a b : n) (v : M), φ (ρ.E a b v) = σ.E a b (φ v)) :
    σ.filtration 1 (φ x) 0 ≤ LinearMap.range φ := by
  refine sInf_le ⟨⟨x, rfl⟩, fun a b _ ↦ ?_⟩
  rw [Module.End.mem_invtSubmodule]
  rintro _ ⟨v, rfl⟩
  exact ⟨ρ.E a b v, hE a b v⟩

end Intertwine

/-! ### The comparison: a realisation coordinate is a convolution -/

section Compare

variable [Nonempty n] {A A' : ℕ} {l l' : HCParam ε}

/-- Let `ι : (n → M(l)) → (L²)ⁿ` be a derived intertwiner for `σ`, given coordinatewise by bounded
continuous functions `D ξ m`, and `φ : M(l') → n → M(l)` a `gl n`-map with `π(e_{l'}) ι(φ c_{l'}) =
ι(φ c_{l'})`. Then every coordinate `D (φ u) b` is `Z ⋆ u` with `Z = d_{l'} D(φ c_{l'}) b`. -/
theorem realisation_eq_conv (hg' : l'.HasLargeGap A') {σ : GlModule n (n → l.DsModule)}
    {ι : (n → l.DsModule) →ₗ[ℂ] (n → USign ε →₂[volume] ℂ)}
    (hd : IsDerivedAction (piRep rightRegularL2) ι σ)
    (D : (n → l.DsModule) → n → USign ε → ℂ) (hDm : ∀ ξ m, MemLp (D ξ m) 2)
    (hι : ∀ ξ m, ι ξ m = (hDm ξ m).toLp) (hDc : ∀ ξ m, Continuous (D ξ m))
    (hDb : ∀ ξ m, ∃ C : ℝ, ∀ g, ‖D ξ m g‖ ≤ C) (hDi : ∀ ξ m, Integrable (D ξ m))
    (φ : l'.DsModule →ₗ[ℂ] (n → l.DsModule))
    (hE : ∀ (a b : n) (v : l'.DsModule), φ (l'.dsAction.E a b v) = σ.E a b (φ v))
    (hfix : integratedRep (piRep rightRegularL2) l'.dsKernel (ι (φ l'.dsGenerator)) =
      ι (φ l'.dsGenerator))
    (b : n) (u : l'.DsModule) (g : USign ε) :
    D (φ u) b g = conv ((l'.formalDegree : ℂ) • D (φ l'.dsGenerator) b) u.val.val g := by
  set Z0 := D (φ l'.dsGenerator) b
  set Z := (l'.formalDegree : ℂ) • Z0
  have hZi : Integrable Z := (hDi _ b).smul _
  have hZc : Continuous Z := (hDc _ b).const_smul _
  let Φ : l'.DsModule →ₗ[ℂ] (USign ε →₂[volume] ℂ) :=
    (LinearMap.proj (R := ℂ) (φ := fun _ : n ↦ USign ε →₂[volume] ℂ) b) ∘ₗ ι ∘ₗ φ
  have hΦ : IsDerivedAction rightRegularL2 Φ l'.dsAction := by
    intro Y v
    have h := hd Y (φ v)
    rw [← intertwine_all (ρ := l'.dsAction) (σ := σ) φ hE] at h
    simpa [Φ] using h.map_clm
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : n ↦ USign ε →₂[volume] ℂ) b)
  have hΨ := isDerivedAction_convMap hg' hZi hZc
  -- the two agree on the generator (step 2)
  have h0 : conv Z0 (idem l') = Z0 := by
    obtain ⟨C, hC⟩ := hDb (φ l'.dsGenerator) b
    refine conv_idem_of_fixed hg' (hDm _ b) (hDc _ b) hC ?_
    have := congrFun hfix b
    rw [integratedRep_piRep_apply hg'] at this
    rwa [hι] at this
  have hgen : Φ l'.dsGenerator = convMap hg' hZi hZc l'.dsGenerator := by
    simp only [Φ, LinearMap.comp_apply, LinearMap.proj_apply, convMap_apply, hι]
    refine MemLp.toLp_congr _ _ (.of_forall fun x ↦ ?_)
    have h1 : conv Z (l'.dsGenerator.val.val) = conv Z0 (idem l') := by
      rw [show Z = (l'.formalDegree : ℂ) • Z0 from rfl, smul_conv, ← conv_smul]
      rfl
    rw [h1, h0]
  have hEq := derived_unique hΦ hΨ hgen
  have hu : Φ u = convMap hg' hZi hZc u := by rw [hEq]
  simp only [Φ, LinearMap.comp_apply, LinearMap.proj_apply, convMap_apply, hι] at hu
  have hae := (MemLp.toLp_eq_toLp_iff _ _).1 hu
  obtain ⟨C, hC⟩ := exists_bound_ds hg' u
  have hcont : Continuous (conv Z u.val.val) := continuous_conv hZi (by fun_prop) hC
  exact congrFun ((Continuous.ae_eq_iff_eq volume (hDc _ b) hcont).1 hae) g

end Compare

/-! ### The realisations `daMap`, `daMapDual` coordinatewise -/

section Realisations

variable [Nonempty n] {A : ℕ} {l : HCParam ε}

lemma WInt.sum {ι : Type*} (s : Finset ι) {k : ℕ} {f : ι → USign ε → ℂ}
    (hf : ∀ i ∈ s, WInt k (f i)) (hc : ∀ i, Continuous (f i)) :
    WInt k fun g ↦ ∑ i ∈ s, f i g := by
  unfold WInt at *
  calc ∫⁻ g, wt k g * ‖∑ i ∈ s, f i g‖ₑ ≤ ∫⁻ g, ∑ i ∈ s, wt k g * ‖f i g‖ₑ := by
        refine lintegral_mono fun g ↦ ?_
        rw [← Finset.mul_sum]
        gcongr
        exact eNorm_sum_le _ _
    _ = ∑ i ∈ s, ∫⁻ g, wt k g * ‖f i g‖ₑ :=
        lintegral_finsetSum' _ fun i _ ↦
          ((measurable_wt k).mul (hc i).measurable.eNorm).aemeasurable
    _ < ∞ := ENNReal.sum_lt_top.2 hf

lemma continuous_daFun (ξ : n → l.DsModule) (m : n) : Continuous (daFun ξ m) :=
  continuous_finsetSum _ fun i _ ↦ continuous_entryMul m i (by fun_prop)

lemma continuous_daFunDual (ξ : n → l.DsModule) (m : n) : Continuous (daFunDual ξ m) :=
  continuous_finsetSum _ fun i _ ↦ continuous_invEntryMul i m (by fun_prop)

lemma daFun_sum {ι : Type*} (s : Finset ι) (η : ι → n → l.DsModule) (m : n) (g : USign ε) :
    daFun (∑ c ∈ s, η c) m g = ∑ c ∈ s, daFun (η c) m g := by
  simp only [daFun, entryMul_apply, Finset.sum_apply, Submodule.coe_sum, Finset.mul_sum]
  exact Finset.sum_comm

lemma daFunDual_sum {ι : Type*} (s : Finset ι) (η : ι → n → l.DsModule) (m : n) (g : USign ε) :
    daFunDual (∑ c ∈ s, η c) m g = ∑ c ∈ s, daFunDual (η c) m g := by
  simp only [daFunDual, invEntryMul_apply, Finset.sum_apply, Submodule.coe_sum, Finset.mul_sum]
  exact Finset.sum_comm

lemma daFun_single (x : l.DsModule) (j m : n) (g : USign ε) :
    daFun (Pi.single j x) m g = g.val.val m j * x.val.val g := by
  simp only [daFun, entryMul_apply]
  rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [hi]) (by simp)]
  simp

lemma daFunDual_single (x : l.DsModule) (i m : n) (g : USign ε) :
    daFunDual (Pi.single i x) m g = (g⁻¹).val.val i m * x.val.val g := by
  simp only [daFunDual, invEntryMul_apply]
  rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)]
  simp

variable (hg : l.HasLargeGap A)
include hg

lemma bound_daFun (ξ : n → l.DsModule) (m : n) : ∃ C : ℝ, ∀ g, ‖daFun ξ m g‖ ≤ C := by
  choose K hK using fun i ↦ exists_bound_entryMul hg (ξ i) m i
  exact ⟨∑ i, K i, fun g ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hK i g)⟩

lemma bound_daFunDual (ξ : n → l.DsModule) (m : n) : ∃ C : ℝ, ∀ g, ‖daFunDual ξ m g‖ ≤ C := by
  choose K hK using fun i ↦ exists_bound_invEntryMul hg (ξ i) i m
  exact ⟨∑ i, K i, fun g ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hK i g)⟩

lemma wint_ds (f : l.DsModule) {k : ℕ} (hk : k ≤ A + 1) : WInt k f.val.val :=
  wint_of_integrable_mul_norm_pow (hg.integrable_mul_norm_pow f k hk)

lemma wint_daFun (ξ : n → l.DsModule) (m : n) {k : ℕ} (hk : k ≤ A) : WInt k (daFun ξ m) :=
  WInt.sum _ (fun i _ ↦ (wint_ds hg (ξ i) (k := k + 1) (by omega)).entry m i)
    fun i ↦ continuous_entryMul m i (by fun_prop)

lemma wint_daFunDual (ξ : n → l.DsModule) (m : n) {k : ℕ} (hk : k ≤ A) :
    WInt k (daFunDual ξ m) :=
  WInt.sum _ (fun i _ ↦ (wint_ds hg (ξ i) (k := k + 1) (by omega)).invEntry i m)
    fun i ↦ continuous_invEntryMul i m (by fun_prop)

lemma integrable_daFun (ξ : n → l.DsModule) (m : n) : Integrable (daFun ξ m) :=
  (wint_daFun hg ξ m (Nat.zero_le _)).integrable (continuous_daFun ξ m)

lemma integrable_daFunDual (ξ : n → l.DsModule) (m : n) : Integrable (daFunDual ξ m) :=
  (wint_daFunDual hg ξ m (Nat.zero_le _)).integrable (continuous_daFunDual ξ m)

end Realisations

/-! ### Step 4 -/

section DegreeOne

variable [Nonempty n] {A : ℕ} {l : HCParam ε}

/-- The kernel of a realisation coordinate that is fixed by `π(e_{l'})` is good. -/
lemma kerOK_of_fixed {l' : HCParam ε} {A' : ℕ} (hg' : l'.HasLargeGap A') {k : ℕ}
    {F : USign ε → ℂ} (hF : MemLp F 2) (hFc : Continuous F) {C : ℝ} (hFb : ∀ g, ‖F g‖ ≤ C)
    (hFw : WInt k F)
    (hfix : integratedRep rightRegularL2 l'.dsKernel hF.toLp = hF.toLp) :
    KerOK l' k ((l'.formalDegree : ℂ) • F) where
  continuous := hFc.const_smul _
  bounded := ⟨‖(l'.formalDegree : ℂ)‖ * C, fun g ↦ by
    rw [Pi.smul_apply, norm_smul]; exact mul_le_mul_of_nonneg_left (hFb g) (norm_nonneg _)⟩
  wint := hFw.smul _
  idem := by rw [smul_conv, conv_idem_of_fixed hg' hF hFc hFb hfix]

/-- **Step 4 (`V ⊗ M(l)`).** For `x ∈ M(l)`, `g_{bj} x(g) = ∑_{c ∈ Reg⁺(l)} (Z_{c,b} ⋆ u_c)(g)`
with `u_c ∈ M(l + 2e_c)` and `Z_{c,b}` a good kernel for `l + 2e_c` of weight `A`. -/
theorem degreeOne (hg : OSGap l) (hA : l.HasLargeGap A) (x : l.DsModule) (j : n) :
    ∃ (Z : regSet l → n → USign ε → ℂ) (u : ∀ c : regSet l, (shift l c).DsModule),
      (∀ (c : regSet l) (b : n), KerOK (shift l c) A (Z c b)) ∧
      ∀ b g, g.val.val b j * x.val.val g = ∑ c, conv (Z c b) (u c).val.val g := by
  obtain ⟨z, -, -, -, hfix, -, hsup, hφ⟩ := osConclusion hg
  choose φ hφgen hφE _ using hφ
  have hgl := hg.hasLargeGap
  have hξ : Pi.single j x ∈ ⨆ c, (stdTensor l.dsAction).filtration 1 (z c) 0 := by
    rw [hsup]; trivial
  obtain ⟨f, hf, hfsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hξ
  have hrange (c : regSet l) : f c ∈ LinearMap.range (φ c) := by
    have := filtration_le_range (ρ := (shift l c).dsAction) (σ := stdTensor l.dsAction) (φ c)
      (x := (shift l c).dsGenerator) (hφE c)
    rw [hφgen c] at this
    exact this (hf c)
  choose u hu using hrange
  have hfix' (c : regSet l) : integratedRep (piRep rightRegularL2) (shift l c).dsKernel
      (daMap hgl (φ c (shift l c).dsGenerator)) = daMap hgl (φ c (shift l c).dsGenerator) := by
    rw [hφgen c]; exact hfix c
  have hconv (c : regSet l) (b : n) (w : (shift l c).DsModule) (g : USign ε) :=
    realisation_eq_conv (hg.hasLargeGap_shift c.2) (isDerivedAction_daMap hgl) daFun
      (memLp_daFun hgl) (fun ξ m ↦ daMap_apply hgl ξ m) continuous_daFun (bound_daFun hgl)
      (integrable_daFun hgl) (φ c) (hφE c) (hfix' c) b w g
  refine ⟨fun c b ↦ ((shift l c).formalDegree : ℂ) • daFun (φ c (shift l c).dsGenerator) b, u,
    fun c b ↦ ?_, fun b g ↦ ?_⟩
  · obtain ⟨C, hC⟩ := bound_daFun hgl (φ c (shift l c).dsGenerator) b
    refine kerOK_of_fixed (hg.hasLargeGap_shift c.2) (memLp_daFun hgl _ b) (continuous_daFun _ b)
      hC (wint_daFun hA _ b le_rfl) ?_
    have := congrFun (hfix' c) b
    rwa [integratedRep_piRep_apply (hg.hasLargeGap_shift c.2), daMap_apply] at this
  · rw [← daFun_single, ← hfsum, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), daFun_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [← hu c]; exact hconv c b (u c) g

/-- **Step 4 (`V* ⊗ M(l)`).** For `x ∈ M(l)`, `(g⁻¹)_{ib} x(g) = ∑_{c ∈ Reg⁻(l)} (Z_{c,b} ⋆ u_c)(g)`
with `u_c ∈ M(l − 2e_c)` and `Z_{c,b}` a good kernel for `l − 2e_c` of weight `A`. -/
theorem degreeOneDual (hg : OSGap l) (hA : l.HasLargeGap A) (x : l.DsModule) (i : n) :
    ∃ (Z : regSetNeg l → n → USign ε → ℂ) (u : ∀ c : regSetNeg l, (shiftNeg l c).DsModule),
      (∀ (c : regSetNeg l) (b : n), KerOK (shiftNeg l c) A (Z c b)) ∧
      ∀ b g, (g⁻¹).val.val i b * x.val.val g = ∑ c, conv (Z c b) (u c).val.val g := by
  obtain ⟨z, -, -, -, hfix, -, hsup, hφ⟩ := osDualConclusion' hg
  choose φ hφgen hφE _ using hφ
  have hgl := hg.hasLargeGap
  have hξ : Pi.single i x ∈ ⨆ c, (dualTensor l.dsAction).filtration 1 (z c) 0 := by
    rw [hsup]; trivial
  obtain ⟨f, hf, hfsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hξ
  have hrange (c : regSetNeg l) : f c ∈ LinearMap.range (φ c) := by
    have := filtration_le_range (ρ := (shiftNeg l c).dsAction) (σ := dualTensor l.dsAction)
      (φ c) (x := (shiftNeg l c).dsGenerator) (hφE c)
    rw [hφgen c] at this
    exact this (hf c)
  choose u hu using hrange
  have hfix' (c : regSetNeg l) : integratedRep (piRep rightRegularL2) (shiftNeg l c).dsKernel
      (daMapDual hgl (φ c (shiftNeg l c).dsGenerator)) =
        daMapDual hgl (φ c (shiftNeg l c).dsGenerator) := by
    rw [hφgen c]; exact hfix c
  have hconv (c : regSetNeg l) (b : n) (w : (shiftNeg l c).DsModule) (g : USign ε) :=
    realisation_eq_conv (hg.hasLargeGap_shiftNeg c.2) (isDerivedAction_daMapDual hgl) daFunDual
      (memLp_daFunDual hgl) (fun ξ m ↦ daMapDual_apply hgl ξ m) continuous_daFunDual
      (bound_daFunDual hgl) (integrable_daFunDual hgl) (φ c) (hφE c) (hfix' c) b w g
  refine ⟨fun c b ↦ ((shiftNeg l c).formalDegree : ℂ) •
    daFunDual (φ c (shiftNeg l c).dsGenerator) b, u, fun c b ↦ ?_, fun b g ↦ ?_⟩
  · obtain ⟨C, hC⟩ := bound_daFunDual hgl (φ c (shiftNeg l c).dsGenerator) b
    refine kerOK_of_fixed (hg.hasLargeGap_shiftNeg c.2) (memLp_daFunDual hgl _ b)
      (continuous_daFunDual _ b) hC (wint_daFunDual hA _ b le_rfl) ?_
    have := congrFun (hfix' c) b
    rwa [integratedRep_piRep_apply (hg.hasLargeGap_shiftNeg c.2), daMapDual_apply] at this
  · rw [← daFunDual_single, ← hfsum, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), daFunDual_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [← hu c]; exact hconv c b (u c) g

end DegreeOne

end New.KZ.Conv
