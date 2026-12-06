module

public import Strip.New.Strip.KZTheoremOS

set_option autoImplicit false

/-!
# Lemma DA\*: `V* ⊗ M(l)` realised unitarily in `L²` (Lemma DA for `V*`)

* `New.KZ.daMapDual hg : (n → M(l)) →ₗ (n → L²)`: `ξ ↦ (g ↦ ∑ᵢ (g⁻¹)_{im} ξᵢ(g))ₘ`.
* **Lemma DA\*** (`New.KZ.isDerivedAction_daMapDual`): right translation on `(L²)ⁿ` has derived
  action `dualTensor l.dsAction` along `daMapDual`; `daMapDual` is injective.
* `New.KZ.OS.theoremOSDual'`: Theorem OS\* with the realisation `daMapDual` plugged in.

Route, as for DA: with `ξᵢ = smear c_λ βᵢ` and `g⁻¹ = y (g y)⁻¹`, the `m`-th coordinate is
`∑ₖ smear (x ↦ (x⁻¹)_{km} c_λ(x)) γₖ` with `γₖ(w) = ∑ᵢ βᵢ(w) (w⁻¹)_{ik}`; the inverse is
`X ↦ J Xᴴ J`, real linear, so all the smoothness and bounds are those of DA.
-/

@[expose] public section

noncomputable section

namespace New.KZ

open MeasureTheory Matrix ComplexConjugate Complex DiscreteSeries Norms.L2Operator Finset
  ContinuousLinearMap InnerProductSpace
open scoped ContDiff

section Dual

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}

/-- `X ↦ J Xᴴ J`, the inverse on `U(J)`, as a real continuous linear map. -/
def invCLM (ε : n → ℤˣ) : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun X := signMatrix ε * Xᴴ * signMatrix ε
      map_add' X Y := by simp [conjTranspose_add, mul_add, add_mul]
      map_smul' r X := by
        simp [conjTranspose_smul, star_trivial] }

@[simp] lemma invCLM_apply (X : Matrix n n ℂ) :
    invCLM ε X = signMatrix ε * Xᴴ * signMatrix ε := rfl

lemma inv_val_eq_invCLM (g : USign ε) : (g⁻¹).val.val = invCLM ε g.val.val :=
  U.coe_inv (signMatrix_mul_self ε) g

/-- `J (g Y)ᴴ J = -Y g⁻¹` for `Y` in the Lie algebra. -/
lemma invCLM_mul_lie (g : USign ε) (Y : unitaryLie (signMatrix ε)) :
    invCLM ε (g.val.val * (Y : Matrix n n ℂ)) = -((Y : Matrix n n ℂ) * (g⁻¹).val.val) := by
  have hY : (Y : Matrix n n ℂ)ᴴ * signMatrix ε + signMatrix ε * Y = 0 := Y.property
  have hJ := signMatrix_mul_self ε
  have h1 : signMatrix ε * (Y : Matrix n n ℂ)ᴴ * signMatrix ε = -(Y : Matrix n n ℂ) := by
    rw [mul_assoc, eq_neg_of_add_eq_zero_left hY, Matrix.mul_neg, ← mul_assoc, hJ, one_mul]
  rw [inv_val_eq_invCLM, invCLM_apply, invCLM_apply, conjTranspose_mul]
  calc signMatrix ε * ((Y : Matrix n n ℂ)ᴴ * g.val.valᴴ) * signMatrix ε
      = (signMatrix ε * (Y : Matrix n n ℂ)ᴴ * signMatrix ε) *
          (signMatrix ε * g.val.valᴴ * signMatrix ε) := by
        simp only [mul_assoc, ← mul_assoc (signMatrix ε) (signMatrix ε), hJ, one_mul]
    _ = _ := by rw [h1, Matrix.neg_mul, mul_assoc]

/-- The function `g ↦ (g⁻¹)_{ij} f(g)` on `U(diag ε)`. -/
def invEntryMul (i j : n) (f : USign ε → ℂ) : USign ε → ℂ := fun g ↦ (g⁻¹).val.val i j * f g

@[simp] lemma invEntryMul_apply (i j : n) (f : USign ε → ℂ) (g : USign ε) :
    invEntryMul i j f g = (g⁻¹).val.val i j * f g := rfl

lemma continuous_invEntry (i j : n) : Continuous fun g : USign ε ↦ (g⁻¹).val.val i j := by
  simp_rw [inv_val_eq_invCLM]
  exact ((entryCLM i j).comp (invCLM ε)).continuous.comp U.continuous_mat

lemma continuous_invEntryMul (i j : n) {f : USign ε → ℂ} (hf : Continuous f) :
    Continuous (invEntryMul i j f) :=
  (continuous_invEntry i j).mul hf

lemma norm_invEntryMul_le (i j : n) (f : USign ε → ℂ) (g : USign ε) :
    ‖invEntryMul i j f g‖ ≤ ‖g.val.val‖ * ‖f g‖ := by
  rw [invEntryMul_apply, norm_mul, ← U.norm_inv (g := g)]
  exact mul_le_mul_of_nonneg_right (norm_apply_le_l2_opNorm _ _ _) (norm_nonneg _)

/-- `γₖ(w) = ∑ᵢ βᵢ(w) (w⁻¹)_{ik}`. -/
def colBumpDual (β : n → Bumps ε) (k : n) : Bumps ε :=
  ⟨⟨fun w ↦ ∑ i, (β i).val.val w * (w⁻¹).val.val i k, by
    have h (i : n) : (fun w : USign ε ↦ (β i).val.val w * (w⁻¹).val.val i k) ∈ SmoothU ε ℂ := by
      obtain ⟨P, hP⟩ := (β i).val.property
      refine ⟨⟨fun X ↦ P.val X * ((entryCLM i k).comp (invCLM ε)) X,
        ContDiff.mul (show ContDiff ℝ ∞ P.val from P.property)
          ((entryCLM i k).comp (invCLM ε)).contDiff⟩, ?_⟩
      funext w
      simp [← hP, U.inv_coe_eq_mul_conjTranspose_mul]
    simpa [Finset.sum_fn] using Submodule.sum_mem (SmoothU ε ℂ) (t := Finset.univ) fun i _ ↦ h i⟩,
    by
      have : HasCompactSupport (∑ i, fun w : USign ε ↦ (β i).val.val w * (w⁻¹).val.val i k) :=
        Finset.sum_induction _ HasCompactSupport (fun _ _ ↦ HasCompactSupport.add)
          HasCompactSupport.zero fun i _ ↦
            (β i).property.mul_right (f' := fun w : USign ε ↦ (w⁻¹).val.val i k)
      simpa [Finset.sum_fn] using this⟩

@[simp] lemma colBumpDual_apply (β : n → Bumps ε) (k : n) (w : USign ε) :
    (colBumpDual β k).val.val w = ∑ i, (β i).val.val w * (w⁻¹).val.val i k := rfl

/-- `g⁻¹ = y (g y)⁻¹` entrywise. -/
lemma inv_entry_eq_sum (g y : USign ε) (i m : n) :
    (g⁻¹).val.val i m = ∑ k, y.val.val i k * ((g * y)⁻¹).val.val k m := by
  rw [← Matrix.mul_apply]
  simp

variable [Nonempty n] {A : ℕ} {l : HCParam ε}

section L2

variable (hg : l.HasLargeGap A)
include hg

lemma exists_bound_invEntryMul (f : l.DsModule) (i j : n) :
    ∃ K : ℝ, ∀ g : USign ε, ‖invEntryMul i j f.val.val g‖ ≤ K := by
  obtain ⟨K, hK⟩ := hg.exists_decay_bound f 1 one_le_gapThreshold
  refine ⟨2 * K, fun g ↦ ?_⟩
  have hpos := norm_val_pos g
  calc ‖invEntryMul i j f.val.val g‖ ≤ ‖g.val.val‖ * (K * (2 / ‖g.val.val‖) ^ 1) :=
        (norm_invEntryMul_le i j _ g).trans (mul_le_mul_of_nonneg_left (hK g) hpos.le)
    _ = 2 * K := by field_simp

lemma memLp_invEntryMul (f : l.DsModule) (i j : n) : MemLp (invEntryMul i j f.val.val) 2 := by
  obtain ⟨K, hK⟩ := exists_bound_invEntryMul hg f i j
  have hc := continuous_invEntryMul i j (f := f.val.val) (by fun_prop)
  have hI : Integrable (invEntryMul i j f.val.val) :=
    (hg.integrable_mul_norm_pow f 1 (by omega)).norm.mono' hc.aestronglyMeasurable
      (.of_forall fun g ↦ by
        refine (norm_invEntryMul_le i j _ g).trans (le_of_eq ?_)
        simp [mul_comm])
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  simpa [sq] using hI.norm.mul_bdd hc.norm.aestronglyMeasurable (.of_forall (by simpa using hK))

omit hg in
/-- The `m`-th coordinate of `ξ ↦ (g ↦ ∑ᵢ (g⁻¹)_{im} ξᵢ(g))`. -/
def daFunDual (ξ : n → l.DsModule) (m : n) : USign ε → ℂ :=
  fun g ↦ ∑ i, invEntryMul i m (ξ i).val.val g

lemma memLp_daFunDual (ξ : n → l.DsModule) (m : n) : MemLp (daFunDual ξ m) 2 :=
  memLp_finsetSum _ fun i _ ↦ memLp_invEntryMul hg (ξ i) i m

/-- **The `L²` realisation of `V* ⊗ M(l)`**: `ξ ↦ (g ↦ ∑ᵢ (g⁻¹)_{im} ξᵢ(g))ₘ`. -/
def daMapDual : (n → l.DsModule) →ₗ[ℂ] (n → USign ε →₂[volume] ℂ) where
  toFun ξ m := (memLp_daFunDual hg ξ m).toLp
  map_add' ξ η := by
    funext m
    rw [Pi.add_apply, ← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (.of_forall fun g ↦ by
      simp [daFunDual, mul_add, Finset.sum_add_distrib])
  map_smul' c ξ := by
    funext m
    rw [Pi.smul_apply, RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (.of_forall fun g ↦ by
      simp [daFunDual, Finset.mul_sum, mul_left_comm])

lemma daMapDual_apply (ξ : n → l.DsModule) (m : n) :
    daMapDual hg ξ m = (memLp_daFunDual hg ξ m).toLp := rfl

end L2

omit [Nonempty n] in
/-- `(Y · ξ)ᵢ = -∑ⱼ Y_{ji} ξⱼ + Y ξᵢ` on `V* ⊗ U`. -/
lemma dualTensor_apply {M : Type*} [AddCommGroup M] [Module ℂ M] (σ : GlModule n M)
    (X : Matrix n n ℂ) (ξ : n → M) (i : n) :
    dualTensor σ X ξ i = -∑ j, X j i • ξ j + σ X (ξ i) := by
  change tensorAct (negT σ) (-Xᵀ) ξ i = _
  rw [tensorAct_apply]
  change _ + σ.ρ (-(-Xᵀ)ᵀ) (ξ i) = _
  simp [Finset.sum_neg_distrib]

section DA

variable (hg : l.HasLargeGap A)

omit [Nonempty n] in
/-- If `ξᵢ = smear c βᵢ`, then `g ↦ ∑ᵢ (g⁻¹)_{im} ξᵢ(g)` is `∑ₖ smear (y ↦ (y⁻¹)_{km} c(y)) γₖ`. -/
lemma daFunDual_eq_sum_smear {ξ : n → l.DsModule} {β : n → Bumps ε}
    (hβ : ∀ i, (smear l.dsCoeffSmooth.val) (β i) = (ξ i).val.val) (m : n) (g : USign ε) :
    daFunDual ξ m g = ∑ k, smear (invEntryMul k m l.dsGenerator.val.val)
      (continuous_invEntryMul k m (by fun_prop)) (colBumpDual β k) g := by
  have hI (φ : USign ε → ℂ) (hφ : Continuous φ) (α : Bumps ε) :
      Integrable fun y : USign ε ↦ α.val.val y⁻¹ • φ y := integrable_bump_inv_smul φ α hφ
  simp only [daFunDual, invEntryMul_apply, ← hβ, smear_apply]
  rw [← integral_finsetSum _ fun k _ ↦ hI _ (by fun_prop) _]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ ↦ (hI _ (by fun_prop) _).const_mul _]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  have hgen : (l.dsGenerator.val.val : USign ε → ℂ) = l.dsCoeffSmooth.val := rfl
  have he : ∀ i, (g⁻¹).val.val i m = ∑ k, y.val.val i k * ((g * y)⁻¹).val.val k m :=
    fun i ↦ inv_entry_eq_sum g y i m
  simp only [colBumpDual_apply, smul_eq_mul, hgen, he, Finset.sum_mul, inv_inv]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

include hg

theorem rightRegularL2_daMapDual_eq_sum_smear {ξ : n → l.DsModule} {β : n → Bumps ε}
    (hβ : ∀ i, (smear l.dsCoeffSmooth.val) (β i) = (ξ i).val.val) (m : n) (g : USign ε) :
    rightRegularL2 g (daMapDual hg ξ m) = ∑ k, smear
      (fun x : USign ε ↦ rightRegularL2 x (memLp_invEntryMul hg l.dsGenerator k m).toLp)
      (isUnitaryRep_rightRegularL2.continuous _) (colBumpDual β k) g := by
  have hfun := funext (daFunDual_eq_sum_smear hβ m)
  have hS := memLp_daFunDual hg ξ m
  rw [hfun] at hS
  have hval : daMapDual hg ξ m = hS.toLp :=
    MemLp.toLp_congr (memLp_daFunDual hg ξ m) hS (.of_forall (congrFun hfun))
  rw [hval]
  exact rightRegularL2_toLp_sum_smear _ _ (fun k ↦ exists_bound_invEntryMul hg l.dsGenerator k m)
    (fun k ↦ memLp_invEntryMul hg l.dsGenerator k m) _ hS g

omit hg [Nonempty n] in
lemma hasDerivAt_invEntry (Y : unitaryLie (signMatrix ε)) (g : USign ε) (i m : n) :
    HasDerivAt (fun t : ℝ ↦ ((g * expU (t • Y))⁻¹).val.val i m)
      (-∑ j, (Y : Matrix n n ℂ) i j * (g⁻¹).val.val j m) 0 := by
  have h := ((entryCLM i m).comp (invCLM ε)).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_expU Y g 0)
  simp only [zero_smul, expU_zero, mul_one, ContinuousLinearMap.coe_comp, Function.comp_apply,
    entryCLM_apply, invCLM_mul_lie] at h
  convert h using 1
  · funext t; simp only [Function.comp_apply, entryCLM_apply, inv_val_eq_invCLM]
  · simp [Matrix.mul_apply]

omit hg [Nonempty n] in
theorem hasDerivAt_daFunDual (ξ : n → l.DsModule) (Y : unitaryLie (signMatrix ε)) (m : n)
    (g : USign ε) :
    HasDerivAt (fun t : ℝ ↦ daFunDual ξ m (g * expU (t • Y)))
      (daFunDual (dualTensor l.dsAction (Y : Matrix n n ℂ) ξ) m g) 0 := by
  have h (i : n) := (hasDerivAt_invEntry Y g i m).mul
    (hasDerivAt_rightDeriv_expU (ξ i).val g Y 0)
  convert HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ h i using 1
  · funext t; rfl
  have hD (i : n) : (l.dsAction (Y : Matrix n n ℂ) (ξ i)).val.val =
      (rightDeriv ε ℂ (Y : Matrix n n ℂ) (ξ i).val).val := rfl
  simp only [daFunDual, invEntryMul_apply, dualTensor_apply, Submodule.coe_add, Submodule.coe_sum,
    Submodule.coe_smul, Submodule.coe_neg, Pi.add_apply, Pi.neg_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, hD, zero_smul, expU_zero, mul_one, mul_add, mul_neg,
    Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib, neg_mul]
  congr 1
  rw [Finset.sum_comm]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- **Lemma DA\***: right translation on `(L²)ⁿ` has, along
`daMapDual : ξ ↦ (g ↦ ∑ᵢ (g⁻¹)_{im} ξᵢ(g))ₘ`, the derived action `dualTensor l.dsAction`. -/
theorem isDerivedAction_daMapDual :
    IsDerivedAction (piRep rightRegularL2) (daMapDual hg) (dualTensor l.dsAction) := by
  intro Y ξ
  refine hasDerivAt_pi.2 fun m ↦ ?_
  simp only [piRep_apply]
  choose β hβ using fun i ↦ exists_smear_dsCoeffSmooth_eq hg (ξ i)
  set ξ' := dualTensor l.dsAction (Y : Matrix n n ℂ) ξ
  have hc (k : n) := continuous_invEntryMul k m (f := l.dsGenerator.val.val) (by fun_prop)
  have hpt (g : USign ε) : daFunDual ξ' m g =
      ∑ k, smear (invEntryMul k m l.dsGenerator.val.val) (hc k)
        (bumpDeriv Y (colBumpDual β k)) g := by
    have h2 : HasDerivAt (fun t : ℝ ↦ daFunDual ξ m (g * expU (t • Y)))
        (∑ k, smear (invEntryMul k m l.dsGenerator.val.val) (hc k)
          (bumpDeriv Y (colBumpDual β k)) g) 0 := by
      simp_rw [daFunDual_eq_sum_smear hβ m]
      simpa using HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
        hasDerivAt_smear _ (colBumpDual β k) (hc k) (hasDerivAt_expU Y g 0)
    exact (hasDerivAt_daFunDual ξ Y m g).unique h2
  have hS' := memLp_daFunDual hg ξ' m
  rw [funext hpt] at hS'
  have hval : daMapDual hg ξ' m = hS'.toLp :=
    MemLp.toLp_congr (memLp_daFunDual hg ξ' m) hS' (.of_forall hpt)
  have hR := rightRegularL2_toLp_sum_smear _ hc
    (fun k ↦ exists_bound_invEntryMul hg l.dsGenerator k m)
    (fun k ↦ memLp_invEntryMul hg l.dsGenerator k m) _ hS' 1
  rw [map_one, one_apply_eq_self] at hR
  rw [hval, hR]
  simp_rw [rightRegularL2_daMapDual_eq_sum_smear hg hβ m]
  simpa using HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
    hasDerivAt_smear _ (colBumpDual β k) (isUnitaryRep_rightRegularL2.continuous _)
      (hasDerivAt_expU Y 1 0)

/-- `daMapDual` is injective: `ξ(g)ᵀ g⁻¹ = 0` forces `ξ(g) = 0`. -/
theorem daMapDual_injective : Function.Injective (daMapDual hg) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro ξ hξ
  have h0 (m : n) (g : USign ε) : daFunDual ξ m g = 0 := by
    have hae : daFunDual ξ m =ᵐ[volume] 0 := by
      have := congrFun hξ m
      rw [daMapDual_apply, Pi.zero_apply] at this
      exact (memLp_daFunDual hg ξ m).coeFn_toLp.symm.trans
        (by rw [this]; exact Lp.coeFn_zero _ _ _)
    have hcont : Continuous (daFunDual ξ m) :=
      continuous_finsetSum _ fun i _ ↦ continuous_invEntryMul i m (by fun_prop)
    exact congrFun ((Continuous.ae_eq_iff_eq volume hcont continuous_zero).1 hae) g
  funext i
  refine Subtype.ext (Subtype.ext (funext fun g ↦ ?_))
  have hv : (fun i ↦ (ξ i).val.val g) ᵥ* (g⁻¹).val.val = 0 := funext fun m ↦ by
    rw [Pi.zero_apply, ← h0 m g]
    simp only [vecMul, dotProduct, daFunDual, invEntryMul_apply, mul_comm]
  have := congrArg (· ᵥ* g.val.val) hv
  simp only [Matrix.vecMul_vecMul, Matrix.zero_vecMul] at this
  simpa using congrFun this i

/-- **Lemma DA\*, packaged for OS\***. -/
theorem isUnitaryRep_and_isDerivedAction_daMapDual :
    IsUnitaryRep 0 (piRep (κ := n) (rightRegularL2 (ε := ε))) piInner ∧
      IsDerivedAction (piRep rightRegularL2) (daMapDual hg) (dualTensor l.dsAction) ∧
      Function.Injective (daMapDual hg) :=
  ⟨isUnitaryRep_piRep isUnitaryRep_rightRegularL2, isDerivedAction_daMapDual hg,
    daMapDual_injective hg⟩

end DA


end Dual

end New.KZ

namespace New.KZ.OS

open MeasureTheory

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] {ε : n → ℤˣ} {l : HCParam ε}

/-- **Theorem OS\* for `V* ⊗ M(l)`**, unconditional: `theoremOSDual` with the realisation
`daMapDual` of Lemma DA\* in `(L²)ⁿ` with the form `∑ₘ ⟪xₘ, yₘ⟫`. -/
theorem theoremOSDual' (hg : OSGap l) :
    ∃ z : regSetNeg l → (n → l.DsModule),
      (∀ c : regSetNeg l, z c ≠ 0) ∧
      (∀ c : regSetNeg l,
        (shiftNeg l c).IsKHighest (dualTensor l.dsAction) (shiftNeg l c).lowestKType (z c)) ∧
      (∀ c : regSetNeg l,
        (dualTensor l.dsAction).casimirK 1 (z c) = ((shiftNeg l c).casimirValue : ℂ) • z c) ∧
      (∀ c : regSetNeg l, integratedRep (piRep rightRegularL2) (shiftNeg l c).dsKernel
        (daMapDual hg.hasLargeGap (z c)) = daMapDual hg.hasLargeGap (z c)) ∧
      (∀ c c' : regSetNeg l, c ≠ c' → ∀ x ∈ (dualTensor l.dsAction).filtration 1 (z c) 0,
        ∀ y ∈ (dualTensor l.dsAction).filtration 1 (z c') 0,
          piInner (κ := n) (H := Lp ℂ 2 (volume : Measure (USign ε)))
            (daMapDual hg.hasLargeGap x) (daMapDual hg.hasLargeGap y) = 0) ∧
      (⨆ c : regSetNeg l, (dualTensor l.dsAction).filtration 1 (z c) 0) = ⊤ ∧
      (∀ c : regSetNeg l, ∃ φ : (shiftNeg l c).DsModule →ₗ[ℂ] (n → l.DsModule),
        φ (shiftNeg l c).dsGenerator = z c ∧
        (∀ (a b : n) (v : (shiftNeg l c).DsModule),
          φ ((shiftNeg l c).dsAction.E a b v) = (dualTensor l.dsAction).E a b (φ v)) ∧
        ∀ u v : (shiftNeg l c).DsModule,
          piInner (κ := n) (H := Lp ℂ 2 (volume : Measure (USign ε)))
            (daMapDual hg.hasLargeGap (φ u)) (daMapDual hg.hasLargeGap (φ v)) =
          piInner (κ := n) (H := Lp ℂ 2 (volume : Measure (USign ε)))
            (daMapDual hg.hasLargeGap (z c)) (daMapDual hg.hasLargeGap (z c)) *
            (haveI := hg.hasLargeGap_shiftNeg c.2; inner ℂ u v)) := by
  obtain ⟨hu, hd, hinj⟩ := isUnitaryRep_and_isDerivedAction_daMapDual hg.hasLargeGap
  exact theoremOSDual hg (Nat.zero_le _) hu hd hinj

end New.KZ.OS
