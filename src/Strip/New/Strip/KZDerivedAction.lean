module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Separation.CompletelyRegular
public import Strip.Lib.Analytic.ThetaTori.AppellHumbertData
public import Strip.Lib.DiscreteSeries.Bruhat.ComplexPlace
public import Strip.Lib.DiscreteSeries.FlenstedJensen.PsiKTypes
public import Strip.Lib.DiscreteSeries.FlenstedJensen.SquareIntegrability
public import Strip.Lib.General.Algebra.BezoutFlat
public import Strip.Lib.General.Measure.IdempotentKernel
public import Strip.New.Strip.KZPieri
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.FieldTheory.Galois.Complex
public import TauCeti.MeasureTheory.Constructions.Polish.Units
public import TauCeti.Topology.Algebra.Group.Basic
public import TauCeti.Topology.Algebra.Group.Units
public import TauCeti.Topology.Instances.Matrix
public import TauCeti.Topology.MetricSpace.Polish.Matrix

set_option autoImplicit false

/-!
# Lemma DA: `V ⊗ M(l)` realised unitarily in `L²` (Lemma DA for `j = 1`)

* `New.KZ.piRep π`, `New.KZ.piInner`: the `κ`-fold power of a representation on an inner product
  space, with the form `∑ₘ ⟪xₘ, yₘ⟫`; `New.KZ.isUnitaryRep_piRep`.
* `New.KZ.daMap hg : (n → M(l)) →ₗ (n → L²)`: `ξ ↦ (g ↦ ∑ᵢ ξᵢ(g) · g eᵢ)`, coordinatewise.
* **Lemma DA** (`New.KZ.isDerivedAction_daMap`): right translation on `(L²)ⁿ` has derived action
  `stdTensor l.dsAction` along `daMap`; `daMap` is injective (`New.KZ.daMap_injective`); packaged
  with `isUnitaryRep_piRep` as `New.KZ.isUnitaryRep_and_isDerivedAction_daMap`.

Route: with `ξᵢ = smear c_λ βᵢ`, the `m`-th coordinate of `daMap ξ` is
`∑ₖ smear (c_λ · y_{mk}) γₖ`, `γₖ(w) = ∑ᵢ βᵢ(w) w_{ki}`; `c_λ · y_{mk}` is bounded and square
integrable, so the translates in `L²` are smears of orbit maps and `hasDerivAt_smear` applies.
-/

@[expose] public section

noncomputable section

namespace New.KZ

open MeasureTheory Matrix ComplexConjugate Complex DiscreteSeries Norms.L2Operator Finset
  ContinuousLinearMap InnerProductSpace
open scoped ContDiff

/-! ### Finite powers of a unitary representation -/

section PiRep

variable {n : Type} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ} {κ : Type} [Fintype κ]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {A : ℕ}

/-- The representation `π` acting coordinatewise on `κ → H`. -/
def piRep (π : U J →* H →L[ℂ] H) : U J →* (κ → H) →L[ℂ] (κ → H) where
  toFun g := ContinuousLinearMap.pi fun m ↦ (π g).comp (ContinuousLinearMap.proj m)
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

omit [Fintype κ] in
@[simp] lemma piRep_apply (π : U J →* H →L[ℂ] H) (g : U J) (x : κ → H) (m : κ) :
    piRep π g x m = π g (x m) := rfl

/-- The form `∑ₘ ⟪xₘ, yₘ⟫` on `κ → H`. -/
def piInner : (κ → H) →L⋆[ℂ] (κ → H) →L[ℂ] ℂ :=
  ∑ m : κ, (innerSL ℂ).bilinearComp (ContinuousLinearMap.proj m) (ContinuousLinearMap.proj m)

@[simp] lemma piInner_apply (x y : κ → H) : piInner (κ := κ) (H := H) x y = ∑ m, ⟪x m, y m⟫_ℂ := by
  simp [piInner]

/-- The coordinatewise power of a unitary representation for the inner product is unitary for
`piInner`, with the same growth exponent. -/
theorem isUnitaryRep_piRep {π : U J →* H →L[ℂ] H} (hu : IsUnitaryRep A π (innerSL ℂ)) :
    IsUnitaryRep A (piRep (κ := κ) π) piInner where
  continuous x := continuous_pi fun m ↦ hu.continuous (x m)
  invariant g x y := by
    simp only [piInner_apply, piRep_apply]
    exact Finset.sum_congr rfl fun m _ ↦ by simpa using hu.invariant g (x m) (y m)
  conj_symm x y := by simp [map_sum]
  pos x hx := by
    obtain ⟨m, hm⟩ := Function.ne_iff.1 hx
    simp only [piInner_apply, re_sum]
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨m, Finset.mem_univ _, ?_⟩
    · exact inner_self_nonneg (𝕜 := ℂ) (x := x i)
    · exact (re_inner_self_pos (𝕜 := ℂ)).2 hm
  growth := by
    obtain ⟨c, hc⟩ := hu.growth
    refine ⟨c, fun g ↦ ContinuousLinearMap.opNorm_le_bound _
      ((norm_nonneg _).trans (hc g)) fun x ↦ ?_⟩
    refine (pi_norm_le_iff_of_nonneg (by
      exact mul_nonneg ((norm_nonneg _).trans (hc g)) (norm_nonneg _))).2 fun m ↦ ?_
    rw [piRep_apply]
    calc ‖π g (x m)‖ ≤ ‖π g‖ * ‖x m‖ := (π g).le_opNorm _
      _ ≤ (c * ‖g.val.val‖ ^ A) * ‖x‖ := by
        gcongr
        · exact (norm_nonneg _).trans (hc g)
        · exact hc g
        · exact norm_le_pi_norm x m

end PiRep

/-! ### Square integrable entry multiples and the map `daMap` -/

section L2

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] {ε : n → ℤˣ} {A : ℕ}
  {l : HCParam ε}

/-- The function `g ↦ g_{ij} f(g)` on `U(diag ε)`. -/
def entryMul (i j : n) (f : USign ε → ℂ) : USign ε → ℂ := fun g ↦ g.val.val i j * f g

omit [Nonempty n] in
@[simp] lemma entryMul_apply (i j : n) (f : USign ε → ℂ) (g : USign ε) :
    entryMul i j f g = g.val.val i j * f g := rfl

lemma norm_val_pos (g : USign ε) : 0 < ‖g.val.val‖ :=
  norm_pos_iff.2 fun h ↦ zero_ne_one (α := Matrix n n ℂ) (by simpa [h] using g.val.val_inv)

omit [Nonempty n] in
lemma continuous_entryMul (i j : n) {f : USign ε → ℂ} (hf : Continuous f) :
    Continuous (entryMul i j f) :=
  ((U.continuous_mat).matrix_elem i j).mul hf

omit [DecidableEq n] in
lemma one_le_gapThreshold : 1 ≤ gapThreshold n A :=
  Nat.succ_le_of_lt (by unfold gapThreshold; have := Fintype.card_pos (α := n); positivity)

variable (hg : l.HasLargeGap A)
include hg

/-- `g ↦ g_{ij} f(g)` is bounded for `f ∈ M(l)`: `|f(g)| ≤ K · 2/‖g‖` and `|g_{ij}| ≤ ‖g‖`. -/
lemma exists_bound_entryMul (f : l.DsModule) (i j : n) :
    ∃ K : ℝ, ∀ g : USign ε, ‖entryMul i j f.val.val g‖ ≤ K := by
  obtain ⟨K, hK⟩ := hg.exists_decay_bound f 1 one_le_gapThreshold
  refine ⟨2 * K, fun g ↦ ?_⟩
  have hpos := norm_val_pos g
  calc ‖entryMul i j f.val.val g‖ ≤ ‖g.val.val‖ * (K * (2 / ‖g.val.val‖) ^ 1) := by
        rw [entryMul_apply, norm_mul]
        exact mul_le_mul (norm_apply_le_l2_opNorm _ _ _) (hK g) (norm_nonneg _) hpos.le
    _ = 2 * K := by field_simp

lemma integrable_entryMul (f : l.DsModule) (i j : n) : Integrable (entryMul i j f.val.val) := by
  refine (hg.integrable_mul_norm_pow f 1 (by omega)).norm.mono'
    (continuous_entryMul i j (by fun_prop)).aestronglyMeasurable (.of_forall fun g ↦ ?_)
  rw [entryMul_apply, norm_mul, norm_mul, mul_comm]
  simpa using mul_le_mul_of_nonneg_left (norm_apply_le_l2_opNorm g.val.val i j) (norm_nonneg _)

lemma memLp_entryMul (f : l.DsModule) (i j : n) : MemLp (entryMul i j f.val.val) 2 := by
  obtain ⟨K, hK⟩ := exists_bound_entryMul hg f i j
  have hc := continuous_entryMul i j (f := f.val.val) (by fun_prop)
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  simpa [sq] using (integrable_entryMul hg f i j).norm.mul_bdd (by fun_prop)
    (.of_forall (by simpa using hK))

omit hg in
/-- The `m`-th coordinate of `ξ ↦ (g ↦ ∑ᵢ ξᵢ(g) · g eᵢ)`: `g ↦ ∑ᵢ g_{mi} ξᵢ(g)`. -/
def daFun (ξ : n → l.DsModule) (m : n) : USign ε → ℂ :=
  fun g ↦ ∑ i, entryMul m i (ξ i).val.val g

lemma memLp_daFun (ξ : n → l.DsModule) (m : n) : MemLp (daFun ξ m) 2 :=
  memLp_finsetSum _ fun i _ ↦ memLp_entryMul hg (ξ i) m i

/-- **The `L²` realisation of `V ⊗ M(l)`**: `ξ ↦ (g ↦ ∑ᵢ ξᵢ(g) · g eᵢ)`, in coordinates. -/
def daMap : (n → l.DsModule) →ₗ[ℂ] (n → USign ε →₂[volume] ℂ) where
  toFun ξ m := (memLp_daFun hg ξ m).toLp
  map_add' ξ η := by
    funext m
    rw [Pi.add_apply, ← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (.of_forall fun g ↦ by
      simp [daFun, mul_add, Finset.sum_add_distrib])
  map_smul' c ξ := by
    funext m
    rw [Pi.smul_apply, RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (.of_forall fun g ↦ by
      simp [daFun, Finset.mul_sum, mul_left_comm])

lemma daMap_apply (ξ : n → l.DsModule) (m : n) :
    daMap hg ξ m = (memLp_daFun hg ξ m).toLp := rfl

end L2

/-! ### Bumps times entries -/

section Bumps

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}

/-- The entry `X ↦ X_{ki}` as a real continuous linear map. -/
def entryCLM (k i : n) : Matrix n n ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ k i)

omit [DecidableEq n] in
@[simp] lemma entryCLM_apply (k i : n) (X : Matrix n n ℂ) : entryCLM k i X = X k i := rfl

/-- `γₖ(w) = ∑ᵢ βᵢ(w) w_{ki}`: a bump times smooth functions is a bump. -/
def colBump (β : n → Bumps ε) (k : n) : Bumps ε :=
  ⟨⟨fun w ↦ ∑ i, (β i).val.val w * w.val.val k i, by
    have h (i : n) : (fun w : USign ε ↦ (β i).val.val w * w.val.val k i) ∈ SmoothU ε ℂ := by
      obtain ⟨P, hP⟩ := (β i).val.property
      refine ⟨⟨fun X ↦ P.val X * X k i, ContDiff.mul (show ContDiff ℝ ∞ P.val from P.property) (entryCLM k i).contDiff⟩, ?_⟩
      funext w
      simp [← hP]
    simpa [Finset.sum_fn] using Submodule.sum_mem (SmoothU ε ℂ) (t := Finset.univ) fun i _ ↦ h i⟩,
    by
      have : HasCompactSupport (∑ i, fun w : USign ε ↦ (β i).val.val w * w.val.val k i) :=
        Finset.sum_induction _ HasCompactSupport (fun _ _ ↦ HasCompactSupport.add)
          HasCompactSupport.zero fun i _ ↦
            (β i).property.mul_right (f' := fun w : USign ε ↦ w.val.val k i)
      simpa [Finset.sum_fn] using this⟩

@[simp] lemma colBump_apply (β : n → Bumps ε) (k : n) (w : USign ε) :
    (colBump β k).val.val w = ∑ i, (β i).val.val w * w.val.val k i := rfl

end Bumps

/-! ### Translates in `L²` of smears, and Lemma DA -/

section DA

open Lp simpleFunc

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] {ε : n → ℤˣ} {A : ℕ}
  {l : HCParam ε}

omit [Nonempty n] in
/-- `g = (g y) y⁻¹` entrywise. -/
lemma entry_eq_sum_mul_inv (g y : USign ε) (m i : n) :
    g.val.val m i = ∑ k, (g * y).val.val m k * (y⁻¹).val.val k i := by
  rw [← Matrix.mul_apply]
  simp [mul_assoc]

omit [Nonempty n] in
/-- If `ξᵢ = smear c βᵢ`, then `g ↦ ∑ᵢ g_{mi} ξᵢ(g)` is `∑ₖ smear (y ↦ y_{mk} c(y)) γₖ`. -/
lemma daFun_eq_sum_smear {ξ : n → l.DsModule} {β : n → Bumps ε}
    (hβ : ∀ i, (smear l.dsCoeffSmooth.val) (β i) = (ξ i).val.val) (m : n) (g : USign ε) :
    daFun ξ m g = ∑ k, smear (entryMul m k l.dsGenerator.val.val)
      (continuous_entryMul m k (by fun_prop)) (colBump β k) g := by
  have hI (φ : USign ε → ℂ) (hφ : Continuous φ) (α : Bumps ε) :
      Integrable fun y : USign ε ↦ α.val.val y⁻¹ • φ y := integrable_bump_inv_smul φ α hφ
  simp only [daFun, entryMul_apply, ← hβ, smear_apply]
  rw [← integral_finsetSum _ fun k _ ↦ hI _ (by fun_prop) _]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ ↦ (hI _ (by fun_prop) _).const_mul _]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  have hgen : (l.dsGenerator.val.val : USign ε → ℂ) = l.dsCoeffSmooth.val := rfl
  have he : ∀ i, g.val.val m i = ∑ k, (g * y).val.val m k * (y⁻¹).val.val k i :=
    entry_eq_sum_mul_inv g y m
  simp only [colBump_apply, smul_eq_mul, hgen, he, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

omit [Nonempty n] in
/-- Let `Hₖ` be continuous, bounded and square integrable, `γₖ` bumps, and suppose the function
`S = ∑ₖ smear Hₖ γₖ` is square integrable. Then the right translate of `S` by `g` in `L²` is
`∑ₖ ∫ γₖ(u⁻¹) R(g u) Hₖ du`, the sum of the smears of the orbit maps of the `Hₖ`. -/
theorem rightRegularL2_toLp_sum_smear {κ : Type} [Fintype κ] (H : κ → USign ε → ℂ)
    (hc : ∀ k, Continuous (H k)) (hb : ∀ k, ∃ C : ℝ, ∀ y, ‖H k y‖ ≤ C)
    (hL : ∀ k, MemLp (H k) 2) (γ : κ → Bumps ε)
    (hS : MemLp (fun g ↦ ∑ k, smear (H k) (hc k) (γ k) g) 2) (g : USign ε) :
    rightRegularL2 g hS.toLp = ∑ k, smear (fun x : USign ε ↦ rightRegularL2 x (hL k).toLp)
      (isUnitaryRep_rightRegularL2.continuous _) (γ k) g := by
  -- Test against simple functions, which are dense, and exchange the two integrals.
  suffices h : ∀ (φ : USign ε → ℂ) (hφ : MemLp φ 2), Integrable φ →
      ⟪hφ.toLp φ, rightRegularL2 g hS.toLp⟫_ℂ =
        ⟪hφ.toLp φ, ∑ k, smear (fun x : USign ε ↦ rightRegularL2 x (hL k).toLp)
          (isUnitaryRep_rightRegularL2.continuous _) (γ k) g⟫_ℂ by
    refine (simpleFunc.denseRange (by simp)).eq_of_inner_right ℂ fun w ↦ ?_
    have hw : Integrable (toSimpleFunc w) :=
      (SimpleFunc.memLp_iff_integrable two_ne_zero nofun).1 (simpleFunc.memLp w)
    rw [← toLp_toSimpleFunc w]
    simpa only [Lp.simpleFunc.toLp_eq_toLp] using h _ (simpleFunc.memLp w) hw
  intro φ hφ hφ1
  have hk : Integrable fun x ↦ conj (φ x) := by simpa using hφ1.inner_const (𝕜 := ℂ) (1 : ℂ)
  have hα (k : κ) : Integrable fun u : USign ε ↦ (γ k).val.val u⁻¹ := by
    simpa using integrable_bump_inv_smul (E := ℂ) 1 (γ k)
  have hP (k : κ) := integrable_mul_smul_comp_mul (· * g) hk (hα k)
    (.of_continuous (hb k) (hc k))
  rw [inner_toLp_rightRegularL2_toLp hφ hS g, inner_sum]
  calc ∫ x, (∑ k, smear (H k) (hc k) (γ k) (x * g)) * conj (φ x)
      = ∫ x, ∑ k, ∫ u, (conj (φ x) * (γ k).val.val u⁻¹) • H k (x * g * u) := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp only [smear_apply, Finset.sum_mul, ← integral_mul_const]
        exact Finset.sum_congr rfl fun k _ ↦ integral_congr_ae (.of_forall fun u ↦ by
          simp only [smul_eq_mul]; ring)
    _ = ∑ k, ∫ x, ∫ u, (conj (φ x) * (γ k).val.val u⁻¹) • H k (x * g * u) :=
        integral_finsetSum _ fun k _ ↦ (hP k).integral_prod_left
    _ = ∑ k, ∫ u, ∫ x, (conj (φ x) * (γ k).val.val u⁻¹) • H k (x * g * u) :=
        Finset.sum_congr rfl fun k _ ↦ integral_integral_swap (hP k)
    _ = _ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hI : Integrable fun y : USign ε ↦
            (γ k).val.val y⁻¹ • rightRegularL2 (g * y) (hL k).toLp :=
          integrable_bump_inv_smul (fun y ↦ rightRegularL2 (g * y) (hL k).toLp) (γ k)
            ((isUnitaryRep_rightRegularL2.continuous _).comp (continuous_const_mul g))
        simp only [smear_apply]
        refine Eq.trans ?_ (integral_inner hI _)
        refine integral_congr_ae (.of_forall fun u ↦ ?_)
        beta_reduce
        rw [inner_smul_right, inner_toLp_rightRegularL2_toLp hφ (hL k), ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp only [smul_eq_mul, mul_assoc]
        ring

variable (hg : l.HasLargeGap A)
include hg

/-- `R(g) (daMap ξ)_m = ∑ₖ smear (x ↦ R(x) (y ↦ y_{mk} c_λ(y))) γₖ g` when `ξᵢ = smear c_λ βᵢ`. -/
theorem rightRegularL2_daMap_eq_sum_smear {ξ : n → l.DsModule} {β : n → Bumps ε}
    (hβ : ∀ i, (smear l.dsCoeffSmooth.val) (β i) = (ξ i).val.val) (m : n) (g : USign ε) :
    rightRegularL2 g (daMap hg ξ m) = ∑ k, smear
      (fun x : USign ε ↦ rightRegularL2 x (memLp_entryMul hg l.dsGenerator m k).toLp)
      (isUnitaryRep_rightRegularL2.continuous _) (colBump β k) g := by
  have hfun := funext (daFun_eq_sum_smear hβ m)
  have hS := memLp_daFun hg ξ m
  rw [hfun] at hS
  have hval : daMap hg ξ m = hS.toLp :=
    MemLp.toLp_congr (memLp_daFun hg ξ m) hS (.of_forall (congrFun hfun))
  rw [hval]
  exact rightRegularL2_toLp_sum_smear _ _ (fun k ↦ exists_bound_entryMul hg l.dsGenerator m k)
    (fun k ↦ memLp_entryMul hg l.dsGenerator m k) _ hS g

/-- The derivative of `t ↦ ∑ᵢ (g exp tY)_{mi} ξᵢ(g exp tY)` at `0` is the `m`-th coordinate of
`(Y · ξ)(g)` for the tensor action. -/
theorem hasDerivAt_daFun (ξ : n → l.DsModule) (Y : unitaryLie (signMatrix ε)) (m : n)
    (g : USign ε) :
    HasDerivAt (fun t : ℝ ↦ daFun ξ m (g * expU (t • Y)))
      (daFun (stdTensor l.dsAction (Y : Matrix n n ℂ) ξ) m g) 0 := by
  have h (i : n) := ((entryCLM m i).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_expU Y g 0)).mul
    (hasDerivAt_rightDeriv_expU (ξ i).val g Y 0)
  convert HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ h i using 1
  · funext t; rfl
  have hξ (i : n) : stdTensor l.dsAction (Y : Matrix n n ℂ) ξ i =
      ∑ j, (Y : Matrix n n ℂ) i j • ξ j + l.dsAction (Y : Matrix n n ℂ) (ξ i) :=
    tensorAct_apply _ _ _ _
  have hD (i : n) : (l.dsAction (Y : Matrix n n ℂ) (ξ i)).val.val =
      (rightDeriv ε ℂ (Y : Matrix n n ℂ) (ξ i).val).val := rfl
  simp only [daFun, entryMul_apply, hξ, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul,
    Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hD, Function.comp_apply,
    entryCLM_apply, zero_smul, expU_zero, mul_one, Matrix.mul_apply, mul_add, Finset.mul_sum,
    Finset.sum_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Lemma DA** (`j = 1`). For `l` of gap `500 N³ + A`, right translation on `(L²)ⁿ` has, along
`daMap : ξ ↦ (g ↦ ∑ᵢ ξᵢ(g) · g eᵢ)`, the derived action `stdTensor l.dsAction` of `V ⊗ M(l)`. -/
theorem isDerivedAction_daMap :
    IsDerivedAction (piRep rightRegularL2) (daMap hg) (stdTensor l.dsAction) := by
  intro Y ξ
  refine hasDerivAt_pi.2 fun m ↦ ?_
  simp only [piRep_apply]
  choose β hβ using fun i ↦ exists_smear_dsCoeffSmooth_eq hg (ξ i)
  set ξ' := stdTensor l.dsAction (Y : Matrix n n ℂ) ξ
  have hc (k : n) := continuous_entryMul m k (f := l.dsGenerator.val.val) (by fun_prop)
  -- Pointwise, the coordinate of `Y ξ` is the sum of the smears with the derived bumps.
  have hpt (g : USign ε) : daFun ξ' m g =
      ∑ k, smear (entryMul m k l.dsGenerator.val.val) (hc k) (bumpDeriv Y (colBump β k)) g := by
    have h2 : HasDerivAt (fun t : ℝ ↦ daFun ξ m (g * expU (t • Y)))
        (∑ k, smear (entryMul m k l.dsGenerator.val.val) (hc k)
          (bumpDeriv Y (colBump β k)) g) 0 := by
      simp_rw [daFun_eq_sum_smear hβ m]
      simpa using HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
        hasDerivAt_smear _ (colBump β k) (hc k) (hasDerivAt_expU Y g 0)
    exact (hasDerivAt_daFun hg ξ Y m g).unique h2
  have hS' := memLp_daFun hg ξ' m
  rw [funext hpt] at hS'
  have hval : daMap hg ξ' m = hS'.toLp :=
    MemLp.toLp_congr (memLp_daFun hg ξ' m) hS' (.of_forall hpt)
  have hR := rightRegularL2_toLp_sum_smear _ hc
    (fun k ↦ exists_bound_entryMul hg l.dsGenerator m k)
    (fun k ↦ memLp_entryMul hg l.dsGenerator m k) _ hS' 1
  rw [map_one, one_apply_eq_self] at hR
  rw [hval, hR]
  simp_rw [rightRegularL2_daMap_eq_sum_smear hg hβ m]
  simpa using HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
    hasDerivAt_smear _ (colBump β k) (isUnitaryRep_rightRegularL2.continuous _)
      (hasDerivAt_expU Y 1 0)

/-- `daMap` is injective: `g ↦ g ξ(g)` vanishes only if `ξ` does, `g` being invertible. -/
theorem daMap_injective : Function.Injective (daMap hg) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro ξ hξ
  have h0 (m : n) (g : USign ε) : daFun ξ m g = 0 := by
    have hae : daFun ξ m =ᵐ[volume] 0 := by
      have := congrFun hξ m
      rw [daMap_apply, Pi.zero_apply] at this
      exact (memLp_daFun hg ξ m).coeFn_toLp.symm.trans (by rw [this]; exact Lp.coeFn_zero _ _ _)
    have hcont : Continuous (daFun ξ m) :=
      continuous_finsetSum _ fun i _ ↦ continuous_entryMul m i (by fun_prop)
    exact congrFun ((Continuous.ae_eq_iff_eq volume hcont continuous_zero).1 hae) g
  funext i
  refine Subtype.ext (Subtype.ext (funext fun g ↦ ?_))
  have hv : g.val.val *ᵥ (fun i ↦ (ξ i).val.val g) = 0 := funext fun m ↦ h0 m g
  have := congrArg ((g⁻¹).val.val *ᵥ ·) hv
  simp only [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at this
  simpa using congrFun this i

/-- **Lemma DA, packaged for OS**: `(L²)ⁿ` with coordinatewise right translation and the form
`∑ₘ ⟪xₘ, yₘ⟫` is unitary (growth exponent `0`), and `daMap` intertwines its derivative with
`V ⊗ M(l)`; moreover `daMap` is injective. -/
theorem isUnitaryRep_and_isDerivedAction_daMap :
    IsUnitaryRep 0 (piRep (κ := n) (rightRegularL2 (ε := ε))) piInner ∧
      IsDerivedAction (piRep rightRegularL2) (daMap hg) (stdTensor l.dsAction) ∧
      Function.Injective (daMap hg) :=
  ⟨isUnitaryRep_piRep isUnitaryRep_rightRegularL2, isDerivedAction_daMap hg, daMap_injective hg⟩

end DA

end New.KZ
