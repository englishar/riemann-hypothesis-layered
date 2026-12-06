module

public import Strip.New.Strip.Cover.Assembly
public import Strip.New.Strip.SepLiftK

set_option autoImplicit false

/-! # The assembly with a scalar `K` per class (option (a), batch 4)

* **`ClassLiftK`**: `ClassLift` with the chart replaced by the class constant `Kc B 𝔇`, Theorem A's
  operator bound `hbound` (for every admissible cut) and the combined (LB)·(MB) bound `mass_le`.
* `ClassLift.toK`: the adapter (`Kc = 𝔳·const·𝔇`).
* `ClassSepK`, `ClassSep.toK`.
* **`coverTheoremVolK_of_slice`**, **`riemannZeta_ne_zero_three_quarters_of_packagesK`**.
-/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal Finset ProbabilityTheory Measure

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace New.AvgC

variable {P : Parameters} {D : Data P} {v : NumberField.InfinitePlace D.E} {γ : D.shape.G₁}
  {Λ : ℝ}

/-- **A class lift with a scalar constant.** -/
structure ClassLiftK (D : Data P) (v : NumberField.InfinitePlace D.E) (γ : D.shape.G₁)
    (Ω : Set D.shape.G₁) where
  Z : D.shape.FrameMatrix
  s : D.shape.G₁
  s_mem : s ∈ besselS
  t : D.shape.FixerFactors → D.shape.G₁
  t_meas : Measurable t
  t_mem (x : D.shape.FixerFactors) : t x ∈ besselFixer
  shift_eq (x : D.shape.FixerFactors) : γ * t x = s * (gramSection Z * D.shape.fixerShift x)
  c : ℝ
  𝔅 : Set D.shape.FixerFactors
  measurableSet_𝔅 : MeasurableSet 𝔅
  𝔅_ne_zero : D.shape.fixerMeasure c 𝔅 ≠ 0
  𝔅_ne_top : D.shape.fixerMeasure c 𝔅 ≠ ⊤
  A : Set D.shape.G₁
  isCompact_A : IsCompact A
  R_A : ℝ
  one_le_R_A : 1 ≤ R_A
  R_A_le : R_A ≤ Rmax D γ
  Kc : (D.shape.EntryIndex → ℝ) → ℝ≥0∞ → ℝ≥0∞
  hbound (ψ : C(D.shape.G₁, ℝ)) (B : D.shape.EntryIndex → ℝ) (𝔇 : ℝ≥0∞) (h𝔇 : 𝔇 ≠ ⊤)
    (hS : HasSchurBoundPerLetterOn R_A ((D.filling.besselSystem v).pieceFn ψ)
      (D.filling.besselSystem v).rep B 𝔇) :
    Kc B 𝔇 ≠ ⊤ ∧ (D.filling.besselSystem v).HBound ψ Z c 𝔅 A (Kc B 𝔇)
  tube : ∀ᵐ x ∂(D.shape.fixerMeasure c)[|𝔅], ∀ z, t x * z ∈ Ω → z ∈ A
  /-- **(LB)·(MB) combined**. -/
  mass_le (B : D.shape.EntryIndex → ℝ) (Bmax : ℝ) (hB : ∀ l, |B l| ≤ Bmax) (𝔇 : ℝ≥0∞) :
    (D.shape.fixerMeasure c 𝔅)⁻¹ * Kc B 𝔇 * tubeMeas (D.filling.besselSystem v) A 1 .univ ≤
      ENNReal.ofReal (TubeMassBound D v γ) * ENNReal.ofReal (LiftBound D γ Bmax) * 𝔇

/-- The Theorem B″ measure of a scalar-`K` lift. -/
def ClassLiftK.measB {Ω : Set D.shape.G₁} (L : ClassLiftK D v γ Ω) (B : D.shape.EntryIndex → ℝ)
    (𝔇 : ℝ≥0∞) : Measure D.shape.G₁ :=
  tubeMeas (D.filling.besselSystem v) L.A ((D.shape.fixerMeasure L.c L.𝔅)⁻¹ * L.Kc B 𝔇)

/-- **Separation output for scalar-`K` lifts.** -/
structure ClassSepK {ρ' Λ' : ℝ} (w : ClassWeights D γ ρ' Λ')
    (L : ∀ k, ClassLiftK D v γ (w.region k)) where
  Ξ : w.K → Type
  [measurableSpaceΞ (k : w.K) : MeasurableSpace (Ξ k)]
  lam : (k : w.K) → Measure (Ξ k)
  [sigmaFinite_lam (k : w.K) : SigmaFinite (lam k)]
  sepP : (k : w.K) → Ξ k → D.shape.FixerFactors → ℂ
  sepQ : (k : w.K) → Ξ k → D.shape.G₁ → ℂ
  measurable_sepP (k : w.K) : Measurable ↿(sepP k)
  measurable_sepQ (k : w.K) : Measurable ↿(sepQ k)
  bounded_sepQ (k : w.K) : ∃ C, ∀ ξ z, ‖sepQ k ξ z‖ ≤ C
  integrable_sepP (k : w.K) :
    ∀ᵐ x ∂(D.shape.fixerMeasure (L k).c)[|(L k).𝔅], Integrable (fun ξ ↦ sepP k ξ x) (lam k)
  sep (k : w.K) : ∀ᵐ x ∂(D.shape.fixerMeasure (L k).c)[|(L k).𝔅], ∀ z ∈ (L k).A,
    w.χ k ((L k).t x * z) = ∫ ξ, sepP k ξ x * sepQ k ξ z ∂lam k
  cost_le (k : w.K) (B : D.shape.EntryIndex → ℝ) (𝔇 : ℝ≥0∞) :
    sepCost ((D.shape.fixerMeasure (L k).c)[|(L k).𝔅]) ((L k).measB B 𝔇) (lam k) (sepP k)
      (sepQ k) ≤ ENNReal.ofReal (SepBound D γ) * ((L k).measB B 𝔇 Set.univ) ^ (1 / 2 : ℝ)

attribute [instance] ClassSepK.measurableSpaceΞ ClassSepK.sigmaFinite_lam

/-- **Class data of one slice** from scalar-`K` packages. -/
def ClassWeights.toSepLiftClassesK (w : ClassWeights D γ (ρ D) Λ)
    (L : ∀ k, ClassLiftK D v γ (w.region k)) (S : ClassSepK w L) :
    (D.filling.besselSystem v).SepLiftClassesK γ D.filling.frameBoxRadius Λ where
  K := w.K
  χ := w.χ
  measurable_χ := w.measurable_χ
  bounded_χ := w.bounded_χ
  sum_χ := w.sum_χ
  Λ_nonneg := w.Λ_nonneg
  abs_χ := w.abs_χ
  Z k := (L k).Z
  s k := (L k).s
  s_mem k := (L k).s_mem
  t k := (L k).t
  t_meas k := (L k).t_meas
  t_mem k := (L k).t_mem
  shift_eq k := (L k).shift_eq
  c k := (L k).c
  𝔅 k := (L k).𝔅
  measurableSet_𝔅 k := (L k).measurableSet_𝔅
  𝔅_ne_zero k := (L k).𝔅_ne_zero
  𝔅_ne_top k := (L k).𝔅_ne_top
  A k := (L k).A
  isCompact_A k := (L k).isCompact_A
  R_A k := (L k).R_A
  Kc k := (L k).Kc
  hbound k := (L k).hbound
  Ξ := S.Ξ
  lam := S.lam
  sepP := S.sepP
  sepQ := S.sepQ
  measurable_sepP := S.measurable_sepP
  measurable_sepQ := S.measurable_sepQ
  bounded_sepQ := S.bounded_sepQ
  integrable_sepP := S.integrable_sepP
  capture k := by
    filter_upwards [(L k).tube] with x hx z _ _ hχ
    exact hx z (w.supp k _ hχ)
  sep := S.sep

/-- **One class against the frozen bounds** (scalar `K`). -/
theorem costK_le_ledger (w : ClassWeights D γ (ρ D) Λ)
    (L : ∀ k, ClassLiftK D v γ (w.region k)) (S : ClassSepK w L) (k : w.K)
    (B : D.shape.EntryIndex → ℝ) (Bmax : ℝ) (hB : ∀ l, |B l| ≤ Bmax) (𝔇 : ℝ≥0∞) :
    (w.toSepLiftClassesK L S).cost k B 𝔇 ≤
      ENNReal.ofReal (SepBound D γ) * (ENNReal.ofReal (LiftBound D γ Bmax) * 𝔇 *
        ENNReal.ofReal (TubeMassBound D v γ)) ^ (1 / 2 : ℝ) := by
  refine le_trans (le_of_eq_of_le ?_ (S.cost_le k B 𝔇)) ?_
  · rfl
  · gcongr
    have hm := (L k).mass_le B Bmax hB 𝔇
    unfold ClassLiftK.measB
    simp only [tubeMeas, smul_apply, smul_eq_mul, one_mul] at hm ⊢
    calc _ ≤ ENNReal.ofReal (TubeMassBound D v γ) * ENNReal.ofReal (LiftBound D γ Bmax) * 𝔇 := hm
      _ = _ := by ring

/-- **The assembly at one slice**, scalar `K`. -/
theorem classData_of_packagesK (hD : D.profile = .strip34)
    (hγ : 0 < gramDiscReal (realFrameGram γ)) (hT : 1 ≤ T D γ)
    (w : ClassWeights D γ (ρ D) Λ) (L : ∀ k, ClassLiftK D v γ (w.region k)) (S : ClassSepK w L) :
    ∃ (cl : (D.filling.besselSystem v).SepLiftClassesK γ D.filling.frameBoxRadius Λ)
        (ι : Type) (_ : Fintype ι) (cut : ι → C(D.shape.G₁, ℝ)),
        (∀ i g, 0 ≤ cut i g) ∧ (∀ g, ∑ i, cut i g = 1) ∧ (∀ i, besselS.FixesLeft (cut i)) ∧
        (∀ i k, (flSchurConstants kernelΛhat (fun _ D R ↦ volConst D.shape R)).piece P D v
          (cut i) (cl.R_A k)) ∧
        (∑ i, ∑ k, cl.cost k
          ((flSchurConstants kernelΛhat (fun _ D R ↦ volConst D.shape R)).B P D v (cut i)
            (cl.R_A k))
          ((flSchurConstants kernelΛhat (fun _ D R ↦ volConst D.shape R)).𝔇 P D v (cut i)
            (cl.R_A k))) ^ 2 ≤
          ENNReal.ofReal (pairingBoundSq₃ γ (D.filling.besselSystem v).deg
            D.filling.frameBoxRadius (Fintype.card (D.filling.besselSystem v).Index)) := by
  set N : ∀ (P : Parameters) (D : Data P), ℝ → ℝ := fun _ D R ↦ volConst D.shape R
  let Kp := kernelPartition D v N (Rmax D γ)
  have hL0 : 0 ≤ LiftBound D γ (Bkernel D) := LiftBound_nonneg D hT (one_add_Bkernel_nonneg D)
  have hM0 : 0 ≤ massConst D v := massConst_nonneg D v
  have hT0 : 0 ≤ TubeMassBound D v γ := TubeMassBound_nonneg D v hγ hT
  have hS0 : 0 ≤ SepBound D γ := SepBound_nonneg hT
  have hNB0 : 0 ≤ NB D := le_trans zero_le_one (one_le_NB D)
  have hNc0 : 0 ≤ NclassBound D γ := NclassBound_nonneg hT
  set X : ℝ := SepBound D γ * (√(LiftBound D γ (Bkernel D)) * √(massConst D v) *
    √(TubeMassBound D v γ)) with hX
  have hX0 : 0 ≤ X := by positivity
  refine ⟨w.toSepLiftClassesK L S, Kp.ι, inferInstance, Kp.cut, Kp.nonneg, Kp.sum_one, Kp.fixes,
    fun i k ↦ Kp.piece i _ (L k).one_le_R_A (L k).R_A_le, ?_⟩
  have hterm : ∀ (i : Kp.ι) (k : w.K),
      (w.toSepLiftClassesK L S).cost k
        ((flSchurConstants kernelΛhat N).B P D v (Kp.cut i) (L k).R_A)
        ((flSchurConstants kernelΛhat N).𝔇 P D v (Kp.cut i) (L k).R_A) ≤ ENNReal.ofReal X := by
    intro i k
    refine (costK_le_ledger w L S k _ (Bkernel D) (fun l ↦ Kp.B_le i _ l) _).trans
      (le_of_eq ?_)
    rw [flSchurConstants_𝔇_eq, ← ENNReal.ofReal_mul hL0, ← ENNReal.ofReal_mul (mul_nonneg hL0 hM0),
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (mul_nonneg hL0 hM0) hT0) (by norm_num),
      ← ENNReal.ofReal_mul hS0, ← Real.sqrt_eq_rpow, Real.sqrt_mul (mul_nonneg hL0 hM0),
      Real.sqrt_mul hL0]
  have hcardι : (Fintype.card Kp.ι : ℝ≥0∞) ≤ ENNReal.ofReal (NB D) := by
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal Kp.card_le
  have hcardK : (Fintype.card w.K : ℝ≥0∞) ≤ ENNReal.ofReal (NclassBound D γ) := by
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal w.card_le
  calc _ ≤ (∑ _i : Kp.ι, ∑ _k : w.K, ENNReal.ofReal X) ^ 2 := by
        exact pow_le_pow_left₀ (by simp)
          (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ hterm i k) 2
    _ = ((Fintype.card Kp.ι : ℝ≥0∞) * (Fintype.card w.K : ℝ≥0∞) * ENNReal.ofReal X) ^ 2 := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, nsmul_eq_mul,
          nsmul_eq_mul, mul_assoc]
    _ ≤ (ENNReal.ofReal (NB D) * ENNReal.ofReal (NclassBound D γ) * ENNReal.ofReal X) ^ 2 := by
        gcongr
    _ = ENNReal.ofReal (ledgerLHS D v γ) := by
        rw [← ENNReal.ofReal_mul hNB0, ← ENNReal.ofReal_mul (mul_nonneg hNB0 hNc0),
          ← ENNReal.ofReal_pow (by positivity)]
        refine congrArg ENNReal.ofReal ?_
        unfold ledgerLHS
        rw [hX]
        ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (ledger_fits D hD v hγ hT)

/-- The empty slice, scalar `K`. -/
def emptyClassesK (hΛ : 0 ≤ Λ) (h : ∀ z ∈ frameBox (ρ D), ¬ besselLength (γ * z) ≤ ρ D) :
    (D.filling.besselSystem v).SepLiftClassesK γ D.filling.frameBoxRadius Λ where
  K := Empty
  χ k := k.elim
  measurable_χ k := k.elim
  bounded_χ k := k.elim
  sum_χ z hz hl := (h z hz hl).elim
  Λ_nonneg := hΛ
  abs_χ _ := by rw [Finset.univ_eq_empty, Finset.sum_empty]; exact hΛ
  Z k := k.elim
  s k := k.elim
  s_mem k := k.elim
  t k := k.elim
  t_meas k := k.elim
  t_mem k := k.elim
  shift_eq k := k.elim
  c k := k.elim
  𝔅 k := k.elim
  measurableSet_𝔅 k := k.elim
  𝔅_ne_zero k := k.elim
  𝔅_ne_top k := k.elim
  A k := k.elim
  isCompact_A k := k.elim
  R_A k := k.elim
  Kc k := k.elim
  hbound k := k.elim
  Ξ k := k.elim
  measurableSpaceΞ k := k.elim
  lam k := k.elim
  sigmaFinite_lam k := k.elim
  sepP k := k.elim
  sepQ k := k.elim
  measurable_sepP k := k.elim
  measurable_sepQ k := k.elim
  bounded_sepQ k := k.elim
  integrable_sepP k := k.elim
  capture k := k.elim
  sep k := k.elim

/-- The cover theorem, scalar-`K` class data. -/
def CoverTheoremVolK : Prop :=
  ClassDataHypothesisK (flSchurConstants kernelΛhat (fun _ D R ↦ volConst D.shape R)) Λstar

/-- **The cover theorem from scalar-`K` packages on nonempty slices** (empty slices: the adapter
of `coverTheoremVol_of_slice`'s empty classes through `toK`). -/
theorem coverTheoremVolK_of_slice
    (h : ∀ (P : Parameters) (D : Data P), D.profile = .strip34 →
      ∀ (v : NumberField.InfinitePlace D.E) (γ : D.shape.G₁),
        0 < gramDiscReal (realFrameGram γ) →
        (∃ z ∈ frameBox (ρ D), besselLength (γ * z) ≤ ρ D) →
        ∃ (_ : 1 ≤ T D γ) (w : ClassWeights D γ (ρ D) (Λstar P D v γ))
          (L : ∀ k, ClassLiftK D v γ (w.region k)), Nonempty (ClassSepK w L)) :
    CoverTheoremVolK := by
  intro P D hD v γ y hγ hy hγy
  by_cases hs : ∃ z ∈ frameBox (ρ D), besselLength (γ * z) ≤ ρ D
  · obtain ⟨hT, w, L, ⟨S⟩⟩ := h P D hD v γ hγ hs
    exact classData_of_packagesK hD hγ hT w L S
  · push Not at hs
    refine ⟨emptyClassesK (v := v) Λstar_nonneg (fun z hz hl ↦ (hs z hz).not_ge hl), Unit,
      inferInstance, fun _ ↦ oneCut D.shape, fun _ _ ↦ zero_le_one, fun _ ↦ by simp,
      fun _ _ _ _ ↦ rfl, fun _ k ↦ k.elim, ?_⟩
    simp only [emptyClassesK]
    rw [Finset.sum_eq_zero (fun _ _ ↦ Finset.sum_eq_zero (fun k _ ↦ Empty.elim k))]
    simp

/-- **ζ ≠ 0 on `Re s > 3/4`** from the scalar-`K` cover theorem. -/
theorem riemannZeta_ne_zero_three_quarters_of_coverK (hcov : CoverTheoremVolK) (hm : MhatLeKSq) :
    ∀ s : ℂ, 3 / 4 < s.re → riemannZeta s ≠ 0 :=
  riemannZeta_ne_zero_three_quarters_avgK
    (hypothesesAvgK_of_classDataK remainderConstHypothesis_volConst hcov
      (lamBoundHypothesis_fourExp hm))

theorem dirichletL_ne_zero_three_quarters_of_coverK (hcov : CoverTheoremVolK) (hm : MhatLeKSq) :
    ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M) (s : ℂ),
      3 / 4 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0 :=
  dirichletL_ne_zero_three_quarters_avgK
    (hypothesesAvgK_of_classDataK remainderConstHypothesis_volConst hcov
      (lamBoundHypothesis_fourExp hm))

/-! ### Adapters from the chart form -/

lemma HBound.mono {𝔰 : Shape} {b : ℝ} {f : ℕ} {X : BesselSystem 𝔰 b f} {ψ : C(𝔰.G₁, ℝ)}
    {Z : 𝔰.FrameMatrix} {c : ℝ} {𝔅 : Set 𝔰.FixerFactors} {A : Set 𝔰.G₁} {K K' : ℝ≥0∞}
    (h : X.HBound ψ Z c 𝔅 A K) (hK : K ≤ K') : X.HBound ψ Z c 𝔅 A K' :=
  fun β hβ hi hs ↦ (h β hβ hi hs).trans (by gcongr)

end New.Strip34.Cover
