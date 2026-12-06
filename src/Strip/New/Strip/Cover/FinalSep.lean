module

public import Strip.New.Strip.Cover.TubeFinal
public import Strip.New.Strip.Cover.FinalLift
public import Strip.New.Strip.Cover.SepIndicator
public import Strip.New.Strip.Cover.AssemblyK

set_option autoImplicit false

/-! # Final integration, glue: scalar-`K` lifts on the separation side

* `ClassLiftK.toSepLift`: the separation data (`SepLift`) of a scalar-`K` lift, given `0 < c` and
  the fixer-orbit volume of its tube;
* `ClassSepDataK`, **`classSepK`**: `ClassSepK w L` from per-class presentations at cost
  `≤ SepBound` (the scalar-`K` form of `classSep`);
* **`ClassWeights.transportFix`**, `ClassSepK.transportFix`: class weights, and their separation,
  moved along `γ = s·γ′·k` (`s ∈ besselS`, `k ∈ besselFixer`, equal discriminants), matching
  `ClassLiftK.transportDisc` (`χ_κ(z) = χ′_κ(k z)`, `t x = k⁻¹·t′ x`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal ProbabilityTheory Measure

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace Shape New.ShearHaar New.AvgC

variable {P : Parameters} {D : Data P} {v : NumberField.InfinitePlace D.E} {γ : D.shape.G₁}

/-- **The separation data of a scalar-`K` lift** (`Ω'` is free: `SepLift` does not see the
region). -/
def ClassLiftK.toSepLift {Ω Ω' : Set D.shape.G₁} (L : ClassLiftK D v γ Ω) (hc : 0 < L.c)
    (horb : ∀ y ∈ L.A, D.shape.fixerMeasure L.c L.𝔅 ≤
      fixerConst D.shape L.c * fixerHaar D.shape {s | s * y ∈ L.A}) : SepLift D v γ Ω' where
  c := L.c
  c_pos := hc
  𝔅 := L.𝔅
  measurableSet_𝔅 := L.measurableSet_𝔅
  𝔅_ne_zero := L.𝔅_ne_zero
  𝔅_ne_top := L.𝔅_ne_top
  t := L.t
  t_meas := L.t_meas
  t_mem := L.t_mem
  A := L.A
  isCompact_A := L.isCompact_A
  orbit_vol := horb

section Sep

variable {ρ' Λ' : ℝ}

/-- Per-class presentations on scalar-`K` lifts at cost `≤ SepBound`. -/
abbrev ClassSepDataK (w : ClassWeights D γ ρ' Λ') (L : ∀ k, ClassLiftK D v γ (w.region k)) :
    Type 1 :=
  ∀ k, SepPresentation ((D.shape.fixerMeasure (L k).c)[|(L k).𝔅])
    (tubeMeas (D.filling.besselSystem v) (L k).A 1)
    (fun x z ↦ w.χ k ((L k).t x * z)) (L k).A (ENNReal.ofReal (SepBound D γ))

/-- The cost of a presented class against its mass, scalar `K`. -/
theorem classSepK_cost_le {w : ClassWeights D γ ρ' Λ'}
    {L : ∀ k, ClassLiftK D v γ (w.region k)} (h : ClassSepDataK w L) (k : w.K)
    (B : D.shape.EntryIndex → ℝ) (𝔇 : ℝ≥0∞) :
    sepCost ((D.shape.fixerMeasure (L k).c)[|(L k).𝔅]) ((L k).measB B 𝔇) (h k).lam (h k).p
      (h k).q ≤ ENNReal.ofReal (SepBound D γ) * ((L k).measB B 𝔇 Set.univ) ^ (1 / 2 : ℝ) := by
  have hmeas : (L k).measB B 𝔇 = ((D.shape.fixerMeasure (L k).c (L k).𝔅)⁻¹ * (L k).Kc B 𝔇) •
      tubeMeas (D.filling.besselSystem v) (L k).A 1 := by
    simp only [ClassLiftK.measB, tubeMeas, one_smul]
  refine (sepCost_le_supCost_mul _ _ _ (h k).measurable_p _ (h k).measurable_Q fun ξ ↦ ?_).trans ?_
  · rw [hmeas]
    exact l2_le_smul ((h k).q_l2 ξ) _
  · exact mul_le_mul' (h k).cost_le le_rfl

/-- **`ClassSepK w L` from per-class presentations.** -/
def classSepK {w : ClassWeights D γ ρ' Λ'} {L : ∀ k, ClassLiftK D v γ (w.region k)}
    (h : ClassSepDataK w L) : ClassSepK w L where
  Ξ k := (h k).Ξ
  lam k := (h k).lam
  sepP k := (h k).p
  sepQ k := (h k).q
  measurable_sepP k := (h k).measurable_p
  measurable_sepQ k := (h k).measurable_q
  bounded_sepQ k := (h k).bounded_q
  integrable_sepP k := (h k).integrable_p
  sep k := (h k).sep
  cost_le k B 𝔇 := classSepK_cost_le h k B 𝔇

end Sep

/-! ### Transport along `γ = s·γ′·k` -/

section Transport

variable {γ' : D.shape.G₁} {ρ' Λ' : ℝ} {s k : D.shape.G₁}

/-- **Class weights at `γ = s·γ′·k`** from class weights at `γ′`: `χ_κ(z) = χ′_κ(k z)`. -/
def ClassWeights.transportFix (w : ClassWeights D γ' ρ' Λ') (hs : s ∈ besselS)
    (hk : k ∈ besselFixer) (heq : γ = s * γ' * k)
    (hdisc : gramDiscReal (realFrameGram γ') = gramDiscReal (realFrameGram γ)) :
    ClassWeights D γ ρ' Λ' where
  K := w.K
  χ κ z := w.χ κ (k * z)
  measurable_χ κ := (w.measurable_χ κ).comp (measurable_const_mul k)
  bounded_χ κ := by
    obtain ⟨C, hC⟩ := w.bounded_χ κ
    exact ⟨C, fun z ↦ hC _⟩
  sum_χ z h1 h2 := by
    refine w.sum_χ (k * z) ?_ ?_
    · simpa only [frameBox, Set.mem_setOf_eq, frameVector_mul_of_mem_besselFixer hk] using h1
    · have e : γ * z = s * (γ' * (k * z)) := by rw [heq]; group
      rwa [e, besselLength_besselS_mul hs] at h2
  Λ_nonneg := w.Λ_nonneg
  abs_χ z := w.abs_χ _
  label := w.label
  region κ := (k * ·) ⁻¹' w.region κ
  supp κ z h := w.supp κ _ h
  card_le := by
    have h := w.card_le
    unfold NclassBound at h ⊢
    rw [T_congr_disc hdisc] at h
    exact h

/-- **The lifts at `γ = s·γ′·k`** (`ClassLiftK.transportDisc` on the transported regions). -/
def ClassWeights.liftTransportFix (w : ClassWeights D γ' ρ' Λ') (hs : s ∈ besselS)
    (hk : k ∈ besselFixer) (heq : γ = s * γ' * k)
    (hdisc : gramDiscReal (realFrameGram γ') = gramDiscReal (realFrameGram γ))
    (L : ∀ κ, ClassLiftK D v γ' (w.region κ)) (κ : (w.transportFix hs hk heq hdisc).K) :
    ClassLiftK D v γ ((w.transportFix hs hk heq hdisc).region κ) :=
  (L κ).transportDisc hdisc hs hk heq (fun _ ↦ Iff.rfl)

/-- **The separation at `γ = s·γ′·k`**: the same presentation (`t x = k⁻¹·t′ x`, so
`χ_κ(t x·z) = χ′_κ(t′ x·z)`; the base, tube and `K` are unchanged). -/
def ClassSepK.transportFix {w : ClassWeights D γ' ρ' Λ'}
    {L : ∀ κ, ClassLiftK D v γ' (w.region κ)} (S : ClassSepK w L) (hs : s ∈ besselS)
    (hk : k ∈ besselFixer) (heq : γ = s * γ' * k)
    (hdisc : gramDiscReal (realFrameGram γ') = gramDiscReal (realFrameGram γ)) :
    ClassSepK (w.transportFix hs hk heq hdisc) (w.liftTransportFix hs hk heq hdisc L) where
  Ξ := S.Ξ
  measurableSpaceΞ := S.measurableSpaceΞ
  lam := S.lam
  sigmaFinite_lam := S.sigmaFinite_lam
  sepP := S.sepP
  sepQ := S.sepQ
  measurable_sepP := S.measurable_sepP
  measurable_sepQ := S.measurable_sepQ
  bounded_sepQ := S.bounded_sepQ
  integrable_sepP := S.integrable_sepP
  sep κ := by
    filter_upwards [S.sep κ] with x hx z hz
    show w.χ κ (k * (k⁻¹ * (L κ).t x * z)) = _
    rw [mul_assoc, mul_inv_cancel_left]
    exact hx z hz
  cost_le κ B 𝔇 := by
    have h := S.cost_le κ B 𝔇
    unfold SepBound at h ⊢
    rw [T_congr_disc hdisc] at h
    exact h

end Transport

end New.Strip34.Cover
