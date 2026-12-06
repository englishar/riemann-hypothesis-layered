module

public import Strip.New.Strip.Cover.FinalOrbit

set_option autoImplicit false

/-! # Final integration: the 3/4 theorems from the canonical class lifts

Everything runs at the canonical base `γ′ = γ_{Z₀}`, `B′ = B.canonZ0 hB` (`k₀ = kTw = 1`), and is
transported to `γ` at the end:

* `cK`, `w0`, **`wCut`**: the concrete chart `CellInputP.ofK B′`, its piece class weights
  `classWeightsσs34P (SmoothInputP.frob _)` and their `classSat` cut at radius `R_cap + 1`
  (Theorem A's weights; capture from `cellRegionSP_capture`);
* **`liftBaseK_canon`**: `LiftBaseK B′ Q L` for any `SepLift` on the class-chart base
  `twistBase 1 (chartBase Q R_w R_S)` with `t = fixerShift`;
* **`CanonLift`**: what the lift side has to supply per class: radii in the separation window, a
  scalar-`K` lift of the cut region on the chart base, `0 < c` and the orbit volume of its tube;
* `canonPresentation`: the separated presentation of the cut class on that lift
  (`sepPresentation_ofK` + `SepPresentation.mulIndicator`);
* **`coverTheoremVolK_of_canonLifts`**, **`riemannZeta_ne_zero_three_quarters_of_canonLifts`** and
  the Dirichlet twin.
-/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal ProbabilityTheory Measure Matrix Matrix.Norms.L2Operator

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace Shape New.ShearHaar

variable {P : Parameters} {D : Data P} {v : NumberField.InfinitePlace D.E} {γ : D.shape.G₁}

local notation "Mϱ" => Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ

/-! ### The chart base at `k₀ = 1` -/

lemma skewM_unipotentH (q : D.shape.UnipotentParams) :
    skewM (unipotentH q) = skewOfReal q.2 := by
  unfold unipotentH
  rw [skewM_sub, skewM_of_skew (conjTranspose_skewOfReal _), skewM_of_herm, sub_zero]
  simp [conjTranspose_smul, conjTranspose_mul]

/-- On `twistBase 1 S` the inverse shift is `u(q)·embedH h` with `q ∈ S`. -/
lemma inv_fixerShift_of_twistBase_one {S : Set D.shape.UnipotentParams} {x : D.shape.FixerFactors}
    (hx : x ∈ twistBase (1 : D.shape.G₁) S) :
    ∃ q ∈ S, ∃ h : U (1 : Matrix D.shape.κ D.shape.κ ℂ),
      (D.shape.fixerShift x)⁻¹ = unipotentOf q * embedH h := by
  obtain ⟨q, hq, h, he⟩ := conj_inv_t_of_twistBase (1 : D.shape.G₁) hx
  exact ⟨q, hq, h, by simpa using he⟩

/-- **`LiftBaseK` at the canonical base** for a lift on the class-chart base with `t = fixerShift`:
`k₀′ = 1`, `base_sup` by definition, `baseQ_le`/`baseQC_le` from the chart-ball description of
the base (`fcY(u(q)h) = q.1·h`, `fcC(u(q)h) = H(q)`). -/
def liftBaseK_canon (B : SliceBase D γ) (hB : B.Z = realFrameGram γ) (Q : Mϱ) {Rw RS : ℝ}
    (Rw_le : Rw ≤ (NhatN D : ℝ) * (bR D + R1 D)) (RS_le : RS ≤ Rw * (bR D + R1 D))
    (Rw_ge : (D.shape.ϱ * Fintype.card D.shape.κ : ℝ) * (2 * bR D + 2 * R1 D) ≤ Rw)
    (one_le_RS : 1 ≤ RS) {Ω : Set D.shape.G₁}
    (L : SepLift D v (gramSection (gsMat B.Z)) Ω)
    (h𝔅 : L.𝔅 = twistBase (1 : D.shape.G₁) (chartBase (D := D) Q Rw RS))
    (ht : ∀ x, L.t x = D.shape.fixerShift x)
    (hA : L.A ⊆ {z | ∃ x ∈ L.𝔅, L.t x * z ∈ closure Ω}) :
    LiftBaseK (B.canonZ0 hB) Q L where
  Rw := Rw
  RS := RS
  Rw_le := Rw_le
  RS_le := RS_le
  Rw_ge := Rw_ge
  one_le_RS := one_le_RS
  k₀' := 1
  k₀'_mem := one_mem _
  base_sup := by rw [h𝔅]; rfl
  A_sub := hA
  baseQ_le x hx := by
    rw [h𝔅] at hx
    obtain ⟨q, hq, h, he⟩ := inv_fixerShift_of_twistBase_one hx
    rw [SliceBase.canonZ0_k₀, one_mul, inv_one, mul_one, ht, he]
    have e : fcY (unipotentOf q * embedH h) = q.1 * h.val.val := fcY_unip_embedH q h
    have hu : h.val.val * (h.val.val)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.1 (U_one_mem_unitaryGroup h)
    rw [e, ← Matrix.mul_assoc, frobSq_mul_unitary _ hu]
    exact hq.1
  baseQC_le x hx p := by
    rw [h𝔅] at hx
    obtain ⟨q, hq, h, he⟩ := inv_fixerShift_of_twistBase_one hx
    rw [SliceBase.canonZ0_k₀, one_mul, inv_one, mul_one, ht, he]
    have e : fcC (unipotentOf q * embedH h) = unipotentH q := fcC_unip_embedH q h
    rw [e, fixerChartShift, skewM_unipotentH]
    have h2 := hq.2 p
    rw [Matrix.mul_neg, Matrix.neg_mul, skewCoords_neg, Pi.neg_apply, abs_neg] at h2
    exact h2

/-! ### The classes at the canonical base -/

/-- The concrete chart at the canonical base. -/
abbrev cK (hD : D.profile = .strip34) (B : SliceBase D γ) (hB : B.Z = realFrameGram γ) :
    CellInputP (sliceShearK (B.canonZ0 hB) (one_le_ρ D) le_rfl) :=
  CellInputP.ofK (B.canonZ0 hB) (one_le_ρ D) le_rfl (one_le_varrho D hD)

/-- The piece class weights at the canonical base. -/
abbrev w0 (hD : D.profile = .strip34) (B : SliceBase D γ) (hB : B.Z = realFrameGram γ) :
    ClassWeights D (gramSection (gsMat B.Z)) (ρ D) ((4 * Real.exp 1) ^ mhat D) :=
  classWeightsσs34P (SmoothInputP.frob (cK hD B hB)) hD

/-- The class saturation set of class `k` (Theorem A, radius `R_cap + 1`, frame `k₀ = 1`). -/
abbrev satK (hD : D.profile = .strip34) (B : SliceBase D γ) (hB : B.Z = realFrameGram γ)
    (k : CellClassIdxP (cK hD B hB)) : Set D.shape.G₁ :=
  classSat (gramSection (gsMat B.Z)) (ρ D) 1 ((cK hD B hB).Qgl k.1)
    (skewOf (ofInt (k.2 : CellIdx D → ℤ))) (Rcap D + 1)

/-- **Theorem A's weights at the canonical base**: the piece classes cut by `classSat`. -/
def wCut (hD : D.profile = .strip34) (B : SliceBase D γ) (hB : B.Z = realFrameGram γ) :
    ClassWeights D (gramSection (gsMat B.Z)) (ρ D) ((4 * Real.exp 1) ^ mhat D) :=
  (w0 hD B hB).cutClassSat 1 (fun k : CellClassIdxP (cK hD B hB) ↦ (cK hD B hB).Qgl k.1)
    (fun k : CellClassIdxP (cK hD B hB) ↦ skewOf (ofInt (k.2 : CellIdx D → ℤ)))
    (Rcap_nonneg (D := D)) (lt_add_one _)
    (fun k z hz ↦ by
      have h := cellRegionSP_capture (cK hD B hB) (fun _ ↦ rfl) k ((w0 hD B hB).supp k z hz)
      rwa [SliceBase.canonZ0_k₀] at h)

lemma wCut_region (hD : D.profile = .strip34) (B : SliceBase D γ) (hB : B.Z = realFrameGram γ)
    (k : CellClassIdxP (cK hD B hB)) :
    (wCut hD B hB).region k = cellRegionSP (cK hD B hB) k ∩ satK hD B hB k := rfl

/-- Covariance of the cut (Theorem A.2): at `f·z`, `f ∈ Fix`, the cut factor is `1_{Sat_k}(z)`. -/
lemma wCut_χ_fixer_mul (hD : D.profile = .strip34) (B : SliceBase D γ)
    (hB : B.Z = realFrameGram γ) (k : CellClassIdxP (cK hD B hB)) {f z : D.shape.G₁}
    (hf : f ∈ besselFixer) :
    (wCut hD B hB).χ k (f * z) =
      (satK hD B hB k).indicator (fun _ ↦ (1 : ℂ)) z * (w0 hD B hB).χ k (f * z) := by
  unfold wCut ClassWeights.cutClassSat
  exact ClassWeights.cutBy_χ_fixer_mul (w0 hD B hB)
    (fun k : CellClassIdxP (cK hD B hB) ↦ satK hD B hB k) _ _ k
    (fun f z hf ↦ classSat_fixer_mul _ _ _ _ _ _ hf) hf

/-- **The lift side's per-class output at the canonical base**: radii in the separation window, a
scalar-`K` lift of the cut class region on the class-chart base (`t = fixerShift`), `0 < c` and
the fixer-orbit volume of its tube. -/
structure CanonLift (hD : D.profile = .strip34) (v : NumberField.InfinitePlace D.E)
    (B : SliceBase D γ) (hB : B.Z = realFrameGram γ) (k : CellClassIdxP (cK hD B hB)) where
  Rw : ℝ
  RS : ℝ
  Rw_le : Rw ≤ (NhatN D : ℝ) * (bR D + R1 D)
  RS_le : RS ≤ Rw * (bR D + R1 D)
  Rw_ge : (D.shape.ϱ * Fintype.card D.shape.κ : ℝ) * (2 * bR D + 2 * R1 D) ≤ Rw
  one_le_RS : 1 ≤ RS
  L : ClassLiftK D v (gramSection (gsMat B.Z)) ((wCut hD B hB).region k)
  h𝔅 : L.𝔅 = twistBase (1 : D.shape.G₁)
    (chartBase (D := D) ((cK hD B hB).Q k.1.1 k.1.2) Rw RS)
  ht : ∀ x, L.t x = D.shape.fixerShift x
  hc : 0 < L.c
  orbit_vol : ∀ y ∈ L.A, D.shape.fixerMeasure L.c L.𝔅 ≤
    fixerConst D.shape L.c * fixerHaar D.shape {s | s * y ∈ L.A}

variable {hD : D.profile = .strip34} {B : SliceBase D γ} {hB : B.Z = realFrameGram γ}
  {k : CellClassIdxP (cK hD B hB)}

/-- The separation data of a canonical lift. -/
def CanonLift.sepLift (I : CanonLift hD v B hB k) :
    SepLift D v (gramSection (gsMat B.Z)) Set.univ :=
  I.L.toSepLift I.hc I.orbit_vol

/-- Its `LiftBaseK` at the class chart. -/
def CanonLift.liftBaseK (I : CanonLift hD v B hB k) :
    LiftBaseK (B.canonZ0 hB) ((cK hD B hB).Q k.1.1 k.1.2) I.sepLift :=
  liftBaseK_canon B hB _ I.Rw_le I.RS_le I.Rw_ge I.one_le_RS I.sepLift I.h𝔅 I.ht (by
    intro z _
    have hne : I.L.𝔅.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      exact I.L.𝔅_ne_zero (by rw [h, measure_empty])
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx, by rw [closure_univ]; exact Set.mem_univ _⟩)

/-- **The separated presentation of the cut class on a canonical lift** at cost `≤ SepBound`. -/
def CanonLift.presentation (I : CanonLift hD v B hB k) :
    SepPresentation ((D.shape.fixerMeasure I.L.c)[|I.L.𝔅])
      (tubeMeas (D.filling.besselSystem v) I.L.A 1)
      (fun x z ↦ (wCut hD B hB).χ k (I.L.t x * z)) I.L.A
      (ENNReal.ofReal (SepBound D (gramSection (gsMat B.Z)))) :=
  have e : (fun (x : D.shape.FixerFactors) (z : D.shape.G₁) ↦
      (satK hD B hB k).indicator (fun _ ↦ (1 : ℂ)) z * (w0 hD B hB).χ k (I.L.t x * z)) =
      fun x z ↦ (wCut hD B hB).χ k (I.L.t x * z) := by
    funext x z
    exact (wCut_χ_fixer_mul hD B hB k (I.L.t_mem x)).symm
  e ▸ (sepPresentation_ofK hD (B.canonZ0 hB) k I.sepLift I.liftBaseK).mulIndicator
    (measurableSet_classSat _ _ _ _ _ _)

/-! ### The canonical lift from the split (`split86_canonZ0`) -/

/-- The class chart `Q_k` of class `k`. -/
abbrev qK (hD : D.profile = .strip34) (B : SliceBase D γ) (hB : B.Z = realFrameGram γ)
    (k : CellClassIdxP (cK hD B hB)) : Mϱ := (cK hD B hB).Q k.1.1 k.1.2

lemma isUnit_qK (hD : D.profile = .strip34) (B : SliceBase D γ) (hB : B.Z = realFrameGram γ)
    (k : CellClassIdxP (cK hD B hB)) : IsUnit (qK hD B hB k).det :=
  (cK hD B hB).isUnit_det_Q k.1

/-- The base of class `k`: `twistBase 1 (chartBase Q_k R_w R_S)` (written with `kTw = 1`). -/
abbrev baseK (hD : D.profile = .strip34) (B : SliceBase D γ) (hB : B.Z = realFrameGram γ)
    (k : CellClassIdxP (cK hD B hB)) (Rw RS : ℝ) : Set D.shape.FixerFactors :=
  twistBase (kTw (B.canonZ0 hB)) (chartBase (D := D) (qK hD B hB k) Rw RS)

/-- The net cell `j` of class `k` (Löwner net at `capExp86`, base `baseK`, `K = chartK`). -/
abbrev cellK (hD : D.profile = .strip34) (B : SliceBase D γ) (hB : B.Z = realFrameGram γ)
    (hent : ∀ a : Fin (D.shape.ϱ + 1), baseA B.Z a ≤ √(n D : ℝ) * ρ D ^ 2)
    (k : CellClassIdxP (cK hD B hB)) {Rw RS : ℝ} (hw : 0 < Rw) (hs : 0 < RS)
    (j : Fin (capNet86 (B.canonZ0 hB).one_le_T).card) : RotCellPre D.shape :=
  netCell' (B.canonZ0 hB) (canonZ0_hB B hB) (capNet86_net (B.canonZ0 hB).one_le_T)
    (capE86 (B.canonZ0 hB).one_le_T) (hent_canonZ0 B hB hent)
    (isCompact_chartBase (isUnit_qK hD B hB k) Rw RS)
    (volume_chartBase_ne_zero (qK hD B hB k) hw hs) (chartK (qK hD B hB k) Rw RS)
    (hKn_canonZ0_chart B hB (isUnit_qK hD B hB k) hw.le hs.le) j

/-- **The remaining named inputs of one class**: radii in the separation and
Theorem A windows, the routine numeric inputs of `split86_canonZ0`, and the tube mass. -/
structure SplitInputs (hD : D.profile = .strip34) (v : NumberField.InfinitePlace D.E)
    (B : SliceBase D γ) (hB : B.Z = realFrameGram γ)
    (hent : ∀ a : Fin (D.shape.ϱ + 1), baseA B.Z a ≤ √(n D : ℝ) * ρ D ^ 2)
    (k : CellClassIdxP (cK hD B hB)) where
  Rw : ℝ
  RS : ℝ
  hw : 0 < Rw
  hs : 0 < RS
  Rw_le : Rw ≤ (NhatN D : ℝ) * (bR D + R1 D)
  RS_le : RS ≤ Rw * (bR D + R1 D)
  Rw_ge : (D.shape.ϱ * Fintype.card D.shape.κ : ℝ) * (2 * bR D + 2 * R1 D) ≤ Rw
  one_le_RS : 1 ≤ RS
  hRw : (Rw + 2 * Rcap D + 2) ^ 2 ≤ ρ D ^ 10
  hRS : 2 * D.shape.ϱ * RS ≤ Rw ^ 2
  hK : chartK (qK hD B hB k) Rw RS ≤ T D (gramSection (gsMat B.Z)) ^ 9 * ρ D ^ (4 * n D)
  RΩ : ℝ
  hΩ : ∀ z ∈ (wCut hD B hB).region k,
    ‖((z : D.shape.G₁) : Matrix D.shape.BesselIndex D.shape.BesselIndex ℂ)‖ ≤ RΩ
  one_le_RA : 1 ≤ 5 * (chartK (qK hD B hB k) Rw RS * RΩ)
  RA_le : 5 * (chartK (qK hD B hB k) Rw RS * RΩ) ≤ T D (gramSection (gsMat B.Z)) ^ 9
  hZ : ∀ j, ‖(cellK hD B hB hent k hw hs j).Z‖ ≤
    2 * (T D (gramSection (gsMat B.Z)) * ρ D ^ (4 * n D))
  eT : ℕ
  eρ : ℕ
  heT : 2 * n D * eT ≤ 1000 * n D
  heρ : 2 * n D * eρ ≤ 200 * n D ^ 2
  hdet : ∀ j, (1 + netQ (capE86 (B.canonZ0 hB).one_le_T) j).det.re ≤
    T D (gramSection (gsMat B.Z)) ^ eT * ρ D ^ eρ
  /-- **(MB)**: the tube mass of the class. -/
  tubeMass_le : ∀ j, (D.shape.fixerMeasure (netC (B.canonZ0 hB)) (baseK hD B hB k Rw RS))⁻¹ *
    (cellK hD B hB hent k hw hs j).toRotCell.𝔳 *
      tubeMeas (D.filling.besselSystem v)
        (tubeCap D.shape.fixerShift (baseK hD B hB k Rw RS) ((wCut hD B hB).region k)) 1 .univ ≤
      ENNReal.ofReal (TubeMassBound D v (gramSection (gsMat B.Z)))

/-- The split lift of class `k` from its inputs. -/
def SplitInputs.lift {hent : ∀ a : Fin (D.shape.ϱ + 1), baseA B.Z a ≤ √(n D : ℝ) * ρ D ^ 2}
    (I : SplitInputs hD v B hB hent k) :
    ClassLiftK D v (gramSection (gsMat B.Z)) ((wCut hD B hB).region k) :=
  split86_canonZ0 B hB (isUnit_qK hD B hB k) I.hw I.hs I.hK I.hΩ I.one_le_RA I.RA_le
    (fun x hx z hz ↦ by
      have h := hΩdet_canonZ0_cell B hB (cK hD B hB) (fun _ ↦ rfl) k I.hw.le I.hRw I.hRS
        (Ω := (wCut hD B hB).region k) (by rw [wCut_region]) x hx z hz
      rwa [kTw_canonZ0, inv_one, one_mul] at h)
    (fun x _ z hz ↦ by
      have hz' : z ∈ frameBox (ρ D) := by rw [wCut_region] at hz; exact hz.2.1
      simpa only [frameBox, Set.mem_setOf_eq, frameVector_mul_of_mem_besselFixer
        (inv_mem (fixerShift_mem_besselFixer x))] using hz')
    hent I.hZ I.heT I.heρ I.hdet I.tubeMass_le

/-- **The canonical lift of class `k` from the split inputs**: `0 < c` (open cell), the base and
shift by definition, the orbit volume from `orbit_vol_tubeCap`. -/
def SplitInputs.toCanonLift {hent : ∀ a : Fin (D.shape.ϱ + 1), baseA B.Z a ≤ √(n D : ℝ) * ρ D ^ 2}
    (I : SplitInputs hD v B hB hent k) : CanonLift hD v B hB k where
  Rw := I.Rw
  RS := I.RS
  Rw_le := I.Rw_le
  RS_le := I.RS_le
  Rw_ge := I.Rw_ge
  one_le_RS := I.one_le_RS
  L := I.lift
  h𝔅 := by
    show twistBase (kTw (B.canonZ0 hB)) _ = _
    rw [kTw_canonZ0]
  ht _ := rfl
  hc := half_pos (mem_openCell_iff.1 (gsMat_mem_openCell_of (B.canonZ0 hB).hZ))
  orbit_vol := by
    have h := orbit_vol_tubeCap (D := D) (netC (B.canonZ0 hB))
      (isCompact_chartBase (isUnit_qK hD B hB k) I.Rw I.RS) ((wCut hD B hB).region k)
    rw [← kTw_canonZ0 B hB] at h
    exact h

/-! ### The cover theorem and the 3/4 theorems -/

end New.Strip34.Cover
