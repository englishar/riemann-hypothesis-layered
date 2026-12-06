module

public import Strip.New.Strip.SchurIso

set_option autoImplicit false

/-!
# Proposition 3.6: the split from the isotypic core

* `New.tphi φ G`: `T_φ G (γ) = ∫ φ(y) G(γ y) dy`; `T_φ = ⋆ (φ ∘ inv)`.
* **Lemma 3.2, second half** (`New.IsoSpan.tphi`): `T_φ IsoSpan(l) ⊆ IsoSpan(l)`.
* `IsoSpan(l)` is a subspace (`New.IsoSpan.add`, `.smul`, `.zero`), and
  `span (⋃_{l ∈ Λs} IsoSpan(l))` is `∑_{l ∈ Λs} IsoSpan(l)` (`New.exists_parts_of_mem_isoSpanSum`).
* **`New.IsotypicCore rep Λs`**, the genuinely spectral input (+ SC and S3, on the
  generating sets only): (S2) every `G ∈ IsoSpan(l)` has `SchurLe G (‖G‖² / d(l))`; (S3) `IsoSpan(l)`
  and `IsoSpan(l')` are orthogonal for `l ≠ l'` in `Λs`.
* **Proposition 3.6** (`New.spectralSplitOn_specQ`): `IsotypicCore` and an `L²`-remainder constant
  `N` at radius `R` (Definition 3.3) give `SpectralSplitOn rep Λs (specQ rep Λs) N R`.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 1000000

namespace New

open MeasureTheory Filter Topology Matrix Set
open scoped InnerProductSpace ENNReal

variable {𝔰 : Shape} {I : Type} [Fintype I] [DecidableEq I] {ε : 𝔰.BesselIndex → ℤˣ}
  [DiscreteSeries.UnitarySignFrame 𝔰 ε] {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ}

/-! ### `IsoSpan(l)` is a subspace -/

lemma convolve_const_mul_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : 𝔰.G₁ → E) (x : 𝔰.G₁ → ℂ) (c : ℂ) :
    convolve F (fun a ↦ c * x a) = fun y ↦ c • convolve F x y := by
  funext y
  unfold convolve
  simp_rw [mul_smul]
  exact integral_smul c _

lemma IsoSpan.zero (l : HCParam ε) : (fun _ ↦ 0 : 𝔰.G₁ → EuclideanSpace ℂ I) ∈ IsoSpan rep l :=
  ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by funext y; exact (Finset.sum_of_isEmpty _).symm⟩

lemma IsoSpan.add {l : HCParam ε} {W W' : 𝔰.G₁ → EuclideanSpace ℂ I} (hW : W ∈ IsoSpan rep l)
    (hW' : W' ∈ IsoSpan rep l) : (fun y ↦ W y + W' y) ∈ IsoSpan rep l := by
  obtain ⟨m, F, x, hF, hx, rfl⟩ := hW
  obtain ⟨m', F', x', hF', hx', rfl⟩ := hW'
  refine ⟨m + m', Fin.append F F', Fin.append x x', fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i <;> simp [hF, hF']
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i <;> simp [hx, hx']
  · funext y
    rw [Fin.sum_univ_add]
    simp

lemma IsoSpan.smul {l : HCParam ε} {W : 𝔰.G₁ → EuclideanSpace ℂ I} (hW : W ∈ IsoSpan rep l)
    (c : ℂ) : (fun y ↦ c • W y) ∈ IsoSpan rep l := by
  obtain ⟨m, F, x, hF, hx, rfl⟩ := hW
  refine ⟨m, F, fun i a ↦ c * x i a, hF, fun i ↦ ⟨(hx i).1.const_mul c, ?_⟩, ?_⟩
  · rw [convolve_const_mul_right, (hx i).2]; rfl
  · funext y
    simp [convolve_const_mul_right, Finset.smul_sum]

lemma toH_zero_fun : toH (fun _ ↦ 0 : 𝔰.G₁ → EuclideanSpace ℂ I) = 0 := by
  have h0 : MemLp (0 : 𝔰.G₁ → EuclideanSpace ℂ I) 2 besselQuotMeasure := by simp [MemLp]
  rw [show (fun _ : 𝔰.G₁ ↦ (0 : EuclideanSpace ℂ I)) = 0 from rfl, toH_eq h0]
  exact MemLp.toLp_zero _

/-- Every element of `span (⋃_{l ∈ Λs} IsoSpan(l))` is `∑_{l ∈ Λs} G_l` with `G_l ∈ IsoSpan(l)`. -/
lemma exists_parts_of_mem_isoSpanSum {Λs : Finset (HCParam ε)} {s : BesselL2 𝔰 I}
    (hs : s ∈ isoSpanSum rep Λs) :
    ∃ Gl : HCParam ε → 𝔰.G₁ → EuclideanSpace ℂ I, (∀ l ∈ Λs, Gl l ∈ IsoSpan rep l) ∧
      s = ∑ l ∈ Λs, toH (Gl l) := by
  classical
  induction hs using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨l₀, hl₀, W, hW, rfl⟩ := Set.mem_iUnion₂.1 ht
    refine ⟨fun l ↦ if l = l₀ then W else fun _ ↦ 0, fun l _ ↦ ?_, ?_⟩
    · by_cases h : l = l₀
      · subst h; simpa using hW
      · simpa [h] using IsoSpan.zero (rep := rep) l
    · rw [Finset.sum_eq_single l₀ (fun l _ h ↦ by simp [h, toH_zero_fun]) (fun h ↦ (h hl₀).elim)]
      simp
  | zero => exact ⟨fun _ _ ↦ 0, fun l _ ↦ IsoSpan.zero l, by simp [toH_zero_fun]⟩
  | add x z _ _ ihx ihz =>
    obtain ⟨Gx, hGx, rfl⟩ := ihx
    obtain ⟨Gz, hGz, rfl⟩ := ihz
    refine ⟨fun l y ↦ Gx l y + Gz l y, fun l hl ↦ IsoSpan.add (hGx l hl) (hGz l hl), ?_⟩
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [toH_add (IsoSpan.memLp (hGx l hl)) (IsoSpan.memLp (hGz l hl))]
  | smul c x _ ihx =>
    obtain ⟨Gx, hGx, rfl⟩ := ihx
    refine ⟨fun l y ↦ c • Gx l y, fun l hl ↦ IsoSpan.smul (hGx l hl) c, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [toH_smul (IsoSpan.memLp (hGx l hl))]

/-! ### `T_φ` and Lemma 3.2, second half -/

/-- `T_φ G (γ) = ∫ φ(y) G(γ y) dy`. -/
def tphi (φ : 𝔰.G₁ → ℂ) (G : 𝔰.G₁ → EuclideanSpace ℂ I) : 𝔰.G₁ → EuclideanSpace ℂ I :=
  fun γ ↦ ∫ y, φ y • G (γ * y)

lemma tphi_eq_convolve (φ : 𝔰.G₁ → ℂ) (G : 𝔰.G₁ → EuclideanSpace ℂ I) :
    tphi φ G = convolve G (fun a ↦ φ a⁻¹) := by
  funext γ; simp [tphi, convolve]

lemma tphi_add {φ : 𝔰.G₁ → ℂ} (hφ : Integrable φ) {G G' : 𝔰.G₁ → EuclideanSpace ℂ I}
    (hG : IsBoundedMeasurable G) (hG' : IsBoundedMeasurable G') :
    tphi φ (fun y ↦ G y + G' y) = fun γ ↦ tphi φ G γ + tphi φ G' γ := by
  funext γ
  simp only [tphi, smul_add]
  exact integral_add (hG.integrable_smul hφ γ) (hG'.integrable_smul hφ γ)

lemma tphi_finsetSum {ι : Type*} (s : Finset ι) {φ : 𝔰.G₁ → ℂ} (hφ : Integrable φ)
    {G : ι → 𝔰.G₁ → EuclideanSpace ℂ I} (hG : ∀ i ∈ s, IsBoundedMeasurable (G i)) :
    tphi φ (fun y ↦ ∑ i ∈ s, G i y) = fun γ ↦ ∑ i ∈ s, tphi φ (G i) γ := by
  funext γ
  simp only [tphi, Finset.smul_sum]
  exact integral_finsetSum s fun i hi ↦ (hG i hi).integrable_smul hφ γ

/-- **Lemma 3.2, second half**: `T_φ` maps `IsoSpan(l)` into itself
(`T_φ (F ⋆ x) = F ⋆ (x ⋆ φ̌)`, associativity of convolution). -/
lemma IsoSpan.tphi {l : HCParam ε} {A : ℕ} (h_gap : l.HasLargeGap A) {φ : 𝔰.G₁ → ℂ}
    (hφ : Integrable φ) {W : 𝔰.G₁ → EuclideanSpace ℂ I} (hW : W ∈ IsoSpan rep l) :
    tphi φ W ∈ IsoSpan rep l := by
  obtain ⟨m, F, x, hF, hx, rfl⟩ := hW
  have hz : Integrable (fun a : 𝔰.G₁ ↦ φ a⁻¹) := hφ.comp_inv
  have hidem : IsBoundedMeasurable (dsIdem (𝔰 := 𝔰) l) :=
    isBoundedMeasurable_formalDegree_mul_dsCoeffInFrame h_gap
  refine ⟨m, F, fun i ↦ convolve (x i) (fun a ↦ φ a⁻¹), hF, fun i ↦
    ⟨integrable_convolve (hx i).1 hz, ?_⟩, ?_⟩
  · rw [← hidem.convolve_assoc (hx i).1 hz, (hx i).2]
  · rw [tphi_finsetSum _ hφ fun i _ ↦ ((hF i).1.convolve_of_integrable (hx i).1).toIsBoundedMeasurable]
    funext γ
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [tphi_eq_convolve, (hF i).1.toIsBoundedMeasurable.convolve_assoc (hx i).1 hz]

/-! ### Pythagoras for finite orthogonal families -/

lemma norm_sum_sq_of_orthogonal {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [DecidableEq ι] (s : Finset ι) (v : ι → E)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i, v j⟫_ℂ = 0) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih fun i hi j hj hij ↦
      h i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij]
    have h0 : ⟪v a, ∑ i ∈ s, v i⟫_ℂ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun i hi ↦ h a (Finset.mem_insert_self _ _) i
        (Finset.mem_insert_of_mem hi) (fun hai ↦ ha (hai ▸ hi))
    rw [@norm_add_sq ℂ, h0]
    simp

/-! ### The isotypic core and Proposition 3.6 -/

/-- **The isotypic core**, on the generating sets `IsoSpan(l)` only:
(S2) every `G ∈ IsoSpan(l)`, `l ∈ Λs`, has `SchurLe G (‖G‖² / d(l))`;
(S3) `IsoSpan(l) ⊥ IsoSpan(l')` in `L²(ν)` for `l ≠ l'` in `Λs`.
On paper both are consequences of Theorem OS / KZ-G / KZ-B. -/
structure IsotypicCore (rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ)
    (Λs : Finset (HCParam ε)) : Prop where
  s2 : ∀ l ∈ Λs, ∀ G ∈ IsoSpan rep l, SchurLe G (ENNReal.ofReal (‖toH G‖ ^ 2 / l.formalDegree))
  s3 : ∀ l ∈ Λs, ∀ l' ∈ Λs, l ≠ l' → ∀ G ∈ IsoSpan rep l, ∀ G' ∈ IsoSpan rep l',
    ⟪toH G, toH G'⟫_ℂ = 0

/-- **Definition 3.3**: `N` is an `L²`-remainder constant at radius `R` on `ℋ`. -/
def IsRemainderConst (rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ) (N R : ℝ) : Prop :=
  ∀ F : 𝔰.G₁ → EuclideanSpace ℂ I, IsBesselL2 rep F →
    SchurLeOn R F (ENNReal.ofReal (N * ‖toH F‖ ^ 2))

/-- Lemma 3.4 (1): `volConst 𝔰 R` is a remainder constant (for `r ≥ 55`). -/
theorem isRemainderConst_volConst (hr : 55 ≤ 𝔰.r) (R : ℝ) :
    IsRemainderConst rep (volConst 𝔰 R) R :=
  fun _ hF ↦ hF.schurLeOn_vol hr R

/-- From an `L²` Schur bound with finite right side: `T_φ W ∈ ℋ` and `‖T_φ W‖² ≤ max X 0 · ‖φ‖₂²`. -/
lemma tphi_bound {φ : 𝔰.G₁ → ℂ} (hφ : Integrable φ) {Φr : ℝ} (hΦr : 0 ≤ Φr)
    (hΦ : ∫⁻ y, ‖φ y‖ₑ ^ 2 = ENNReal.ofReal Φr) {W : 𝔰.G₁ → EuclideanSpace ℂ I}
    (hW : IsBesselFunction rep W) {X : ℝ}
    (h : ∫⁻ γ, ‖tphi φ W γ‖ₑ ^ 2 ∂besselQuotMeasure ≤ ENNReal.ofReal X * ∫⁻ y, ‖φ y‖ₑ ^ 2) :
    IsBesselL2 rep (tphi φ W) ∧ ‖toH (tphi φ W)‖ ^ 2 ≤ max X 0 * Φr := by
  have hb : IsBesselFunction rep (tphi φ W) := by
    rw [tphi_eq_convolve]; exact hW.convolve_of_integrable hφ.comp_inv
  have h' : ∫⁻ γ, ‖tphi φ W γ‖ₑ ^ 2 ∂besselQuotMeasure ≤ ENNReal.ofReal (max X 0 * Φr) := by
    refine h.trans ?_
    rw [hΦ, ENNReal.ofReal_mul (le_max_right _ _)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl
  have hL2 : IsBesselL2 rep (tphi φ W) := ⟨hb, ne_top_of_le_ne_top ENNReal.ofReal_ne_top h'⟩
  refine ⟨hL2, ?_⟩
  rw [← ofReal_norm_toH_sq hL2.memLp] at h'
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h'

lemma specQ_empty : specQ rep (∅ : Finset (HCParam ε)) = ContinuousLinearMap.id ℂ _ := by
  have h : isoHSum rep (∅ : Finset (HCParam ε)) = ⊥ := by
    simp [isoHSum, isoSpanSum]
  ext1 v
  rw [ContinuousLinearMap.id_apply]
  unfold specQ
  rw [Submodule.starProjection_eq_self_iff]
  refine (Submodule.mem_orthogonal _ _).2 fun u hu ↦ ?_
  rw [h, Submodule.mem_bot] at hu
  simp [hu]

/-- **Proposition 3.6** (`DiscreteSplit.schurLeOn`): the isotypic core and a remainder constant `N`
at radius `R` give the split for the concrete `Q = specQ`. -/
theorem spectralSplitOn_specQ {Λs : Finset (HCParam ε)}
    (h_gap : ∀ l ∈ Λs, ∃ A : ℕ, l.HasLargeGap A) (hcore : IsotypicCore rep Λs) {N R : ℝ}
    (hN : IsRemainderConst rep N R) : SpectralSplitOn rep Λs (specQ rep Λs) N R := by
  classical
  intro c hc hcl F hF φ hφ hsupp
  set K := isoHSum rep Λs
  set M : ℝ := √(c * ‖toH F‖ ^ 2) + √(N * ‖specQ rep Λs (toH F)‖ ^ 2) with hMdef
  set Φ : ℝ≥0∞ := ∫⁻ y, ‖φ y‖ₑ ^ 2 with hΦdef
  change ∫⁻ γ, ‖tphi φ F γ‖ₑ ^ 2 ∂besselQuotMeasure ≤ ENNReal.ofReal (M ^ 2) * Φ
  have hM0 : 0 ≤ M := by positivity
  rcases eq_top_or_lt_top Φ with hΦtop | hΦfin
  · -- `‖φ‖₂ = ∞`
    rcases (sq_nonneg M).eq_or_lt with hM | hM
    · have hM' : M = 0 := by nlinarith
      rw [hMdef] at hM'
      have h1 : √(c * ‖toH F‖ ^ 2) = 0 := by
        have := Real.sqrt_nonneg (N * ‖specQ rep Λs (toH F)‖ ^ 2)
        have := Real.sqrt_nonneg (c * ‖toH F‖ ^ 2); linarith
      have h2 : √(N * ‖specQ rep Λs (toH F)‖ ^ 2) = 0 := by
        have := Real.sqrt_nonneg (N * ‖specQ rep Λs (toH F)‖ ^ 2)
        have := Real.sqrt_nonneg (c * ‖toH F‖ ^ 2); linarith
      rw [Real.sqrt_eq_zero'] at h1 h2
      rcases (norm_nonneg (toH F)).eq_or_lt with hF0 | hF0
      · refine (hF.bessel.schurLeOn_volume R φ hφ hsupp).trans (le_of_eq ?_)
        rw [← ofReal_norm_toH_sq hF.memLp, ← hF0]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ENNReal.ofReal_zero,
          mul_zero, zero_mul]
        rw [← hM, ENNReal.ofReal_zero, zero_mul]
      · have hc0 : c = 0 := by
          by_contra hne
          have : 0 < c * ‖toH F‖ ^ 2 := mul_pos (lt_of_le_of_ne hc (Ne.symm hne)) (by positivity)
          linarith
        have hΛ : Λs = ∅ := Finset.eq_empty_of_forall_notMem fun l hl ↦ by
          have := hcl l hl; rw [hc0, zero_mul] at this; linarith
        subst hΛ
        rw [specQ_empty] at h2
        refine (hN F hF φ hφ hsupp).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_of_nonpos (by simpa using h2), ← hM, ENNReal.ofReal_zero]
    · rw [hΦtop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hM).ne']; exact le_top
  -- `‖φ‖₂ < ∞`
  set Φr := Φ.toReal
  have hΦr : 0 ≤ Φr := ENNReal.toReal_nonneg
  have hΦ : Φ = ENNReal.ofReal Φr := (ENNReal.ofReal_toReal hΦfin.ne).symm
  have hdeg : ∀ l ∈ Λs, 0 < l.formalDegree := fun l hl ↦ by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos hc (not_lt.1 h)
    linarith [hcl l hl]
  -- the norm of `T_φ` on elements of `ℋ`
  have hrem : ∀ H, IsBesselL2 rep H → IsBesselL2 rep (tphi φ H) ∧
      ‖toH (tphi φ H)‖ ≤ √(N * ‖toH H‖ ^ 2) * √Φr := by
    intro H hH
    obtain ⟨h1, h2⟩ := tphi_bound hφ hΦr hΦ hH.bessel (hN H hH φ hφ hsupp)
    refine ⟨h1, ?_⟩
    have hmax : √(max (N * ‖toH H‖ ^ 2) 0) = √(N * ‖toH H‖ ^ 2) := by
      rcases le_total 0 (N * ‖toH H‖ ^ 2) with h | h
      · rw [max_eq_left h]
      · rw [max_eq_right h, Real.sqrt_zero, Real.sqrt_eq_zero'.2 h]
    rw [← hmax, ← Real.sqrt_mul (le_max_right _ _), ← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt h2
  -- approximate `P (toH F)` from `∑ IsoSpan`
  set P := K.starProjection with hPdef
  have hPF : P (toH F) ∈ closure (isoSpanSum rep Λs : Set (BesselL2 𝔰 I)) := by
    rw [← Submodule.topologicalClosure_coe]; exact K.starProjection_apply_mem _
  obtain ⟨s, hsS, hs⟩ := mem_closure_iff_seq_limit.1 hPF
  have hQ : specQ rep Λs (toH F) = toH F - P (toH F) := by
    unfold specQ; rw [Submodule.starProjection_orthogonal']; rfl
  have hbound : ∀ n, ‖toH (tphi φ F)‖ ≤
      √Φr * (√c * ‖s n‖ + √(N * ‖toH F - s n‖ ^ 2)) := by
    intro n
    obtain ⟨Gl, hGl, hsn⟩ := exists_parts_of_mem_isoSpanSum (hsS n)
    have hGL2 : ∀ l ∈ Λs, IsBesselL2 rep (Gl l) := fun l hl ↦ IsoSpan.isBesselL2 (hGl l hl)
    set G : 𝔰.G₁ → EuclideanSpace ℂ I := fun y ↦ ∑ l ∈ Λs, Gl l y with hGdef
    have hGm : MemLp G 2 besselQuotMeasure := by
      simpa [hGdef, Finset.sum_fn] using memLp_finsetSum' Λs fun l hl ↦ (hGL2 l hl).memLp
    have hG : IsBesselL2 rep G := ⟨IsBesselFunction.finsetSum Λs fun l hl ↦ (hGL2 l hl).bessel,
      by rw [← ofReal_norm_toH_sq hGm]; exact ENNReal.ofReal_ne_top⟩
    have hGs : toH G = s n := by
      rw [hsn, hGdef, toH_finsetSum Λs fun l hl ↦ (hGL2 l hl).memLp]
    have hFG := hF.sub hG
    -- splitting `T_φ F`
    have e : tphi φ F = fun γ ↦ tphi φ G γ + tphi φ (fun y ↦ F y - G y) γ := by
      rw [← tphi_add hφ hG.bessel.toIsBoundedMeasurable hFG.bessel.toIsBoundedMeasurable]
      congr 1; funext y; abel
    obtain ⟨hTG, -⟩ := hrem G hG
    obtain ⟨hTFG, hTFGn⟩ := hrem _ hFG
    have htri : ‖toH (tphi φ F)‖ ≤ ‖toH (tphi φ G)‖ + ‖toH (tphi φ (fun y ↦ F y - G y))‖ := by
      rw [e, toH_add hTG.memLp hTFG.memLp]; exact norm_add_le _ _
    rw [toH_sub hF.memLp hG.memLp, hGs] at hTFGn
    -- the isotypic part
    have hparts : ∀ l ∈ Λs, IsBesselL2 rep (tphi φ (Gl l)) ∧
        ‖toH (tphi φ (Gl l))‖ ^ 2 ≤ c * ‖toH (Gl l)‖ ^ 2 * Φr := by
      intro l hl
      obtain ⟨h1, h2⟩ := tphi_bound hφ hΦr hΦ (hGL2 l hl).bessel
        (hcore.s2 l hl (Gl l) (hGl l hl) φ hφ)
      refine ⟨h1, h2.trans ?_⟩
      rw [max_eq_left (by have := hdeg l hl; positivity)]
      refine mul_le_mul_of_nonneg_right ?_ hΦr
      rw [div_le_iff₀ (hdeg l hl)]
      have := hcl l hl
      nlinarith [sq_nonneg ‖toH (Gl l)‖]
    have hTGsum : tphi φ G = fun γ ↦ ∑ l ∈ Λs, tphi φ (Gl l) γ :=
      tphi_finsetSum Λs hφ fun l hl ↦ (hGL2 l hl).bessel.toIsBoundedMeasurable
    have hTGn : ‖toH (tphi φ G)‖ ^ 2 ≤ c * ‖s n‖ ^ 2 * Φr := by
      rw [hTGsum, toH_finsetSum Λs fun l hl ↦ (hparts l hl).1.memLp,
        norm_sum_sq_of_orthogonal Λs _ fun l hl l' hl' hll' ↦ hcore.s3 l hl l' hl' hll' _
          (IsoSpan.tphi (h_gap l hl).choose_spec hφ (hGl l hl)) _
          (IsoSpan.tphi (h_gap l' hl').choose_spec hφ (hGl l' hl')),
        ← hGs, hGdef, toH_finsetSum Λs fun l hl ↦ (hGL2 l hl).memLp,
        norm_sum_sq_of_orthogonal Λs _ fun l hl l' hl' hll' ↦ hcore.s3 l hl l' hl' hll' _
          (hGl l hl) _ (hGl l' hl'), Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_le_sum fun l hl ↦ (hparts l hl).2
    have hTGn' : ‖toH (tphi φ G)‖ ≤ √Φr * (√c * ‖s n‖) := by
      rw [← Real.sqrt_sq (norm_nonneg (toH (tphi φ G))), ← Real.sqrt_sq (norm_nonneg (s n)),
        ← Real.sqrt_mul hc, ← Real.sqrt_mul hΦr]
      exact Real.sqrt_le_sqrt (by linarith)
    calc ‖toH (tphi φ F)‖ ≤ ‖toH (tphi φ G)‖ + ‖toH (tphi φ (fun y ↦ F y - G y))‖ := htri
      _ ≤ √Φr * (√c * ‖s n‖) + √(N * ‖toH F - s n‖ ^ 2) * √Φr := add_le_add hTGn' hTFGn
      _ = _ := by ring
  -- the limit
  have hlim : Tendsto (fun n ↦ √Φr * (√c * ‖s n‖ + √(N * ‖toH F - s n‖ ^ 2))) atTop
      (𝓝 (√Φr * (√c * ‖P (toH F)‖ + √(N * ‖toH F - P (toH F)‖ ^ 2)))) := by
    refine Tendsto.const_mul _ (Tendsto.add (hs.norm.const_mul _) ?_)
    exact (Real.continuous_sqrt.tendsto _).comp
      (((tendsto_const_nhds.sub hs).norm.pow 2).const_mul N)
  have hfin := ge_of_tendsto' hlim hbound
  rw [← hQ] at hfin
  have hPn : √c * ‖P (toH F)‖ ≤ √(c * ‖toH F‖ ^ 2) := by
    rw [Real.sqrt_mul hc, Real.sqrt_sq (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left (K.norm_starProjection_apply_le _) (Real.sqrt_nonneg _)
  have ha : ‖toH (tphi φ F)‖ ≤ √Φr * M := by
    refine hfin.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    rw [hMdef]; linarith
  obtain ⟨hTF, -⟩ := hrem F hF
  rw [← ofReal_norm_toH_sq hTF.memLp, hΦ, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := pow_le_pow_left₀ (norm_nonneg _) ha 2
  rw [mul_pow, Real.sq_sqrt hΦr] at h1
  linarith
end New
