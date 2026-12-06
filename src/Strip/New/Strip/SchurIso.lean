module

public import Strip.New.Strip.SchurSpectral

set_option autoImplicit false

/-!
# The isotypic spaces `𝓗(l)` and the remainder projection

* `New.isoH rep l`: `𝓗(l)`, the closure in `L²(ν)` of the classes of `IsoSpan(l)`;
* `New.isoHSum rep Λs`: the closure of `∑_{l ∈ Λs} 𝓗(l)`;
* `New.specQ rep Λs`: the orthogonal projection onto its orthogonal complement, `Q = 1 - P_{Λs}`.

`IsoSpan(l)` lies in `ℋ` (`New.IsoSpan.isBesselL2`) and is stable under right translation
(`New.IsoSpan.translate`, the first half of Lemma 3.2). `specQ` is an orthogonal projection that kills
`∑ IsoSpan(l)` (`New.specQ_isOrthProj`, `New.specQ_kills`).
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 1000000

namespace New.SchurInterp

open Filter Topology
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **A map that is unitary on a dense set commutes with the projection.** Let `S ⊆ D` be
submodules, `K = closure S`, and let `u` be additive and inner-product preserving on `D`, with
`u S ⊆ S`, and with a right inverse `v` on `S` that maps `S` into `S`. Then
`⟪u x, P_K (u y)⟫ = ⟪x, P_K y⟫` for `x, y ∈ D`. -/
theorem inner_starProjection_comm (S D : Submodule ℂ E) (hSD : S ≤ D) (u v : E → E)
    (hu_sub : ∀ x ∈ D, ∀ z ∈ D, u (x - z) = u x - u z)
    (hu_inner : ∀ x ∈ D, ∀ z ∈ D, ⟪u x, u z⟫_ℂ = ⟪x, z⟫_ℂ)
    (huS : ∀ s ∈ S, u s ∈ S) (hvS : ∀ s ∈ S, v s ∈ S) (huv : ∀ s ∈ S, u (v s) = s)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    ⟪u x, S.topologicalClosure.starProjection (u y)⟫_ℂ =
      ⟪x, S.topologicalClosure.starProjection y⟫_ℂ := by
  set K := S.topologicalClosure
  have hSK : S ≤ K := Submodule.le_topologicalClosure S
  have hPy : K.starProjection y ∈ closure (S : Set E) :=
    Submodule.topologicalClosure_coe S ▸ K.starProjection_apply_mem y
  obtain ⟨s, hsS, hs⟩ := mem_closure_iff_seq_limit.1 hPy
  have hdist : ∀ a ∈ D, ∀ b ∈ D, dist (u a) (u b) = dist a b := by
    intro a ha b hb
    rw [dist_eq_norm, dist_eq_norm, ← hu_sub a ha b hb]
    have h := hu_inner (a - b) (D.sub_mem ha hb) (a - b) (D.sub_mem ha hb)
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    have h2 : ‖u (a - b)‖ ^ 2 = ‖a - b‖ ^ 2 := by exact_mod_cast h
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2
  have hcs : CauchySeq fun n ↦ u (s n) := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hs.cauchySeq δ hδ
    exact ⟨N, fun m hm n hn ↦ by
      rw [hdist _ (hSD (hsS m)) _ (hSD (hsS n))]; exact hN m hm n hn⟩
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcs
  have hwK : w ∈ K := by
    have : w ∈ closure (S : Set E) :=
      mem_closure_of_tendsto hw (Eventually.of_forall fun n ↦ huS _ (hsS n))
    rwa [← Submodule.topologicalClosure_coe] at this
  -- `u y - w ⊥ K`
  have horth : ∀ k ∈ K, ⟪u y - w, k⟫_ℂ = 0 := by
    have hS : ∀ k ∈ S, ⟪u y - w, k⟫_ℂ = 0 := by
      intro k hk
      have h1 : Tendsto (fun n ↦ ⟪u y - u (s n), k⟫_ℂ) atTop (𝓝 ⟪u y - w, k⟫_ℂ) :=
        ((tendsto_const_nhds.sub hw).inner tendsto_const_nhds)
      have h2 : ∀ n, ⟪u y - u (s n), k⟫_ℂ = ⟪y - s n, v k⟫_ℂ := by
        intro n
        rw [← hu_sub y hy _ (hSD (hsS n))]
        conv_lhs => rw [← huv k hk]
        exact hu_inner _ (D.sub_mem hy (hSD (hsS n))) _ (hSD (hvS k hk))
      have h3 : Tendsto (fun n ↦ ⟪y - s n, v k⟫_ℂ) atTop (𝓝 ⟪y - K.starProjection y, v k⟫_ℂ) :=
        ((tendsto_const_nhds.sub hs).inner tendsto_const_nhds)
      simp_rw [h2] at h1
      rw [tendsto_nhds_unique h1 h3]
      exact K.starProjection_inner_eq_zero y (v k) (hSK (hvS k hk))
    intro k hk
    have hk' : k ∈ closure (S : Set E) := by rwa [← Submodule.topologicalClosure_coe]
    have hc : IsClosed {k : E | ⟪u y - w, k⟫_ℂ = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    exact closure_minimal (fun k hk ↦ hS k hk) hc hk'
  have hP : K.starProjection (u y) = w :=
    K.eq_starProjection_of_mem_of_inner_eq_zero hwK horth
  rw [hP]
  have h1 : Tendsto (fun n ↦ ⟪u x, u (s n)⟫_ℂ) atTop (𝓝 ⟪u x, w⟫_ℂ) :=
    tendsto_const_nhds.inner hw
  have h2 : Tendsto (fun n ↦ ⟪x, s n⟫_ℂ) atTop (𝓝 ⟪x, K.starProjection y⟫_ℂ) :=
    tendsto_const_nhds.inner hs
  simp_rw [hu_inner x hx _ (hSD (hsS _))] at h1
  exact tendsto_nhds_unique h1 h2

omit [CompleteSpace E] in
/-- A map that is additive and homogeneous on `D` and maps a generating set `T ⊆ D` into
`span T` maps `span T` into itself. -/
theorem map_span_le (T : Set E) (D : Submodule ℂ E) (hTD : T ⊆ D) (u : E → E)
    (hu_add : ∀ x ∈ D, ∀ z ∈ D, u (x + z) = u x + u z)
    (hu_smul : ∀ (c : ℂ), ∀ x ∈ D, u (c • x) = c • u x) (hu0 : u 0 = 0)
    (huT : ∀ t ∈ T, u t ∈ Submodule.span ℂ T) :
    ∀ s ∈ Submodule.span ℂ T, u s ∈ Submodule.span ℂ T := by
  have hD : Submodule.span ℂ T ≤ D := Submodule.span_le.2 hTD
  intro s hs
  induction hs using Submodule.span_induction with
  | mem t ht => exact huT t ht
  | zero => rw [hu0]; exact Submodule.zero_mem _
  | add x z hx hz ihx ihz => rw [hu_add x (hD hx) z (hD hz)]; exact Submodule.add_mem _ ihx ihz
  | smul c x hx ihx => rw [hu_smul c x (hD hx)]; exact Submodule.smul_mem _ c ihx

end New.SchurInterp

namespace New

open MeasureTheory Filter Topology Matrix Set
open scoped InnerProductSpace ENNReal

section

variable {𝔰 : Shape} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Right translation of a convolution: `(F ⋆ x)(g a) = (F ⋆ x(· a))(g)` (left invariance of the
Haar measure). -/
lemma convolve_mul_right (F : 𝔰.G₁ → E) (x : 𝔰.G₁ → ℂ) (g a : 𝔰.G₁) :
    convolve F x (g * a) = convolve F (fun c ↦ x (c * a)) g := by
  unfold convolve
  rw [← integral_mul_left_eq_self (fun b ↦ x b⁻¹ • F (g * a * b)) a⁻¹]
  refine integral_congr_ae (.of_forall fun c ↦ ?_)
  simp only [_root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]

end

variable {𝔰 : Shape} {I : Type} [Fintype I] [DecidableEq I] {ε : 𝔰.BesselIndex → ℤˣ}
  [DiscreteSeries.UnitarySignFrame 𝔰 ε] {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ}

/-- **Lemma 3.2, first half**: `IsoSpan(l)` is stable under right translation. -/
lemma IsoSpan.translate {l : HCParam ε} {W : 𝔰.G₁ → EuclideanSpace ℂ I} (hW : W ∈ IsoSpan rep l)
    (a : 𝔰.G₁) : (fun g ↦ W (g * a)) ∈ IsoSpan rep l := by
  obtain ⟨m, F, x, hF, hx, rfl⟩ := hW
  refine ⟨m, F, fun i c ↦ x i (c * a), hF, fun i ↦ ⟨(hx i).1.comp_mul_right a, ?_⟩, ?_⟩
  · funext d
    rw [← convolve_mul_right]
    exact congrFun (hx i).2 (d * a)
  · funext g
    simp only [convolve_mul_right]

/-- Elements of `IsoSpan(l)` are Bessel functions, integrable over `𝖴∖G₁`. -/
lemma IsoSpan.bessel_integrable {l : HCParam ε} {W : 𝔰.G₁ → EuclideanSpace ℂ I}
    (hW : W ∈ IsoSpan rep l) :
    IsBesselFunction rep W ∧ Integrable W besselQuotMeasure := by
  obtain ⟨m, F, x, hF, hx, rfl⟩ := hW
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin m)), IsBesselFunction rep (convolve (F i) (x i)) :=
    fun i _ ↦ (hF i).1.convolve_of_integrable (hx i).1
  refine ⟨IsBesselFunction.finsetSum _ h1, ?_⟩
  refine integrable_finsetSum _ fun i _ ↦ ?_
  exact (hF i).1.integrable_convolve_orbit rfl (by simp) (hF i).1.map_unipotent_mul (hF i).2.1
    (hx i).1

lemma IsoSpan.memLp {l : HCParam ε} {W : 𝔰.G₁ → EuclideanSpace ℂ I} (hW : W ∈ IsoSpan rep l) :
    MemLp W 2 besselQuotMeasure :=
  (IsoSpan.bessel_integrable hW).1.1.memLp_two (IsoSpan.bessel_integrable hW).2

lemma IsoSpan.isBesselL2 {l : HCParam ε} {W : 𝔰.G₁ → EuclideanSpace ℂ I}
    (hW : W ∈ IsoSpan rep l) : IsBesselL2 rep W :=
  ⟨(IsoSpan.bessel_integrable hW).1, by
    have := IsoSpan.memLp hW
    rw [← ofReal_norm_toH_sq this]; exact ENNReal.ofReal_ne_top⟩

/-! ### The Hilbert spaces -/

/-- The classes of `IsoSpan(l)` in `L²(ν)`. -/
def isoSet (rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ) (l : HCParam ε) :
    Set (BesselL2 𝔰 I) :=
  toH '' IsoSpan rep l

/-- **`𝓗(l)`**: the closure in `L²(ν)` of the span of `IsoSpan(l)`. -/
def isoH (rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ) (l : HCParam ε) :
    Submodule ℂ (BesselL2 𝔰 I) :=
  (Submodule.span ℂ (isoSet rep l)).topologicalClosure

/-- The span of `⋃_{l ∈ Λs} IsoSpan(l)`. -/
def isoSpanSum (rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ) (Λs : Finset (HCParam ε)) :
    Submodule ℂ (BesselL2 𝔰 I) :=
  Submodule.span ℂ (⋃ l ∈ Λs, isoSet rep l)

/-- **`H_{Λs}`**: the closure of `∑_{l ∈ Λs} IsoSpan(l)`, i.e. of `∑_{l ∈ Λs} 𝓗(l)`. -/
def isoHSum (rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ) (Λs : Finset (HCParam ε)) :
    Submodule ℂ (BesselL2 𝔰 I) :=
  (isoSpanSum rep Λs).topologicalClosure

instance (Λs : Finset (HCParam ε)) : CompleteSpace (isoHSum rep Λs) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- **The remainder projection** `Q_{Λs} = 1 - P_{Λs}`: the orthogonal projection onto `H_{Λs}ᗮ`. -/
def specQ (rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ) (Λs : Finset (HCParam ε)) :
    BesselL2 𝔰 I →L[ℂ] BesselL2 𝔰 I :=
  (isoHSum rep Λs)ᗮ.starProjection

lemma specQ_isOrthProj (Λs : Finset (HCParam ε)) : SchurInterp.IsOrthProj (specQ rep Λs) :=
  ⟨fun x y ↦ Submodule.inner_starProjection_left_eq_right _ x y,
    fun x ↦ congrFun (congrArg DFunLike.coe (Submodule.isIdempotentElem_starProjection
      (K := (isoHSum rep Λs)ᗮ)).eq) x⟩

lemma isoH_le_isoHSum {Λs : Finset (HCParam ε)} {l : HCParam ε} (hl : l ∈ Λs) :
    isoH rep l ≤ isoHSum rep Λs :=
  Submodule.topologicalClosure_mono (Submodule.span_mono (Set.subset_biUnion_of_mem
    (u := fun l ↦ isoSet rep l) hl))

lemma toH_mem_isoH {l : HCParam ε} {W : 𝔰.G₁ → EuclideanSpace ℂ I} (hW : W ∈ IsoSpan rep l) :
    toH W ∈ isoH rep l :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨W, hW, rfl⟩)

lemma specQ_eq_zero_of_mem {Λs : Finset (HCParam ε)} {v : BesselL2 𝔰 I}
    (hv : v ∈ isoHSum rep Λs) : specQ rep Λs v = 0 := by
  unfold specQ
  rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
  exact hv

lemma toH_mem_isoHSum_of_isIsoApprox {Λs : Finset (HCParam ε)} {G : 𝔰.G₁ → EuclideanSpace ℂ I}
    (hG : IsIsoApprox rep Λs G) : toH G ∈ isoHSum rep Λs := by
  obtain ⟨Gl, hGl, rfl⟩ := hG
  rw [toH_finsetSum Λs (fun l hl ↦ IsoSpan.memLp (hGl l hl))]
  exact Submodule.sum_mem _ fun l hl ↦ isoH_le_isoHSum hl (toH_mem_isoH (hGl l hl))

/-- `specQ` kills `∑_{l ∈ Λs} IsoSpan(l)`. -/
lemma specQ_kills {Λs : Finset (HCParam ε)} {G : 𝔰.G₁ → EuclideanSpace ℂ I}
    (hG : IsIsoApprox rep Λs G) : specQ rep Λs (toH G) = 0 :=
  specQ_eq_zero_of_mem (toH_mem_isoHSum_of_isIsoApprox hG)

/-! ### Lemma 3.2: the projection commutes with right translation on `ℋ` -/

/-- The classes of the elements of `ℋ` (Bessel functions in `L²(ν)`), a subspace of `L²(ν)`. -/
def besselH0 (rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ) : Submodule ℂ (BesselL2 𝔰 I) where
  carrier := {w | ∃ F, IsBesselL2 rep F ∧ toH F = w}
  add_mem' := by
    rintro _ _ ⟨F, hF, rfl⟩ ⟨G, hG, rfl⟩
    exact ⟨_, hF.add hG, toH_add hF.memLp hG.memLp⟩
  zero_mem' := ⟨fun _ ↦ 0, ⟨isBesselFunction_zero, by simp⟩, by
    have h0 : MemLp (0 : 𝔰.G₁ → EuclideanSpace ℂ I) 2 besselQuotMeasure := by simp [MemLp]
    rw [show (fun _ : 𝔰.G₁ ↦ (0 : EuclideanSpace ℂ I)) = 0 from rfl, toH_eq h0]
    exact MemLp.toLp_zero _⟩
  smul_mem' := by
    rintro c _ ⟨F, hF, rfl⟩
    exact ⟨_, hF.const_smul c, toH_smul hF.memLp c⟩

/-- Right translation by `a` on `ℋ` (well defined on classes; `0` off `ℋ`). -/
def translH (rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ) (a : 𝔰.G₁)
    (w : BesselL2 𝔰 I) : BesselL2 𝔰 I :=
  open Classical in
  if h : ∃ F, IsBesselL2 rep F ∧ toH F = w then toH (fun g ↦ h.choose (g * a)) else 0

lemma toH_translate_eq {F F' : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : IsBesselL2 rep F)
    (hF' : IsBesselL2 rep F') (h : toH F = toH F') (a : 𝔰.G₁) :
    toH (fun g ↦ F (g * a)) = toH (fun g ↦ F' (g * a)) := by
  rw [← sub_eq_zero, ← norm_eq_zero, ← toH_sub (hF.translate a).memLp (hF'.translate a).memLp,
    (hF.sub hF').norm_toH_translate a, toH_sub hF.memLp hF'.memLp, h, sub_self, norm_zero]

lemma translH_toH {F : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : IsBesselL2 rep F) (a : 𝔰.G₁) :
    translH rep a (toH F) = toH (fun g ↦ F (g * a)) := by
  have h : ∃ F', IsBesselL2 rep F' ∧ toH F' = toH F := ⟨F, hF, rfl⟩
  rw [translH, dite_eq_left_of_eq_true (eq_true h)]
  exact toH_translate_eq h.choose_spec.1 hF h.choose_spec.2 a

lemma translH_add (a : 𝔰.G₁) : ∀ x ∈ besselH0 rep, ∀ z ∈ besselH0 rep,
    translH rep a (x + z) = translH rep a x + translH rep a z := by
  rintro _ ⟨F, hF, rfl⟩ _ ⟨G, hG, rfl⟩
  rw [← toH_add hF.memLp hG.memLp, translH_toH (hF.add hG), translH_toH hF, translH_toH hG,
    ← toH_add (hF.translate a).memLp (hG.translate a).memLp]

lemma translH_sub (a : 𝔰.G₁) : ∀ x ∈ besselH0 rep, ∀ z ∈ besselH0 rep,
    translH rep a (x - z) = translH rep a x - translH rep a z := by
  rintro _ ⟨F, hF, rfl⟩ _ ⟨G, hG, rfl⟩
  rw [← toH_sub hF.memLp hG.memLp, translH_toH (hF.sub hG), translH_toH hF, translH_toH hG,
    ← toH_sub (hF.translate a).memLp (hG.translate a).memLp]

lemma translH_smul (a : 𝔰.G₁) (c : ℂ) : ∀ x ∈ besselH0 rep,
    translH rep a (c • x) = c • translH rep a x := by
  rintro _ ⟨F, hF, rfl⟩
  rw [← toH_smul hF.memLp c, translH_toH (hF.const_smul c), translH_toH hF,
    ← toH_smul (hF.translate a).memLp c]

lemma translH_zero (a : 𝔰.G₁) : translH rep a 0 = 0 := by
  have := translH_smul (rep := rep) a 0 0 (besselH0 rep).zero_mem
  simpa using this

lemma translH_inner (a : 𝔰.G₁) : ∀ x ∈ besselH0 rep, ∀ z ∈ besselH0 rep,
    ⟪translH rep a x, translH rep a z⟫_ℂ = ⟪x, z⟫_ℂ := by
  rintro _ ⟨F, hF, rfl⟩ _ ⟨G, hG, rfl⟩
  rw [translH_toH hF, translH_toH hG, hF.inner_toH_translate hG]

lemma isoSet_subset_besselH0 (l : HCParam ε) : isoSet rep l ⊆ besselH0 rep := by
  rintro _ ⟨W, hW, rfl⟩
  exact ⟨W, IsoSpan.isBesselL2 hW, rfl⟩

lemma translH_mem_isoSpanSum {Λs : Finset (HCParam ε)} (a : 𝔰.G₁) :
    ∀ s ∈ isoSpanSum rep Λs, translH rep a s ∈ isoSpanSum rep Λs := by
  refine SchurInterp.map_span_le _ (besselH0 rep) (Set.iUnion₂_subset fun l _ ↦
    isoSet_subset_besselH0 l) _ (translH_add a) (translH_smul a) (translH_zero a) ?_
  rintro _ ht
  obtain ⟨l, hl, W, hW, rfl⟩ := Set.mem_iUnion₂.1 ht
  rw [translH_toH (IsoSpan.isBesselL2 hW)]
  exact Submodule.subset_span (Set.mem_iUnion₂.2 ⟨l, hl, _, IsoSpan.translate hW a, rfl⟩)

lemma isoSpanSum_le_besselH0 (Λs : Finset (HCParam ε)) : isoSpanSum rep Λs ≤ besselH0 rep :=
  Submodule.span_le.2 (Set.iUnion₂_subset fun l _ ↦ isoSet_subset_besselH0 l)

lemma translH_translH_inv {a : 𝔰.G₁} {w : BesselL2 𝔰 I} (hw : w ∈ besselH0 rep) :
    translH rep a (translH rep a⁻¹ w) = w := by
  obtain ⟨F, hF, rfl⟩ := hw
  rw [translH_toH hF, translH_toH (hF.translate _)]
  simp [mul_assoc]

/-- **Lemma 3.2**: `specQ` commutes with right translation on `ℋ`; with `specQ_kills`, it is a
remainder projection in the sense of `New.IsSpectralRemainder`. -/
theorem isSpectralRemainder_specQ (Λs : Finset (HCParam ε)) :
    IsSpectralRemainder rep Λs (specQ rep Λs) := by
  refine ⟨⟨specQ_isOrthProj Λs, fun F G hF hG a ↦ ?_⟩, fun G hG _ ↦ specQ_kills hG⟩
  have hc := SchurInterp.inner_starProjection_comm (isoSpanSum rep Λs) (besselH0 rep)
    (isoSpanSum_le_besselH0 Λs) (translH rep a) (translH rep a⁻¹) (translH_sub a) (translH_inner a)
    (translH_mem_isoSpanSum a) (translH_mem_isoSpanSum a⁻¹)
    (fun s hs ↦ translH_translH_inv (isoSpanSum_le_besselH0 Λs hs))
    (x := toH F) (y := toH G) ⟨F, hF, rfl⟩ ⟨G, hG, rfl⟩
  rw [translH_toH hF, translH_toH hG] at hc
  unfold specQ
  rw [Submodule.starProjection_orthogonal']
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_right]
  rw [hF.inner_toH_translate hG]
  exact congrArg _ hc

end New
