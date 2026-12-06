module

public import Strip.New.Strip.EntryPolySplit
public import Strip.New.Strip.KZGTheorem
public import Strip.New.Strip.SchurKZ
public import Strip.New.Strip.SchurSplit
public import Strip.New.Strip.ThreeQuarters

set_option autoImplicit false

/-!
# Theorem KZ-B

`New.kzBStatement : KZBStatement 𝔰 ε`: for a Bessel system `X` of discrete series type `l₀` with gap
`20 N⁵ + 4 N² + 2 + t` and an entry polynomial `p` of degree `< t`, left invariant under `besselS`,
`p W ∈ ∑_{l ∈ Λ_t(l₀)} IsoSpan(l)`.

Proof:
1. `W = W ⋆ d`, `d = dsIdem l₀` (the field `integral_dsKernel_mul`).
2. The invariant split `p(y) = ∑ₖ Pₖ(ya) Qₖ(a⁻¹)` (`exists_split_inv`), so
   `p W = ∑ₖ (Pₖ W) ⋆ (Qₖ d)` (`eval_smul_convolve_eq_sum`).
3. Through the frame `g ↦ p⁻¹ g p`, `Qₖ` is a combination of monomials on `U(diag ε)` of the same
   degree (`EntryMonomial.exists_eval_frame`), and `d` is `idem l₀` (`dsIdem_eq_idem_comp`).
4. Theorem KZ-G (`New.KZ.Conv.kzG`) writes `mono q · idem l₀ = ∑ z ⋆ x` with `x ∈ M(l')`,
   `z ⋆ idem l' = z`, `l' ∈ Λ_t(l₀)`.
5. `(Pₖ W) ⋆ (z ⋆ x) = ((Pₖ W) ⋆ z) ⋆ x`, and `(Pₖ W) ⋆ z ∈ dsGenSpace l'` by Theorem H
   (`hypothesisH`) and `z ⋆ idem l' = z`; `idem l' ⋆ x = x` (`conv_idem_ds`). So each term is in
   `IsoSpan(l')`.
-/

@[expose] public section

noncomputable section

namespace New

open MeasureTheory Matrix DiscreteSeries New.KZ.Conv New.KZ.OS

variable {𝔰 : Shape} {ε : 𝔰.BesselIndex → ℤˣ} [UnitarySignFrame 𝔰 ε]

/-! ### `IsIsoApprox` is a subspace -/

section IsoApprox

variable {I : Type} [Fintype I] [DecidableEq I] {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ}
  {Λs : Finset (HCParam ε)}

lemma IsIsoApprox.zero : IsIsoApprox rep Λs (fun _ ↦ 0) :=
  ⟨fun _ _ ↦ 0, fun l _ ↦ IsoSpan.zero l, by funext y; simp⟩

lemma IsIsoApprox.add {G G' : 𝔰.G₁ → EuclideanSpace ℂ I} (h : IsIsoApprox rep Λs G)
    (h' : IsIsoApprox rep Λs G') : IsIsoApprox rep Λs fun y ↦ G y + G' y := by
  obtain ⟨Gl, hGl, rfl⟩ := h
  obtain ⟨Gl', hGl', rfl⟩ := h'
  exact ⟨fun l y ↦ Gl l y + Gl' l y, fun l hl ↦ IsoSpan.add (hGl l hl) (hGl' l hl),
    by funext y; simp [Finset.sum_add_distrib]⟩

lemma IsIsoApprox.smul {G : 𝔰.G₁ → EuclideanSpace ℂ I} (h : IsIsoApprox rep Λs G) (c : ℂ) :
    IsIsoApprox rep Λs fun y ↦ c • G y := by
  obtain ⟨Gl, hGl, rfl⟩ := h
  exact ⟨fun l y ↦ c • Gl l y, fun l hl ↦ IsoSpan.smul (hGl l hl) c,
    by funext y; simp [Finset.smul_sum]⟩

lemma IsIsoApprox.of_mem {l : HCParam ε} (hl : l ∈ Λs) {G : 𝔰.G₁ → EuclideanSpace ℂ I}
    (hG : G ∈ IsoSpan rep l) : IsIsoApprox rep Λs G := by
  classical
  refine ⟨fun l' ↦ if l' = l then G else fun _ ↦ 0, fun l' _ ↦ ?_, ?_⟩
  · by_cases h : l' = l
    · subst h; simpa using hG
    · simpa [h] using IsoSpan.zero (rep := rep) l'
  · funext y
    rw [Finset.sum_eq_single l (fun l' _ h ↦ by simp [h]) (fun h ↦ (h hl).elim)]
    simp

lemma IsIsoApprox.congr {G G' : 𝔰.G₁ → EuclideanSpace ℂ I} (h : IsIsoApprox rep Λs G)
    (e : ∀ y, G y = G' y) : IsIsoApprox rep Λs G' := by
  rwa [← funext e]

lemma IsIsoApprox.finsetSum {ι : Type*} (s : Finset ι) {G : ι → 𝔰.G₁ → EuclideanSpace ℂ I}
    (h : ∀ i ∈ s, IsIsoApprox rep Λs (G i)) : IsIsoApprox rep Λs fun y ↦ ∑ i ∈ s, G i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsIsoApprox.zero (rep := rep) (Λs := Λs)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

lemma IsIsoApprox.listSum {ι : Type*} (L : List ι) {G : ι → 𝔰.G₁ → EuclideanSpace ℂ I}
    (h : ∀ i ∈ L, IsIsoApprox rep Λs (G i)) :
    IsIsoApprox rep Λs fun y ↦ (L.map fun i ↦ G i y).sum := by
  induction L with
  | nil => simpa using IsIsoApprox.zero (rep := rep) (Λs := Λs)
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a List.mem_cons_self).add (ih fun i hi ↦ h i (List.mem_cons_of_mem _ hi))

end IsoApprox

/-! ### Linearity of `convolve` in the kernel -/

lemma convolve_listSum_right_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : 𝔰.G₁ → E} {ι : Type*} (L : List ι) {k : ι → 𝔰.G₁ → ℂ} (y : 𝔰.G₁)
    (hk : ∀ i ∈ L, Integrable fun a : 𝔰.G₁ ↦ k i a⁻¹ • F (y * a)) :
    Integrable (fun a : 𝔰.G₁ ↦ (L.map fun i ↦ k i a⁻¹).sum • F (y * a)) ∧
      convolve F (fun b ↦ (L.map fun i ↦ k i b).sum) y =
        (L.map fun i ↦ convolve F (k i) y).sum := by
  induction L with
  | nil => exact ⟨by simp, by simp [convolve]⟩
  | cons a L ih =>
    obtain ⟨hi, he⟩ := ih fun i hi ↦ hk i (List.mem_cons_of_mem _ hi)
    have ha := hk a List.mem_cons_self
    refine ⟨(ha.add hi).congr (.of_forall fun b ↦ by simp [add_smul]), ?_⟩
    simp only [List.map_cons, List.sum_cons]
    rw [← he]
    unfold convolve
    simp only [add_smul]
    exact integral_add ha hi

lemma convolve_listSum_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : 𝔰.G₁ → E} {ι : Type*} (L : List ι) {k : ι → 𝔰.G₁ → ℂ} (y : 𝔰.G₁)
    (hk : ∀ i ∈ L, Integrable fun a : 𝔰.G₁ ↦ k i a⁻¹ • F (y * a)) :
    convolve F (fun b ↦ (L.map fun i ↦ k i b).sum) y = (L.map fun i ↦ convolve F (k i) y).sum :=
  (convolve_listSum_right_aux L y hk).2

/-! ### The frame `g ↦ p⁻¹ g p` -/

/-- The frame isomorphism `G₁ → U(diag ε)`, `g ↦ p⁻¹ g p`. -/
abbrev fr : 𝔰.G₁ ≃ₜ* USign ε := frameEquiv

lemma val_eq_frame (g : 𝔰.G₁) :
    g.val.val = (SignFrame.matrix (J := 𝔰.J₁) (ε := ε)).val * ((fr (ε := ε) g).val.val) *
      (SignFrame.matrix (J := 𝔰.J₁) (ε := ε))⁻¹.val := by
  have h : (fr (ε := ε) g).val = (SignFrame.matrix (J := 𝔰.J₁) (ε := ε))⁻¹ * g.val *
      SignFrame.matrix (J := 𝔰.J₁) (ε := ε) := rfl
  rw [h]
  simp [mul_assoc]

/-- An entry of `g` or `g⁻¹` is a combination of the same entries of `p⁻¹ g p`. -/
lemma entry_eq_frame (g : 𝔰.G₁) (f : Bool × 𝔰.BesselIndex × 𝔰.BesselIndex) :
    EntryMonomial.entry g f = ∑ ac : 𝔰.BesselIndex × 𝔰.BesselIndex,
      ((SignFrame.matrix (J := 𝔰.J₁) (ε := ε)).val f.2.1 ac.1 *
        (SignFrame.matrix (J := 𝔰.J₁) (ε := ε))⁻¹.val ac.2 f.2.2) *
        KZ.Conv.factor (f.1, ac.1, ac.2) (fr (ε := ε) g) := by
  obtain ⟨_ | _, i, k⟩ := f
  · change g.val.val i k = _
    rw [val_eq_frame (ε := ε) g, Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, Finset.sum_mul, KZ.Conv.factor]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    ring
  · change g⁻¹.val.val i k = _
    rw [val_eq_frame (ε := ε) g⁻¹, Fintype.sum_prod_type, map_inv]
    simp only [Matrix.mul_apply, Finset.sum_mul, KZ.Conv.factor]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [↓reduceIte]
    ring

/-- A monomial on `G₁` is a combination of monomials of the same degree in the entries of
`p⁻¹ g p` and its inverse. -/
theorem EntryMonomial.exists_eval_frame (m : EntryMonomial 𝔰) :
    ∃ (J : Type) (_ : Fintype J) (c : J → ℂ) (q : J → List (Bool × 𝔰.BesselIndex × 𝔰.BesselIndex)),
      (∀ j, (q j).length = m.degree) ∧
      ∀ g : 𝔰.G₁, m.eval g = ∑ j, c j * KZ.Conv.mono (q j) (fr (ε := ε) g) := by
  obtain ⟨fs⟩ := m
  induction fs with
  | nil => exact ⟨Unit, inferInstance, fun _ ↦ 1, fun _ ↦ [], fun _ ↦ rfl,
      fun g ↦ by simp [EntryMonomial.eval, KZ.Conv.mono]⟩
  | cons f fs ih =>
    obtain ⟨J, _, c, q, hq, h⟩ := ih
    refine ⟨(𝔰.BesselIndex × 𝔰.BesselIndex) × J, inferInstance,
      fun x ↦ ((SignFrame.matrix (J := 𝔰.J₁) (ε := ε)).val f.2.1 x.1.1 *
        (SignFrame.matrix (J := 𝔰.J₁) (ε := ε))⁻¹.val x.1.2 f.2.2) * c x.2,
      fun x ↦ (f.1, x.1.1, x.1.2) :: q x.2, fun x ↦ by simp [hq, EntryMonomial.degree], fun g ↦ ?_⟩
    have hg := h g
    simp only [EntryMonomial.eval, List.map_cons, List.prod_cons] at hg ⊢
    rw [hg, entry_eq_frame (ε := ε), Finset.sum_mul_sum]
    rw [eq_comm, Fintype.sum_prod_type (f := fun x : (𝔰.BesselIndex × 𝔰.BesselIndex) × J ↦ _)]
    refine Finset.sum_congr rfl fun ac _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [KZ.Conv.mono, List.map_cons, List.prod_cons]
    ring

/-- Convolution commutes with the frame. -/
lemma convolve_comp_fr (Z u : USign ε → ℂ) (g : 𝔰.G₁) :
    convolve (fun h ↦ Z (fr h)) (fun h ↦ u (fr h)) g = convolve Z u (fr (ε := ε) g) := by
  unfold convolve
  simp only [map_mul, map_inv]
  exact integral_comp_frameEquiv (fun a ↦ u a⁻¹ • Z (fr (ε := ε) g * a))

lemma integrable_comp_fr {u : USign ε → ℂ} (hu : Integrable u) :
    Integrable fun h : 𝔰.G₁ ↦ u (fr h) :=
  (measurePreserving_frameEquiv.integrable_comp_emb frameEquiv.measurableEmbedding).2 hu

lemma dsIdem_eq_idem (l : HCParam ε) (g : 𝔰.G₁) : dsIdem l g = KZ.Conv.idem l (fr g) := rfl

/-! ### Helpers -/

lemma integrable_listSum_map {ι : Type*} (L : List ι) {k : ι → 𝔰.G₁ → ℂ}
    (hk : ∀ i ∈ L, Integrable (k i)) : Integrable fun b ↦ (L.map fun i ↦ k i b).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hk a List.mem_cons_self).add (ih fun i hi ↦ hk i (List.mem_cons_of_mem _ hi))

lemma convolve_finsetSum_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : 𝔰.G₁ → E} {ι : Type*} [Fintype ι] (c : ι → ℂ) {k : ι → 𝔰.G₁ → ℂ} (y : 𝔰.G₁)
    (hk : ∀ i, Integrable fun a : 𝔰.G₁ ↦ k i a⁻¹ • F (y * a)) :
    convolve F (fun b ↦ ∑ i, c i * k i b) y = ∑ i, c i • convolve F (k i) y := by
  unfold convolve
  simp only [Finset.sum_smul, mul_smul]
  rw [integral_finsetSum (f := fun i a ↦ c i • (k i a⁻¹ • F (y * a))) _
    fun i _ ↦ (hk i).smul (c i)]
  exact Finset.sum_congr rfl fun i _ ↦ integral_smul _ _

/-- The kernel expansion of step 4 passes through `F ⋆ ·`. -/
lemma convolve_expand {I : Type} [Fintype I] {F : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : IsBoundedMeasurable F) {ι τ : Type*} [Fintype ι] (c : ι → ℂ)
    (L : ι → List τ) (K : τ → 𝔰.G₁ → ℂ) (hK : ∀ j, ∀ T ∈ L j, Integrable (K T)) (y : 𝔰.G₁) :
    convolve F (fun b ↦ ∑ j, c j * ((L j).map fun T ↦ K T b).sum) y =
      ∑ j, c j • ((L j).map fun T ↦ convolve F (K T) y).sum := by
  have h1 (j : ι) : Integrable fun b ↦ ((L j).map fun T ↦ K T b).sum :=
    integrable_listSum_map _ (hK j)
  have h2 (j : ι) : Integrable fun a : 𝔰.G₁ ↦ ((L j).map fun T ↦ K T a⁻¹).sum • F (y * a) :=
    hF.integrable_smul (h1 j).comp_inv y
  rw [convolve_finsetSum_const (k := fun j b ↦ ((L j).map fun T ↦ K T b).sum) c y h2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h3 : ∀ T ∈ L j, Integrable fun a : 𝔰.G₁ ↦ K T a⁻¹ • F (y * a) :=
    fun T hT ↦ hF.integrable_smul (hK j T hT).comp_inv y
  rw [convolve_listSum_right _ y h3]

/-! ### One term of KZ-G is in `IsoSpan` -/

variable {I : Type} [Fintype I] [DecidableEq I] {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ}

/-- For a Bessel function `F`, integrable over `𝖴∖G₁`, and a term `⟨l, z, x⟩` of KZ-G
(`x ∈ M(l)`, `z ⋆ idem_l = z`), `F ⋆ (z ⋆ x) ∈ IsoSpan(l)`, everything carried to `G₁` by the
frame. -/
lemma term_mem_isoSpan {F : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : IsBesselFunction rep F)
    (hFi : Integrable F besselQuotMeasure) (T : KZ.Conv.Term ε) (hG : OSGap T.1)
    (hz : Integrable T.2.1) (hzi : convolve T.2.1 (KZ.Conv.idem T.1) = T.2.1) :
    (fun y ↦ convolve F (convolve (fun h ↦ T.2.1 (fr h)) (fun h ↦ T.2.2.val.val (fr h))) y) ∈
      IsoSpan rep T.1 := by
  have : Nonempty 𝔰.BesselIndex := ⟨𝔰.z⟩
  have hA : T.1.HasLargeGap (10 * Fintype.card 𝔰.BesselIndex ^ 5) :=
    hG.mono (by simp only [gapThreshold]; omega)
  have hz' := integrable_comp_fr hz
  have hx' := integrable_comp_fr (hA.integrable T.2.2)
  have hdi : dsIdem T.1 = fun h : 𝔰.G₁ ↦ KZ.Conv.idem T.1 (fr h) := rfl
  have hzd : convolve (fun h ↦ T.2.1 (fr h)) (dsIdem T.1) = fun h ↦ T.2.1 (fr h) := by
    funext g
    rw [hdi, convolve_comp_fr, hzi]
  have hxd : convolve (dsIdem T.1) (fun h ↦ T.2.2.val.val (fr h)) =
      fun h ↦ T.2.2.val.val (fr h) := by
    funext g
    rw [hdi, convolve_comp_fr, convolve_eq_conv, conv_idem_ds hA]
  have hd := (isIdempotentKernel_dsIdem (𝔰 := 𝔰) hA).integrable
  refine ⟨1, fun _ ↦ convolve F (fun h ↦ T.2.1 (fr h)), fun _ ↦ fun h ↦ T.2.2.val.val (fr h),
    fun _ ↦ ⟨hF.convolve_of_integrable hz',
      hF.integrable_convolve_orbit rfl (by simp) hF.map_unipotent_mul hFi hz', ?_⟩,
    fun _ ↦ ⟨hx', hxd⟩, ?_⟩
  · rw [hF.toIsBoundedMeasurable.convolve_assoc hz' hd, hzd]
  · funext y
    simp [hF.toIsBoundedMeasurable.convolve_assoc hz' hx']

/-! ### Theorem KZ-B -/

/-- **Theorem KZ-B**. -/
theorem kzBStatement : KZBStatement 𝔰 ε := by
  intro b f X l₀ kw t hX h_gap p hp hdeg
  have : Nonempty 𝔰.BesselIndex := ⟨𝔰.z⟩
  -- `W` is a Bessel function fixed by `dsIdem l₀`
  have hW : IsBesselFunction X.rep (X.besselFn .full) := by
    obtain ⟨V, hWV, hV⟩ := X.hasSchurBound (b ^ 5) le_rfl
    rw [hWV]
    exact (hV []).1
  have hWd : convolve (X.besselFn .full) (dsIdem l₀) = X.besselFn .full :=
    hW.convolve_dsIdem_eq_of_integral_dsKernel_mul h_gap hX.integral_dsKernel_mul
  -- the invariant split and Theorem H for the left factors
  obtain ⟨κ, _, P, Q, hP, hPQ, hsplit⟩ := hp.exists_split_inv
  have hH (k : κ) := hX.hypothesisH h_gap (hP k) (by have := (hPQ k).1; omega)
  -- the right factors through the frame
  choose J hJ c q hq hQ using fun k ↦ (Q k).exists_eval_frame (ε := ε)
  let _ : ∀ k, Fintype (J k) := hJ
  -- Theorem KZ-G for every monomial
  have hgapG : l₀.HasLargeGap (10 * Fintype.card 𝔰.BesselIndex ^ 5 + 2 + t) :=
    h_gap.mono (by simp only [gapThreshold]; omega)
  let y₀ : l₀.DsModule := (l₀.formalDegree : ℂ) • l₀.dsGenerator
  have hy₀ (g : USign ε) : y₀.val.val g = KZ.Conv.idem l₀ g := rfl
  choose L hL eL using fun k (j : J k) ↦ kzG hgapG (q k j)
    (by rw [hq k j]; exact lt_of_le_of_lt (hPQ k).2 hdeg) y₀
  -- the transported pieces
  have hz' (k : κ) (j : J k) (T) (hT : T ∈ L k j) : Integrable fun h : 𝔰.G₁ ↦ T.2.1 (fr h) :=
    integrable_comp_fr (hL k j T hT).2.2.2.1
  have hx' (k : κ) (j : J k) (T) (hT : T ∈ L k j) :
      Integrable fun h : 𝔰.G₁ ↦ T.2.2.val.val (fr h) := by
    have hA : T.1.HasLargeGap (10 * Fintype.card 𝔰.BesselIndex ^ 5) :=
      (hL k j T hT).2.1.mono (by simp only [gapThreshold]; omega)
    exact integrable_comp_fr (hA.integrable T.2.2)
  have hzx (k : κ) (j : J k) (T) (hT : T ∈ L k j) := integrable_convolve (hz' k j T hT) (hx' k j T hT)
  -- `Q_k d = ∑_j c_kj ∑_T z ⋆ x`
  have hQd (k : κ) (b : 𝔰.G₁) : (Q k).eval b * dsIdem l₀ b = ∑ j, c k j *
      ((L k j).map fun T ↦ convolve (fun h ↦ T.2.1 (fr h)) (fun h ↦ T.2.2.val.val (fr h)) b).sum := by
    rw [hQ k b, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, dsIdem_eq_idem, ← hy₀, eL k j (fr b)]
    simp only [convolve_comp_fr]
  have hQdi (k : κ) : Integrable fun b ↦ (Q k).eval b * dsIdem l₀ b := by
    simp_rw [hQd k]
    exact integrable_finsetSum _ fun j _ ↦
      (integrable_listSum_map _ fun T hT ↦ hzx k j T hT).const_mul _
  -- the identity
  have key (y : 𝔰.G₁) : p.eval y • X.besselFn .full y = ∑ k, ∑ j, c k j •
      ((L k j).map fun T ↦ convolve (fun g ↦ (P k).eval g • X.besselFn .full g)
        (convolve (fun h ↦ T.2.1 (fr h)) (fun h ↦ T.2.2.val.val (fr h))) y).sum := by
    conv_lhs => rw [← hWd]
    rw [eval_smul_convolve_eq_sum (P := fun k ↦ (P k).eval) (Q := fun k ↦ (Q k).eval) hsplit _ _ y
      fun k ↦ (hH k).1.toIsBoundedMeasurable.integrable_smul (hQdi k).comp_inv y]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (fun b ↦ (Q k).eval b * dsIdem l₀ b) = _ from funext (hQd k)]
    exact convolve_expand (hH k).1.toIsBoundedMeasurable (c k) (L k)
      (fun T b ↦ convolve (fun h ↦ T.2.1 (fr h)) (fun h ↦ T.2.2.val.val (fr h)) b)
      (hzx k) y
  refine IsIsoApprox.congr ?_ fun y ↦ (key y).symm
  refine IsIsoApprox.finsetSum _ fun k _ ↦ IsIsoApprox.finsetSum _ fun j _ ↦
    IsIsoApprox.smul (IsIsoApprox.listSum _ fun T hT ↦ ?_) _
  obtain ⟨⟨ν, hν, hs, ho⟩, hG, -, hzi, -, hzc⟩ := hL k j T hT
  exact IsIsoApprox.of_mem (mem_shiftFinset.2 ⟨ν, hν, hs, ho⟩)
    (term_mem_isoSpan (hH k).1 (hH k).2 T hG hzi hzc)

end New
