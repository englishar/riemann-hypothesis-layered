module

public import Strip.New.Strip.SchurDeriv

set_option autoImplicit false

/-!
# The cut class and the Leibniz family

* `New.IsAdmissibleCut ψ Λ` (Definition 4.1): `ψ` with a word family `ψ_u` of bounded, left
  `besselS`-invariant continuous functions with the chain rule, and `|ψ_u| ≤ ∏_{l ∈ u} 2Λ_l` for
  `|u| ≤ 4n²`, with symmetric scales `Λ_{l†} = Λ_l`.
* `New.splits`, `New.cutWord` (Definition 4.2): `V′_w = ∑_{(u, u′) ∈ splits w} ψ_u · V_{u′}`.
* Lemma 4.2 (`New.isDerivFamily_cutWord`): the Leibniz family is a word family in `ℋ` with the
  chain rule.
* Lemma 4.3 (`New.norm_toH_cutWord_le`): `‖V′_u‖ ≤ ∏_{l ∈ u} (B + 2Λ_l) · √|I|`.
* Lemma 2.1 (`New.exists_derivFamily_of_convolve_eq`): the right-derivative family `V_u = W ⋆ X_u`
  of a Bessel function fixed by `dsIdem l`, with `‖V_u‖² ≤ β_{|u|}^{2|u|} ‖W‖²`.
-/

@[expose] public section

noncomputable section

namespace New

open MeasureTheory Filter Topology Matrix
open scoped InnerProductSpace ENNReal

/-! ### `splits` -/

/-- The pairs (subword, complementary subword) of a word, in Leibniz order. -/
def splits {α : Type*} : List α → List (List α × List α)
  | [] => [([], [])]
  | l :: w => (splits w).map (fun p ↦ (l :: p.1, p.2)) ++ (splits w).map (fun p ↦ (p.1, l :: p.2))

lemma sum_map_splits_cons {α M : Type*} [AddCommMonoid M] (f : List α × List α → M) (l : α)
    (w : List α) :
    ((splits (l :: w)).map f).sum = ((splits w).map fun p ↦ f (l :: p.1, p.2)).sum +
      ((splits w).map fun p ↦ f (p.1, l :: p.2)).sum := by
  simp [splits, List.map_append, List.sum_append, List.map_map, Function.comp_def]

lemma length_add_of_mem_splits {α : Type*} :
    ∀ {w : List α} {p : List α × List α}, p ∈ splits w → p.1.length + p.2.length = w.length
  | [], p, h => by simp [splits] at h; simp [h]
  | l :: w, p, h => by
    simp only [splits, List.mem_append, List.mem_map] at h
    rcases h with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ <;>
      · have := length_add_of_mem_splits hq; simp; omega

lemma sum_splits_prod {α : Type*} (a c : α → ℝ) :
    ∀ w : List α, ((splits w).map fun p ↦ (p.1.map a).prod * (p.2.map c).prod).sum =
      (w.map fun l ↦ c l + a l).prod
  | [] => by simp [splits]
  | l :: w => by
    rw [sum_map_splits_cons, List.map_cons, List.prod_cons, ← sum_splits_prod a c w]
    simp only [List.map_cons, List.prod_cons, mul_assoc, mul_left_comm _ (c l)]
    rw [List.sum_map_mul_left, List.sum_map_mul_left]
    ring

lemma list_sum_map_finset_sum {β ι M : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → β → M) : ∀ L : List β,
      (L.map fun p ↦ ∑ i ∈ s, f i p).sum = ∑ i ∈ s, (L.map (f i)).sum
  | [] => by simp
  | p :: L => by
    simp only [List.map_cons, List.sum_cons, list_sum_map_finset_sum s f L,
      Finset.sum_add_distrib]

lemma hasDerivAt_list_sum {β E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : β → ℝ → E) (F' : β → E) {t : ℝ} :
    ∀ L : List β, (∀ p ∈ L, HasDerivAt (F p) (F' p) t) →
      HasDerivAt (fun s ↦ (L.map fun p ↦ F p s).sum) (L.map F').sum t
  | [], _ => by simpa using hasDerivAt_const t (0 : E)
  | p :: L, h => by
    simp only [List.map_cons, List.sum_cons]
    exact (h p List.mem_cons_self).add
      (hasDerivAt_list_sum F F' L fun q hq ↦ h q (List.mem_cons_of_mem _ hq))

variable {𝔰 : Shape} {I : Type} [Fintype I] [DecidableEq I]
  {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ}

/-! ### Admissible cuts -/

/-- **Definition 4.1 (admissible cut)**: `ψ` has a word family `ψ_u` of bounded, continuous, left
`besselS`-invariant functions with `ψ_[] = ψ` and the chain rule, and `|ψ_u| ≤ ∏_{l ∈ u} 2Λ_l` for
`|u| ≤ 4n²`; the scales are nonnegative and symmetric under the dagger. -/
structure IsAdmissibleCut (ψ : C(𝔰.G₁, ℝ)) (Λ : 𝔰.EntryIndex → ℝ) : Prop where
  nonneg : ∀ l, 0 ≤ Λ l
  symm : ∀ l, Λ (𝔰.dagger l) = Λ l
  exists_words : ∃ ψw : List 𝔰.EntryIndex → C(𝔰.G₁, ℂ),
    (∀ g, ψw [] g = (ψ g : ℂ)) ∧ ∀ w : List 𝔰.EntryIndex,
      (∀ s ∈ besselS, ∀ y : 𝔰.G₁, ψw w (s * y) = ψw w y) ∧ (∃ M, ∀ g, ‖ψw w g‖ ≤ M) ∧
      (∀ (γ : ℝ → 𝔰.G₁) (X : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (t : ℝ),
        HasDerivAt (fun s : ℝ ↦ (γ s).val.val) (γ t * X) t →
        HasDerivAt (ψw w ∘ γ) (∑ a : 𝔰.BesselIndex, ∑ b : 𝔰.BesselIndex,
          X a b • ψw ((a, b) :: w) (γ t)) t) ∧
      (w.length ≤ 4 * 𝔰.n ^ 2 → ∀ g, ‖ψw w g‖ ≤ (w.map fun l ↦ 2 * Λ l).prod)

/-- A bounded, left `besselS`-invariant scalar times a Bessel function is a Bessel function. -/
lemma IsBesselFunction.smul_left {F : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : IsBesselFunction rep F)
    {ψ : 𝔰.G₁ → ℂ} (hψm : StronglyMeasurable ψ) {M : ℝ} (hψb : ∀ g, ‖ψ g‖ ≤ M)
    (hψi : ∀ s ∈ besselS, ∀ y : 𝔰.G₁, ψ (s * y) = ψ y) :
    IsBesselFunction rep (fun g ↦ ψ g • F g) := by
  obtain ⟨⟨hm, C, hC⟩, hU, hH⟩ := hF
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hψb 1)
  refine ⟨⟨hψm.smul hm, M * C, fun y ↦ ?_⟩, fun n hn y ↦ ?_, fun h y ↦ ?_⟩
  · rw [norm_smul]
    exact mul_le_mul (hψb y) (hC y) (norm_nonneg _) hM0
  · have hn' : n ∈ besselS := mem_besselS.2 ⟨n, hn, 1, one_mem _, (mul_one n).symm⟩
    rw [hψi n hn' y, hU n hn, smul_comm]
  · rw [hψi _ (𝔰.embedH_mem_besselS h) y, hH, map_smul]

lemma lintegral_smul_left_le {F : 𝔰.G₁ → EuclideanSpace ℂ I} {ψ : 𝔰.G₁ → ℂ} {M : ℝ}
    (hψb : ∀ g, ‖ψ g‖ ≤ M) :
    ∫⁻ g, ‖ψ g • F g‖ₑ ^ 2 ∂besselQuotMeasure ≤
      ENNReal.ofReal (M ^ 2) * ∫⁻ g, ‖F g‖ₑ ^ 2 ∂besselQuotMeasure := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun g ↦ ?_
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hψb 1)
  rw [enorm_smul, mul_pow, ← ofReal_norm_eq_enorm (ψ g), ← ENNReal.ofReal_pow (norm_nonneg _)]
  gcongr
  exact hψb g

lemma IsBesselL2.smul_left {F : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : IsBesselL2 rep F)
    {ψ : 𝔰.G₁ → ℂ} (hψm : StronglyMeasurable ψ) {M : ℝ} (hψb : ∀ g, ‖ψ g‖ ≤ M)
    (hψi : ∀ s ∈ besselS, ∀ y : 𝔰.G₁, ψ (s * y) = ψ y) :
    IsBesselL2 rep (fun g ↦ ψ g • F g) :=
  ⟨hF.bessel.smul_left hψm hψb hψi, ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF.lintegral_ne_top) (lintegral_smul_left_le hψb)⟩

lemma norm_toH_smul_left_le {F : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : IsBesselL2 rep F)
    {ψ : 𝔰.G₁ → ℂ} (hψm : StronglyMeasurable ψ) {M : ℝ} (hψb : ∀ g, ‖ψ g‖ ≤ M)
    (hψi : ∀ s ∈ besselS, ∀ y : 𝔰.G₁, ψ (s * y) = ψ y) :
    ‖toH (fun g ↦ ψ g • F g)‖ ≤ M * ‖toH F‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hψb 1)
  have h1 := ofReal_norm_toH_sq (hF.smul_left hψm hψb hψi).memLp
  have h2 := ofReal_norm_toH_sq hF.memLp
  have h3 := lintegral_smul_left_le (F := F) hψb
  rw [← h1, ← h2, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  have : ‖toH (fun g ↦ ψ g • F g)‖ ^ 2 ≤ (M * ‖toH F‖) ^ 2 := by rw [mul_pow]; exact h3
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 this

/-! ### The Leibniz family -/

/-- **Definition 4.2**: `V′_w = ∑_{(u, u′) ∈ splits w} ψ_u · V_{u′}`. -/
def cutWord (ψw : List 𝔰.EntryIndex → C(𝔰.G₁, ℂ))
    (V : List 𝔰.EntryIndex → C(𝔰.G₁, EuclideanSpace ℂ I)) (w : List 𝔰.EntryIndex) :
    C(𝔰.G₁, EuclideanSpace ℂ I) :=
  ⟨fun g ↦ ((splits w).map fun p ↦ ψw p.1 g • V p.2 g).sum,
    continuous_list_sum _ fun p _ ↦ (ψw p.1).continuous.smul (V p.2).continuous⟩

lemma cutWord_apply (ψw : List 𝔰.EntryIndex → C(𝔰.G₁, ℂ))
    (V : List 𝔰.EntryIndex → C(𝔰.G₁, EuclideanSpace ℂ I)) (w : List 𝔰.EntryIndex) (g : 𝔰.G₁) :
    cutWord ψw V w g = ((splits w).map fun p ↦ ψw p.1 g • V p.2 g).sum := rfl

lemma cutWord_nil (ψw : List 𝔰.EntryIndex → C(𝔰.G₁, ℂ))
    (V : List 𝔰.EntryIndex → C(𝔰.G₁, EuclideanSpace ℂ I)) (g : 𝔰.G₁) :
    cutWord ψw V [] g = ψw [] g • V [] g := by
  simp [cutWord_apply, splits]

lemma IsBesselL2.list_sum {β : Type*} (F : β → 𝔰.G₁ → EuclideanSpace ℂ I) :
    ∀ L : List β, (∀ p ∈ L, IsBesselL2 rep (F p)) →
      IsBesselL2 rep (fun g ↦ (L.map fun p ↦ F p g).sum)
  | [], _ => ⟨by simpa using (isBesselFunction_zero (I := I) (𝔰 := 𝔰) (rep := rep)), by simp⟩
  | p :: L, h => by
    simp only [List.map_cons, List.sum_cons]
    exact (h p List.mem_cons_self).add
      (IsBesselL2.list_sum F L fun q hq ↦ h q (List.mem_cons_of_mem _ hq))

lemma toH_list_sum {β : Type*} (F : β → 𝔰.G₁ → EuclideanSpace ℂ I) :
    ∀ L : List β, (∀ p ∈ L, IsBesselL2 rep (F p)) →
      toH (fun g ↦ (L.map fun p ↦ F p g).sum) = (L.map fun p ↦ toH (F p)).sum
  | [], _ => by
    simp only [List.map_nil, List.sum_nil]
    have h0 : MemLp (0 : 𝔰.G₁ → EuclideanSpace ℂ I) 2 besselQuotMeasure := by simp [MemLp]
    rw [show (fun _ : 𝔰.G₁ ↦ (0 : EuclideanSpace ℂ I)) = 0 from rfl, toH_eq h0]
    exact MemLp.toLp_zero _
  | p :: L, h => by
    simp only [List.map_cons, List.sum_cons]
    rw [toH_add (h p List.mem_cons_self).memLp
      (IsBesselL2.list_sum F L fun q hq ↦ h q (List.mem_cons_of_mem _ hq)).memLp,
      toH_list_sum F L fun q hq ↦ h q (List.mem_cons_of_mem _ hq)]

section Leibniz

variable {ψ : C(𝔰.G₁, ℝ)} {Λ : 𝔰.EntryIndex → ℝ} {ψw : List 𝔰.EntryIndex → C(𝔰.G₁, ℂ)}
  {V : List 𝔰.EntryIndex → C(𝔰.G₁, EuclideanSpace ℂ I)}

/-- The properties of the word family of an admissible cut, unpacked. -/
structure IsCutFamily (ψ : C(𝔰.G₁, ℝ)) (Λ : 𝔰.EntryIndex → ℝ)
    (ψw : List 𝔰.EntryIndex → C(𝔰.G₁, ℂ)) : Prop where
  nil : ∀ g, ψw [] g = (ψ g : ℂ)
  inv : ∀ w, ∀ s ∈ besselS, ∀ y : 𝔰.G₁, ψw w (s * y) = ψw w y
  bdd : ∀ w, ∃ M, ∀ g, ‖ψw w g‖ ≤ M
  deriv : ∀ w (γ : ℝ → 𝔰.G₁) (X : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (t : ℝ),
    HasDerivAt (fun s : ℝ ↦ (γ s).val.val) (γ t * X) t →
    HasDerivAt (ψw w ∘ γ) (∑ a : 𝔰.BesselIndex, ∑ b : 𝔰.BesselIndex,
      X a b • ψw ((a, b) :: w) (γ t)) t
  le : ∀ w : List 𝔰.EntryIndex, w.length ≤ 4 * 𝔰.n ^ 2 → ∀ g, ‖ψw w g‖ ≤ (w.map fun l ↦ 2 * Λ l).prod

lemma IsAdmissibleCut.exists_cutFamily (hψ : IsAdmissibleCut ψ Λ) :
    ∃ ψw, IsCutFamily ψ Λ ψw := by
  obtain ⟨ψw, h0, h⟩ := hψ.exists_words
  exact ⟨ψw, h0, fun w ↦ (h w).1, fun w ↦ (h w).2.1, fun w ↦ (h w).2.2.1, fun w ↦ (h w).2.2.2⟩

/-- **Lemma 4.2**: the Leibniz family `V′` is a word family in `ℋ` with the chain rule. -/
theorem isDerivFamily_cutWord (hψw : IsCutFamily ψ Λ ψw) (hV : IsDerivFamily rep V) :
    IsDerivFamily rep (cutWord ψw V) where
  l2 u := by
    refine IsBesselL2.list_sum (fun (p : List 𝔰.EntryIndex × List 𝔰.EntryIndex) g ↦
      ψw p.1 g • V p.2 g) (splits u) fun p _ ↦ ?_
    obtain ⟨M, hM⟩ := hψw.bdd p.1
    exact (hV.l2 p.2).smul_left (ψw p.1).continuous.stronglyMeasurable hM (hψw.inv p.1)
  deriv u γ X t hγ := by
    have hd : ∀ p : List 𝔰.EntryIndex × List 𝔰.EntryIndex,
        HasDerivAt (fun s ↦ ψw p.1 (γ s) • V p.2 (γ s))
          ((∑ a : 𝔰.BesselIndex, ∑ b : 𝔰.BesselIndex, X a b • ψw ((a, b) :: p.1) (γ t)) •
            V p.2 (γ t) + ψw p.1 (γ t) • ∑ a : 𝔰.BesselIndex, ∑ b : 𝔰.BesselIndex,
              X a b • V ((a, b) :: p.2) (γ t)) t := by
      intro p
      have h1 : HasDerivAt (fun s ↦ ψw p.1 (γ s)) (∑ a : 𝔰.BesselIndex, ∑ b : 𝔰.BesselIndex,
          X a b • ψw ((a, b) :: p.1) (γ t)) t := hψw.deriv p.1 γ X t hγ
      have h2 : HasDerivAt (fun s ↦ V p.2 (γ s)) (∑ a : 𝔰.BesselIndex, ∑ b : 𝔰.BesselIndex,
          X a b • V ((a, b) :: p.2) (γ t)) t := hV.deriv p.2 γ X t hγ
      exact (h1.smul h2).congr_deriv (add_comm _ _)
    have h := hasDerivAt_list_sum (fun (p : List 𝔰.EntryIndex × List 𝔰.EntryIndex) s ↦
      ψw p.1 (γ s) • V p.2 (γ s))
      (fun p ↦ (∑ a : 𝔰.BesselIndex, ∑ b : 𝔰.BesselIndex, X a b • ψw ((a, b) :: p.1) (γ t)) •
        V p.2 (γ t) + ψw p.1 (γ t) • ∑ a : 𝔰.BesselIndex, ∑ b : 𝔰.BesselIndex,
          X a b • V ((a, b) :: p.2) (γ t)) (splits u) fun p _ ↦ hd p
    refine h.congr_deriv ?_
    have hp : ∀ p : List 𝔰.EntryIndex × List 𝔰.EntryIndex,
        (∑ a : 𝔰.BesselIndex, ∑ b : 𝔰.BesselIndex, X a b • ψw ((a, b) :: p.1) (γ t)) •
          V p.2 (γ t) + ψw p.1 (γ t) • ∑ a : 𝔰.BesselIndex, ∑ b : 𝔰.BesselIndex,
            X a b • V ((a, b) :: p.2) (γ t) =
        ∑ a : 𝔰.BesselIndex, ∑ b : 𝔰.BesselIndex, X a b • (ψw ((a, b) :: p.1) (γ t) •
          V p.2 (γ t) + ψw p.1 (γ t) • V ((a, b) :: p.2) (γ t)) := by
      intro p
      simp only [Finset.sum_smul, Finset.smul_sum, smul_add, Finset.sum_add_distrib, smul_smul,
        mul_comm (ψw p.1 (γ t)), smul_eq_mul]
    rw [List.map_congr_left fun p _ ↦ hp p, list_sum_map_finset_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [list_sum_map_finset_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [cutWord_apply, sum_map_splits_cons, ← List.sum_map_add, List.smul_sum, List.map_map]
    rfl

lemma norm_list_sum_map_le {β E : Type*} [SeminormedAddCommGroup E] (f : β → E) :
    ∀ L : List β, ‖(L.map f).sum‖ ≤ (L.map fun p ↦ ‖f p‖).sum
  | [] => by simp
  | p :: L => by
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_list_sum_map_le f L))

lemma list_sum_map_le_map {β : Type*} (f g : β → ℝ) :
    ∀ L : List β, (∀ p ∈ L, f p ≤ g p) → (L.map f).sum ≤ (L.map g).sum
  | [], _ => by simp
  | p :: L, h => by
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h p List.mem_cons_self)
      (list_sum_map_le_map f g L fun q hq ↦ h q (List.mem_cons_of_mem _ hq))

/-- **Lemma 4.3 (norms)**: if `‖V u‖ ≤ B^{|u|} K` for `|u| ≤ 4n²`, then
`‖V′_u‖ ≤ ∏_{l ∈ u} (B + 2Λ_l) · K` for `|u| ≤ 4n²`. -/
theorem norm_toH_cutWord_le (hψw : IsCutFamily ψ Λ ψw) (hV : IsDerivFamily rep V) {B K : ℝ}
    (hK : 0 ≤ K) (hVn : ∀ u : List 𝔰.EntryIndex, u.length ≤ 4 * 𝔰.n ^ 2 →
      ‖toH (V u)‖ ≤ B ^ u.length * K)
    (u : List 𝔰.EntryIndex) (hu : u.length ≤ 4 * 𝔰.n ^ 2) :
    ‖toH (cutWord ψw V u)‖ ≤ (u.map fun l ↦ B + 2 * Λ l).prod * K := by
  have hterm : ∀ p : List 𝔰.EntryIndex × List 𝔰.EntryIndex, IsBesselL2 rep
      (fun g ↦ ψw p.1 g • V p.2 g) := fun p ↦ by
    obtain ⟨M, hM⟩ := hψw.bdd p.1
    exact (hV.l2 p.2).smul_left (ψw p.1).continuous.stronglyMeasurable hM (hψw.inv p.1)
  have h_eq : toH (cutWord ψw V u) = ((splits u).map fun p ↦ toH (fun g ↦ ψw p.1 g • V p.2 g)).sum :=
    toH_list_sum (fun (p : List 𝔰.EntryIndex × List 𝔰.EntryIndex) g ↦ ψw p.1 g • V p.2 g)
      (splits u) fun p _ ↦ hterm p
  rw [h_eq]
  refine (norm_list_sum_map_le _ _).trans ?_
  have hsum := sum_splits_prod (fun l ↦ 2 * Λ l) (fun _ ↦ B) u
  calc ((splits u).map fun p ↦ ‖toH (fun g ↦ ψw p.1 g • V p.2 g)‖).sum
      ≤ ((splits u).map fun p ↦ ((p.1.map fun l ↦ 2 * Λ l).prod *
          (p.2.map fun _ ↦ B).prod) * K).sum := by
        refine list_sum_map_le_map _ _ _ fun p hp ↦ ?_
        have hlen := length_add_of_mem_splits hp
        have h1 : p.1.length ≤ 4 * 𝔰.n ^ 2 := by omega
        have h2 : p.2.length ≤ 4 * 𝔰.n ^ 2 := by omega
        refine (norm_toH_smul_left_le (hV.l2 p.2) (ψw p.1).continuous.stronglyMeasurable
          (hψw.le p.1 h1) (hψw.inv p.1)).trans ?_
        rw [List.map_const', List.prod_replicate, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hVn p.2 h2)
          ((norm_nonneg _).trans (hψw.le p.1 h1 1))
    _ = (u.map fun l ↦ B + 2 * Λ l).prod * K := by
        rw [List.sum_map_mul_right, hsum]

end Leibniz

/-! ### Lemma 2.1: the derivative family of `W` -/

section DerivFamily

variable {ε : 𝔰.BesselIndex → ℤˣ} [DiscreteSeries.UnitarySignFrame 𝔰 ε]

/-- **K1 and Lemma 2.1**: a Bessel function `W`, integrable over `𝖴∖G₁` and fixed by
`deg · c_l`, has a right-derivative family `V u = W ⋆ X_u` (`New.exists_derivative_kernels`) of
continuous Bessel functions in `ℋ` with the chain rule and
`‖V u‖² ≤ ((r+1)⁴ (L + r + 1 + |u|))^{2|u|} ‖W‖²`. -/
theorem exists_derivFamily_of_convolve_eq {W : 𝔰.G₁ → EuclideanSpace ℂ I}
    (hW : IsBesselFunction rep W) (W_int : Integrable W besselQuotMeasure) {l : HCParam ε}
    {A L : ℕ} (h_gap : l.HasLargeGap A) (hL : ∀ a : 𝔰.BesselIndex, |l a| ≤ L)
    (W_conv : convolve W (fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) = W) :
    ∃ V : List 𝔰.EntryIndex → C(𝔰.G₁, EuclideanSpace ℂ I), (∀ g, V [] g = W g) ∧
      IsDerivFamily rep V ∧ ∀ u : List 𝔰.EntryIndex,
        ∫⁻ g, ‖V u g‖ₑ ^ 2 ∂besselQuotMeasure ≤
          ENNReal.ofReal ((((𝔰.r + 1) ^ 4 * (L + 𝔰.r + 1 + u.length) : ℕ) : ℝ) ^ (2 * u.length)) *
            ∫⁻ g, ‖W g‖ₑ ^ 2 ∂besselQuotMeasure := by
  obtain ⟨X, X_nil, X_int, X_conv, X_norm, X_deriv⟩ := exists_derivative_kernels (I := I) h_gap hL
  have W_conv' : convolve W (X []) = W := by rw [X_nil]; exact W_conv
  have hdeg : 0 < l.formalDegree := formalDegree_pos h_gap
  -- Schur's bound for `W` itself (K2)
  have hschur : SchurLe W (ENNReal.ofReal l.formalDegree⁻¹ *
      ∫⁻ y, ‖W y‖ₑ ^ 2 ∂besselQuotMeasure) := by
    obtain ⟨V', hV'0, hV'⟩ := hW.hasSchurBound_of_convolve_eq h_gap hL W_int
      (((𝔰.r + 1) ^ 4 * (L + 𝔰.r + 1 + (2 * 𝔰.n ^ 2 : ℕ)) : ℝ)) W_conv le_rfl
    have := (hV' []).2.2 (by simp)
    simpa [← hV'0] using this
  have hWL2 : ∫⁻ y, ‖W y‖ₑ ^ 2 ∂besselQuotMeasure ≠ ⊤ := by
    rw [lintegral_enorm_sq W_int hW.memLp_top]; exact ENNReal.ofReal_ne_top
  -- the kernels are bounded, hence square integrable
  have X_bdd (u : List 𝔰.EntryIndex) : IsBoundedMeasurable (X u) := by
    have := (isBoundedMeasurable_formalDegree_mul_dsCoeffInFrame h_gap).convolve_right
      (X_int u)
    rwa [← X_nil, X_conv] at this
  have X_l2 (u : List 𝔰.EntryIndex) :
      ∫⁻ g, ‖X u g‖ₑ ^ 2 ≤ ENNReal.ofReal (l.formalDegree *
        (((𝔰.r + 1) ^ 4 * (L + 𝔰.r + 1 + u.length) : ℕ) : ℝ) ^ (2 * u.length)) := by
    rw [lintegral_enorm_sq (X_int u) (X_bdd u).memLp_top]
    refine ENNReal.ofReal_le_ofReal ?_
    have := X_norm u
    rw [div_le_iff₀ hdeg] at this
    push_cast at this ⊢
    linarith
  let V (u : List 𝔰.EntryIndex) : C(𝔰.G₁, EuclideanSpace ℂ I) :=
    ⟨convolve W (X u), hW.continuous_convolve (X_int u)⟩
  have hV_l2 (u : List 𝔰.EntryIndex) : ∫⁻ g, ‖V u g‖ₑ ^ 2 ∂besselQuotMeasure ≤
      ENNReal.ofReal ((((𝔰.r + 1) ^ 4 * (L + 𝔰.r + 1 + u.length) : ℕ) : ℝ) ^ (2 * u.length)) *
        ∫⁻ g, ‖W g‖ₑ ^ 2 ∂besselQuotMeasure := by
    have h1 := hschur (fun a ↦ X u a⁻¹) (X_int u).comp_inv
    rw [lintegral_inv_eq_self (fun a ↦ ‖X u a‖ₑ ^ 2)] at h1
    calc ∫⁻ g, ‖V u g‖ₑ ^ 2 ∂besselQuotMeasure
        = ∫⁻ γ, ‖∫ y, X u y⁻¹ • W (γ * y)‖ₑ ^ 2 ∂besselQuotMeasure := rfl
      _ ≤ ENNReal.ofReal l.formalDegree⁻¹ * (∫⁻ y, ‖W y‖ₑ ^ 2 ∂besselQuotMeasure) *
            ∫⁻ y, ‖X u y‖ₑ ^ 2 := h1
      _ ≤ ENNReal.ofReal l.formalDegree⁻¹ * (∫⁻ y, ‖W y‖ₑ ^ 2 ∂besselQuotMeasure) *
            ENNReal.ofReal (l.formalDegree *
              (((𝔰.r + 1) ^ 4 * (L + 𝔰.r + 1 + u.length) : ℕ) : ℝ) ^ (2 * u.length)) := by
          gcongr; exact X_l2 u
      _ = _ := by
          rw [mul_comm (ENNReal.ofReal l.formalDegree⁻¹), mul_assoc, ← ENNReal.ofReal_mul
            (inv_nonneg.2 hdeg.le), ← mul_assoc, inv_mul_cancel₀ hdeg.ne', one_mul, mul_comm]
  refine ⟨V, fun g ↦ by simp [V, W_conv'], ⟨fun u ↦ ⟨hW.convolve_of_integrable (X_int u),
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWL2) (hV_l2 u)⟩,
    fun u γ Z t hZ ↦ X_deriv W hW.toIsBoundedMeasurable W_conv' u γ Z t hZ⟩, hV_l2⟩

end DerivFamily

end New
