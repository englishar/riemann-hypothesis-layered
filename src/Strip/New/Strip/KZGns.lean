module

public import Strip.Lib.DiscreteSeries.FlenstedJensen.SquareIntegrability
public import Strip.Lib.DiscreteSeries.Rigidity.HighestVectorsAndFiltration
public import Strip.Lib.DiscreteSeries.Rigidity.KernelFixes
public import Strip.New.Strip.KZMultiplicity

set_option autoImplicit false

/-!
# Lemma GNS

Let `ρ₁` be a `gl n`-module on an inner product space with `New.IsUnitaryCasimirGe l ρ₁` (the
inner product is `𝔲(ε)`-invariant and `Ω ≥ κ_λ`), `l` of large gap, and `x₀` a `K`-highest vector of
weight `Λ(l)`. Then for all words `w, w'` in the `E_ab`:

  `⟪w x₀, w' x₀⟫ = ⟪x₀, x₀⟫ · ⟪w c_λ, w' c_λ⟫_{M(l)}`  (`New.KZ.inner_word_word`),

so `w c_λ ↦ w x₀` is a well defined `gl n`-map `M(l) → H₁`, isometric up to `⟪x₀, x₀⟫`
(`New.KZ.exists_gns`). This is what `IsUnitaryCasimirGe.exists_prodL2_orthogonal_filtration`
(KernelFixes.lean:517, now public) proves on the way to F5.
-/

@[expose] public section

noncomputable section

namespace New.KZ

open Matrix Module InnerProductSpace
open scoped InnerProductSpace

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}

section Words

variable {M : Type*} [AddCommGroup M] [Module ℂ M] (ρ : GlModule n M)

lemma word_nil : ρ.word [] = 1 := by simp [GlModule.word]

lemma word_cons (p : n × n) (w : List (n × n)) : ρ.word (p :: w) = ρ.E p.1 p.2 * ρ.word w := by
  simp [GlModule.word]; rfl

lemma word_append (w₁ w₂ : List (n × n)) : ρ.word (w₁ ++ w₂) = ρ.word w₁ * ρ.word w₂ := by
  simp [GlModule.word]

lemma word_mem_filtration (x : M) (w : List (n × n)) :
    ρ.word w x ∈ ρ.filtration ε x w.length := by
  induction w with
  | nil => simpa [word_nil] using GlModule.self_mem_filtration
  | cons p w ih =>
    rw [word_cons, Module.End.mul_apply]
    exact GlModule.E_mem_filtration_succ ih

end Words

/-- The adjoint word: reversed, with every letter transposed. -/
def adjWord (w : List (n × n)) : List (n × n) := (w.map Prod.swap).reverse

/-- The sign `∏ ε_a ε_b` of a word. -/
def sgnWord (ε : n → ℤˣ) (w : List (n × n)) : ℂ :=
  (w.map fun p ↦ ((((ε p.1 * ε p.2 : ℤˣ) : ℤ)) : ℂ)).prod

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {l : HCParam ε}
  {ρ : GlModule n H}

/-- `⟪w u, v⟫ = sgn(w) ⟪u, w^† v⟫` for an invariant inner product. -/
lemma inner_word_left (h : IsUnitaryCasimirGe l ρ) (w : List (n × n)) (u v : H) :
    ⟪ρ.word w u, v⟫_ℂ = sgnWord ε w * ⟪u, ρ.word (adjWord w) v⟫_ℂ := by
  induction w generalizing v with
  | nil => simp [word_nil, sgnWord, adjWord]
  | cons p w ih =>
    rw [word_cons, Module.End.mul_apply, h.inner_E_left, ih]
    simp only [sgnWord, adjWord, List.map_cons, List.prod_cons, List.reverse_cons, word_append,
      Module.End.mul_apply, word_cons, word_nil, Module.End.one_apply, Prod.fst_swap, Prod.snd_swap]
    simp only [sgnWord, adjWord] at ih
    push_cast
    ring

/-- **Lemma GNS, inner products.** For `x₀` `K`-highest of weight `Λ(l)` in a module with
`IsUnitaryCasimirGe l`: `⟪w x₀, w' x₀⟫ = ⟪x₀, x₀⟫ ⟪w c_λ, w' c_λ⟫`. -/
theorem inner_word_word [Nonempty n] {A : ℕ} (h₁ : IsUnitaryCasimirGe l ρ) (hg : l.HasLargeGap A)
    {x₀ : H} (hx₀ : l.IsKHighest ρ l.lowestKType x₀) (w w' : List (n × n)) :
    ⟪ρ.word w x₀, ρ.word w' x₀⟫_ℂ = ⟪x₀, x₀⟫_ℂ *
      ⟪l.dsAction.word w l.dsGenerator, l.dsAction.word w' l.dsGenerator⟫_ℂ := by
  obtain ⟨P, P_apply, -, -, perp⟩ := h₁.exists_prodL2_orthogonal_filtration hg hx₀
  have hPword : ∀ (v : List (n × n)) (d : WithLp 2 (H × l.DsModule)),
      P.word v d = WithLp.toLp 2 (ρ.word v d.fst, l.dsAction.word v d.snd) := by
    intro v
    induction v with
    | nil => intro d; simp [word_nil]; rfl
    | cons p v ih =>
      intro d
      rw [word_cons, Module.End.mul_apply, ih, word_cons, word_cons]
      simp [GlModule.E, P_apply]
  have hreal : (starRingEnd ℂ) ⟪x₀, x₀⟫_ℂ = ⟪x₀, x₀⟫_ℂ := inner_conj_symm x₀ x₀
  have key : ∀ v : List (n × n), ⟪x₀, ρ.word v x₀⟫_ℂ =
      ⟪x₀, x₀⟫_ℂ * ⟪l.dsGenerator, l.dsAction.word v l.dsGenerator⟫_ℂ := by
    intro v
    have hmem := word_mem_filtration (ε := ε) P (WithLp.toLp 2 (x₀, l.dsGenerator)) v
    have h0 := Submodule.inner_left_of_mem_orthogonal hmem (perp v.length)
    rw [hPword, WithLp.prod_inner_apply] at h0
    have e1 : (WithLp.toLp 2 (x₀, l.dsGenerator)).fst = x₀ := rfl
    have e2 : (WithLp.toLp 2 (x₀, l.dsGenerator)).snd = l.dsGenerator := rfl
    have e3 : (WithLp.toLp 2 (x₀, (-⟪x₀, x₀⟫_ℂ) • l.dsGenerator)).fst = x₀ := rfl
    have e4 : (WithLp.toLp 2 (x₀, (-⟪x₀, x₀⟫_ℂ) • l.dsGenerator)).snd =
      (-⟪x₀, x₀⟫_ℂ) • l.dsGenerator := rfl
    rw [e1, e2] at h0
    simp only [WithLp.ofLp_toLp, inner_smul_left, map_neg, hreal] at h0
    linear_combination h0
  rw [inner_word_left h₁, show ρ.word (adjWord w) (ρ.word w' x₀) = ρ.word (adjWord w ++ w') x₀ by
      rw [word_append]; rfl, key, inner_word_left hg.isUnitaryCasimirGe,
    show l.dsAction.word (adjWord w) (l.dsAction.word w' l.dsGenerator) =
      l.dsAction.word (adjWord w ++ w') l.dsGenerator by rw [word_append]; rfl]
  ring

section Lin

variable {M : Type*} [AddCommGroup M] [Module ℂ M] (σ : GlModule n M) (x : M)

/-- `w ↦ w x`, extended linearly to formal combinations of words. -/
def wordComb : (List (n × n) →₀ ℂ) →ₗ[ℂ] M :=
  Finsupp.linearCombination ℂ fun w ↦ σ.word w x

lemma E_wordComb (a b : n) (f : List (n × n) →₀ ℂ) :
    σ.E a b (wordComb σ x f) = wordComb σ x (Finsupp.mapDomain (List.cons (a, b)) f) := by
  simp only [wordComb, Finsupp.linearCombination_mapDomain, Finsupp.apply_linearCombination]
  congr 1

lemma wordComb_single_nil : wordComb σ x (Finsupp.single [] 1) = x := by
  simp [wordComb, word_nil]

end Lin

/-- **Lemma GNS**: for `x₀` `K`-highest of weight `Λ(l)` in a module with
`IsUnitaryCasimirGe l`, there is a `gl n`-map `φ : M(l) → H` with `φ c_λ = x₀`, isometric up to
`⟪x₀, x₀⟫`. -/
theorem exists_gns [Nonempty n] {A : ℕ} (h₁ : IsUnitaryCasimirGe l ρ) (hg : l.HasLargeGap A)
    {x₀ : H} (hx₀ : l.IsKHighest ρ l.lowestKType x₀) :
    ∃ φ : l.DsModule →ₗ[ℂ] H, φ l.dsGenerator = x₀ ∧
      (∀ (a b : n) (v : l.DsModule), φ (l.dsAction.E a b v) = ρ.E a b (φ v)) ∧
      ∀ u v : l.DsModule, ⟪φ u, φ v⟫_ℂ = ⟪x₀, x₀⟫_ℂ * ⟪u, v⟫_ℂ := by
  classical
  set Lc := wordComb l.dsAction l.dsGenerator with hLc
  set Lx := wordComb ρ x₀ with hLx
  have hinner : ∀ f g, ⟪Lx f, Lx g⟫_ℂ = ⟪x₀, x₀⟫_ℂ * ⟪Lc f, Lc g⟫_ℂ := by
    intro f g
    simp only [hLx, hLc, wordComb, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner,
      inner_sum, inner_smul_left, inner_smul_right, inner_word_word h₁ hg hx₀, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hker : LinearMap.ker Lc ≤ LinearMap.ker Lx := by
    intro f hf
    rw [LinearMap.mem_ker] at hf ⊢
    have := hinner f f
    rw [hf, inner_zero_left, mul_zero] at this
    exact inner_self_eq_zero.1 this
  have hsurj : Function.Surjective Lc := by
    intro v
    obtain ⟨t, ht⟩ := l.mem_iSup_filtration_dsGenerator v
    have hle := (isKHighest_dsGenerator hg).filtration_le_of_word_mem (s := t) (LinearMap.range Lc)
      (fun a b _ _ ↦ by
        rintro _ ⟨f, rfl⟩
        exact ⟨_, (E_wordComb _ _ a b f).symm⟩)
      (fun w _ ↦ ⟨Finsupp.single w 1, by simp [hLc, wordComb]⟩)
    exact hle ht
  let φ : l.DsModule →ₗ[ℂ] H :=
    (LinearMap.ker Lc).liftQ Lx hker ∘ₗ (Lc.quotKerEquivOfSurjective hsurj).symm.toLinearMap
  have hφ : ∀ f, φ (Lc f) = Lx f := by
    intro f
    have : (Lc.quotKerEquivOfSurjective hsurj).symm (Lc f) = (LinearMap.ker Lc).mkQ f := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe, this, Submodule.mkQ_apply,
      Submodule.liftQ_apply]
  refine ⟨φ, ?_, fun a b v ↦ ?_, fun u v ↦ ?_⟩
  · rw [← wordComb_single_nil l.dsAction l.dsGenerator, ← hLc, hφ, hLx, wordComb_single_nil]
  · obtain ⟨f, rfl⟩ := hsurj v
    rw [hLc, E_wordComb, ← hLc, hφ, hφ, hLx, E_wordComb]
  · obtain ⟨f, rfl⟩ := hsurj u
    obtain ⟨g, rfl⟩ := hsurj v
    rw [hφ, hφ, hinner]

end New.KZ
