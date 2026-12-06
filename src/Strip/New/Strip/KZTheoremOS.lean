module

public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Topology.Sheaves.Presheaf
public import Strip.Lib.DiscreteSeries.Rigidity.HighestVectorsAndFiltration
public import Strip.Lib.DiscreteSeries.Rigidity.KernelFixes
public import Strip.New.Strip.KZDerivedAction
public import Strip.New.Strip.KZGns
public import Strip.New.Strip.KZOsNumerics
public import Strip.New.Strip.KZPieriDual

set_option autoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace New.KZ.OS

open Finset Module

/-! ### Counting eigenvalues of a symmetric operator -/

section LA

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {T : Module.End ℂ V} (hT : T.IsSymmetric)

open Classical in
/-- An eigenvector for `κ` lies in the span of the basis eigenvectors with eigenvalue `κ`. -/
lemma mem_span_eigenvectorBasis {κ : ℝ} {x : V} (hx : T x = (κ : ℂ) • x) :
    x ∈ Submodule.span ℂ (((univ.filter fun i ↦ hT.eigenvalues rfl i = κ).image
      (hT.eigenvectorBasis rfl)) : Set V) := by
  set b := hT.eigenvectorBasis (rfl : finrank ℂ V = finrank ℂ V)
  set e := hT.eigenvalues (rfl : finrank ℂ V = finrank ℂ V)
  have hcoef (i : Fin (finrank ℂ V)) (hi : e i ≠ κ) : inner ℂ (b i) x = 0 := by
    have h1 : inner ℂ (b i) (T x) = (κ : ℂ) * inner ℂ (b i) x := by rw [hx, inner_smul_right]
    have h2 : inner ℂ (b i) (T x) = (e i : ℂ) * inner ℂ (b i) x := by
      rw [← hT (b i) x, hT.apply_eigenvectorBasis, inner_smul_left]; simp; rfl
    have h3 : ((e i : ℂ) - κ) * inner ℂ (b i) x = 0 := by rw [sub_mul, ← h1, ← h2, sub_self]
    exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 (by exact_mod_cast hi))
  rw [← b.sum_repr' x]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  by_cases hi : e i = κ
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [b, e] at hi ⊢; exact ⟨i, hi, rfl⟩))
  · rw [hcoef i hi, zero_smul]; exact Submodule.zero_mem _

open Classical in
lemma finrank_le_card_of_eigen {κ : ℝ} (I : Submodule ℂ V) (hI : ∀ x ∈ I, T x = (κ : ℂ) • x) :
    finrank ℂ I ≤ #(univ.filter fun i ↦ hT.eigenvalues rfl i = κ) := by
  have hle : I ≤ Submodule.span ℂ (((univ.filter fun i ↦ hT.eigenvalues rfl i = κ).image
      (hT.eigenvectorBasis rfl)) : Set V) := fun x hx ↦ mem_span_eigenvectorBasis hT (hI x hx)
  exact (Submodule.finrank_mono hle).trans ((finrank_span_finset_le_card _).trans card_image_le)

lemma trace_eq_sum_eigenvalues :
    LinearMap.trace ℂ V T = ∑ i, (hT.eigenvalues rfl i : ℂ) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (hT.eigenvectorBasis rfl).toBasis,
    hT.toMatrix_eigenvectorBasis, Matrix.trace_diagonal]
  rfl

open Classical in
lemma disjoint_filter_eigen {ι : Type*} {S : Finset ι} {κ : ι → ℝ} (hκ : Set.InjOn κ S) :
    (S : Set ι).PairwiseDisjoint fun c ↦ univ.filter fun i ↦ hT.eigenvalues rfl i = κ c := by
  intro c hc c' hc' hne
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro i hi hi'
  simp only [mem_filter, mem_univ, true_and] at hi hi'
  exact hne (hκ hc hc' (hi.symm.trans hi'))

include hT in
open Classical in
/-- **Dimension count.** If `dim V = ∑_{c ∈ S} m_c` and for each `c` a subspace of dimension
`≥ m_c` lies in the `κ_c`-eigenspace (distinct `κ_c`), these subspaces span `V`. -/
theorem iSup_eq_top_of_finrank {ι : Type*} (S : Finset ι) (κ : ι → ℝ) (hκ : Set.InjOn κ S)
    (m : ι → ℕ) (hdim : finrank ℂ V = ∑ c ∈ S, m c) (I : ι → Submodule ℂ V)
    (hI : ∀ c ∈ S, ∀ x ∈ I c, T x = (κ c : ℂ) • x) (hIm : ∀ c ∈ S, m c ≤ finrank ℂ (I c)) :
    ⨆ c ∈ S, I c = ⊤ := by
  set b := hT.eigenvectorBasis (rfl : finrank ℂ V = finrank ℂ V)
  set e := hT.eigenvalues (rfl : finrank ℂ V = finrank ℂ V)
  let A : ι → Finset (Fin (finrank ℂ V)) := fun c ↦ univ.filter fun i ↦ e i = κ c
  have hA (c) (hc : c ∈ S) : finrank ℂ (I c) ≤ #(A c) := finrank_le_card_of_eigen hT _ (hI c hc)
  have hdisj := disjoint_filter_eigen hT hκ
  have hcard : #(S.biUnion A) = ∑ c ∈ S, #(A c) := card_biUnion hdisj
  have hle : #(S.biUnion A) ≤ finrank ℂ V := by
    simpa using card_le_univ (S.biUnion A)
  have h1 : ∑ c ∈ S, finrank ℂ (I c) ≤ ∑ c ∈ S, #(A c) := sum_le_sum hA
  have h2 : ∑ c ∈ S, m c ≤ ∑ c ∈ S, finrank ℂ (I c) := sum_le_sum hIm
  have heq : ∑ c ∈ S, finrank ℂ (I c) = ∑ c ∈ S, #(A c) := by omega
  have heach := (sum_eq_sum_iff_of_le hA).1 heq
  have huniv : S.biUnion A = univ := by
    apply eq_univ_of_card; simp; omega
  have hIeq (c) (hc : c ∈ S) : I c = Submodule.span ℂ (((A c).image b) : Set V) := by
    refine Submodule.eq_of_le_of_finrank_le (fun x hx ↦ mem_span_eigenvectorBasis hT (hI c hc x hx)) ?_
    exact (finrank_span_finset_le_card _).trans (card_image_le.trans (heach c hc).ge)
  rw [eq_top_iff]
  intro x _
  rw [← b.sum_repr' x]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  have hi : i ∈ S.biUnion A := huniv ▸ mem_univ i
  obtain ⟨c, hc, hic⟩ := mem_biUnion.1 hi
  refine Submodule.mem_iSup_of_mem c (Submodule.mem_iSup_of_mem hc ?_)
  rw [hIeq c hc]
  exact Submodule.subset_span (mem_image_of_mem _ hic)

include hT in
open Classical in
/-- **Trace count.** If `dim V = ∑_{c ∈ S} m_c`, `tr T = ∑_{c ∈ S} κ_c m_c` (distinct `κ_c`),
`m_{c₀} = 1`, and for each `c ≠ c₀` a subspace of dimension `≥ m_c` lies in the `κ_c`-eigenspace,
then `κ_{c₀}` is an eigenvalue. -/
theorem exists_eigen_of_trace {ι : Type*} [DecidableEq ι] (S : Finset ι) (κ : ι → ℝ) (hκ : Set.InjOn κ S)
    (m : ι → ℕ) {c₀ : ι} (hc₀ : c₀ ∈ S) (hm₀ : m c₀ = 1) (hdim : finrank ℂ V = ∑ c ∈ S, m c)
    (htr : LinearMap.trace ℂ V T = ∑ c ∈ S, (κ c : ℂ) * m c)
    (hI : ∀ c ∈ S.erase c₀, ∃ I : Submodule ℂ V, (∀ x ∈ I, T x = (κ c : ℂ) • x) ∧
      m c ≤ finrank ℂ I) :
    ∃ x : V, x ≠ 0 ∧ T x = (κ c₀ : ℂ) • x := by
  set b := hT.eigenvectorBasis (rfl : finrank ℂ V = finrank ℂ V)
  set e := hT.eigenvalues (rfl : finrank ℂ V = finrank ℂ V)
  suffices h : ∃ i, e i = κ c₀ by
    obtain ⟨i, hi⟩ := h
    refine ⟨b i, b.orthonormal.ne_zero i, ?_⟩
    rw [hT.apply_eigenvectorBasis]; simp [e] at hi; rw [hi]; rfl
  by_contra hne
  push Not at hne
  set S' := S.erase c₀
  let A : ι → Finset (Fin (finrank ℂ V)) := fun c ↦ univ.filter fun i ↦ e i = κ c
  have hA (c) (hc : c ∈ S') : m c ≤ #(A c) := by
    obtain ⟨I, hI1, hI2⟩ := hI c hc
    exact hI2.trans (finrank_le_card_of_eigen hT _ hI1)
  have hdisj : (S' : Set ι).PairwiseDisjoint A :=
    (disjoint_filter_eigen hT hκ).subset (by simp [S'])
  set B := S'.biUnion A
  have hcard : #B = ∑ c ∈ S', #(A c) := card_biUnion hdisj
  have hdim' : finrank ℂ V = 1 + ∑ c ∈ S', m c := by rw [hdim, ← add_sum_erase _ _ hc₀, hm₀]
  have hBc : #Bᶜ + #B = finrank ℂ V := by rw [card_compl_add_card]; simp
  -- the trace as a real identity
  have htr' : ∑ i, e i = κ c₀ + ∑ c ∈ S', κ c * m c := by
    have := (trace_eq_sum_eigenvalues hT).symm.trans htr
    rw [← add_sum_erase _ _ hc₀, hm₀, Nat.cast_one, mul_one] at this
    exact_mod_cast this
  have hsplit : ∑ i, e i = ∑ c ∈ S', κ c * #(A c) + ∑ i ∈ Bᶜ, e i := by
    rw [← sum_add_sum_compl B, sum_biUnion hdisj]
    congr 1
    refine sum_congr rfl fun c _ ↦ ?_
    rw [sum_congr rfl fun i hi ↦ (mem_filter.1 hi).2, sum_const, nsmul_eq_mul, mul_comm]
  have hsum_le : ∑ c ∈ S', m c ≤ ∑ c ∈ S', #(A c) := sum_le_sum hA
  rcases (Bᶜ).eq_empty_or_nonempty with hE | ⟨i, hi⟩
  · -- `∑ (#A - m) = 1`: one `c₁ ≠ c₀` carries an extra eigenvalue `κ c₁ = κ c₀`
    rw [hE, card_empty] at hBc
    set δ : ι → ℕ := fun c ↦ #(A c) - m c
    have hδ : ∑ c ∈ S', δ c = 1 := by
      have : ∑ c ∈ S', (δ c + m c) = ∑ c ∈ S', #(A c) :=
        sum_congr rfl fun c hc ↦ Nat.sub_add_cancel (hA c hc)
      rw [sum_add_distrib] at this; omega
    obtain ⟨c₁, hc₁, hδ₁⟩ := exists_ne_zero_of_sum_ne_zero (s := S') (f := δ) (by omega)
    have hδ₁' : δ c₁ = 1 := le_antisymm (hδ ▸ single_le_sum (by simp) hc₁) (by omega)
    have hrest : ∀ c ∈ S'.erase c₁, δ c = 0 := by
      have := add_sum_erase S' δ hc₁
      rw [hδ, hδ₁'] at this
      exact sum_eq_zero_iff.1 (by omega)
    have hreal : ∑ c ∈ S', κ c * #(A c) = ∑ c ∈ S', κ c * m c + κ c₁ := by
      have : ∀ c ∈ S', κ c * (#(A c) : ℝ) = κ c * m c + κ c * δ c := fun c hc ↦ by
        simp only [δ]; rw [Nat.cast_sub (hA c hc)]; ring
      rw [sum_congr rfl this, sum_add_distrib]
      congr 1
      rw [← add_sum_erase S' (fun c ↦ κ c * (δ c : ℝ)) hc₁,
        sum_eq_zero fun c hc ↦ by rw [hrest c hc]; simp]
      rw [hδ₁']; simp
    have hκ₁ : κ c₁ = κ c₀ := by
      rw [hsplit, hE, sum_empty, add_zero, hreal] at htr'; linarith
    exact (mem_erase.1 hc₁).1 (hκ (mem_of_mem_erase hc₁) hc₀ hκ₁)
  · -- one extra index `i`, and all the `m c` are attained exactly
    have hB1 : #Bᶜ = 1 := by
      have := card_pos.2 ⟨i, hi⟩; omega
    have hfeq := (sum_eq_sum_iff_of_le hA).1 (by omega)
    obtain ⟨j, hj⟩ := card_eq_one.1 hB1
    have : ∑ c ∈ S', κ c * #(A c) = ∑ c ∈ S', κ c * m c :=
      sum_congr rfl fun c hc ↦ by rw [hfeq c hc]
    rw [hsplit, this, hj, sum_singleton] at htr'
    exact hne j (by linarith)

end LA

/-! ### `Ω` on highest vectors, and transport along an intertwining equivalence -/

section Transport

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
  {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-- `Ω` preserves `K`-highest vectors of a given weight. -/
lemma casimir_mem_hiSpace {σ : GlModule n M} {l : HCParam ε} {ν : n → ℤ} {x : M} (hx : x ∈ hiSpace σ l ν) :
    σ.casimirK 1 x ∈ hiSpace σ l ν := by
  have hc : ∀ a b : n, Commute (σ.E a b) (σ.casimirK 1) :=
    fun a b ↦ GlModule.commute_E_casimirK (ε := (1 : n → ℤˣ)) rfl
  refine ⟨fun a ↦ ?_, fun a b hab hlt ↦ ?_⟩
  · rw [← mul_apply_eq_comp, (hc a a).eq, mul_apply_eq_comp, hx.1 a, map_smul]
  · rw [← mul_apply_eq_comp, (hc a b).eq, mul_apply_eq_comp, hx.2 a b hab hlt, map_zero]

/-- `Ω` on `H[ν-hi]`. -/
def casimirOn (σ : GlModule n M) (l : HCParam ε) (ν : n → ℤ) : Module.End ℂ (hiSpace σ l ν) :=
  (σ.casimirK 1).restrict fun _ hx ↦ casimir_mem_hiSpace hx

/-- The `gl n`-module carried along a linear equivalence. -/
def transport (τ : GlModule n M) (e : M ≃ₗ[ℂ] N) : GlModule n N where
  ρ := e.conj.toLinearMap ∘ₗ τ.ρ
  map_bracket X Y := by
    ext v; simp [LinearEquiv.conj_apply, τ.map_bracket]

lemma transport_apply (τ : GlModule n M) (e : M ≃ₗ[ℂ] N) (X : Matrix n n ℂ) (v : M) :
    transport τ e X (e v) = e (τ X v) := by
  simp [transport, LinearEquiv.conj_apply]

variable {τ : GlModule n M} {σ : GlModule n N} {e : M ≃ₗ[ℂ] N}
  (he : ∀ (X : Matrix n n ℂ) (v : M), σ X (e v) = e (τ X v))
include he

lemma casimir_intertwine (r : n → n → Prop) [DecidableRel r] (v : M) :
    σ.casimir r (e v) = e (τ.casimir r v) := by
  simp only [GlModule.casimir, LinearMap.sum_apply, mul_apply_eq_comp, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [GlModule.E, GlModule.E, he, he]

lemma mem_hiSpace_intertwine {l : HCParam ε} {ν : n → ℤ} {v : M} :
    e v ∈ hiSpace σ l ν ↔ v ∈ hiSpace τ l ν := by
  simp only [mem_hiSpace, HCParam.IsKHighest, GlModule.IsCompactPrimitive, GlModule.E, he,
    ← map_smul, e.injective.eq_iff, map_eq_zero_iff _ e.injective]

/-- `e` restricted to highest vectors. -/
def hiEquiv (l : HCParam ε) (ν : n → ℤ) : hiSpace τ l ν ≃ₗ[ℂ] hiSpace σ l ν :=
  e.ofSubmodules _ _ (by
    ext x
    refine ⟨?_, fun hx ↦ ⟨e.symm x, ?_, by simp⟩⟩
    · rintro ⟨v, hv, rfl⟩; exact (mem_hiSpace_intertwine he).2 hv
    · change e.symm x ∈ hiSpace τ l ν
      rw [← mem_hiSpace_intertwine he]; simpa using hx)

lemma trace_casimirOn_intertwine (l : HCParam ε) (ν : n → ℤ) :
    LinearMap.trace ℂ _ (casimirOn σ l ν) = LinearMap.trace ℂ _ (casimirOn τ l ν) := by
  rw [← LinearMap.trace_conj' (casimirOn τ l ν) (hiEquiv he l ν)]
  congr 1
  ext ⟨x, hx⟩
  obtain ⟨v, rfl⟩ := e.surjective x
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  change σ.casimirK 1 (e v) = (e (τ.casimirK 1 (e.symm (e v))))
  rw [casimir_intertwine he, e.symm_apply_apply]

lemma filtration_zero_intertwine (x : M) :
    σ.filtration ε (e x) 0 = (τ.filtration ε x 0).map (e : M →ₗ[ℂ] N) := by
  apply le_antisymm
  · refine sInf_le ⟨⟨x, GlModule.self_mem_filtration, rfl⟩, fun a b hab ↦ ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨τ.E a b v, GlModule.E_mem_filtration hv hab, (he _ v).symm⟩
  · rintro _ ⟨v, hv, rfl⟩
    have : τ.filtration ε x 0 ≤ (σ.filtration ε (e x) 0).comap e.toLinearMap := by
      refine sInf_le ⟨(GlModule.self_mem_filtration (ρ := σ) (ε := ε) (x := e x) (s := 0) :), fun a b hab w hw ↦ ?_⟩
      change e (τ.E a b w) ∈ σ.filtration ε (e x) 0
      rw [show e (τ.E a b w) = σ.E a b (e w) from (he _ w).symm]
      exact GlModule.E_mem_filtration hw hab
    exact this hv

end Transport

/-! ### A `gl n`-module with an invariant inner product -/

section Skew

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The inner product of `H` is `𝔲(ε)`-invariant for `σ`: `E_ab† = ε_a ε_b E_ba`. -/
def IsSkew (ε : n → ℤˣ) (σ : GlModule n H) : Prop :=
  ∀ (a b : n) (v w : H), inner ℂ (σ.E a b v) w = ((ε a * ε b).val : ℂ) * inner ℂ v (σ.E b a w)

variable {σ : GlModule n H}

lemma units_sq (u : ℤˣ) : ((u.val : ℂ)) * (u.val : ℂ) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp

/-- `Ω` is symmetric. -/
lemma IsSkew.inner_casimir (hσ : IsSkew ε σ) (x y : H) :
    inner ℂ (σ.casimirK 1 x) y = inner ℂ x (σ.casimirK 1 y) := by
  simp only [GlModule.casimir, LinearMap.sum_apply, mul_apply_eq_comp,
    sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hσ, hσ, ← mul_assoc, mul_comm (ε b), units_sq, one_mul]

lemma IsSkew.inner_eq_zero (hσ : IsSkew ε σ) {x y : H} {κ κ' : ℝ}
    (hx : σ.casimirK 1 x = (κ : ℂ) • x) (hy : σ.casimirK 1 y = (κ' : ℂ) • y) (hne : κ ≠ κ') :
    inner ℂ x y = 0 := by
  have h := hσ.inner_casimir x y
  rw [hx, hy, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h
  have : ((κ : ℂ) - κ') * inner ℂ x y = 0 := by rw [sub_mul, h, sub_self]
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (by exact_mod_cast hne))

lemma IsSkew.isSymmetric_casimirOn (hσ : IsSkew ε σ) (l : HCParam ε) (ν : n → ℤ) :
    (casimirOn σ l ν).IsSymmetric := fun x y ↦ hσ.inner_casimir (x : H) y

/-- Parameters of the same order have the same `K`-highest vectors. -/
lemma isKHighest_of_sameOrder {M : Type*} [AddCommGroup M] [Module ℂ M] {ρ : GlModule n M}
    {l l' : HCParam ε} (h : SameOrder l l') {ν : n → ℤ} {x : M} (hx : l.IsKHighest ρ ν x) :
    l'.IsKHighest ρ ν x :=
  ⟨hx.1, fun a b hab hlt ↦ hx.2 a b hab ((h b a).2 hlt)⟩

omit [Fintype n] [DecidableEq n] in
lemma SameOrder.symm' {l l' : n → ℤ} (h : SameOrder l l') : SameOrder l' l := fun i j ↦ (h i j).symm

/-- **GNS for an eigenvector.** A `K`-highest vector `z` of weight `Λ(l')` with `Ω z = κ(l') z`
gives a `gl n`-map `M(l') → H`, `c_λ ↦ z`, isometric up to `⟪z, z⟫`, into `U(𝔤) z`. -/
theorem exists_gns_of_eigen [Nonempty n] (hσ : IsSkew ε σ) {l' : HCParam ε} {A : ℕ}
    (hg : l'.HasLargeGap A) {z : H} (hz : l'.IsKHighest σ l'.lowestKType z)
    (hΩ : σ.casimirK 1 z = (l'.casimirValue : ℂ) • z) :
    ∃ φ : l'.DsModule →ₗ[ℂ] H, φ l'.dsGenerator = z ∧
      (∀ (a b : n) (v : l'.DsModule), φ (l'.dsAction.E a b v) = σ.E a b (φ v)) ∧
      (∀ u v : l'.DsModule, inner ℂ (φ u) (φ v) = inner ℂ z z * inner ℂ u v) ∧
      ∀ v, φ v ∈ σ.filtration 1 z 0 := by
  set G := σ.filtration 1 z 0
  set ρ := σ.generatedModule z
  have hρ : IsUnitaryCasimirGe l' ρ := by
    refine ⟨fun a b v w ↦ ?_, fun y ↦ ?_⟩
    · simp only [Submodule.coe_inner]; exact hσ a b v w
    · rw [GlModule.casimirK_generatedModule hΩ y, inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp [← Complex.ofReal_pow]
  let x₀ : G := ⟨z, GlModule.self_mem_filtration⟩
  have hx₀ : l'.IsKHighest ρ l'.lowestKType x₀ :=
    ⟨fun a ↦ Subtype.ext (hz.1 a), fun a b h1 h2 ↦ Subtype.ext (hz.2 a b h1 h2)⟩
  obtain ⟨φ₀, h0, hE, hinner⟩ := exists_gns hρ hg hx₀
  refine ⟨G.subtype ∘ₗ φ₀, by simp [h0, x₀], fun a b v ↦ ?_, fun u v ↦ ?_, fun v ↦ (φ₀ v).2⟩
  · simp only [LinearMap.comp_apply, hE]; rfl
  · simpa [Submodule.coe_inner] using hinner u v

/-- **The image of `M(l')[ν-hi]`.** Under the GNS map of a nonzero eigenvector `z`, the `K`-highest
vectors of weight `ν` of `M(l')` give a subspace of `H[ν-hi]` of dimension `m_{l'}(ν)`, in the
`κ(l')`-eigenspace of `Ω` and inside `U(𝔤) z`. -/
theorem exists_image [Nonempty n] (hσ : IsSkew ε σ) {l l' : HCParam ε} {A : ℕ}
    (hg : l'.HasLargeGap A) (hord : SameOrder l l') {z : H} (hz0 : z ≠ 0)
    (hz : l'.IsKHighest σ l'.lowestKType z) (hΩ : σ.casimirK 1 z = (l'.casimirValue : ℂ) • z)
    (ν : n → ℤ) :
    ∃ I : Submodule ℂ (hiSpace σ l ν),
      (∀ x ∈ I, casimirOn σ l ν x = (l'.casimirValue : ℂ) • x) ∧
      finrank ℂ I = finrank ℂ (l'.kHighestSpace ν) ∧ ∀ x ∈ I, (x : H) ∈ σ.filtration 1 z 0 := by
  obtain ⟨φ, -, hE, hin, hmem⟩ := exists_gns_of_eigen hσ hg hz hΩ
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have h := hin u u
    rw [hu, inner_zero_left] at h
    exact inner_self_eq_zero.1
      ((mul_eq_zero.1 h.symm).resolve_left (inner_self_ne_zero.2 hz0))
  set K := (l'.kHighestSpace ν).map φ
  have hle : K ≤ hiSpace σ l ν := by
    rintro _ ⟨v, hv, rfl⟩
    have hv' : l'.IsKHighest σ ν (φ v) :=
      ⟨fun a ↦ by rw [← hE, hv.1 a, map_smul], fun a b h1 h2 ↦ by rw [← hE, hv.2 a b h1 h2, map_zero]⟩
    exact isKHighest_of_sameOrder (SameOrder.symm' hord) hv'
  refine ⟨K.comap (hiSpace σ l ν).subtype, fun x hx ↦ ?_, ?_, fun x hx ↦ ?_⟩
  · obtain ⟨v, -, hv⟩ := hx
    have hv' : (x : H) = φ v := hv.symm
    apply Subtype.ext
    change σ.casimirK 1 x = _
    rw [Submodule.coe_smul, hv']
    exact GlModule.casimirK_eq_smul_of_mem_filtration (hmem v) hΩ
  · rw [(Submodule.comapSubtypeEquivOfLe hle).finrank_eq,
      ← (Submodule.equivMapOfInjective φ hinj _).finrank_eq]
  · obtain ⟨v, -, hv⟩ := hx
    have hv' : (x : H) = φ v := hv.symm
    rw [hv']; exact hmem v

/-- **Theorem OS, piece 1 (abstract).** In a `gl n`-module `H` with invariant inner product,
suppose that for each `c ∈ S` the space `H[Λ_c-hi]`, `Λ_c = Λ(L c)`, has dimension
`∑_{c'} m_{c'}(Λ_c)` and `Ω` has trace `∑_{c'} κ_{c'} m_{c'}(Λ_c)` on it, with distinct `κ_c`,
`m_c(Λ_c) = 1` and `m_{c'}(Λ_c) = 0` unless `c' = c` or `r c' < r c`. Then each `Λ_c` carries a
nonzero `K`-highest vector `z` with `Ω z = κ_c z`. -/
theorem exists_eigen_family [Nonempty n] (hσ : IsSkew ε σ) (l : HCParam ε) (r : n → ℤ)
    (S : Finset n) (L : n → HCParam ε) {A : ℕ} (hg : ∀ c ∈ S, (L c).HasLargeGap A)
    (hord : ∀ c ∈ S, SameOrder l (L c)) (hκ : Set.InjOn (fun c ↦ (L c).casimirValue) S)
    (hfin : ∀ c ∈ S, FiniteDimensional ℂ (hiSpace σ l (L c).lowestKType))
    (hdim : ∀ c ∈ S, finrank ℂ (hiSpace σ l (L c).lowestKType) =
      ∑ c' ∈ S, finrank ℂ ((L c').kHighestSpace (L c).lowestKType))
    (htr : ∀ c ∈ S, LinearMap.trace ℂ _ (casimirOn σ l (L c).lowestKType) =
      ∑ c' ∈ S, ((L c').casimirValue : ℂ) * finrank ℂ ((L c').kHighestSpace (L c).lowestKType))
    (hone : ∀ c ∈ S, finrank ℂ ((L c).kHighestSpace (L c).lowestKType) = 1)
    (hlow : ∀ c ∈ S, ∀ c' ∈ S, c' ≠ c →
      finrank ℂ ((L c').kHighestSpace (L c).lowestKType) ≠ 0 → r c' < r c) :
    ∀ c ∈ S, ∃ z : H, z ≠ 0 ∧ (L c).IsKHighest σ (L c).lowestKType z ∧
      σ.casimirK 1 z = ((L c).casimirValue : ℂ) • z := by
  classical
  suffices h : ∀ k : ℕ, ∀ c ∈ S, #(univ.filter fun i ↦ r i < r c) = k →
      ∃ z : H, z ≠ 0 ∧ (L c).IsKHighest σ (L c).lowestKType z ∧
        σ.casimirK 1 z = ((L c).casimirValue : ℂ) • z from fun c hc ↦ h _ c hc rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro c hc hk
  have := hfin c hc
  set ν := (L c).lowestKType
  have hT := hσ.isSymmetric_casimirOn l ν
  have hI : ∀ c' ∈ S.erase c, ∃ I : Submodule ℂ (hiSpace σ l ν),
      (∀ x ∈ I, casimirOn σ l ν x = ((L c').casimirValue : ℂ) • x) ∧
      finrank ℂ ((L c').kHighestSpace ν) ≤ finrank ℂ I := by
    intro c' hc'
    obtain ⟨hne, hc'S⟩ := mem_erase.1 hc'
    by_cases hm : finrank ℂ ((L c').kHighestSpace ν) = 0
    · exact ⟨⊥, fun x hx ↦ by rw [(Submodule.mem_bot ℂ).1 hx]; simp, by rw [hm]; exact Nat.zero_le _⟩
    have hlt := hlow c hc c' hc'S hne hm
    have hcard : #(univ.filter fun i ↦ r i < r c') < k := by
      rw [← hk]
      refine card_lt_card ⟨fun i hi ↦ ?_, fun hsub ↦ ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hi.trans hlt
      · have := hsub (by simp [hlt] : c' ∈ univ.filter fun i ↦ r i < r c)
        simp at this
    obtain ⟨z', hz0, hz', hΩ'⟩ := ih _ hcard c' hc'S rfl
    obtain ⟨I, hI1, hI2, -⟩ := exists_image hσ (hg c' hc'S) (hord c' hc'S) hz0 hz' hΩ' ν
    exact ⟨I, hI1, hI2.ge⟩
  obtain ⟨x, hx0, hx⟩ := exists_eigen_of_trace hT S (fun c ↦ (L c).casimirValue) hκ
    (fun c' ↦ finrank ℂ ((L c').kHighestSpace ν)) hc (hone c hc) (hdim c hc) (htr c hc) hI
  refine ⟨x, fun h ↦ hx0 (Subtype.ext h), isKHighest_of_sameOrder (hord c hc) x.2, ?_⟩
  exact congrArg Subtype.val hx

/-- **Spanning by highest vectors.** Let `F` be a finite-dimensional `𝔨`-stable subspace and `N` a
`𝔨`-stable subspace. If every nonzero weight vector of `F` killed by the compact raising operators
lies in `N`, then `F ≤ N`. (The orthogonal complement of `F ⊓ N` in `F` is `𝔨`-stable, so it is
`0` or contains such a vector.) -/
theorem le_of_highest_mem (hσ : IsSkew ε σ) (l : HCParam ε) (F N : Submodule ℂ H)
    [FiniteDimensional ℂ F]
    (hF : ∀ a b : n, ε a = ε b → F ∈ (σ.E a b).invtSubmodule)
    (hN : ∀ a b : n, ε a = ε b → N ∈ (σ.E a b).invtSubmodule)
    (hmem : ∀ v ∈ F, v ≠ 0 → ∀ μ : n → ℂ, (∀ a, σ.E a a v = μ a • v) →
      σ.IsCompactPrimitive l v → v ∈ N) : F ≤ N := by
  set G := F ⊓ N
  haveI : FiniteDimensional ℂ G := Submodule.finiteDimensional_of_le inf_le_left
  set P := F ⊓ Gᗮ
  haveI : FiniteDimensional ℂ P := Submodule.finiteDimensional_of_le inf_le_left
  have hP : P = ⊥ := by
    by_contra hne
    have hstab (a b : n) (hab : ε a = ε b) : P ∈ (σ.E a b).invtSubmodule := by
      rintro x ⟨hxF, hxG⟩
      refine ⟨hF a b hab hxF, ?_⟩
      change σ.E a b x ∈ Gᗮ
      rw [Submodule.mem_orthogonal']
      intro g hg
      rw [hσ, Submodule.inner_left_of_mem_orthogonal
        (⟨hF b a hab.symm hg.1, hN b a hab.symm hg.2⟩ : σ.E b a g ∈ G) hxG, mul_zero]
    obtain ⟨μ, v, hvP, hv0, hμ, hprim⟩ := l.exists_highest_vector P hne hstab
    have hvG : v ∈ G := ⟨hvP.1, hmem v hvP.1 hv0 μ hμ hprim⟩
    exact hv0 (inner_self_eq_zero.1 (Submodule.inner_left_of_mem_orthogonal hvG hvP.2))
  intro x hx
  have h1 : x - G.starProjection x ∈ P :=
    ⟨F.sub_mem hx ((inf_le_left : G ≤ F) (G.starProjection_apply_mem x)),
      G.sub_starProjection_mem_orthogonal x⟩
  rw [hP, Submodule.mem_bot, sub_eq_zero] at h1
  rw [h1]
  exact (inf_le_right : G ≤ N) (G.starProjection_apply_mem x)

end Skew

/-! ### The model of a unitary realisation -/

section Bridge

universe u

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {A : ℕ}
  {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] {W : Type*} [AddCommGroup W] [Module ℂ W]
  {π : USign ε →* X →L[ℂ] X} {B : X →L⋆[ℂ] X →L[ℂ] ℂ} {ι : W →ₗ[ℂ] X} {τ : GlModule n W}

/-- A realisation `ι` of `τ` in a unitary representation is modelled on an inner product space:
an equivalence `e : W ≃ H` with `⟪e v, e w⟫ = B (ι v) (ι w)`, carrying `τ` to an `IsSkew` module. -/
theorem exists_skew_model (hu : IsUnitaryRep A π B) (hd : IsDerivedAction π ι τ)
    (hinj : Function.Injective ι) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (e : W ≃ₗ[ℂ] H),
      IsSkew ε (transport τ e) ∧ ∀ v w, inner ℂ (e v) (e w) = B (ι v) (ι w) := by
  obtain ⟨H₀, i1, i2, j, inner_j, -⟩ := hu.exists_innerProductSpace
  let f : W →ₗ[ℂ] H₀ := j.toLinearMap ∘ₗ ι
  have hf : Function.Injective f := j.injective.comp hinj
  let e : W ≃ₗ[ℂ] LinearMap.range f := LinearEquiv.ofInjective f hf
  have he : ∀ v w, inner ℂ (e v) (e w) = B (ι v) (ι w) := fun v w ↦ by
    rw [Submodule.coe_inner]; exact inner_j _ _
  refine ⟨LinearMap.range f, inferInstance, inferInstance, e, fun a b x y ↦ ?_, he⟩
  obtain ⟨v, rfl⟩ := e.surjective x
  obtain ⟨w, rfl⟩ := e.surjective y
  simp only [GlModule.E, transport_apply, he]
  exact hd.form_E_eq_sign_mul hu a b v w

end Bridge

/-! ### The shifted parameters `l_c = l + 2 e_c`, `c ∈ Reg⁺` -/

section Shift

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {l : HCParam ε}

/-- The gap hypothesis of the numerical input. -/
abbrev OSGap (l : HCParam ε) : Prop := l.HasGap (gapThreshold n (10 * Fintype.card n ^ 5) + 2)

variable (hg : OSGap l)
include hg

lemma OSGap.hasLargeGap : l.HasLargeGap (10 * Fintype.card n ^ 5) :=
  HasGap.mono' (HasGap.mono' hg)

lemma OSGap.sameOrder {c : n} (hc : c ∈ regSet l) : SameOrder l (shift l c) :=
  sameOrder_shift hg (mem_regSet.1 hc)

lemma OSGap.hasLargeGap_shift {c : n} (hc : c ∈ regSet l) :
    (shift l c).HasLargeGap (10 * Fintype.card n ^ 5) :=
  HasGap.mono' (hasGap_shift (h := gapThreshold n (10 * Fintype.card n ^ 5) + 1) hg
    (mem_regSet.1 hc))

lemma OSGap.hasLargeGap_shift_zero {c : n} (hc : c ∈ regSet l) : (shift l c).HasLargeGap 0 :=
  (hg.hasLargeGap_shift hc).mono (by simp [gapThreshold])

lemma OSGap.lowestKType_shift {c : n} (hc : c ∈ regSet l) :
    (shift l c).lowestKType = l.lowestKType + Pi.single c 1 :=
  New.KZ.lowestKType_shift (hg.sameOrder hc)

lemma OSGap.injOn_casimirValue :
    Set.InjOn (fun c ↦ (shift l c).casimirValue) (regSet l) := by
  intro c hc c' hc' h
  simp only at h
  rw [casimirValue_shift hg (hg.sameOrder hc), casimirValue_shift hg (hg.sameOrder hc')] at h
  have h1 := Orbital.two_mul_numeratorExponent hg c
  have h2 := Orbital.two_mul_numeratorExponent hg c'
  have : Orbital.numeratorExponent l c = Orbital.numeratorExponent l c' := by
    have : (Orbital.numeratorExponent l c : ℝ) = Orbital.numeratorExponent l c' := by linarith
    exact_mod_cast this
  exact hg.injective (by omega)

/-- The weight `Λ_c = Λ(l) + e_c` is `K`-dominant for `-l`. -/
lemma OSGap.isKDominant {c : n} (hc : c ∈ regSet l) :
    IsKDominant ε (-l) (shift l c).lowestKType :=
  ((hg.sameOrder hc).isKDominant_iff _).2
    (hasGap_shift (h := gapThreshold n (10 * Fintype.card n ^ 5) + 1) hg
      (mem_regSet.1 hc)).isKDominant_lowestKType

lemma OSGap.window {c : n} (hc : c ∈ regSet l) (i : n) :
    |(shift l c).lowestKType i - l.lowestKType i| ≤ 1 := by
  rw [hg.lowestKType_shift hc]
  simp only [Pi.add_apply, add_sub_cancel_left]
  by_cases h : i = c
  · subst h; simp
  · simp [h]

omit hg in
lemma lt_of_sub_mem_rootCone (hl : Function.Injective l) {c c' : n} (hne : c' ≠ c)
    (h : (Pi.single c 1 - Pi.single c' 1 : n → ℤ) ∈ l.rootCone) : l c' < l c := by
  by_contra hlt
  have hlt' : l c < l c' := lt_of_le_of_ne (not_lt.1 hlt) (hl.ne (Ne.symm hne))
  have := h (-l) fun i j hij ↦ by simp only [Pi.neg_apply]; omega
  simp only [dotProduct_sub, dotProduct_single, Pi.neg_apply, mul_one] at this
  omega

/-- `m_{c'}(Λ_c)` via Lemma M: `= 1` for `c' = c`, and `≠ 0` only if `l c' ≤ l c`. -/
lemma OSGap.mult [Nonempty n] {c c' : n} (hc : c ∈ regSet l) (hc' : c' ∈ regSet l) :
    (c' = c → finrank ℂ ((shift l c').kHighestSpace (shift l c).lowestKType) = 1) ∧
    (c' ≠ c → finrank ℂ ((shift l c').kHighestSpace (shift l c).lowestKType) ≠ 0 →
      l c' < l c) := by
  have : (shift l c').HasLargeGap (10 * Fintype.card n ^ 5) := hg.hasLargeGap_shift hc'
  have hdom : IsKDominant ε (-(shift l c')) ((shift l c).lowestKType : HCParam ε) :=
    ((hg.sameOrder hc').isKDominant_iff _).1 (hg.isKDominant hc)
  obtain ⟨-, -, h1, h0⟩ := Orbital.exists_kType_multiplicity_eq_finrank hdom
  refine ⟨fun h ↦ by subst h; exact h1 rfl, fun hne hm ↦ ?_⟩
  have := h0 hm
  rw [hg.lowestKType_shift hc, hg.lowestKType_shift hc', ← (hg.sameOrder hc').rootCone_eq] at this
  refine lt_of_sub_mem_rootCone hg.injective hne ?_
  convert this using 1
  abel

end Shift

/-! ### Theorem OS for `V ⊗ M(l)`: piece 1 -/

section OSV

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] {ε : n → ℤˣ} {l : HCParam ε}
  (hg : OSGap l)
include hg

lemma OSGap.finite_hiSpace (ν : n → ℤ) :
    Module.Finite ℂ (hiSpace (stdTensor l.dsAction) l ν) :=
  haveI : ∀ j, Module.Finite ℂ (hiSpace l.dsAction l (ν - Pi.single j 1)) :=
    fun j ↦ finite_hiSpace_dsAction hg _
  finite_hiSpace_stdTensor hg.injective

lemma OSGap.finrank_hi {c : n} (hc : c ∈ regSet l) :
    finrank ℂ (hiSpace (stdTensor l.dsAction) l (shift l c).lowestKType) =
      ∑ c' ∈ regSet l, finrank ℂ ((shift l c').kHighestSpace (shift l c).lowestKType) :=
  finrank_hiSpace_stdTensor_dsModule hg (hg.isKDominant hc) (hg.window hc)

lemma OSGap.trace_hi {c : n} (hc : c ∈ regSet l) :
    LinearMap.trace ℂ _ (casimirOn (stdTensor l.dsAction) l (shift l c).lowestKType) =
      ∑ c' ∈ regSet l, ((shift l c').casimirValue : ℂ) *
        finrank ℂ ((shift l c').kHighestSpace (shift l c).lowestKType) :=
  trace_casimirHi_dsModule hg (hg.isKDominant hc) (hg.window hc)

/-- **Piece 1 for `V ⊗ M(l)`**, in any skew model `e` of `V ⊗ M(l)`: for each `c ∈ Reg⁺` a nonzero
`K`-highest vector of weight `Λ(l_c)` on which `Ω = κ(l_c)`. -/
theorem OSGap.exists_eigen {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : (n → l.DsModule) ≃ₗ[ℂ] H) (hσ : IsSkew ε (transport (stdTensor l.dsAction) e)) :
    ∃ z : n → (n → l.DsModule), ∀ c ∈ regSet l, z c ≠ 0 ∧
      (shift l c).IsKHighest (stdTensor l.dsAction) (shift l c).lowestKType (z c) ∧
      (stdTensor l.dsAction).casimirK 1 (z c) = ((shift l c).casimirValue : ℂ) • z c := by
  have he : ∀ (X : Matrix n n ℂ) (v : n → l.DsModule),
      transport (stdTensor l.dsAction) e X (e v) = e (stdTensor l.dsAction X v) :=
    transport_apply (stdTensor l.dsAction) e
  have hfin (c) (_ : c ∈ regSet l) :
      FiniteDimensional ℂ (hiSpace (transport (stdTensor l.dsAction) e) l (shift l c).lowestKType) :=
    haveI := hg.finite_hiSpace (shift l c).lowestKType
    Module.Finite.equiv (hiEquiv (τ := stdTensor l.dsAction) he l (shift l c).lowestKType)
  have key := exists_eigen_family hσ l l (regSet l) (shift l) (A := 10 * Fintype.card n ^ 5)
    (fun c hc ↦ hg.hasLargeGap_shift hc) (fun c hc ↦ hg.sameOrder hc) hg.injOn_casimirValue hfin
    (fun c hc ↦ ((hiEquiv he l _).finrank_eq).symm.trans (hg.finrank_hi hc))
    (fun c hc ↦ (trace_casimirOn_intertwine he l _).trans (hg.trace_hi hc))
    (fun c hc ↦ (hg.mult hc hc).1 rfl) (fun c hc c' hc' hne hm ↦ (hg.mult hc hc').2 hne hm)
  choose! zH hzH using key
  refine ⟨fun c ↦ e.symm (zH c), fun c hc ↦ ?_⟩
  obtain ⟨h0, hhi, hΩ⟩ := hzH c hc
  refine ⟨by simpa using h0, ?_, ?_⟩
  · have : e (e.symm (zH c)) ∈ hiSpace (transport (stdTensor l.dsAction) e) (shift l c)
        (shift l c).lowestKType := by rw [e.apply_symm_apply]; exact hhi
    exact (mem_hiSpace_intertwine he).1 this
  · apply e.injective
    have h1 := casimir_intertwine (τ := stdTensor l.dsAction) he
      (fun a b ↦ (1 : n → ℤˣ) a = (1 : n → ℤˣ) b) (e.symm (zH c))
    rw [e.apply_symm_apply] at h1
    change e ((stdTensor l.dsAction).casimirK 1 (e.symm (zH c))) =
      e (((shift l c).casimirValue : ℂ) • e.symm (zH c))
    rw [map_smul, e.apply_symm_apply, ← h1]
    exact hΩ

/-! ### Piece 2 for `V ⊗ M(l)`: generation and highest vectors of `V ⊗ U(𝔨) c_λ` -/

omit [Nonempty n] hg in
/-- `V ⊗ M(l)` is generated by the `e_j ⊗ c_λ`. -/
lemma eq_top_of_single_mem (N : Submodule ℂ (n → l.DsModule))
    (hN : ∀ a b : n, N ∈ ((stdTensor l.dsAction).E a b).invtSubmodule)
    (hgen : ∀ j, Pi.single j l.dsGenerator ∈ N) : N = ⊤ := by
  let P : Submodule ℂ l.DsModule := ⨅ j, N.comap (LinearMap.single ℂ (fun _ ↦ l.DsModule) j)
  have hP (v : l.DsModule) : v ∈ P ↔ ∀ j, Pi.single j v ∈ N := by
    simp [P, Submodule.mem_iInf]
  have hstab (a b : n) (v : l.DsModule) (hv : v ∈ P) : l.dsAction.E a b v ∈ P := by
    rw [hP] at hv ⊢
    intro j
    have h1 : (stdTensor l.dsAction).E a b (Pi.single j v) ∈ N := hN a b (hv j)
    have heq : Pi.single j (l.dsAction.E a b v) =
        (stdTensor l.dsAction).E a b (Pi.single j v) +
          (-1 : ℂ) • (if b = j then (Pi.single a v : n → l.DsModule) else 0) := by
      funext i
      rw [Pi.add_apply, Pi.smul_apply, stdTensor_E_apply]
      by_cases hij : i = j <;> by_cases hia : i = a <;> by_cases hb : b = j <;> subst_vars <;>
        simp [*, neg_smul, smul_eq_mul] <;> abel
    have h2 : (if b = j then (Pi.single a v : n → l.DsModule) else 0) ∈ N := by
      split_ifs with hb
      · exact hv a
      · exact N.zero_mem
    rw [heq]
    exact N.add_mem h1 (N.smul_mem _ h2)
  have hfil (t : ℕ) : l.dsAction.filtration ε l.dsGenerator t ≤ P := by
    induction t with
    | zero =>
      exact sInf_le ⟨(hP _).2 hgen, fun a b _ v hv ↦ hstab a b v hv⟩
    | succ t ih =>
      refine sup_le ih (iSup₂_le fun a b ↦ ?_)
      rintro _ ⟨v, hv, rfl⟩
      exact hstab a b v (ih hv)
  rw [eq_top_iff]
  intro ξ _
  rw [← Finset.univ_sum_single ξ]
  refine N.sum_mem fun j _ ↦ ?_
  obtain ⟨t, ht⟩ := HCParam.mem_iSup_filtration_dsGenerator (ξ j)
  exact (hP _).1 (hfil t ht) j

/-- A nonzero weight vector of `U(𝔨) c_λ` killed by the compact raising operators has weight `Λ`. -/
lemma OSGap.weight_eq_of_mem_filtration_zero {v : l.DsModule}
    (hv : v ∈ l.dsAction.filtration ε l.dsGenerator 0) (hv0 : v ≠ 0) {μ : n → ℂ}
    (hμ : ∀ a, l.dsAction.E a a v = μ a • v) (hprim : l.dsAction.IsCompactPrimitive l v) (a : n) :
    μ a = l.lowestKType a := by
  have hA := hg.hasLargeGap
  have hU : IsUnitaryCasimirGe l l.dsAction := hA.isUnitaryCasimirGe
  have hc := isKHighest_dsGenerator hA
  have hne : inner ℂ l.dsGenerator v ≠ 0 := by
    intro h0
    have hle := hc.filtration_le_of_word_mem (s := 0) (innerSLFlip ℂ v).ker ?_ ?_
    · have := hle hv
      simp at this
      exact hv0 this
    · intro a b hab hlt y hy
      simp_all [hU.inner_E_left, hprim b a hab.symm hlt]
    · intro w hw
      rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hw)]
      simpa [GlModule.word] using h0
  have h1 := hU.inner_E_left a a l.dsGenerator v
  rw [hc.1 a, hμ a, inner_smul_left, inner_smul_right] at h1
  have hs : (((ε a * ε a).val : ℤ) : ℂ) = 1 := by rw [Units.val_mul, Int.cast_mul, units_sq]
  rw [hs, one_mul] at h1
  simp only [map_intCast] at h1
  exact (mul_right_cancel₀ hne h1).symm

/-- A nonzero weight vector of `V ⊗ U(𝔨) c_λ` killed by the compact raising operators is
`K`-highest of weight `Λ + e_j` for some `j` (its lowest nonzero component is highest in
`U(𝔨) c_λ`, `New.KZ.component_isKHighest`). -/
lemma OSGap.exists_hi_of_mem_F {ξ : n → l.DsModule}
    (hξ : ∀ i, ξ i ∈ l.dsAction.filtration ε l.dsGenerator 0) (hξ0 : ξ ≠ 0) {μ : n → ℂ}
    (hμ : ∀ a, (stdTensor l.dsAction).E a a ξ = μ a • ξ)
    (hprim : (stdTensor l.dsAction).IsCompactPrimitive l ξ) :
    ∃ j, ξ ∈ hiSpace (stdTensor l.dsAction) l (l.lowestKType + Pi.single j 1) := by
  classical
  obtain ⟨j, hjT, hjmin⟩ := (univ.filter fun i ↦ ξ i ≠ 0).exists_min_image l (by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hξ0; exact ⟨i, by simpa using hi⟩)
  have hj0 : ξ j ≠ 0 := by simpa using hjT
  have hlow : ∀ i, l i < l j → ξ i = 0 := fun i hi ↦ by
    by_contra h; exact absurd (hjmin i (by simpa using h)) (not_le.2 hi)
  have hwt (a : n) : l.dsAction.E a a (ξ j) = (μ a - (Pi.single j 1 : n → ℂ) a) • ξ j := by
    have := congrFun (hμ a) j
    rw [stdTensor_E_apply, Pi.smul_apply] at this
    by_cases hja : j = a
    · subst hja; simp only [ite_true, Pi.single_eq_same] at this ⊢
      rw [sub_smul, one_smul, ← this]; abel
    · simp only [hja, ite_false, zero_add] at this
      simp [Pi.single_apply, Ne.symm hja, this]
  have hpr : l.dsAction.IsCompactPrimitive l (ξ j) := by
    intro a b hab hlt
    have := congrFun (hprim a b hab hlt) j
    rw [stdTensor_E_apply, Pi.zero_apply] at this
    by_cases hja : j = a
    · subst hja; simpa [hlow b hlt] using this
    · simpa [hja] using this
  refine ⟨j, fun a ↦ ?_, hprim⟩
  rw [hμ a]
  congr 1
  have := hg.weight_eq_of_mem_filtration_zero (hξ j) hj0 hwt hpr a
  by_cases h : a = j
  · subst h; simp at this ⊢; linear_combination this
  · simp [h] at this ⊢; exact this

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (e : (n → l.DsModule) ≃ₗ[ℂ] H)

omit hg in
lemma model_intertwine (X : Matrix n n ℂ) (v : n → l.DsModule) :
    transport (stdTensor l.dsAction) e X (e v) = e (stdTensor l.dsAction X v) :=
  transport_apply _ e X v

omit hg in
lemma model_facts {z : n → l.DsModule} {c : n} (h0 : z ≠ 0)
    (hhi : (shift l c).IsKHighest (stdTensor l.dsAction) (shift l c).lowestKType z)
    (hΩ : (stdTensor l.dsAction).casimirK 1 z = ((shift l c).casimirValue : ℂ) • z) :
    e z ≠ 0 ∧ (shift l c).IsKHighest (transport (stdTensor l.dsAction) e)
      (shift l c).lowestKType (e z) ∧
      (transport (stdTensor l.dsAction) e).casimirK 1 (e z) =
        ((shift l c).casimirValue : ℂ) • e z := by
  refine ⟨fun h ↦ h0 (e.injective (h.trans (map_zero e).symm)), (mem_hiSpace_intertwine (model_intertwine e)).2 hhi, ?_⟩
  rw [casimir_intertwine (τ := stdTensor l.dsAction) (model_intertwine e)
    (fun a b ↦ (1 : n → ℤˣ) a = (1 : n → ℤˣ) b) z]
  change e ((stdTensor l.dsAction).casimirK 1 z) = _
  rw [hΩ, map_smul]

/-- **Piece 2 for `V ⊗ M(l)`**: the modules generated by the `z_c` exhaust `V ⊗ M(l)`. -/
theorem OSGap.iSup_eq_top (hσ : IsSkew ε (transport (stdTensor l.dsAction) e))
    {z : n → (n → l.DsModule)}
    (hz : ∀ c ∈ regSet l, z c ≠ 0 ∧
      (shift l c).IsKHighest (stdTensor l.dsAction) (shift l c).lowestKType (z c) ∧
      (stdTensor l.dsAction).casimirK 1 (z c) = ((shift l c).casimirValue : ℂ) • z c)
    (hdom : ∀ (ν : n → ℤ) (ξ : n → l.DsModule), ξ ≠ 0 →
      l.IsKHighest (stdTensor l.dsAction) ν ξ → IsKDominant ε (-l) ν) :
    ⨆ c ∈ regSet l, (stdTensor l.dsAction).filtration 1 (z c) 0 = ⊤ := by
  classical
  have he := model_intertwine e
  set N := ⨆ c ∈ regSet l, (stdTensor l.dsAction).filtration 1 (z c) 0 with hNdef
  have hNstab (a b : n) : N ∈ ((stdTensor l.dsAction).E a b).invtSubmodule := by
    rw [Module.End.mem_invtSubmodule]
    refine iSup₂_le fun c hc x hx ↦ ?_
    exact Submodule.mem_iSup_of_mem c (Submodule.mem_iSup_of_mem hc
      (GlModule.E_mem_filtration hx rfl))
  apply eq_top_of_single_mem N hNstab
  intro j
  -- `F = V ⊗ U(𝔨) c_λ` in the model
  set F0 := l.dsAction.filtration ε l.dsGenerator 0
  have := hg.hasLargeGap
  have : FiniteDimensional ℂ F0 :=
    (isKHighest_dsGenerator hg.hasLargeGap).finite_filtration hg.hasLargeGap.isUnitaryCasimirGe 0
  let G : (n → F0) →ₗ[ℂ] H :=
    e.toLinearMap ∘ₗ LinearMap.pi fun i ↦ F0.subtype ∘ₗ LinearMap.proj i
  have hG (x : H) : x ∈ LinearMap.range G ↔ ∃ ξ : n → l.DsModule, (∀ i, ξ i ∈ F0) ∧ e ξ = x := by
    constructor
    · rintro ⟨f, rfl⟩; exact ⟨fun i ↦ f i, fun i ↦ (f i).2, rfl⟩
    · rintro ⟨ξ, hξ, rfl⟩; exact ⟨fun i ↦ ⟨ξ i, hξ i⟩, rfl⟩
  have hle := le_of_highest_mem hσ l (LinearMap.range G) (N.map (e : _ →ₗ[ℂ] H))
    (fun a b hab x hx ↦ by
      obtain ⟨ξ, hξ, rfl⟩ := (hG x).1 hx
      refine (hG _).2 ⟨_, fun i ↦ ?_, (he _ ξ).symm⟩
      rw [← GlModule.E, stdTensor_E_apply]
      refine F0.add_mem ?_ (GlModule.E_mem_filtration (hξ i) hab)
      split_ifs
      · exact hξ b
      · exact F0.zero_mem)
    (fun a b _ x hx ↦ by
      obtain ⟨w, hw, rfl⟩ := hx
      exact ⟨_, hNstab a b hw, (he _ w).symm⟩)
    (fun x hx hx0 μ hμ hprim ↦ by
      obtain ⟨ξ, hξ, rfl⟩ := (hG x).1 hx
      have hμ' (a : n) : (stdTensor l.dsAction).E a a ξ = μ a • ξ :=
        e.injective (by rw [map_smul, ← hμ a]; exact (he _ ξ).symm)
      have hprim' : (stdTensor l.dsAction).IsCompactPrimitive l ξ := fun a b hab hlt ↦
        e.injective (by rw [map_zero, ← hprim a b hab hlt]; exact (he _ ξ).symm)
      have hξ0 : ξ ≠ 0 := by rintro rfl; exact hx0 (map_zero e)
      obtain ⟨k, hk⟩ := hg.exists_hi_of_mem_F hξ hξ0 hμ' hprim'
      set ν := l.lowestKType + Pi.single k 1
      have hν := hdom ν ξ hξ0 hk
      have hwin (i : n) : |ν i - l.lowestKType i| ≤ 1 := by
        simp only [ν, Pi.add_apply, add_sub_cancel_left]
        by_cases h : i = k
        · subst h; simp
        · simp [h]
      -- the model of `(V ⊗ M(l))[ν-hi]`, and the images of the `M(l_c)[ν-hi]`
      have := hg.finite_hiSpace ν
      have : FiniteDimensional ℂ (hiSpace (transport (stdTensor l.dsAction) e) l ν) :=
        Module.Finite.equiv (hiEquiv (τ := stdTensor l.dsAction) he l ν)
      have hI : ∀ c ∈ regSet l, ∃ I : Submodule ℂ (hiSpace (transport (stdTensor l.dsAction) e) l ν),
          (∀ y ∈ I, casimirOn (transport (stdTensor l.dsAction) e) l ν y =
            ((shift l c).casimirValue : ℂ) • y) ∧
          finrank ℂ I = finrank ℂ ((shift l c).kHighestSpace ν) ∧
          ∀ y ∈ I, (y : H) ∈ (transport (stdTensor l.dsAction) e).filtration 1 (e (z c)) 0 := by
        intro c hc
        obtain ⟨h0, hhi, hΩ⟩ := model_facts e (hz c hc).1 (hz c hc).2.1 (hz c hc).2.2
        exact exists_image hσ (hg.hasLargeGap_shift hc) (hg.sameOrder hc) h0 hhi hΩ ν
      choose! I hI1 hI2 hI3 using hI
      have htop := iSup_eq_top_of_finrank (hσ.isSymmetric_casimirOn l ν) (regSet l)
        (fun c ↦ (shift l c).casimirValue) hg.injOn_casimirValue
        (fun c ↦ finrank ℂ ((shift l c).kHighestSpace ν))
        (((hiEquiv (τ := stdTensor l.dsAction) he l ν).finrank_eq).symm.trans
          (finrank_hiSpace_stdTensor_dsModule hg hν hwin))
        I hI1 (fun c hc ↦ (hI2 c hc).ge)
      have hsub : (⨆ c ∈ regSet l, I c) ≤
          (N.map (e : _ →ₗ[ℂ] H)).comap (hiSpace (transport (stdTensor l.dsAction) e) l ν).subtype := by
        refine iSup₂_le fun c hc y hy ↦ ?_
        have := hI3 c hc y hy
        rw [filtration_zero_intertwine he] at this
        exact Submodule.map_mono (le_iSup₂ (f := fun c (_ : c ∈ regSet l) ↦
          (stdTensor l.dsAction).filtration 1 (z c) 0) c hc) this
      have hmemν : e ξ ∈ hiSpace (transport (stdTensor l.dsAction) e) l ν :=
        (mem_hiSpace_intertwine he).2 hk
      have := hsub (htop ▸ Submodule.mem_top : (⟨e ξ, hmemν⟩ : hiSpace _ l ν) ∈ ⨆ c ∈ regSet l, I c)
      exact this)
  have hsingle : e (Pi.single j l.dsGenerator) ∈ LinearMap.range G := by
    refine (hG _).2 ⟨_, fun i ↦ ?_, rfl⟩
    by_cases h : i = j
    · subst h; simpa using GlModule.self_mem_filtration
    · simpa [h] using F0.zero_mem
  obtain ⟨w, hw, hwe⟩ := hle hsingle
  rwa [e.injective hwe] at hw

omit hg in
lemma model_casimir (x : n → l.DsModule) :
    (transport (stdTensor l.dsAction) e).casimirK 1 (e x) =
      e ((stdTensor l.dsAction).casimirK 1 x) :=
  casimir_intertwine (τ := stdTensor l.dsAction) (model_intertwine e)
    (fun a b ↦ (1 : n → ℤˣ) a = (1 : n → ℤˣ) b) x

end OSV

/-! ### Models of a general realisation -/

section Model

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
  {W H : Type*} [AddCommGroup W] [Module ℂ W] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (τ : GlModule n W) (e : W ≃ₗ[ℂ] H)

lemma gmodel_casimir (x : W) : (transport τ e).casimirK 1 (e x) = e (τ.casimirK 1 x) :=
  casimir_intertwine (τ := τ) (transport_apply τ e)
    (fun a b ↦ (1 : n → ℤˣ) a = (1 : n → ℤˣ) b) x

lemma gmodel_facts {l' : HCParam ε} {z : W} (h0 : z ≠ 0)
    (hhi : l'.IsKHighest τ l'.lowestKType z)
    (hΩ : τ.casimirK 1 z = (l'.casimirValue : ℂ) • z) :
    e z ≠ 0 ∧ l'.IsKHighest (transport τ e) l'.lowestKType (e z) ∧
      (transport τ e).casimirK 1 (e z) = (l'.casimirValue : ℂ) • e z :=
  ⟨fun h ↦ h0 (e.injective (h.trans (map_zero e).symm)),
    (mem_hiSpace_intertwine (transport_apply τ e)).2 hhi, by rw [gmodel_casimir, hΩ, map_smul]⟩

/-- **Piece 1 in a model** (`exists_eigen_family` read back in `W`). -/
theorem exists_eigen_model [Nonempty n] (hσ : IsSkew ε (transport τ e)) (l : HCParam ε)
    (r : n → ℤ) (S : Finset n) (L : n → HCParam ε) {A : ℕ} (hg : ∀ c ∈ S, (L c).HasLargeGap A)
    (hord : ∀ c ∈ S, SameOrder l (L c)) (hκ : Set.InjOn (fun c ↦ (L c).casimirValue) S)
    (hfin : ∀ c ∈ S, Module.Finite ℂ (hiSpace τ l (L c).lowestKType))
    (hdim : ∀ c ∈ S, finrank ℂ (hiSpace τ l (L c).lowestKType) =
      ∑ c' ∈ S, finrank ℂ ((L c').kHighestSpace (L c).lowestKType))
    (htr : ∀ c ∈ S, LinearMap.trace ℂ _ (casimirOn τ l (L c).lowestKType) =
      ∑ c' ∈ S, ((L c').casimirValue : ℂ) * finrank ℂ ((L c').kHighestSpace (L c).lowestKType))
    (hone : ∀ c ∈ S, finrank ℂ ((L c).kHighestSpace (L c).lowestKType) = 1)
    (hlow : ∀ c ∈ S, ∀ c' ∈ S, c' ≠ c →
      finrank ℂ ((L c').kHighestSpace (L c).lowestKType) ≠ 0 → r c' < r c) :
    ∃ z : n → W, ∀ c ∈ S, z c ≠ 0 ∧ (L c).IsKHighest τ (L c).lowestKType (z c) ∧
      τ.casimirK 1 (z c) = ((L c).casimirValue : ℂ) • z c := by
  have he := transport_apply τ e
  have hfin' (c) (hc : c ∈ S) :
      FiniteDimensional ℂ (hiSpace (transport τ e) l (L c).lowestKType) :=
    haveI := hfin c hc
    Module.Finite.equiv (hiEquiv (τ := τ) he l (L c).lowestKType)
  have key := exists_eigen_family hσ l r S L hg hord hκ hfin'
    (fun c hc ↦ ((hiEquiv he l _).finrank_eq).symm.trans (hdim c hc))
    (fun c hc ↦ (trace_casimirOn_intertwine he l _).trans (htr c hc)) hone hlow
  choose! zH hzH using key
  refine ⟨fun c ↦ e.symm (zH c), fun c hc ↦ ?_⟩
  obtain ⟨h0, hhi, hΩ⟩ := hzH c hc
  refine ⟨by simpa using h0, ?_, ?_⟩
  · have : e (e.symm (zH c)) ∈ hiSpace (transport τ e) (L c) (L c).lowestKType := by
      rw [e.apply_symm_apply]; exact hhi
    exact (mem_hiSpace_intertwine he).1 this
  · apply e.injective
    rw [← gmodel_casimir, map_smul, e.apply_symm_apply]
    exact hΩ

end Model

/-! ### Theorem OS\* for `V* ⊗ M(l)`, given a unitary realisation -/

section ShiftNeg

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {l : HCParam ε}
  (hg : OSGap l)
include hg

lemma OSGap.sameOrderNeg {c : n} (hc : c ∈ regSetNeg l) : SameOrder l (shiftNeg l c) :=
  sameOrder_shiftNeg hg (mem_regSetNeg.1 hc)

lemma OSGap.hasLargeGap_shiftNeg {c : n} (hc : c ∈ regSetNeg l) :
    (shiftNeg l c).HasLargeGap (10 * Fintype.card n ^ 5) :=
  HasGap.mono' (hasGap_shiftNeg (h := gapThreshold n (10 * Fintype.card n ^ 5) + 1) hg
    (mem_regSetNeg.1 hc))

lemma OSGap.lowestKType_shiftNeg {c : n} (hc : c ∈ regSetNeg l) :
    (shiftNeg l c).lowestKType = l.lowestKType - Pi.single c 1 :=
  New.KZ.lowestKType_shiftNeg (hg.sameOrderNeg hc)

lemma OSGap.injOn_casimirValueNeg :
    Set.InjOn (fun c ↦ (shiftNeg l c).casimirValue) (regSetNeg l) := by
  intro c hc c' hc' h
  simp only at h
  rw [casimirValue_shiftNeg hg (hg.sameOrderNeg hc),
    casimirValue_shiftNeg hg (hg.sameOrderNeg hc')] at h
  have h1 := Orbital.two_mul_numeratorExponent hg c
  have h2 := Orbital.two_mul_numeratorExponent hg c'
  have : Orbital.numeratorExponent l c = Orbital.numeratorExponent l c' := by
    have : (Orbital.numeratorExponent l c : ℝ) = Orbital.numeratorExponent l c' := by linarith
    exact_mod_cast this
  exact hg.injective (by omega)

lemma OSGap.isKDominantNeg {c : n} (hc : c ∈ regSetNeg l) :
    IsKDominant ε (-l) (shiftNeg l c).lowestKType :=
  ((hg.sameOrderNeg hc).isKDominant_iff _).2
    (hasGap_shiftNeg (h := gapThreshold n (10 * Fintype.card n ^ 5) + 1) hg
      (mem_regSetNeg.1 hc)).isKDominant_lowestKType

lemma OSGap.windowNeg {c : n} (hc : c ∈ regSetNeg l) (i : n) :
    |(shiftNeg l c).lowestKType i - l.lowestKType i| ≤ 1 := by
  rw [hg.lowestKType_shiftNeg hc]
  simp only [Pi.sub_apply, sub_sub_cancel_left]
  by_cases h : i = c
  · subst h; simp
  · simp [h]

lemma OSGap.multNeg [Nonempty n] {c c' : n} (hc : c ∈ regSetNeg l) (hc' : c' ∈ regSetNeg l) :
    (c' = c → finrank ℂ ((shiftNeg l c').kHighestSpace (shiftNeg l c).lowestKType) = 1) ∧
    (c' ≠ c → finrank ℂ ((shiftNeg l c').kHighestSpace (shiftNeg l c).lowestKType) ≠ 0 →
      (-l) c' < (-l) c) := by
  have : (shiftNeg l c').HasLargeGap (10 * Fintype.card n ^ 5) := hg.hasLargeGap_shiftNeg hc'
  have hdom : IsKDominant ε (-(shiftNeg l c')) ((shiftNeg l c).lowestKType : HCParam ε) :=
    ((hg.sameOrderNeg hc').isKDominant_iff _).1 (hg.isKDominantNeg hc)
  obtain ⟨-, -, h1, h0⟩ := Orbital.exists_kType_multiplicity_eq_finrank hdom
  refine ⟨fun h ↦ by subst h; exact h1 rfl, fun hne hm ↦ ?_⟩
  have := h0 hm
  rw [hg.lowestKType_shiftNeg hc, hg.lowestKType_shiftNeg hc',
    ← (hg.sameOrderNeg hc').rootCone_eq] at this
  have := lt_of_sub_mem_rootCone hg.injective (Ne.symm hne) (by convert this using 1; abel)
  simp only [Pi.neg_apply]; omega

lemma OSGap.finite_hiSpaceNeg [Nonempty n] (ν : n → ℤ) :
    Module.Finite ℂ (hiSpace (dualTensor l.dsAction) l ν) := by
  have : ∀ j, Module.Finite ℂ (hiSpace l.dsAction l (ν + Pi.single j 1)) :=
    fun j ↦ finite_hiSpace_dsAction hg _
  have := finite_negT (σ := l.dsAction) (l := l) (μ := ν)
  have hl' : Function.Injective (-l) := fun a b h ↦ hg.injective (by simpa using h)
  rw [hiSpace_dualTensor]
  exact finite_hiSpace_stdTensor hl'

end ShiftNeg

section OSVdual

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] {ε : n → ℤˣ} {l : HCParam ε}
  (hg : OSGap l)
include hg

omit [Nonempty n] hg in
/-- `V* ⊗ M(l)` is generated by the `e_j* ⊗ c_λ`. -/
lemma eq_top_of_single_mem_dual (N : Submodule ℂ (n → l.DsModule))
    (hN : ∀ a b : n, N ∈ ((dualTensor l.dsAction).E a b).invtSubmodule)
    (hgen : ∀ j, Pi.single j l.dsGenerator ∈ N) : N = ⊤ := by
  let P : Submodule ℂ l.DsModule := ⨅ j, N.comap (LinearMap.single ℂ (fun _ ↦ l.DsModule) j)
  have hP (v : l.DsModule) : v ∈ P ↔ ∀ j, Pi.single j v ∈ N := by
    simp [P, Submodule.mem_iInf]
  have hstab (a b : n) (v : l.DsModule) (hv : v ∈ P) : l.dsAction.E a b v ∈ P := by
    rw [hP] at hv ⊢
    intro j
    have h1 : (dualTensor l.dsAction).E a b (Pi.single j v) ∈ N := hN a b (hv j)
    have heq : Pi.single j (l.dsAction.E a b v) =
        (dualTensor l.dsAction).E a b (Pi.single j v) +
          (if a = j then (Pi.single b v : n → l.DsModule) else 0) := by
      funext i
      rw [Pi.add_apply, dualTensor_E_apply]
      by_cases hij : i = j <;> by_cases hib : i = b <;> by_cases ha : a = j <;> subst_vars <;>
        simp [*] <;> abel
    have h2 : (if a = j then (Pi.single b v : n → l.DsModule) else 0) ∈ N := by
      split_ifs with ha
      · exact hv b
      · exact N.zero_mem
    rw [heq]
    exact N.add_mem h1 h2
  have hfil (t : ℕ) : l.dsAction.filtration ε l.dsGenerator t ≤ P := by
    induction t with
    | zero =>
      exact sInf_le ⟨(hP _).2 hgen, fun a b _ v hv ↦ hstab a b v hv⟩
    | succ t ih =>
      refine sup_le ih (iSup₂_le fun a b ↦ ?_)
      rintro _ ⟨v, hv, rfl⟩
      exact hstab a b v (ih hv)
  rw [eq_top_iff]
  intro ξ _
  rw [← Finset.univ_sum_single ξ]
  refine N.sum_mem fun j _ ↦ ?_
  obtain ⟨t, ht⟩ := HCParam.mem_iSup_filtration_dsGenerator (ξ j)
  exact (hP _).1 (hfil t ht) j

/-- A nonzero weight vector of `V* ⊗ U(𝔨) c_λ` killed by the compact raising operators is
`K`-highest of weight `Λ - e_j` for some `j` (its top nonzero component is highest in
`U(𝔨) c_λ`). -/
lemma OSGap.exists_hi_of_mem_F_dual {ξ : n → l.DsModule}
    (hξ : ∀ i, ξ i ∈ l.dsAction.filtration ε l.dsGenerator 0) (hξ0 : ξ ≠ 0) {μ : n → ℂ}
    (hμ : ∀ a, (dualTensor l.dsAction).E a a ξ = μ a • ξ)
    (hprim : (dualTensor l.dsAction).IsCompactPrimitive l ξ) :
    ∃ j, ξ ∈ hiSpace (dualTensor l.dsAction) l (l.lowestKType - Pi.single j 1) := by
  classical
  obtain ⟨j, hjT, hjmax⟩ := (univ.filter fun i ↦ ξ i ≠ 0).exists_max_image l (by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hξ0; exact ⟨i, by simpa using hi⟩)
  have hj0 : ξ j ≠ 0 := by simpa using hjT
  have hhigh : ∀ i, l j < l i → ξ i = 0 := fun i hi ↦ by
    by_contra h; exact absurd (hjmax i (by simpa using h)) (not_le.2 hi)
  have hwt (a : n) : l.dsAction.E a a (ξ j) = (μ a + (Pi.single j 1 : n → ℂ) a) • ξ j := by
    have := congrFun (hμ a) j
    rw [dualTensor_E_apply, Pi.smul_apply] at this
    by_cases hja : j = a
    · subst hja; simp only [ite_true, Pi.single_eq_same] at this ⊢
      rw [add_smul, one_smul, ← this]; abel
    · simp only [hja, ite_false, neg_zero, zero_add] at this
      simp [Pi.single_apply, Ne.symm hja, this]
  have hpr : l.dsAction.IsCompactPrimitive l (ξ j) := by
    intro a b hab hlt
    have := congrFun (hprim a b hab hlt) j
    rw [dualTensor_E_apply, Pi.zero_apply] at this
    by_cases hjb : j = b
    · subst hjb; simpa [hhigh a hlt] using this
    · simpa [hjb] using this
  refine ⟨j, fun a ↦ ?_, hprim⟩
  rw [hμ a]
  congr 1
  have := hg.weight_eq_of_mem_filtration_zero (hξ j) hj0 hwt hpr a
  by_cases h : a = j
  · subst h; simp at this ⊢; linear_combination this
  · simp [h] at this ⊢; exact this

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (e : (n → l.DsModule) ≃ₗ[ℂ] H)

/-- **Piece 2 for `V* ⊗ M(l)`**. -/
theorem OSGap.iSup_eq_top_dual (hσ : IsSkew ε (transport (dualTensor l.dsAction) e))
    {z : n → (n → l.DsModule)}
    (hz : ∀ c ∈ regSetNeg l, z c ≠ 0 ∧
      (shiftNeg l c).IsKHighest (dualTensor l.dsAction) (shiftNeg l c).lowestKType (z c) ∧
      (dualTensor l.dsAction).casimirK 1 (z c) = ((shiftNeg l c).casimirValue : ℂ) • z c)
    (hdom : ∀ (ν : n → ℤ) (ξ : n → l.DsModule), ξ ≠ 0 →
      l.IsKHighest (dualTensor l.dsAction) ν ξ → IsKDominant ε (-l) ν) :
    ⨆ c ∈ regSetNeg l, (dualTensor l.dsAction).filtration 1 (z c) 0 = ⊤ := by
  classical
  have he := transport_apply (dualTensor l.dsAction) e
  set N := ⨆ c ∈ regSetNeg l, (dualTensor l.dsAction).filtration 1 (z c) 0 with hNdef
  have hNstab (a b : n) : N ∈ ((dualTensor l.dsAction).E a b).invtSubmodule := by
    rw [Module.End.mem_invtSubmodule]
    refine iSup₂_le fun c hc x hx ↦ ?_
    exact Submodule.mem_iSup_of_mem c (Submodule.mem_iSup_of_mem hc
      (GlModule.E_mem_filtration hx rfl))
  apply eq_top_of_single_mem_dual N hNstab
  intro j
  set F0 := l.dsAction.filtration ε l.dsGenerator 0
  have := hg.hasLargeGap
  have : FiniteDimensional ℂ F0 :=
    (isKHighest_dsGenerator hg.hasLargeGap).finite_filtration hg.hasLargeGap.isUnitaryCasimirGe 0
  let G : (n → F0) →ₗ[ℂ] H :=
    e.toLinearMap ∘ₗ LinearMap.pi fun i ↦ F0.subtype ∘ₗ LinearMap.proj i
  have hG (x : H) : x ∈ LinearMap.range G ↔ ∃ ξ : n → l.DsModule, (∀ i, ξ i ∈ F0) ∧ e ξ = x := by
    constructor
    · rintro ⟨f, rfl⟩; exact ⟨fun i ↦ f i, fun i ↦ (f i).2, rfl⟩
    · rintro ⟨ξ, hξ, rfl⟩; exact ⟨fun i ↦ ⟨ξ i, hξ i⟩, rfl⟩
  have hle := le_of_highest_mem hσ l (LinearMap.range G) (N.map (e : _ →ₗ[ℂ] H))
    (fun a b hab x hx ↦ by
      obtain ⟨ξ, hξ, rfl⟩ := (hG x).1 hx
      refine (hG _).2 ⟨_, fun i ↦ ?_, (he _ ξ).symm⟩
      rw [← GlModule.E, dualTensor_E_apply]
      refine F0.add_mem ?_ (GlModule.E_mem_filtration (hξ i) hab)
      split_ifs
      · exact F0.neg_mem (hξ a)
      · simpa using F0.zero_mem)
    (fun a b _ x hx ↦ by
      obtain ⟨w, hw, rfl⟩ := hx
      exact ⟨_, hNstab a b hw, (he _ w).symm⟩)
    (fun x hx hx0 μ hμ hprim ↦ by
      obtain ⟨ξ, hξ, rfl⟩ := (hG x).1 hx
      have hμ' (a : n) : (dualTensor l.dsAction).E a a ξ = μ a • ξ :=
        e.injective (by rw [map_smul, ← hμ a]; exact (he _ ξ).symm)
      have hprim' : (dualTensor l.dsAction).IsCompactPrimitive l ξ := fun a b hab hlt ↦
        e.injective (by rw [map_zero, ← hprim a b hab hlt]; exact (he _ ξ).symm)
      have hξ0 : ξ ≠ 0 := by rintro rfl; exact hx0 (map_zero e)
      obtain ⟨k, hk⟩ := hg.exists_hi_of_mem_F_dual hξ hξ0 hμ' hprim'
      set ν := l.lowestKType - Pi.single k 1
      have hν := hdom ν ξ hξ0 hk
      have hwin (i : n) : |ν i - l.lowestKType i| ≤ 1 := by
        simp only [ν, Pi.sub_apply, sub_sub_cancel_left]
        by_cases h : i = k
        · subst h; simp
        · simp [h]
      have := hg.finite_hiSpaceNeg ν
      have : FiniteDimensional ℂ (hiSpace (transport (dualTensor l.dsAction) e) l ν) :=
        Module.Finite.equiv (hiEquiv (τ := dualTensor l.dsAction) he l ν)
      have hI : ∀ c ∈ regSetNeg l,
          ∃ I : Submodule ℂ (hiSpace (transport (dualTensor l.dsAction) e) l ν),
          (∀ y ∈ I, casimirOn (transport (dualTensor l.dsAction) e) l ν y =
            ((shiftNeg l c).casimirValue : ℂ) • y) ∧
          finrank ℂ I = finrank ℂ ((shiftNeg l c).kHighestSpace ν) ∧
          ∀ y ∈ I, (y : H) ∈ (transport (dualTensor l.dsAction) e).filtration 1 (e (z c)) 0 := by
        intro c hc
        obtain ⟨h0, hhi, hΩ⟩ := gmodel_facts (dualTensor l.dsAction) e (hz c hc).1 (hz c hc).2.1
          (hz c hc).2.2
        exact exists_image hσ (hg.hasLargeGap_shiftNeg hc) (hg.sameOrderNeg hc) h0 hhi hΩ ν
      choose! I hI1 hI2 hI3 using hI
      have htop := iSup_eq_top_of_finrank (hσ.isSymmetric_casimirOn l ν) (regSetNeg l)
        (fun c ↦ (shiftNeg l c).casimirValue) hg.injOn_casimirValueNeg
        (fun c ↦ finrank ℂ ((shiftNeg l c).kHighestSpace ν))
        (((hiEquiv (τ := dualTensor l.dsAction) he l ν).finrank_eq).symm.trans
          (finrank_hiSpace_dualTensor_dsModule hg hν hwin))
        I hI1 (fun c hc ↦ (hI2 c hc).ge)
      have hsub : (⨆ c ∈ regSetNeg l, I c) ≤ (N.map (e : _ →ₗ[ℂ] H)).comap
          (hiSpace (transport (dualTensor l.dsAction) e) l ν).subtype := by
        refine iSup₂_le fun c hc y hy ↦ ?_
        have := hI3 c hc y hy
        rw [filtration_zero_intertwine he] at this
        exact Submodule.map_mono (le_iSup₂ (f := fun c (_ : c ∈ regSetNeg l) ↦
          (dualTensor l.dsAction).filtration 1 (z c) 0) c hc) this
      have hmemν : e ξ ∈ hiSpace (transport (dualTensor l.dsAction) e) l ν :=
        (mem_hiSpace_intertwine he).2 hk
      exact hsub (htop ▸ Submodule.mem_top :
        (⟨e ξ, hmemν⟩ : hiSpace _ l ν) ∈ ⨆ c ∈ regSetNeg l, I c))
  have hsingle : e (Pi.single j l.dsGenerator) ∈ LinearMap.range G := by
    refine (hG _).2 ⟨_, fun i ↦ ?_, rfl⟩
    by_cases h : i = j
    · subst h; simpa using GlModule.self_mem_filtration
    · simpa [h] using F0.zero_mem
  obtain ⟨w, hw, hwe⟩ := hle hsingle
  rwa [e.injective hwe] at hw

end OSVdual

/-! ### Theorem OS for `V ⊗ M(l)` -/

section TheoremOS

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] {ε : n → ℤˣ} {l : HCParam ε}

/-- **Theorem OS for `V ⊗ M(l)`**. Let `l` have gap `500N³ + 10N⁵ + 2` and realise
`V ⊗ M(l)` in `(L²)ⁿ` by `daMap` (Lemma DA). For each `c ∈ Reg⁺(l)` there is `z_c ∈ V ⊗ M(l)`,
nonzero, `K`-highest of weight `Λ(l_c)` (`l_c = l + 2e_c`), with `Ω z_c = κ(l_c) z_c`, fixed by
`π(e_{λ_c})`; the modules `U(𝔤) z_c` are pairwise orthogonal and together exhaust `V ⊗ M(l)`; and
`c_{λ_c} ↦ z_c` extends to a `gl n`-map `M(l_c) → V ⊗ M(l)`, isometric up to `‖z_c‖²`. -/
theorem theoremOS (hg : OSGap l) :
    ∃ z : regSet l → (n → l.DsModule),
      (∀ c : regSet l, z c ≠ 0) ∧
      (∀ c : regSet l, (shift l c).IsKHighest (stdTensor l.dsAction) (shift l c).lowestKType (z c)) ∧
      (∀ c : regSet l,
        (stdTensor l.dsAction).casimirK 1 (z c) = ((shift l c).casimirValue : ℂ) • z c) ∧
      (∀ c : regSet l, integratedRep (piRep rightRegularL2) (shift l c).dsKernel
          (daMap hg.hasLargeGap (z c)) = daMap hg.hasLargeGap (z c)) ∧
      (∀ c c' : regSet l, c ≠ c' → ∀ x ∈ (stdTensor l.dsAction).filtration 1 (z c) 0,
        ∀ y ∈ (stdTensor l.dsAction).filtration 1 (z c') 0,
          piInner (κ := n) (H := MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure (USign ε)))
            (daMap hg.hasLargeGap x) (daMap hg.hasLargeGap y) = 0) ∧
      (⨆ c : regSet l, (stdTensor l.dsAction).filtration 1 (z c) 0) = ⊤ ∧
      (∀ c : regSet l, ∃ φ : (shift l c).DsModule →ₗ[ℂ] (n → l.DsModule),
        φ (shift l c).dsGenerator = z c ∧
        (∀ (a b : n) (v : (shift l c).DsModule),
          φ ((shift l c).dsAction.E a b v) = (stdTensor l.dsAction).E a b (φ v)) ∧
        ∀ u v : (shift l c).DsModule,
          piInner (κ := n) (H := MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure (USign ε)))
            (daMap hg.hasLargeGap (φ u)) (daMap hg.hasLargeGap (φ v)) =
          piInner (κ := n) (H := MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure (USign ε)))
            (daMap hg.hasLargeGap (z c)) (daMap hg.hasLargeGap (z c)) *
            (haveI := hg.hasLargeGap_shift c.2; inner ℂ u v)) := by
  classical
  obtain ⟨hu, hd, hinj⟩ := isUnitaryRep_and_isDerivedAction_daMap hg.hasLargeGap
  obtain ⟨H, i1, i2, e, hσ, hinner⟩ := exists_skew_model hu hd hinj
  obtain ⟨z, hz⟩ := hg.exists_eigen e hσ
  have hdom : ∀ (ν : n → ℤ) (ξ : n → l.DsModule), ξ ≠ 0 →
      l.IsKHighest (stdTensor l.dsAction) ν ξ → IsKDominant ε (-l) ν :=
    fun ν ξ h0 hξ ↦ hξ.isKDominant_of_isUnitaryRep hu hd
      (fun h ↦ h0 (hinj (h.trans (map_zero _).symm)))
  have htop := hg.iSup_eq_top e hσ hz hdom
  refine ⟨fun c ↦ z c, fun c ↦ (hz c c.2).1, fun c ↦ (hz c c.2).2.1, fun c ↦ (hz c c.2).2.2,
    fun c ↦ ?_, fun c c' hne x hx y hy ↦ ?_, ?_, fun c ↦ ?_⟩
  · -- `π(e_{λ_c})` fixes `z_c` (rigidity)
    have hgc := hg.hasLargeGap_shift_zero c.2
    have hk := hgc.isIdempotentKernel_dsKernel
    refine integratedRep_fix_of_isKHighest hgc hu hd ?_ (hz c c.2).2.1 ?_ le_rfl ?_
    · simpa using hk.integrable
    · rw [(hz c c.2).2.2, map_smul]
    · intro g
      have := hk.convolution_eq 1 g
      simpa [hk.apply_one_ne_zero] using this
  · -- orthogonality: distinct eigenvalues of the symmetric `Ω`
    have hcc : (c : n) ≠ c' := fun h ↦ hne (Subtype.ext h)
    have hx' := GlModule.casimirK_eq_smul_of_mem_filtration hx (hz c c.2).2.2
    have hy' := GlModule.casimirK_eq_smul_of_mem_filtration hy (hz c' c'.2).2.2
    rw [← hinner]
    refine hσ.inner_eq_zero (κ := (shift l c).casimirValue) (κ' := (shift l c').casimirValue)
      ?_ ?_ fun h ↦ hcc (hg.injOn_casimirValue c.2 c'.2 h)
    · rw [model_casimir, hx', map_smul]
    · rw [model_casimir, hy', map_smul]
  · rw [eq_top_iff, ← htop]
    exact iSup₂_le fun c hc ↦ le_iSup_of_le (⟨c, hc⟩ : regSet l) le_rfl
  · -- the GNS map
    obtain ⟨h0, hhi, hΩ⟩ := model_facts e (hz c c.2).1 (hz c c.2).2.1 (hz c c.2).2.2
    obtain ⟨φ, hφ1, hφE, hφin, -⟩ := exists_gns_of_eigen hσ (hg.hasLargeGap_shift c.2) hhi hΩ
    refine ⟨e.symm.toLinearMap ∘ₗ φ, by simp [hφ1], fun a b v ↦ ?_, fun u v ↦ ?_⟩
    · apply e.injective
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      rw [show e ((stdTensor l.dsAction).E a b (e.symm (φ v))) =
          transport (stdTensor l.dsAction) e (Matrix.single a b 1) (e (e.symm (φ v))) from
          (model_intertwine e _ _).symm, e.apply_symm_apply]
      exact hφE a b v
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [← hinner, ← hinner, e.apply_symm_apply, e.apply_symm_apply]
      exact hφin u v

end TheoremOS

/-! ### Theorem OS\* for `V* ⊗ M(l)` -/

section TheoremOSDual

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] {ε : n → ℤˣ} {l : HCParam ε}

lemma OSGap.finrank_hiNeg (hg : OSGap l) {c : n} (hc : c ∈ regSetNeg l) :
    finrank ℂ (hiSpace (dualTensor l.dsAction) l (shiftNeg l c).lowestKType) =
      ∑ c' ∈ regSetNeg l, finrank ℂ ((shiftNeg l c').kHighestSpace (shiftNeg l c).lowestKType) :=
  finrank_hiSpace_dualTensor_dsModule hg (hg.isKDominantNeg hc) (hg.windowNeg hc)

lemma OSGap.trace_hiNeg (hg : OSGap l) {c : n} (hc : c ∈ regSetNeg l) :
    LinearMap.trace ℂ _ (casimirOn (dualTensor l.dsAction) l (shiftNeg l c).lowestKType) =
      ∑ c' ∈ regSetNeg l, ((shiftNeg l c').casimirValue : ℂ) *
        finrank ℂ ((shiftNeg l c').kHighestSpace (shiftNeg l c).lowestKType) :=
  trace_casimirHiDual_dsModule hg (hg.isKDominantNeg hc) (hg.windowNeg hc)

/-- **Theorem OS\* for `V* ⊗ M(l)`**, for a given unitary realisation: `ι` injective,
intertwining `dualTensor l.dsAction` with the derivative of a unitary representation `π` of growth
`A ≤ 10N⁵`. For each `c ∈ Reg⁻(l)` there is `z_c ∈ V* ⊗ M(l)`, nonzero, `K`-highest of weight
`Λ(l - 2e_c)`, with `Ω z_c = κ(l - 2e_c) z_c`, fixed by `π(e_{λ_c})`; the modules `U(𝔤) z_c` are
pairwise `B`-orthogonal and exhaust `V* ⊗ M(l)`; and `c_{λ_c} ↦ z_c` extends to a `gl n`-map
`M(l - 2e_c) → V* ⊗ M(l)`, `B`-isometric up to `B(ι z_c, ι z_c)`. -/
theorem theoremOSDual (hg : OSGap l) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {π : USign ε →* X →L[ℂ] X} {B : X →L⋆[ℂ] X →L[ℂ] ℂ}
    {ι : (n → l.DsModule) →ₗ[ℂ] X} {A : ℕ} (hA : A ≤ 10 * Fintype.card n ^ 5)
    (hu : IsUnitaryRep A π B) (hd : IsDerivedAction π ι (dualTensor l.dsAction))
    (hinj : Function.Injective ι) :
    ∃ z : regSetNeg l → (n → l.DsModule),
      (∀ c : regSetNeg l, z c ≠ 0) ∧
      (∀ c : regSetNeg l,
        (shiftNeg l c).IsKHighest (dualTensor l.dsAction) (shiftNeg l c).lowestKType (z c)) ∧
      (∀ c : regSetNeg l,
        (dualTensor l.dsAction).casimirK 1 (z c) = ((shiftNeg l c).casimirValue : ℂ) • z c) ∧
      (∀ c : regSetNeg l, integratedRep π (shiftNeg l c).dsKernel (ι (z c)) = ι (z c)) ∧
      (∀ c c' : regSetNeg l, c ≠ c' → ∀ x ∈ (dualTensor l.dsAction).filtration 1 (z c) 0,
        ∀ y ∈ (dualTensor l.dsAction).filtration 1 (z c') 0, B (ι x) (ι y) = 0) ∧
      (⨆ c : regSetNeg l, (dualTensor l.dsAction).filtration 1 (z c) 0) = ⊤ ∧
      (∀ c : regSetNeg l, ∃ φ : (shiftNeg l c).DsModule →ₗ[ℂ] (n → l.DsModule),
        φ (shiftNeg l c).dsGenerator = z c ∧
        (∀ (a b : n) (v : (shiftNeg l c).DsModule),
          φ ((shiftNeg l c).dsAction.E a b v) = (dualTensor l.dsAction).E a b (φ v)) ∧
        ∀ u v : (shiftNeg l c).DsModule, B (ι (φ u)) (ι (φ v)) =
          B (ι (z c)) (ι (z c)) * (haveI := hg.hasLargeGap_shiftNeg c.2; inner ℂ u v)) := by
  classical
  obtain ⟨H, i1, i2, e, hσ, hinner⟩ := exists_skew_model hu hd hinj
  obtain ⟨z, hz⟩ := exists_eigen_model (dualTensor l.dsAction) e hσ l (-l) (regSetNeg l)
    (shiftNeg l) (A := 10 * Fintype.card n ^ 5) (fun c hc ↦ hg.hasLargeGap_shiftNeg hc)
    (fun c hc ↦ hg.sameOrderNeg hc) hg.injOn_casimirValueNeg
    (fun c _ ↦ hg.finite_hiSpaceNeg _) (fun c hc ↦ hg.finrank_hiNeg hc)
    (fun c hc ↦ hg.trace_hiNeg hc) (fun c hc ↦ (hg.multNeg hc hc).1 rfl)
    (fun c hc c' hc' hne hm ↦ (hg.multNeg hc hc').2 hne hm)
  have hdom : ∀ (ν : n → ℤ) (ξ : n → l.DsModule), ξ ≠ 0 →
      l.IsKHighest (dualTensor l.dsAction) ν ξ → IsKDominant ε (-l) ν :=
    fun ν ξ h0 hξ ↦ hξ.isKDominant_of_isUnitaryRep hu hd
      (fun h ↦ h0 (hinj (h.trans (map_zero _).symm)))
  have htop := hg.iSup_eq_top_dual e hσ hz hdom
  refine ⟨fun c ↦ z c, fun c ↦ (hz c c.2).1, fun c ↦ (hz c c.2).2.1, fun c ↦ (hz c c.2).2.2,
    fun c ↦ ?_, fun c c' hne x hx y hy ↦ ?_, ?_, fun c ↦ ?_⟩
  · have hgc : (shiftNeg l c).HasLargeGap A :=
      (hg.hasLargeGap_shiftNeg c.2).mono (by simp only [gapThreshold]; omega)
    have hk := hgc.isIdempotentKernel_dsKernel
    refine integratedRep_fix_of_isKHighest hgc hu hd ?_ (hz c c.2).2.1 ?_ le_rfl ?_
    · simpa using (hg.hasLargeGap_shiftNeg c.2).integrable_dsKernel_mul_norm_pow A (by omega)
    · rw [(hz c c.2).2.2, map_smul]
    · intro g
      have := hk.convolution_eq 1 g
      simpa [hk.apply_one_ne_zero] using this
  · have hcc : (c : n) ≠ c' := fun h ↦ hne (Subtype.ext h)
    have hx' := GlModule.casimirK_eq_smul_of_mem_filtration hx (hz c c.2).2.2
    have hy' := GlModule.casimirK_eq_smul_of_mem_filtration hy (hz c' c'.2).2.2
    rw [← hinner]
    refine hσ.inner_eq_zero (κ := (shiftNeg l c).casimirValue)
      (κ' := (shiftNeg l c').casimirValue) ?_ ?_ fun h ↦ hcc (hg.injOn_casimirValueNeg c.2 c'.2 h)
    · rw [gmodel_casimir, hx', map_smul]
    · rw [gmodel_casimir, hy', map_smul]
  · rw [eq_top_iff, ← htop]
    exact iSup₂_le fun c hc ↦ le_iSup_of_le (⟨c, hc⟩ : regSetNeg l) le_rfl
  · obtain ⟨h0, hhi, hΩ⟩ := gmodel_facts (dualTensor l.dsAction) e (hz c c.2).1 (hz c c.2).2.1
      (hz c c.2).2.2
    obtain ⟨φ, hφ1, hφE, hφin, -⟩ := exists_gns_of_eigen hσ (hg.hasLargeGap_shiftNeg c.2) hhi hΩ
    refine ⟨e.symm.toLinearMap ∘ₗ φ, by simp [hφ1], fun a b v ↦ ?_, fun u v ↦ ?_⟩
    · apply e.injective
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      rw [show e ((dualTensor l.dsAction).E a b (e.symm (φ v))) =
          transport (dualTensor l.dsAction) e (Matrix.single a b 1) (e (e.symm (φ v))) from
          (transport_apply _ e _ _).symm, e.apply_symm_apply]
      exact hφE a b v
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [← hinner, ← hinner, e.apply_symm_apply, e.apply_symm_apply]
      exact hφin u v

end TheoremOSDual

end New.KZ.OS
