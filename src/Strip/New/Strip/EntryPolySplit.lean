module

public import Strip.New.Spanning.Bessel.HypothesisH
public import Strip.New.Strip.Prelude

set_option autoImplicit false

/-!
# The invariant split of an entry polynomial (Theorem A)

Let `p` be an entry polynomial (`New.EntryPoly`) whose value is left invariant under `besselS`.

* `New.EntryMonomial.exists_eval_mul` (Lemma 1): `m(xy) = ∑ᵢ uᵢ(x) vᵢ(y)` with monomials of the
  degree of `m`.
* `New.EntryPoly.exists_eval_mul` (Lemma 2, the naive split): `p(xy) = ∑ᵢ γᵢ uᵢ(x) vᵢ(y)`.
* `New.left_invariant_of_linearIndependent` (Lemma 3): independent right factors force left
  invariant left factors. Pure algebra, `S` any subset of a group.
* **`New.EntryPoly.IsLeftInvariant.exists_split`** (Theorem A): `p(xy) = ∑ₖ Pₖ(x) Qₖ(y)` with every
  `Pₖ` left invariant, `Qₖ` monomials with linearly independent values, all of degree `≤ deg p`.
* `New.EntryPoly.IsLeftInvariant.exists_split_inv` (Corollary A′): `p(y) = ∑ₖ Pₖ(ya) Qₖ(a⁻¹)`.
* `New.eval_smul_convolve_eq_sum` (Corollary A″): `p(y) (F ⋆ x)(y) = ∑ₖ ((Pₖ F) ⋆ (Qₖ x))(y)`.
-/

@[expose] public section

noncomputable section

namespace New

open Matrix MeasureTheory

variable {𝔰 : Shape}

namespace EntryMonomial

/-- The left factor of the coproduct of one factor, at the summation index `b`. -/
def leftFactor : Bool × 𝔰.BesselIndex × 𝔰.BesselIndex → 𝔰.BesselIndex →
    Bool × 𝔰.BesselIndex × 𝔰.BesselIndex
  | (false, i, _), b => (false, i, b)
  | (true, _, k), b => (true, b, k)

/-- The right factor of the coproduct of one factor, at the summation index `b`. -/
def rightFactor : Bool × 𝔰.BesselIndex × 𝔰.BesselIndex → 𝔰.BesselIndex →
    Bool × 𝔰.BesselIndex × 𝔰.BesselIndex
  | (false, _, k), b => (false, b, k)
  | (true, i, _), b => (true, i, b)

lemma entry_mul (x y : 𝔰.G₁) (f : Bool × 𝔰.BesselIndex × 𝔰.BesselIndex) :
    entry (x * y) f = ∑ b, entry x (leftFactor f b) * entry y (rightFactor f b) := by
  obtain ⟨_ | _, i, k⟩ := f
  · change (x * y).val.val i k = ∑ b, x.val.val i b * y.val.val b k
    simp [Matrix.mul_apply]
  · change (x * y)⁻¹.val.val i k = ∑ b, x⁻¹.val.val b k * y⁻¹.val.val i b
    rw [_root_.mul_inv_rev]
    simp [Matrix.mul_apply, mul_comm]

/-- **Lemma 1.** The coproduct of a monomial, in existential form. -/
theorem exists_eval_mul (m : EntryMonomial 𝔰) :
    ∃ (ι : Type) (_ : Fintype ι) (u v : ι → EntryMonomial 𝔰),
      (∀ i, (u i).degree = m.degree ∧ (v i).degree = m.degree) ∧
      ∀ x y : 𝔰.G₁, m.eval (x * y) = ∑ i, (u i).eval x * (v i).eval y := by
  obtain ⟨fs⟩ := m
  induction fs with
  | nil =>
    exact ⟨Unit, inferInstance, fun _ ↦ ⟨[]⟩, fun _ ↦ ⟨[]⟩, fun _ ↦ ⟨rfl, rfl⟩,
      fun x y ↦ by simp [eval]⟩
  | cons f fs ih =>
    obtain ⟨ι, _, u, v, hdeg, h⟩ := ih
    refine ⟨𝔰.BesselIndex × ι, inferInstance, fun bi ↦ ⟨leftFactor f bi.1 :: (u bi.2).factors⟩,
      fun bi ↦ ⟨rightFactor f bi.1 :: (v bi.2).factors⟩, fun bi ↦ ?_, fun x y ↦ ?_⟩
    · obtain ⟨h1, h2⟩ := hdeg bi.2
      simp only [degree, List.length_cons] at h1 h2 ⊢
      exact ⟨by rw [h1], by rw [h2]⟩
    · have hxy := h x y
      simp only [eval, List.map_cons, List.prod_cons] at hxy ⊢
      rw [hxy, entry_mul, Finset.sum_mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring

end EntryMonomial

namespace EntryPoly

/-- A linear combination of monomials over a finite type, as an entry polynomial. -/
def ofFintype {ι : Type} [Fintype ι] (c : ι → ℂ) (u : ι → EntryMonomial 𝔰) : EntryPoly 𝔰 :=
  ⟨(Finset.univ.toList).map fun i ↦ (c i, u i)⟩

lemma eval_ofFintype {ι : Type} [Fintype ι] (c : ι → ℂ) (u : ι → EntryMonomial 𝔰) (g : 𝔰.G₁) :
    (ofFintype c u).eval g = ∑ i, c i * (u i).eval g := by
  simp only [ofFintype, eval, List.map_map]
  exact Finset.sum_map_toList _ _

lemma degree_le_iff {q : EntryPoly 𝔰} {d : ℕ} :
    q.degree ≤ d ↔ ∀ t ∈ q.terms, t.2.degree ≤ d := by
  obtain ⟨ts⟩ := q
  simp only [degree]
  induction ts with
  | nil => simp
  | cons t ts ih => simp [ih]

lemma degree_ofFintype_le {ι : Type} [Fintype ι] (c : ι → ℂ) (u : ι → EntryMonomial 𝔰) {d : ℕ}
    (h : ∀ i, (u i).degree ≤ d) : (ofFintype c u).degree ≤ d := by
  rw [degree_le_iff]
  intro t ht
  simp only [ofFintype, List.mem_map] at ht
  obtain ⟨i, -, rfl⟩ := ht
  exact h i

/-- The naive split of a list of terms. -/
lemma exists_eval_mul_aux (ts : List (ℂ × EntryMonomial 𝔰)) (d : ℕ)
    (hd : ∀ t ∈ ts, t.2.degree ≤ d) :
    ∃ (ι : Type) (_ : Fintype ι) (γ : ι → ℂ) (u v : ι → EntryMonomial 𝔰),
      (∀ i, (u i).degree ≤ d ∧ (v i).degree ≤ d) ∧
      ∀ x y : 𝔰.G₁, (⟨ts⟩ : EntryPoly 𝔰).eval (x * y) = ∑ i, γ i * (u i).eval x * (v i).eval y := by
  induction ts with
  | nil => exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim, Empty.rec,
      fun x y ↦ by
        simp only [eval, List.map_nil, List.sum_nil]
        exact (Finset.sum_of_isEmpty _).symm⟩
  | cons t ts ih =>
    obtain ⟨ι₂, _, γ₂, u₂, v₂, hd₂, h₂⟩ := ih fun t' ht' ↦ hd t' (List.mem_cons_of_mem _ ht')
    obtain ⟨ι₁, _, u₁, v₁, hd₁, h₁⟩ := t.2.exists_eval_mul
    have ht := hd t List.mem_cons_self
    refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim (fun _ ↦ t.1) γ₂, Sum.elim u₁ u₂, Sum.elim v₁ v₂,
      ?_, fun x y ↦ ?_⟩
    · rintro (i | i)
      · exact ⟨(hd₁ i).1 ▸ ht, (hd₁ i).2 ▸ ht⟩
      · exact hd₂ i
    · have e₂ := h₂ x y
      simp only [eval, List.map_cons, List.sum_cons] at e₂ ⊢
      rw [e₂, h₁, Fintype.sum_sum_type, Finset.mul_sum]
      simp only [Sum.elim_inl, Sum.elim_inr]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Lemma 2.** The naive split. -/
theorem exists_eval_mul (p : EntryPoly 𝔰) :
    ∃ (ι : Type) (_ : Fintype ι) (γ : ι → ℂ) (u v : ι → EntryMonomial 𝔰),
      (∀ i, (u i).degree ≤ p.degree ∧ (v i).degree ≤ p.degree) ∧
      ∀ x y : 𝔰.G₁, p.eval (x * y) = ∑ i, γ i * (u i).eval x * (v i).eval y :=
  exists_eval_mul_aux p.terms p.degree (degree_le_iff.1 le_rfl)

end EntryPoly

/-- **Lemma 3.** Independent right factors force invariant left factors. Pure algebra. -/
theorem left_invariant_of_linearIndependent {G K κ : Type*} [Group G] [Field K] [Fintype κ]
    {S : Set G} {p : G → K} (hp : ∀ s ∈ S, ∀ x, p (s * x) = p x) {P Q : κ → G → K}
    (hQ : LinearIndependent K Q) (h : ∀ x y, p (x * y) = ∑ k, P k x * Q k y) :
    ∀ k, ∀ s ∈ S, ∀ x, P k (s * x) = P k x := by
  intro k s hs x
  refine sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hQ (fun k ↦ P k (s * x) - P k x) ?_ k)
  funext y
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
    Finset.sum_sub_distrib, ← h, mul_assoc, hp s hs, sub_self]

/-- **Theorem A.** A left `besselS`-invariant entry polynomial splits with left invariant left
factors and linearly independent monomial right factors. -/
theorem EntryPoly.IsLeftInvariant.exists_split {p : EntryPoly 𝔰} (hp : p.IsLeftInvariant) :
    ∃ (κ : Type) (_ : Fintype κ) (P : κ → EntryPoly 𝔰) (Q : κ → EntryMonomial 𝔰),
      (∀ k, (P k).IsLeftInvariant) ∧
      (∀ k, (P k).degree ≤ p.degree ∧ (Q k).degree ≤ p.degree) ∧
      LinearIndependent ℂ (fun k ↦ (Q k).eval) ∧
      ∀ x y : 𝔰.G₁, p.eval (x * y) = ∑ k, (P k).eval x * (Q k).eval y := by
  classical
  obtain ⟨ι, _, γ, u, v, hdeg, h⟩ := p.exists_eval_mul
  obtain ⟨κ, a, ha, hspan, hli⟩ :=
    exists_linearIndependent'.{0} ℂ (fun i ↦ (v i).eval)
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  have hc (i : ι) : ∃ c : κ → ℂ, ∑ k, c k • (v (a k)).eval = (v i).eval := by
    have : (v i).eval ∈ Submodule.span ℂ (Set.range ((fun i ↦ (v i).eval) ∘ a)) :=
      hspan ▸ Submodule.subset_span ⟨i, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).1 this
  choose c hc using hc
  let P : κ → EntryPoly 𝔰 := fun k ↦ EntryPoly.ofFintype (fun i ↦ γ i * c i k) u
  let Q : κ → EntryMonomial 𝔰 := fun k ↦ v (a k)
  have hsplit : ∀ x y : 𝔰.G₁, p.eval (x * y) = ∑ k, (P k).eval x * (Q k).eval y := by
    intro x y
    rw [h x y]
    simp only [P, Q, EntryPoly.eval_ofFintype, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hy := congrFun (hc i) y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hy
    rw [← hy, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  refine ⟨κ, inferInstance, P, Q, ?_, fun k ↦ ⟨?_, (hdeg (a k)).2⟩, hli, hsplit⟩
  · intro k s hs y
    exact left_invariant_of_linearIndependent (S := {s | s ∈ besselS}) (p := p.eval)
      (fun s hs x ↦ hp s hs x) (P := fun k ↦ (P k).eval) (Q := fun k ↦ (Q k).eval) hli hsplit
      k s hs y
  · exact EntryPoly.degree_ofFintype_le _ _ fun i ↦ (hdeg i).1

/-- **Corollary A′.** `p(y) = ∑ₖ Pₖ(ya) Qₖ(a⁻¹)`. -/
theorem EntryPoly.IsLeftInvariant.exists_split_inv {p : EntryPoly 𝔰} (hp : p.IsLeftInvariant) :
    ∃ (κ : Type) (_ : Fintype κ) (P : κ → EntryPoly 𝔰) (Q : κ → EntryMonomial 𝔰),
      (∀ k, (P k).IsLeftInvariant) ∧
      (∀ k, (P k).degree ≤ p.degree ∧ (Q k).degree ≤ p.degree) ∧
      ∀ y a : 𝔰.G₁, p.eval y = ∑ k, (P k).eval (y * a) * (Q k).eval a⁻¹ := by
  obtain ⟨κ, _, P, Q, hP, hdeg, -, h⟩ := hp.exists_split
  exact ⟨κ, inferInstance, P, Q, hP, hdeg, fun y a ↦ by rw [← h, mul_inv_cancel_right]⟩

/-- **Corollary A″.** The pointwise convolution identity
`p(y) (F ⋆ x)(y) = ∑ₖ ((Pₖ F) ⋆ (Qₖ x))(y)`. -/
theorem eval_smul_convolve_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {κ : Type} [Fintype κ] {p : 𝔰.G₁ → ℂ} {P Q : κ → 𝔰.G₁ → ℂ}
    (h : ∀ y a : 𝔰.G₁, p y = ∑ k, P k (y * a) * Q k a⁻¹)
    (F : 𝔰.G₁ → E) (x : 𝔰.G₁ → ℂ) (y : 𝔰.G₁)
    (hint : ∀ k, Integrable fun a : 𝔰.G₁ ↦ (Q k a⁻¹ * x a⁻¹) • (P k (y * a) • F (y * a))) :
    p y • convolve F x y = ∑ k, convolve (fun g ↦ P k g • F g) (fun b ↦ Q k b * x b) y := by
  unfold convolve
  beta_reduce
  rw [← integral_smul, ← integral_finsetSum _ fun k _ ↦ hint k]
  refine integral_congr_ae (.of_forall fun a ↦ ?_)
  simp only
  rw [h y a, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [smul_smul]
  ring_nf

end New
