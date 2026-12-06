module

public import Strip.New.Strip.KZCharacter

set_option autoImplicit false

/-!
# Lemma U: window uniqueness

An antisymmetric `u` with `D₀^M · u = 0` vanishes near `a = Λ + δ` once its dominant support near
`a` lies above a level. `New.KZ.window_eq_zero` is the abstract induction on the level; the
concrete instance is `New.KZ.eq_zero_of_rootProd_pow_mul_eq_zero`.
-/

@[expose] public section

noncomputable section

namespace New.KZ

open Finset AddMonoidAlgebra Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **Lemma U, abstract form.** Let `P` have coefficient `1` at `β₀`, every other exponent `β` of
level `o ⬝ᵥ β ≥ o ⬝ᵥ β₀ + 1` and within `B` of `β₀`. Let `∑_β P_β u(γ - β) = 0` for all `γ`. Suppose
every `η` in the box of radius `r ≤ R` around `a` has `u η = 0` or a representative `η' ∈ Dom` in
the same box at the same level with `u η' = 0 → u η = 0`, and that `u γ ≠ 0` for `γ ∈ Dom` in the
`R`-box forces level `≥ -K` (relative to `a`). Then `u γ = 0` for `γ ∈ Dom` in the box of radius
`r` with `r + (k(γ) + K + 1) B ≤ R`. -/
theorem window_eq_zero (u : (n → ℤ) → ℂ) (P : ℂ[n → ℤ]) (β₀ a o : n → ℤ) (Dom : Set (n → ℤ))
    (K B R : ℤ) (hB : 0 ≤ B)
    (hP : ∀ γ, P.coeff.sum (fun β c ↦ c * u (-β + γ)) = 0)
    (hlead : P.coeff β₀ = 1)
    (hlow : ∀ β, P.coeff β ≠ 0 → β ≠ β₀ → o ⬝ᵥ β₀ + 1 ≤ o ⬝ᵥ β)
    (hshift : ∀ β, P.coeff β ≠ 0 → ∀ i, |β i - β₀ i| ≤ B)
    (hsort : ∀ η : n → ℤ, ∀ r ≤ R, (∀ i, |η i - a i| ≤ r) → u η = 0 ∨
      ∃ η' ∈ Dom, (∀ i, |η' i - a i| ≤ r) ∧ o ⬝ᵥ η' = o ⬝ᵥ η ∧ (u η' = 0 → u η = 0))
    (hsupp : ∀ γ ∈ Dom, (∀ i, |γ i - a i| ≤ R) → u γ ≠ 0 → -K ≤ o ⬝ᵥ γ - o ⬝ᵥ a) :
    ∀ γ ∈ Dom, ∀ r : ℤ, (∀ i, |γ i - a i| ≤ r) → r ≤ R →
      r + (o ⬝ᵥ γ - o ⬝ᵥ a + K + 1) * B ≤ R → u γ = 0 := by
  suffices H : ∀ m : ℕ, ∀ γ ∈ Dom, o ⬝ᵥ γ - o ⬝ᵥ a + K < m → ∀ r : ℤ, (∀ i, |γ i - a i| ≤ r) →
      r ≤ R → r + (o ⬝ᵥ γ - o ⬝ᵥ a + K + 1) * B ≤ R → u γ = 0 from
    fun γ hγ r hr hrR hR ↦ H (o ⬝ᵥ γ - o ⬝ᵥ a + K + 1).toNat γ hγ (by omega) r hr hrR hR
  intro m
  induction m with
  | zero =>
    intro γ hγ hm r hr hrR _
    by_contra hu
    have := hsupp γ hγ (fun i ↦ (hr i).trans hrR) hu
    omega
  | succ m ih =>
    intro γ hγ hm r hr hrR hR
    by_cases hneg : o ⬝ᵥ γ - o ⬝ᵥ a + K < 0
    · by_contra hu
      have := hsupp γ hγ (fun i ↦ (hr i).trans hrR) hu
      omega
    push Not at hneg
    have hrB : r + B ≤ R := by nlinarith
    have hsum := hP (γ + β₀)
    rw [Finsupp.sum, Finset.sum_eq_single β₀] at hsum
    · simpa [hlead] using hsum
    · intro β hβ hne
      have hβ' : P.coeff β ≠ 0 := Finsupp.mem_support_iff.1 hβ
      set η := -β + (γ + β₀) with hη
      have hηbox : ∀ i, |η i - a i| ≤ r + B := fun i ↦ by
        have h1 := hr i
        have h2 := hshift β hβ' i
        simp only [hη, Pi.add_apply, Pi.neg_apply]
        calc |-β i + (γ i + β₀ i) - a i| = |(γ i - a i) - (β i - β₀ i)| := by ring_nf
          _ ≤ |γ i - a i| + |β i - β₀ i| := abs_sub _ _
          _ ≤ r + B := add_le_add h1 h2
      have hlev : o ⬝ᵥ η = o ⬝ᵥ γ + o ⬝ᵥ β₀ - o ⬝ᵥ β := by
        simp only [hη, dotProduct_add, dotProduct_neg]; ring
      have hlow' := hlow β hβ' hne
      rcases hsort η (r + B) hrB hηbox with h0 | ⟨η', hη'D, hη'box, hη'lev, himp⟩
      · simp [h0]
      · have : u η' = 0 := ih η' hη'D (by omega) (r + B) hη'box hrB (by nlinarith)
        simp [himp this]
    · intro h
      exact absurd (Finsupp.mem_support_iff.2 (by rw [hlead]; exact one_ne_zero)) h


/-! ### Runs and the run level -/

section Runs

variable (ε : n → ℤˣ) (l : n → ℤ)

/-- `i` and `j` lie in one run of `l`: every index between them (inclusive) has the sign of `i`. -/
def SameRun (i j : n) : Prop :=
  ∀ k, min (l i) (l j) ≤ l k → l k ≤ max (l i) (l j) → ε k = ε i

open Classical in
/-- The run level: the number of indices below `i` outside the run of `i`. It is constant on runs
and increases by at least one across a change of sign. -/
def runLevel (i : n) : ℤ := (#{j | l j < l i ∧ ¬ SameRun ε l i j} : ℤ)

variable {ε l}

lemma runLevel_nonneg (i : n) : 0 ≤ runLevel ε l i := Nat.cast_nonneg _

lemma runLevel_le_card (i : n) : runLevel ε l i ≤ Fintype.card n := by
  unfold runLevel; exact_mod_cast card_le_univ _

open Classical in
lemma runLevel_filter_subset {a b : n} (hab : l a ≤ l b) :
    ({j | l j < l a ∧ ¬ SameRun ε l a j} : Finset n) ⊆
      ({j | l j < l b ∧ ¬ SameRun ε l b j} : Finset n) := by
  intro j hj
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  refine ⟨hj.1.trans_le hab, fun hb ↦ hj.2 fun k hk1 hk2 ↦ ?_⟩
  have hεa : ε a = ε b := hb a (by simp; omega) (by simp; omega)
  rw [hb k (by simp at hk1 hk2 ⊢; omega) (by simp at hk1 hk2 ⊢; omega), hεa]

/-- The run level is weakly increasing in `l`. -/
lemma runLevel_mono {a b : n} (hab : l a ≤ l b) : runLevel ε l a ≤ runLevel ε l b := by
  unfold runLevel; exact_mod_cast card_le_card (runLevel_filter_subset hab)

/-- Across a change of sign the run level increases by at least one. -/
lemma runLevel_add_one_le {a b : n} (hε : ε a ≠ ε b) (hab : l a < l b) :
    runLevel ε l a + 1 ≤ runLevel ε l b := by
  classical
  unfold runLevel
  have hsub : insert a ({j | l j < l a ∧ ¬ SameRun ε l a j} : Finset n) ⊆
      ({j | l j < l b ∧ ¬ SameRun ε l b j} : Finset n) := by
    refine insert_subset ?_ (runLevel_filter_subset hab.le)
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨hab, fun h ↦ hε (h a (by simp [hab.le]) (by simp [hab.le]))⟩
  have := card_le_card hsub
  rw [card_insert_of_notMem (by simp)] at this
  exact_mod_cast this

/-- The run level is constant on runs. -/
lemma runLevel_eq_of_sameRun {i j : n} (h : SameRun ε l i j) : runLevel ε l i = runLevel ε l j := by
  classical
  -- WLOG `l j ≤ l i`; the other case follows by symmetry of `SameRun`.
  have key : ∀ i j : n, SameRun ε l i j → l j ≤ l i → runLevel ε l i ≤ runLevel ε l j := by
    intro i j h hji
    unfold runLevel
    suffices hsub : ({k | l k < l i ∧ ¬ SameRun ε l i k} : Finset n) ⊆
        ({k | l k < l j ∧ ¬ SameRun ε l j k} : Finset n) by exact_mod_cast card_le_card hsub
    intro k hk
    simp only [mem_filter, mem_univ, true_and] at hk ⊢
    have hεij : ε j = ε i := h j (by simp) (by simp)
    have hkj : l k < l j := by
      by_contra! hle
      exact hk.2 fun m hm1 hm2 ↦ h m (by simp at hm1 hm2 ⊢; omega) (by simp at hm1 hm2 ⊢; omega)
    refine ⟨hkj, fun hjk ↦ hk.2 fun m hm1 hm2 ↦ ?_⟩
    by_cases hm : l m ≤ l j
    · rw [hjk m (by simp at hm1 hm2 ⊢; omega) (by simp at hm1 hm2 ⊢; omega), hεij]
    · exact h m (by simp at hm1 hm2 ⊢; omega) (by simp at hm1 hm2 ⊢; omega)
  have hsymm : SameRun ε l j i := fun k hk1 hk2 ↦ by
    rw [h k (by rw [min_comm]; exact hk1) (by rw [max_comm]; exact hk2)]
    exact (h j (by simp) (by simp)).symm
  rcases le_total (l j) (l i) with hji | hij
  · exact le_antisymm (key i j h hji) (runLevel_mono hji)
  · exact le_antisymm (runLevel_mono hij) (key j i hsymm hij)

/-- Elements of the root cone have nonnegative run level. -/
lemma runLevel_dotProduct_nonneg {ε : n → ℤˣ} {l : HCParam ε} {c : n → ℤ} (hc : c ∈ l.rootCone) :
    0 ≤ runLevel ε l ⬝ᵥ c := by
  by_contra! hneg
  set M : ℤ := |l ⬝ᵥ c| + 1
  have hstrict : ∀ i j : n, l j < l i → (-(M • runLevel ε l) - l) i < (-(M • runLevel ε l) - l) j := by
    intro i j hji
    have := runLevel_mono (ε := ε) hji.le
    have hM : 0 ≤ M := by positivity
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  have h := hc _ hstrict
  have e : (-(M • runLevel ε l) - l) ⬝ᵥ c = -(M * (runLevel ε l ⬝ᵥ c)) - l ⬝ᵥ c := by
    rw [sub_dotProduct, neg_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [e] at h
  have hMdef : M = |l ⬝ᵥ c| + 1 := rfl
  have hM : 0 ≤ M := by positivity
  have h1 : M * (runLevel ε l ⬝ᵥ c) ≤ M * (-1) := mul_le_mul_of_nonneg_left (by omega) hM
  linarith [le_abs_self (l ⬝ᵥ c)]

end Runs

/-! ### The leading monomial and the box of `D₀^M` -/

section Leading

open New.Orbital

variable {ε : n → ℤˣ}

/-- Variant of `rootProd_mem_leadingMonomials` asking the order only on the pairs selected by `r`. -/
lemma rootProd_mem_leadingMonomials' (l : HCParam ε) (r : ℤˣ → ℤˣ → Prop) [DecidableRel r]
    (o : n → ℤ) (h_order : ∀ a b : n, r (ε a) (ε b) → l b < l a → o b < o a) :
    (Multiplicative.ofAdd (l.lowerCount r), l.rootProd r) ∈ leadingMonomials o := by
  have h_exponent : l.lowerCount r =
      ∑ a : n, ∑ b : n with r (ε a) (ε b) ∧ l b < l a, (Pi.single a 1 : n → ℤ) := by
    simp [pi_eq_sum_univ' (l.lowerCount r), HCParam.lowerCount]
  rw [h_exponent, HCParam.rootProd]
  simp_rw [ofAdd_sum, prod_mk_prod]
  refine prod_mem fun a _ ↦ prod_mem fun b hb ↦ ?_
  obtain ⟨-, hr, h_lt⟩ := mem_filter.1 hb
  exact single_sub_single_mem_leadingMonomials o (h_order a b hr h_lt)

/-- Pairs `(v, P)` with all exponents of `P` in the box `[0, v]`. -/
def boxMonomials : Submonoid (Multiplicative (n → ℤ) × ℂ[n → ℤ]) where
  carrier := {p | ∀ γ : n → ℤ, p.2.coeff γ ≠ 0 → 0 ≤ γ ∧ γ ≤ p.1.toAdd}
  mul_mem' {a b} ha hb γ hγ := by
    obtain ⟨y, hy, z, hz, rfl⟩ : ∃ y : n → ℤ, a.2.coeff y ≠ 0 ∧ ∃ z : n → ℤ, b.2.coeff z ≠ 0 ∧
        y + z = γ := by
      simpa [mem_add] using a.2.support_coeff_mul_subset b.2 (Finsupp.mem_support_iff.2 hγ)
    obtain ⟨hy0, hy1⟩ := ha y hy
    obtain ⟨hz0, hz1⟩ := hb z hz
    exact ⟨add_nonneg hy0 hz0, by simpa using add_le_add hy1 hz1⟩
  one_mem' γ hγ := by
    have : γ = 0 := by
      by_contra h
      exact hγ (by simp [AddMonoidAlgebra.one_def, Finsupp.single_apply, Ne.symm h])
    subst this
    simp

lemma rootProd_mem_boxMonomials (l : HCParam ε) (r : ℤˣ → ℤˣ → Prop) [DecidableRel r] :
    (Multiplicative.ofAdd (∑ a : n, ∑ b : n with r (ε a) (ε b) ∧ l b < l a,
        (Pi.single a 1 + Pi.single b 1 : n → ℤ)), l.rootProd r) ∈ boxMonomials := by
  rw [HCParam.rootProd]
  simp_rw [ofAdd_sum, prod_mk_prod]
  refine prod_mem fun a _ ↦ prod_mem fun b hb ↦ ?_
  intro γ hγ
  obtain rfl | rfl : γ = Pi.single a 1 ∨ γ = Pi.single b 1 := by
    contrapose! hγ
    simp [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      hγ.1.symm, hγ.2.symm]
  · refine ⟨Pi.single_nonneg.2 zero_le_one, ?_⟩
    simpa using Pi.single_nonneg.2 zero_le_one
  · refine ⟨Pi.single_nonneg.2 zero_le_one, ?_⟩
    simpa using Pi.single_nonneg.2 zero_le_one

omit [Fintype n] in
lemma single_one_nonneg (a i : n) : 0 ≤ (Pi.single a 1 : n → ℤ) i := by
  rw [Pi.single_apply]; split_ifs <;> simp

lemma box_vector_le (l : HCParam ε) (r : ℤˣ → ℤˣ → Prop) [DecidableRel r] (i : n) :
    (∑ a : n, ∑ b : n with r (ε a) (ε b) ∧ l b < l a, (Pi.single a 1 + Pi.single b 1 : n → ℤ)) i ≤
      2 * Fintype.card n := by
  simp only [Finset.sum_apply, Pi.add_apply]
  calc ∑ a : n, ∑ b ∈ ({b | r (ε a) (ε b) ∧ l b < l a} : Finset n),
        ((Pi.single a 1 : n → ℤ) i + (Pi.single b 1 : n → ℤ) i)
      ≤ ∑ a : n, ∑ b : n, ((Pi.single a 1 : n → ℤ) i + (Pi.single b 1 : n → ℤ) i) := by
        refine sum_le_sum fun a _ ↦ sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_
        exact fun b _ _ ↦ add_nonneg (single_one_nonneg a i) (single_one_nonneg b i)
    _ = 2 * Fintype.card n := by
        simp [sum_add_distrib, Pi.single_apply]; ring

end Leading

/-! ### Sorting stays in the box, and inside runs -/

section Sorting

variable {ε : n → ℤˣ}

/-- Sorting a vector `x` in the box of radius `r` around a strictly monotone `a` (on each sign
class) keeps it in the box: the `k`-th largest value of `x` on a class is within `r` of the
`k`-th largest value of `a`. -/
lemma abs_comp_sub_le {l a x : n → ℤ} (hl : Function.Injective l) {w : Equiv.Perm n}
    (hw : ε ∘ w = ε)
    (ha : ∀ i j, ε i = ε j → l j < l i → a j < a i)
    (hx : ∀ i j, ε i = ε j → l j < l i → x (w j) < x (w i))
    {r : ℤ} (hr : ∀ i, |x i - a i| ≤ r) (i : n) : |x (w i) - a i| ≤ r := by
  classical
  have hεw : ∀ j, ε (w j) = ε j := fun j ↦ congrFun hw j
  rw [abs_le]
  constructor
  · by_contra! hlt
    let A : Finset n := {j | ε j = ε i ∧ l j ≤ l i}
    let B : Finset n := {k | ε k = ε i ∧ l k < l i}
    have hAB : A.image w ⊆ B := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hk
      simp only [A, mem_filter, mem_univ, true_and] at hj
      have hxj : x (w j) ≤ x (w i) := by
        rcases hj.2.lt_or_eq with h | h
        · exact (hx i j hj.1.symm h).le
        · rw [hl h]
      have h1 : a (w j) < a i := by have := (abs_le.1 (hr (w j))).1; linarith
      simp only [B, mem_filter, mem_univ, true_and]
      refine ⟨(hεw j).trans hj.1, ?_⟩
      by_contra! hle
      rcases hle.lt_or_eq with h | h
      · exact absurd (ha (w j) i ((hεw j).trans hj.1) h) (not_lt.2 h1.le)
      · rw [← hl h] at h1; exact lt_irrefl _ h1
    have hiB : insert i B ⊆ A := by
      intro j hj
      simp only [A, B, mem_insert, mem_filter, mem_univ, true_and] at hj ⊢
      rcases hj with rfl | hj
      · exact ⟨rfl, le_rfl⟩
      · exact ⟨hj.1, hj.2.le⟩
    have h1 := card_le_card hiB
    have h2 := card_le_card hAB
    rw [card_image_of_injective _ w.injective] at h2
    rw [card_insert_of_notMem (by simp [B])] at h1
    omega
  · by_contra! hlt
    let A : Finset n := {j | ε j = ε i ∧ l i ≤ l j}
    let B : Finset n := {k | ε k = ε i ∧ l i < l k}
    have hAB : A.image w ⊆ B := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hk
      simp only [A, mem_filter, mem_univ, true_and] at hj
      have hxj : x (w i) ≤ x (w j) := by
        rcases hj.2.lt_or_eq with h | h
        · exact (hx j i hj.1 h).le
        · rw [hl h]
      have h1 : a i < a (w j) := by have := (abs_le.1 (hr (w j))).2; linarith
      simp only [B, mem_filter, mem_univ, true_and]
      refine ⟨(hεw j).trans hj.1, ?_⟩
      by_contra! hle
      rcases hle.lt_or_eq with h | h
      · exact absurd (ha i (w j) ((hεw j).trans hj.1).symm h) (not_lt.2 h1.le)
      · rw [hl h] at h1; exact lt_irrefl _ h1
    have hiB : insert i B ⊆ A := by
      intro j hj
      simp only [A, B, mem_insert, mem_filter, mem_univ, true_and] at hj ⊢
      rcases hj with rfl | hj
      · exact ⟨rfl, le_rfl⟩
      · exact ⟨hj.1, hj.2.le⟩
    have h1 := card_le_card hiB
    have h2 := card_le_card hAB
    rw [card_image_of_injective _ w.injective] at h2
    rw [card_insert_of_notMem (by simp [B])] at h1
    omega

omit [DecidableEq n] in
lemma abs_twoRho_le (l : n → ℤ) (r : n → n → Prop) [DecidableRel r] (i : n) :
    |twoRho l r i| ≤ Fintype.card n := by
  unfold twoRho
  have h1 : (#{j : n | r i j ∧ l j < l i} : ℤ) ≤ Fintype.card n := by exact_mod_cast card_le_univ _
  have h2 : (#{j : n | r i j ∧ l i < l j} : ℤ) ≤ Fintype.card n := by exact_mod_cast card_le_univ _
  rw [abs_le]; constructor <;> omega

omit [DecidableEq n] in
/-- `2 a_i` is within `5 N + 1` of `l_i`, for `a = Λ + δ`. -/
lemma abs_two_mul_center_sub_le (l : HCParam ε) (i : n) :
    |2 * (l.lowestKType i + l.lowerCount Eq i) - l i| ≤ 5 * Fintype.card n + 1 := by
  have h1 := abs_le.1 (abs_twoRho_le l ⊤ i)
  have h2 := abs_le.1 (abs_twoRho_le l (fun i j ↦ ε i = ε j) i)
  have h3 := l.lowerCount_nonneg Eq i
  have h4 := l.lowerCount_le_card Eq i
  simp only [lowestKType, paramAddRho] at *
  rw [abs_le]; constructor <;> omega

omit [DecidableEq n] in
/-- Indices of one sign whose centres `a = Λ + δ` are close lie in one run. -/
lemma sameRun_of_abs_center_sub_le {h : ℕ} {l : HCParam ε} (hl : l.HasGap h) {i j : n}
    (hε : ε i = ε j) {r : ℤ} (hr : 2 * r + 5 * Fintype.card n + 1 < 2 * h)
    (hij : |(l.lowestKType i + l.lowerCount Eq i) - (l.lowestKType j + l.lowerCount Eq j)| ≤ 2 * r) :
    SameRun ε l i j := by
  by_contra hne
  simp only [SameRun, not_forall] at hne
  obtain ⟨k, hk1, hk2, hk⟩ := hne
  have hik := hl.gap i k (Ne.symm hk)
  have hjk := hl.gap j k (by rw [← hε]; exact Ne.symm hk)
  have ai := abs_le.1 (abs_two_mul_center_sub_le l i)
  have aj := abs_le.1 (abs_two_mul_center_sub_le l j)
  have hd := abs_le.1 hij
  rcases le_total (l j) (l i) with hji | hij'
  · rw [min_eq_right hji] at hk1; rw [max_eq_left hji] at hk2
    rw [abs_of_nonneg (by omega)] at hik
    rw [abs_of_nonpos (by omega)] at hjk
    omega
  · rw [min_eq_left hij'] at hk1; rw [max_eq_right hij'] at hk2
    rw [abs_of_nonpos (by omega)] at hik
    rw [abs_of_nonneg (by omega)] at hjk
    omega

end Sorting

/-! ### Lemma U -/

section LemmaU

open New.Orbital

variable {ε : n → ℤˣ}

/-- The window constant `R = (N² + N + 1) · 2 (4 N² + 1) N + 1` of Lemma U. -/
def windowRadius (N : ℕ) : ℤ := (N ^ 2 + N + 1) * (2 * (4 * N ^ 2 + 1) * N) + 1

lemma windowRadius_lt {N : ℕ} (hN : 0 < N) :
    2 * windowRadius N + 5 * N + 1 < 2 * ((500 * N ^ 3 + 10 * N ^ 5 : ℕ) : ℤ) := by
  unfold windowRadius
  push_cast
  have hN' : (1 : ℤ) ≤ N := by exact_mod_cast hN
  nlinarith [pow_pos (by omega : (0 : ℤ) < N) 3, pow_pos (by omega : (0 : ℤ) < N) 4,
    pow_pos (by omega : (0 : ℤ) < N) 5, sq_nonneg ((N : ℤ) - 2),
    mul_nonneg (pow_pos (by omega : (0 : ℤ) < N) 3).le (sq_nonneg ((N : ℤ) - 2))]

/-- **Lemma U** (with a corrected `N²` factor). Let `l` have gap `500 N³ + 10 N⁵`, let `u` be
antisymmetric under the Weyl group of `K` with `D₀^M · u = 0` coefficientwise (`D₀ = (-l).rootProd
Ne`, `M = 4 N² + 1`), and suppose that for dominant `μ` with `u(μ + δ) ≠ 0` some `μ - Λ ∓ e_j` lies in
the root cone. Then `u(μ + δ) = 0` for every dominant `μ` with `|μ - Λ|_∞ ≤ 1`. -/
theorem eq_zero_of_rootProd_pow_mul_eq_zero [Nonempty n] {l : HCParam ε}
    (hg : l.HasLargeGap (10 * Fintype.card n ^ 5)) {u : (n → ℤ) → ℂ} (hu : IsWeylAntisymm ε u)
    (hP : ∀ γ, ((-l).rootProd Ne ^ (4 * Fintype.card n ^ 2 + 1)).coeff.sum
      (fun β c ↦ c * u (-β + γ)) = 0)
    (hsupp : ∀ μ, IsKDominant ε (-l) μ → u (μ + l.lowerCount Eq) ≠ 0 → ∃ j,
      μ - l.lowestKType - Pi.single j 1 ∈ l.rootCone ∨ μ - l.lowestKType + Pi.single j 1 ∈ l.rootCone)
    {μ : n → ℤ} (hμ : IsKDominant ε (-l) μ) (hwin : ∀ i, |μ i - l.lowestKType i| ≤ 1) :
    u (μ + l.lowerCount Eq) = 0 := by
  classical
  set N := Fintype.card n with hN
  set M := 4 * N ^ 2 + 1 with hM
  set δ : n → ℤ := l.lowerCount Eq with hδ
  set a : n → ℤ := l.lowestKType + δ with ha_def
  set o : n → ℤ := runLevel ε l with ho
  set D : ℂ[n → ℤ] := (-l).rootProd Ne ^ M with hD
  set β₀ : n → ℤ := M • (-l).lowerCount Ne with hβ₀
  set v : n → ℤ := ∑ a : n, ∑ b : n with ε a ≠ ε b ∧ (-l) b < (-l) a,
    (Pi.single a 1 + Pi.single b 1 : n → ℤ) with hv
  have hl : Function.Injective l := hg.injective
  -- the leading monomial and the box of `D`
  have hlead_mem : (Multiplicative.ofAdd β₀, D) ∈ leadingMonomials (-o) := by
    have := pow_mem (rootProd_mem_leadingMonomials' (-l) Ne (-o) fun a b hab hlt ↦ by
      have := runLevel_add_one_le (ε := ε) (l := l) hab (by simpa using hlt)
      simp only [ho, Pi.neg_apply]; omega) M
    rwa [Prod.pow_mk, ← ofAdd_nsmul] at this
  have hbox_mem : (Multiplicative.ofAdd (M • v), D) ∈ boxMonomials := by
    have := pow_mem (rootProd_mem_boxMonomials (-l) Ne) M
    rwa [Prod.pow_mk, ← ofAdd_nsmul] at this
  rw [mem_leadingMonomials_iff] at hlead_mem
  have hlead : D.coeff β₀ = 1 := hlead_mem.1
  have hlow : ∀ β, D.coeff β ≠ 0 → β ≠ β₀ → o ⬝ᵥ β₀ + 1 ≤ o ⬝ᵥ β := by
    intro β hβ hne
    rcases (hlead_mem.2 β hβ).2 with h | h
    · exact absurd h hne
    · simp only [neg_dotProduct] at h; omega
  have hshift : ∀ β, D.coeff β ≠ 0 → ∀ i, |β i - β₀ i| ≤ 2 * M * N := by
    intro β hβ i
    obtain ⟨h0, h1⟩ := hbox_mem β hβ
    obtain ⟨h0', h1'⟩ := hbox_mem β₀ (by rw [hlead]; exact one_ne_zero)
    have hvi := box_vector_le (-l) Ne i
    have e1 := h0 i; have e2 := h1 i; have e3 := h0' i; have e4 := h1' i
    simp only [Pi.zero_apply, toAdd_ofAdd, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply] at e1 e2 e3 e4
    have hMv : (M : ℤ) * v i ≤ M * (2 * N) := mul_le_mul_of_nonneg_left hvi (by positivity)
    rw [abs_le]; constructor <;> push_cast <;> nlinarith
  -- `a` is strictly increasing on each sign class
  have hδstrict : ∀ i j, ε i = ε j → l j < l i → δ j < δ i := by
    intro i j hε hji
    exact Nat.cast_lt.2 (card_lt_card ((ssubset_iff_of_subset (by
      intro k hk; simp only [mem_filter, mem_univ, true_and] at hk ⊢
      exact ⟨hε.trans hk.1, hk.2.trans hji⟩)).2
      ⟨j, by simp [hε, hji], by simp⟩))
  have ha : ∀ i j, ε i = ε j → l j < l i → a j < a i := fun i j hε hji ↦
    add_lt_add_of_le_of_lt (hg.isKDominant_lowestKType i j hε (neg_lt_neg hji)) (hδstrict i j hε hji)
  have hR := windowRadius_lt (Fintype.card_pos (α := n))
  have hoN : ∀ i, 0 ≤ o i ∧ o i ≤ N := fun i ↦ ⟨runLevel_nonneg i, runLevel_le_card i⟩
  have hlev : ∀ γ : n → ℤ, o ⬝ᵥ γ - o ⬝ᵥ a = o ⬝ᵥ (γ - δ - l.lowestKType) := fun γ ↦ by
    simp only [ha_def, dotProduct_sub, dotProduct_add]; ring
  refine window_eq_zero u D β₀ a o {γ | IsKDominant ε (-l) (γ - δ)} N (2 * M * N) (windowRadius N)
    (by positivity) hP hlead hlow hshift ?_ ?_ (μ + δ) (by simpa using hμ) 1 ?_ ?_ ?_
  · intro η r hrR hη
    by_cases h_inj : ∃ i j : n, ε i = ε j ∧ η i = η j ∧ i ≠ j
    · left
      obtain ⟨i, j, hε, hη', hij⟩ := h_inj
      have h_neg : u η = -u η := by
        simpa [show η ∘ Equiv.swap i j = η from funext (Equiv.apply_swap_eq_self hη'), hij] using
          hu (Equiv.swap i j) (funext (Equiv.apply_swap_eq_self hε)) η
      simpa using self_eq_neg.1 h_neg
    · right
      push Not at h_inj
      obtain ⟨w, hw, h_mono⟩ := exists_perm_comp_eq_and_apply_le_apply hl η
      have h_strict (x y : n) (hε : ε x = ε y) (hxy : l x < l y) : (η ∘ w) x < (η ∘ w) y := by
        refine (h_mono x y hε hxy.le).lt_of_ne fun h_eq ↦ hxy.ne (congrArg l (w.injective ?_))
        exact h_inj (w x) (w y) ((congrFun hw x).trans (hε.trans (congrFun hw y).symm)) h_eq
      have hbox : ∀ i, |η (w i) - a i| ≤ r :=
        abs_comp_sub_le hl hw ha (fun i j hε hji ↦ h_strict j i hε.symm hji) hη
      refine ⟨η ∘ w, isKDominant_sub_lowerCount hl h_strict, hbox, ?_, fun h0 ↦ ?_⟩
      · have hrun : ∀ i, o (w i) = o i := fun i ↦ by
          have hεi : ε i = ε (w i) := (congrFun hw i).symm
          have hd : |(l.lowestKType i + l.lowerCount Eq i) -
              (l.lowestKType (w i) + l.lowerCount Eq (w i))| ≤ 2 * r := by
            have h1 := abs_le.1 (hbox i); have h2 := abs_le.1 (hη (w i))
            simp only [ha_def, hδ, Pi.add_apply] at h1 h2
            rw [abs_le]; constructor <;> linarith
          exact (runLevel_eq_of_sameRun (sameRun_of_abs_center_sub_le hg hεi
            (by push_cast at hR ⊢; linarith) hd)).symm
        simp only [dotProduct, Function.comp_apply]
        rw [← Equiv.sum_comp w (fun i ↦ o i * η i)]
        simp [hrun]
      · have := hu w hw η
        rw [h0] at this
        rcases mul_eq_zero.1 this.symm with h | h
        · simp at h
        · exact h
  · intro γ hγ _ hu0
    obtain ⟨j, hj | hj⟩ := hsupp (γ - δ) hγ (by simpa using hu0)
    · have h := runLevel_dotProduct_nonneg hj
      rw [dotProduct_sub, dotProduct_single, mul_one] at h
      rw [hlev]
      have := hoN j
      simp only [ho] at h this ⊢
      linarith
    · have h := runLevel_dotProduct_nonneg hj
      rw [dotProduct_add, dotProduct_single, mul_one] at h
      rw [hlev]
      have := hoN j
      simp only [ho] at h this ⊢
      linarith
  · intro i
    have := hwin i
    simp only [ha_def, Pi.add_apply]
    rwa [add_sub_add_right_eq_sub]
  · unfold windowRadius
    have : (0 : ℤ) ≤ ((N : ℤ) ^ 2 + N + 1) * (2 * (4 * N ^ 2 + 1) * N) := by positivity
    linarith
  · have hsum : o ⬝ᵥ (μ + δ - δ - l.lowestKType) ≤ N * N := by
      simp only [add_sub_cancel_right, dotProduct]
      calc ∑ i, o i * (μ - l.lowestKType) i ≤ ∑ _i : n, (N : ℤ) := by
            refine sum_le_sum fun i _ ↦ ?_
            have h1 := hoN i
            have h2 := (abs_le.1 (hwin i)).2
            simp only [Pi.sub_apply]
            nlinarith
        _ = N * N := by simp [hN]
    rw [hlev]
    have hB : (0 : ℤ) ≤ 2 * M * N := by positivity
    unfold windowRadius
    have : (o ⬝ᵥ (μ + δ - δ - l.lowestKType) + N + 1) * (2 * M * N) ≤
        (N * N + N + 1) * (2 * M * N) := mul_le_mul_of_nonneg_right (by linarith) hB
    simp only [hM] at this ⊢
    push_cast at this ⊢
    nlinarith

end LemmaU

end New.KZ
