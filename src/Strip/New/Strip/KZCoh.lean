module

public import Strip.New.Strip.KZWindow

set_option autoImplicit false

/-!
# Lemma COH

For `l` of gap `500 N³ + 10 N⁵ + 1`, dominant `μ` with `|μ - Λ(l)|_∞ ≤ 1`:

  `∑_{j : μ - e_j dominant} m_l(μ - e_j) = ∑_{c ∈ Reg⁺(l)} m_{l + 2 e_c}(μ)`,

with `m_l(ν) = finrank (l.kHighestSpace ν)` and `Reg⁺(l) = {c | l + 2 e_c injective}`.
Proof: `χ_V · alt_ε(x^κ) = ∑_c alt_ε(x^{κ + e_c})`, the singular terms vanish, so by (CH) for `l` and
each `l + 2 e_c` the function `u = χ_V t_l - ∑_c t_{l_c}` is antisymmetric with `D₀^{N'+1} u = 0`;
Lemma U gives `u(μ + δ) = 0`.
-/

@[expose] public section

noncomputable section

namespace New.KZ

open Finset AddMonoidAlgebra Matrix New.Orbital

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}

/-! ### Laurent identities -/

variable (n) in
/-- The character `χ_V = ∑_j x_j` of the standard representation. -/
def stdChar : ℂ[n → ℤ] := ∑ j : n, single (Pi.single j 1) 1

lemma coeff_single_one_mul_shift (e : n → ℤ) (A : ℂ[n → ℤ]) (γ : n → ℤ) :
    (single e (1 : ℂ) * A).coeff γ = A.coeff (-e + γ) := by
  rw [coeff_single_mul_eq_mul_coeff (-e + γ) fun m' _ ↦
    ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [h]; abel⟩, one_mul]

lemma coeff_stdChar_mul (A : ℂ[n → ℤ]) (γ : n → ℤ) :
    (stdChar n * A).coeff γ = ∑ j : n, A.coeff (-Pi.single j 1 + γ) := by
  simp only [stdChar, Finset.sum_mul, coeff_sum, Finsupp.finsetSum_apply, coeff_single_one_mul_shift]

/-- `χ_V · alt_ε(x^κ) = ∑_c alt_ε(x^{κ + e_c})`. -/
lemma stdChar_mul_alternant (κ : n → ℤ) :
    stdChar n * alternant ε κ = ∑ c : n, alternant ε (κ + Pi.single c 1) := by
  have hcomp : ∀ (w : Equiv.Perm n) (c : n),
      (κ + Pi.single c 1) ∘ w = κ ∘ w + Pi.single (w.symm c) 1 := fun w c ↦ by
    funext i; simp [Pi.single_apply, Equiv.eq_symm_apply]
  simp only [stdChar, alternant, Finset.sum_mul, Finset.mul_sum, mul_ite, mul_zero,
    single_mul_single, one_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  split_ifs with hw
  · simp only [hw, ite_true, hcomp]
    conv_rhs => rw [← Equiv.sum_comp w]
    simp only [Equiv.symm_apply_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm]
  · simp [hw]

/-- An alternant with two equal entries of one sign vanishes. -/
lemma alternant_eq_zero_of_eq {κ : n → ℤ} {i j : n} (hij : i ≠ j) (hε : ε i = ε j)
    (hκ : κ i = κ j) : alternant ε κ = 0 := by
  set τ := Equiv.swap i j
  have hετ : ε ∘ τ = ε := funext (Equiv.apply_swap_eq_self hε)
  have hκτ : κ ∘ τ = κ := funext (Equiv.apply_swap_eq_self hκ)
  have h : alternant ε κ = -alternant ε κ := by
    conv_lhs => rw [alternant, ← Equiv.sum_comp (Equiv.mulLeft τ)]
    rw [alternant, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [Equiv.coe_mulLeft, Equiv.Perm.coe_mul, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij]
    have e1 : ε ∘ (τ ∘ w) = ε ∘ w := by rw [← Function.comp_assoc, hετ]
    have e2 : κ ∘ (τ ∘ w) = κ ∘ w := by rw [← Function.comp_assoc, hκτ]
    rw [e1, e2]
    split_ifs
    · simp [τ, Equiv.Perm.sign_swap hij, ← AddMonoidAlgebra.single_neg]
    · simp
  have h2 : (2 : ℂ) • alternant ε κ = 0 := by rw [two_smul]; nth_rw 2 [h]; simp
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-! ### Parameters of the same order -/

/-- `l` and `l'` have the same strict order. -/
def SameOrder (l l' : n → ℤ) : Prop := ∀ i j, l i < l j ↔ l' i < l' j

namespace SameOrder

variable {l l' : HCParam ε}

lemma neg (h : SameOrder l l') : SameOrder (-l) (-l') := fun i j ↦ by
  simpa only [Pi.neg_apply, neg_lt_neg_iff] using h j i

lemma lowerCount_eq (h : SameOrder l l') (r : ℤˣ → ℤˣ → Prop) [DecidableRel r] :
    l.lowerCount r = l'.lowerCount r := by
  funext a; simp only [HCParam.lowerCount, show ∀ i j, l i < l j ↔ l' i < l' j from h]

lemma rootProd_eq (h : SameOrder l l') (r : ℤˣ → ℤˣ → Prop) [DecidableRel r] :
    l.rootProd r = l'.rootProd r := by
  simp only [HCParam.rootProd, show ∀ i j, l i < l j ↔ l' i < l' j from h]

omit [DecidableEq n] in
lemma twoRho_eq (h : SameOrder l l') (r : n → n → Prop) [DecidableRel r] :
    twoRho l r = twoRho l' r := by
  funext i; simp only [twoRho, show ∀ i j, l i < l j ↔ l' i < l' j from h]

omit [DecidableEq n] in
lemma isKDominant_iff (h : SameOrder l l') (μ : n → ℤ) :
    IsKDominant ε (-l) μ ↔ IsKDominant ε (-l') μ := by
  simp only [IsKDominant, Pi.neg_apply, neg_lt_neg_iff,
    show ∀ i j, l i < l j ↔ l' i < l' j from h]

omit [DecidableEq n] in
lemma rootCone_eq (h : SameOrder l l') : l.rootCone = l'.rootCone := by
  ext β; simp only [HCParam.rootCone, Set.mem_ofPred_eq, show ∀ i j, l i < l j ↔ l' i < l' j from h]

lemma isStraightening {s : (n → ℤ) → ℤ} {ν : (n → ℤ) → n → ℤ} (h : SameOrder l l')
    (hs : IsStraightening l s ν) : IsStraightening l' s ν :=
  ⟨fun γ ↦ (h.isKDominant_iff _).1 (hs.isKDominant γ), fun γ t ht ↦ by
    rw [← h.lowerCount_eq]; exact hs.apply_eq γ t ht⟩

end SameOrder

/-! ### The shifted parameter `l + 2 e_c` -/

omit [DecidableEq n] in
lemma HasGap.mono' {l : HCParam ε} {h : ℕ} (hg : l.HasGap (h + 1)) : l.HasGap h :=
  ⟨hg.injective, hg.parity, fun i j hij ↦ by have := hg.gap i j hij; push_cast at this; linarith⟩

/-! ### The shifted parameters `l ± 2 e_c`

`shiftBy s l c = l + 2 s e_c`; the facts below hold uniformly for `s = ±1` and serve both
`V` (`shift`, `s = 1`) and `V*` (`shiftNeg` in `KZDual`, `s = -1`). -/

/-- The shifted parameter `l + 2 s e_c`. -/
def shiftBy (s : ℤ) (l : HCParam ε) (c : n) : HCParam ε := l + (2 * s) • Pi.single c 1

omit [Fintype n] in
lemma shiftBy_apply (s : ℤ) (l : HCParam ε) (c i : n) :
    shiftBy s l c i = l i + 2 * s * (Pi.single c 1 : n → ℤ) i := by
  simp only [shiftBy, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- The shifted parameter `l + 2 e_c`. -/
def shift (l : HCParam ε) (c : n) : HCParam ε := l + 2 • Pi.single c 1

omit [Fintype n] in
lemma shift_eq_shiftBy (l : HCParam ε) (c : n) : shift l c = shiftBy 1 l c := by
  funext i; simp [shift, shiftBy]

lemma shift_apply (l : HCParam ε) (c i : n) : shift l c i = l i + 2 * (Pi.single c 1 : n → ℤ) i := by
  simp [shift]

lemma single_one_cases (c i : n) :
    ((Pi.single c 1 : n → ℤ) i = 1 ∧ i = c) ∨ ((Pi.single c 1 : n → ℤ) i = 0 ∧ i ≠ c) := by
  by_cases h : i = c
  · left; subst h; simp
  · right; simp [Pi.single_apply, h]

section ShiftBy

variable {s : ℤ} (hs : s = 1 ∨ s = -1)
include hs

lemma sameOrder_shiftBy {l : HCParam ε} {h : ℕ} (hg : l.HasGap h) {c : n}
    (hinj : Function.Injective (shiftBy s l c)) : SameOrder l (shiftBy s l c) := by
  intro i j
  have pi := Int.even_iff.1 (hg.parity i)
  have pj := Int.even_iff.1 (hg.parity j)
  by_cases hij : i = j
  · subst hij; simp
  have h1 := hg.injective.ne hij
  have h2 := hinj.ne hij
  simp only [shiftBy_apply] at h2 ⊢
  rcases hs with rfl | rfl <;> by_cases hic : i = c <;> by_cases hjc : j = c
  all_goals first
    | exact absurd (hic.trans hjc.symm) hij
    | (subst hic; simp only [Pi.single_apply, hjc, ite_false, ite_true] at h2 ⊢; omega)
    | (subst hjc; simp only [Pi.single_apply, hic, ite_false, ite_true] at h2 ⊢; omega)
    | (simp only [Pi.single_apply, hic, hjc, ite_false] at h2 ⊢; omega)

lemma hasGap_shiftBy {l : HCParam ε} {h : ℕ} (hg : l.HasGap (h + 1)) {c : n}
    (hinj : Function.Injective (shiftBy s l c)) :
    HasGap (ε := ε) (shiftBy s l c) h := by
  refine ⟨hinj, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have := Int.even_iff.1 (hg.parity i)
    refine Int.even_iff.2 ?_
    simp only [shiftBy_apply]
    rcases single_one_cases c i with ⟨hi, -⟩ | ⟨hi, -⟩ <;> rw [hi] <;> omega
  · have hgap := hg.gap i j hij
    simp only [shiftBy_apply]
    push_cast at hgap ⊢
    rw [le_abs] at hgap ⊢
    rcases hs with rfl | rfl <;>
    rcases single_one_cases c i with ⟨hi, -⟩ | ⟨hi, -⟩ <;>
      rcases single_one_cases c j with ⟨hj, -⟩ | ⟨hj, -⟩ <;> rw [hi, hj] <;> omega

omit hs in
lemma lowestKType_shiftBy {l : HCParam ε} {c : n} (hord : SameOrder l (shiftBy s l c)) :
    HCParam.lowestKType (ε := ε) (shiftBy s l c) = l.lowestKType + s • Pi.single c 1 := by
  funext i
  simp only [lowestKType, paramAddRho, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ← hord.twoRho_eq, shiftBy_apply]
  rcases single_one_cases c i with ⟨hi, -⟩ | ⟨hi, -⟩ <;> rw [hi] <;> omega

omit hs in
lemma numeratorExponent_shiftBy {l : HCParam ε} {c : n}
    (hord : SameOrder l (shiftBy s l c)) :
    numeratorExponent (ε := ε) (shiftBy s l c) = numeratorExponent l + s • Pi.single c 1 := by
  have h1 : ∀ i, (-(shiftBy s l c)).compactForm.lowerCount Eq i =
      (-l).compactForm.lowerCount Eq i :=
    fun i ↦ congrFun ((SameOrder.neg (ε := (1 : n → ℤˣ)) (l := l) (l' := shiftBy s l c)
      hord).lowerCount_eq Eq).symm i
  funext i
  simp only [numeratorExponent, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [h1 i]
  simp only [paramAddRho, ← hord.twoRho_eq, shiftBy_apply]
  rcases single_one_cases c i with ⟨hi, -⟩ | ⟨hi, -⟩ <;> rw [hi] <;> omega

/-- For a singular shift (`l + 2 s e_c` not injective) the alternant of `κ + s e_c` vanishes. -/
lemma alternant_shiftBy_eq_zero {l : HCParam ε} {h : ℕ} (hg : l.HasGap (h + 2)) {c : n}
    (hc : ¬ Function.Injective (shiftBy s l c)) :
    alternant ε (numeratorExponent l + s • Pi.single c 1) = 0 := by
  have hl := hg.injective
  obtain ⟨j, hjc, hj⟩ : ∃ j, j ≠ c ∧ l j = l c + 2 * s := by
    simp only [Function.Injective, not_forall] at hc
    obtain ⟨a, b, hab, hne⟩ := hc
    simp only [shiftBy_apply] at hab
    by_cases hac : a = c <;> by_cases hbc : b = c
    · exact absurd (hac.trans hbc.symm) hne
    · subst hac; simp only [Pi.single_apply, hbc, ite_false, ite_true] at hab
      exact ⟨b, hbc, by omega⟩
    · subst hbc; simp only [Pi.single_apply, hac, ite_false, ite_true] at hab
      exact ⟨a, hac, by omega⟩
    · simp only [Pi.single_apply, hac, hbc, ite_false] at hab
      exact absurd (hl (by omega)) hne
  have hε : ε j = ε c := by
    by_contra hne
    have := hg.gap j c hne
    rw [hj, show l c + 2 * s - l c = 2 * s by ring] at this
    rcases hs with rfl | rfl <;> norm_num at this <;> omega
  have k1 := two_mul_numeratorExponent hg j
  have k2 := two_mul_numeratorExponent hg c
  refine alternant_eq_zero_of_eq hjc hε ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, hjc, ite_false, ite_true]
  rcases hs with rfl | rfl <;> omega

end ShiftBy

lemma sameOrder_shift {l : HCParam ε} {h : ℕ} (hg : l.HasGap h) {c : n}
    (hinj : Function.Injective (shift l c)) : SameOrder l (shift l c) := by
  rw [shift_eq_shiftBy] at hinj ⊢; exact sameOrder_shiftBy (.inl rfl) hg hinj

lemma hasGap_shift {l : HCParam ε} {h : ℕ} (hg : l.HasGap (h + 1)) {c : n}
    (hinj : Function.Injective (shift l c)) :
    HasGap (ε := ε) (shift l c) h := by
  rw [shift_eq_shiftBy] at hinj ⊢; exact hasGap_shiftBy (.inl rfl) hg hinj

lemma lowestKType_shift {l : HCParam ε} {c : n} (hord : SameOrder l (shift l c)) :
    HCParam.lowestKType (ε := ε) (shift l c) = l.lowestKType + Pi.single c 1 := by
  rw [shift_eq_shiftBy] at hord ⊢; simpa using lowestKType_shiftBy hord

lemma numeratorExponent_shift {l : HCParam ε} {c : n}
    (hord : SameOrder l (shift l c)) :
    numeratorExponent (ε := ε) (shift l c) = numeratorExponent l + Pi.single c 1 := by
  rw [shift_eq_shiftBy] at hord ⊢; simpa using numeratorExponent_shiftBy hord

/-- For a singular shift (`l + 2 e_c` not injective) the alternant of `κ + e_c` vanishes. -/
lemma alternant_shift_eq_zero {l : HCParam ε} {h : ℕ} (hg : l.HasGap (h + 2)) {c : n}
    (hc : ¬ Function.Injective (shift l c)) :
    alternant ε (numeratorExponent l + Pi.single c 1) = 0 := by
  rw [shift_eq_shiftBy] at hc; simpa using alternant_shiftBy_eq_zero (.inl rfl) hg hc

/-! ### The straightening is antisymmetric -/

/-- An antisymmetric function vanishes where two entries of one sign agree. -/
lemma antisymm_eq_zero_of_eq {t : (n → ℤ) → ℂ} (ht : IsWeylAntisymm ε t) {γ : n → ℤ}
    {i j : n} (hij : i ≠ j) (hε : ε i = ε j) (hγ : γ i = γ j) : t γ = 0 := by
  have h_neg : t γ = -t γ := by
    simpa [show γ ∘ Equiv.swap i j = γ from funext (Equiv.apply_swap_eq_self hγ), hij] using
      ht (Equiv.swap i j) (funext (Equiv.apply_swap_eq_self hε)) γ
  simpa using self_eq_neg.1 h_neg

namespace StraighteningFacts

variable {l : HCParam ε} {s : (n → ℤ) → ℤ} {ν : (n → ℤ) → n → ℤ}

lemma sign_comp (hs : IsStraightening l s ν) (hl : l.Injective) {γ : n → ℤ} (h0 : s γ ≠ 0)
    (w : Equiv.Perm n) (hw : ε ∘ w = ε) : s (γ ∘ w) = w.sign * s γ ∧ ν (γ ∘ w) = ν γ := by
  have key := isWeylAntisymm_alternant (ε := ε) (ν := ν γ + l.lowerCount Eq) w hw γ
  rw [hs.coeff_alternant hl (hs.isKDominant γ), hs.coeff_alternant hl (hs.isKDominant γ)] at key
  simp only [ite_true, mul_one] at key
  have hne : (w.sign : ℂ) * (s γ : ℂ) ≠ 0 := mul_ne_zero (by simp) (by exact_mod_cast h0)
  by_cases hν : ν (γ ∘ w) = ν γ
  · refine ⟨?_, hν⟩
    rw [ite_cond_eq_true _ _ (eq_true hν), mul_one] at key
    exact_mod_cast key
  · rw [ite_cond_eq_false _ _ (eq_false hν), mul_zero] at key
    exact absurd key.symm hne

lemma eq_zero_comp (hs : IsStraightening l s ν) (hl : l.Injective) {γ : n → ℤ} (h0 : s γ = 0)
    (w : Equiv.Perm n) (hw : ε ∘ w = ε) : s (γ ∘ w) = 0 := by
  by_contra hne
  have hw' : ε ∘ w.symm = ε := by
    funext i; have := congrFun hw (w.symm i); simp only [Function.comp_apply,
      Equiv.apply_symm_apply] at this; exact this.symm
  have := (sign_comp hs hl hne w.symm hw').1
  rw [show (γ ∘ w) ∘ w.symm = γ by funext i; simp, h0] at this
  have h2 : (Equiv.Perm.sign w.symm : ℤ) ≠ 0 := by simp
  exact hne (by
    have := this.symm
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h h2
    · exact h)

/-- `γ ↦ s γ · f (ν γ)` is antisymmetric. -/
lemma isWeylAntisymm_mul (hs : IsStraightening l s ν) (hl : l.Injective) (f : (n → ℤ) → ℂ) :
    IsWeylAntisymm ε fun γ ↦ (s γ : ℂ) * f (ν γ) := by
  intro w hw γ
  by_cases h0 : s γ = 0
  · simp [h0, eq_zero_comp hs hl h0 w hw]
  · obtain ⟨h1, h2⟩ := sign_comp hs hl h0 w hw
    show (s (γ ∘ w) : ℂ) * f (ν (γ ∘ w)) = _ * ((s γ : ℂ) * f (ν γ))
    rw [h1, h2]; push_cast; ring

lemma eq_zero_of_eq (hs : IsStraightening l s ν) (hl : l.Injective) {γ : n → ℤ} {i j : n}
    (hij : i ≠ j) (hε : ε i = ε j) (hγ : γ i = γ j) : s γ = 0 := by
  have h := hs.coeff_alternant hl (hs.isKDominant γ) γ
  rw [antisymm_eq_zero_of_eq (isWeylAntisymm_alternant (ε := ε)) hij hε hγ] at h
  simp only [ite_true, mul_one] at h
  exact_mod_cast h.symm

end StraighteningFacts

/-! ### The multiplicity series near `δ` -/

section Mult

variable {l : HCParam ε} {s : (n → ℤ) → ℤ} {ν : (n → ℤ) → n → ℤ}

lemma multSeries_add_lowerCount (hs : IsStraightening l s ν) (hl : l.Injective) {μ : n → ℤ}
    (hμ : IsKDominant ε (-l) μ) :
    multSeries l s ν (μ + l.lowerCount Eq) = Module.finrank ℂ (l.kHighestSpace μ) := by
  obtain ⟨h1, h2⟩ := hs.apply_add_lowerCount hl hμ
  rw [multSeries, h2, h1]
  simp

/-- If `μ` is dominant and `μ - e_j` is not, then `μ + δ - e_j` has two equal entries of one sign:
at `j` and at the index of the sign of `j` just below it. -/
lemma exists_eq_of_not_isKDominant (hl : l.Injective) {μ : n → ℤ} (hμ : IsKDominant ε (-l) μ)
    {j : n} (h : ¬ IsKDominant ε (-l) (μ - Pi.single j 1)) :
    ∃ y, y ≠ j ∧ ε y = ε j ∧
      (μ + l.lowerCount Eq - Pi.single j 1 : n → ℤ) y =
        (μ + l.lowerCount Eq - Pi.single j 1 : n → ℤ) j := by
  classical
  simp only [IsKDominant, not_forall, Pi.neg_apply, neg_lt_neg_iff, not_le] at h
  obtain ⟨x, y, hxy, hlt, hgt⟩ := h
  have hμxy := hμ x y hxy (neg_lt_neg hlt)
  simp only [Pi.sub_apply, Pi.single_apply] at hgt
  have hyx : y ≠ x := fun h ↦ (lt_irrefl _ (h ▸ hlt))
  have hxj : x = j := by
    by_contra hne
    simp only [hne, ite_false] at hgt
    split_ifs at hgt <;> omega
  subst hxj
  simp only [hyx, ite_false, ite_true] at hgt
  let S : Finset n := {z | ε z = ε x ∧ l z < l x}
  obtain ⟨y', hy'S, hmax⟩ := S.exists_max_image l ⟨y, by simp [S, hxy.symm, hlt]⟩
  simp only [S, mem_filter, mem_univ, true_and] at hy'S
  have hyy' : l y ≤ l y' := hmax y (by simp [S, hxy.symm, hlt])
  have h1 : μ y ≤ μ y' := by
    rcases hyy'.lt_or_eq with h | h
    · exact hμ y' y (hy'S.1.trans hxy) (neg_lt_neg h)
    · rw [hl h]
  have h2 : μ y' ≤ μ x := hμ x y' hy'S.1.symm (neg_lt_neg hy'S.2)
  have hδ : l.lowerCount Eq x = l.lowerCount Eq y' + 1 := by
    simp only [HCParam.lowerCount]
    have : ({b | ε x = ε b ∧ l b < l x} : Finset n) =
        insert y' ({b | ε y' = ε b ∧ l b < l y'} : Finset n) := by
      ext b
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨hb1, hb2⟩
        have hb := hmax b (by simp [S, hb1.symm, hb2])
        rcases hb.lt_or_eq with h | h
        · exact Or.inr ⟨hy'S.1.trans hb1, h⟩
        · exact Or.inl (hl h)
      · rintro (rfl | ⟨hb1, hb2⟩)
        · exact ⟨hy'S.1.symm, hy'S.2⟩
        · exact ⟨hy'S.1.symm.trans hb1, hb2.trans hy'S.2⟩
    rw [this, card_insert_of_notMem (by simp)]
    push_cast; ring
  have hy'x : y' ≠ x := fun h ↦ lt_irrefl _ (h ▸ hy'S.2)
  refine ⟨y', hy'x, hy'S.1, ?_⟩
  simp only [Pi.sub_apply, Pi.add_apply, Pi.single_apply, hy'x, ite_false, ite_true]
  omega

open Classical in
lemma multSeries_sub_single (hs : IsStraightening l s ν) (hl : l.Injective) {μ : n → ℤ}
    (hμ : IsKDominant ε (-l) μ) (j : n) :
    multSeries l s ν (-Pi.single j 1 + (μ + l.lowerCount Eq)) =
      if IsKDominant ε (-l) (μ - Pi.single j 1) then
        (Module.finrank ℂ (l.kHighestSpace (μ - Pi.single j 1)) : ℂ) else 0 := by
  split_ifs with hdom
  · rw [show -Pi.single j 1 + (μ + l.lowerCount Eq) = μ - Pi.single j 1 + l.lowerCount Eq by abel]
    exact multSeries_add_lowerCount hs hl hdom
  · obtain ⟨y, hyj, hε, heq⟩ := exists_eq_of_not_isKDominant hl hμ hdom
    have := StraighteningFacts.eq_zero_of_eq hs hl hyj hε heq
    rw [show -Pi.single j 1 + (μ + l.lowerCount Eq) = μ + l.lowerCount Eq - Pi.single j 1 by abel]
    simp [multSeries, this]

end Mult

/-! ### Lemma COH -/

section COH

variable {l : HCParam ε} {s : (n → ℤ) → ℤ} {ν : (n → ℤ) → n → ℤ}

open Classical in
/-- `Reg⁺(l)`: the `c` with `l + 2 e_c` injective. -/
def regSet (l : HCParam ε) : Finset n := univ.filter fun c ↦ Function.Injective (shift l c)

lemma mem_regSet {c : n} : c ∈ regSet l ↔ Function.Injective (shift l c) := by
  classical
  simp [regSet]

/-- `u = χ_V t_l - ∑_{c ∈ Reg⁺} t_{l_c}`. -/
def cohSeries (l : HCParam ε) (s : (n → ℤ) → ℤ) (ν : (n → ℤ) → n → ℤ) (γ : n → ℤ) : ℂ :=
  ∑ j, multSeries l s ν (-Pi.single j 1 + γ) - ∑ c ∈ regSet l, multSeries (shift l c) s ν γ

lemma isWeylAntisymm_multSeries (hs : IsStraightening l s ν) (hl : l.Injective) :
    IsWeylAntisymm ε (multSeries l s ν) := by
  intro w hw γ
  exact StraighteningFacts.isWeylAntisymm_mul hs hl
    (fun μ ↦ (Module.finrank ℂ (l.kHighestSpace μ) : ℂ)) w hw γ

/-- `γ ↦ ∑_j f(γ - e_j)` is antisymmetric when `f` is. -/
lemma isWeylAntisymm_sum_sub_single {f : (n → ℤ) → ℂ} (hf : IsWeylAntisymm ε f) :
    IsWeylAntisymm ε fun γ ↦ ∑ j, f (-Pi.single j 1 + γ) := by
  intro w hw γ
  have e1 : ∀ j, -Pi.single j 1 + γ ∘ w = (-Pi.single (w j) 1 + γ) ∘ w := fun j ↦ by
    funext i; simp [Pi.single_apply, w.injective.eq_iff]
  show ∑ j, f (-Pi.single j 1 + γ ∘ w) = _ * ∑ j, f (-Pi.single j 1 + γ)
  calc ∑ j, f (-Pi.single j 1 + γ ∘ w)
      = ∑ j, ((w.sign : ℤ) : ℂ) * f (-Pi.single (w j) 1 + γ) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [e1 j, hf w hw]
    _ = ∑ j, ((w.sign : ℤ) : ℂ) * f (-Pi.single j 1 + γ) :=
        Equiv.sum_comp w (fun j ↦ ((w.sign : ℤ) : ℂ) * f (-Pi.single j 1 + γ))
    _ = _ := (Finset.mul_sum _ _ _).symm

lemma isWeylAntisymm_cohSeries {h : ℕ} (hg : l.HasGap h) (hs : IsStraightening l s ν) :
    IsWeylAntisymm ε (cohSeries l s ν) := by
  intro w hw γ
  have h1 := isWeylAntisymm_sum_sub_single (isWeylAntisymm_multSeries hs hg.injective) w hw γ
  have h2 : ∑ c ∈ regSet l, multSeries (shift l c) s ν (γ ∘ w) =
      (w.sign : ℂ) * ∑ c ∈ regSet l, multSeries (shift l c) s ν γ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hinj := mem_regSet.1 hc
    exact isWeylAntisymm_multSeries ((sameOrder_shift hg hinj).isStraightening hs) hinj w hw γ
  simp only [cohSeries] at h1 ⊢
  rw [h1, h2, mul_sub]

/-- The convolution `∑_β P_β f(γ - β)` is additive in `f` and commutes with shifts. -/
lemma conv_cohSeries (P : ℂ[n → ℤ]) (γ : n → ℤ) :
    P.coeff.sum (fun β x ↦ x * cohSeries l s ν (-β + γ)) =
      ∑ j, P.coeff.sum (fun β x ↦ x * multSeries l s ν (-β + (-Pi.single j 1 + γ))) -
      ∑ c ∈ regSet l, P.coeff.sum (fun β x ↦ x * multSeries (shift l c) s ν (-β + γ)) := by
  simp only [cohSeries, Finsupp.sum, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [show -Pi.single j 1 + (-β + γ) = -β + (-Pi.single j 1 + γ) by abel]
  · rw [Finset.sum_comm]

/-- `D₀^{N'+1} · u = 0`, from (CH) for `l` and the `l + 2 e_c`, and `χ_V alt(κ) = ∑_c alt(κ + e_c)`. -/
lemma cohSeries_annihilated [Nonempty n]
    (hg : l.HasGap (gapThreshold n (10 * Fintype.card n ^ 5) + 2)) (hs : IsStraightening l s ν)
    (γ : n → ℤ) :
    ((-l).rootProd Ne ^ (4 * Fintype.card n ^ 2 + 1)).coeff.sum
      (fun β x ↦ x * cohSeries l s ν (-β + γ)) = 0 := by
  have hg0 : l.HasLargeGap (10 * Fintype.card n ^ 5) := HasGap.mono' (HasGap.mono' hg)
  have CH_l := coeff_pow_mul_alternant_eq_multSeries hg0 hs
  have CH_c : ∀ c ∈ regSet l, ∀ γ, ((-l).rootProd Ne ^ (4 * Fintype.card n ^ 2) *
      alternant ε (numeratorExponent l + Pi.single c 1)).coeff γ =
      ((-l).rootProd Ne ^ (4 * Fintype.card n ^ 2 + 1)).coeff.sum
        fun β x ↦ x * multSeries (shift l c) s ν (-β + γ) := fun c hc γ ↦ by
    have hinj := mem_regSet.1 hc
    have hord := sameOrder_shift hg hinj
    have := coeff_pow_mul_alternant_eq_multSeries (HasGap.mono' (hasGap_shift hg hinj))
      (hord.isStraightening hs) γ
    rwa [← (hord.neg).rootProd_eq Ne, numeratorExponent_shift hord] at this
  rw [conv_cohSeries]
  simp_rw [← CH_l]
  rw [Finset.sum_congr rfl fun c hc ↦ (CH_c c hc γ).symm, ← coeff_stdChar_mul, mul_left_comm,
    stdChar_mul_alternant, Finset.mul_sum, coeff_sum, Finsupp.finsetSum_apply, sub_eq_zero]
  classical
  rw [regSet]
  refine (Finset.sum_filter_of_ne fun c _ hc ↦ ?_).symm
  by_contra hnc
  exact hc (by rw [alternant_shift_eq_zero hg hnc]; simp)

/-- The dominant support of `u` lies in `⋃_j (Λ + δ + e_j + C)`. -/
lemma cohSeries_support [Nonempty n]
    (hg : l.HasGap (gapThreshold n (10 * Fintype.card n ^ 5) + 2)) (hs : IsStraightening l s ν)
    (μ' : n → ℤ) (hμ' : IsKDominant ε (-l) μ') (hu0 : cohSeries l s ν (μ' + l.lowerCount Eq) ≠ 0) :
    ∃ j, μ' - l.lowestKType - Pi.single j 1 ∈ l.rootCone ∨
      μ' - l.lowestKType + Pi.single j 1 ∈ l.rootCone := by
  classical
  have hl : l.Injective := hg.injective
  have hg0 : l.HasLargeGap (10 * Fintype.card n ^ 5) := HasGap.mono' (HasGap.mono' hg)
  simp only [cohSeries] at hu0
  by_cases hA : ∑ j, multSeries l s ν (-Pi.single j 1 + (μ' + l.lowerCount Eq)) = 0
  · rw [hA, zero_sub, neg_ne_zero] at hu0
    obtain ⟨c, hc, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu0
    have hinj := mem_regSet.1 hc
    have hord := sameOrder_shift hg hinj
    have hdom : IsKDominant ε (-shift l c) μ' := (hord.isKDominant_iff μ').1 hμ'
    rw [hord.lowerCount_eq, multSeries_add_lowerCount (hord.isStraightening hs) hinj hdom] at hne
    have : (shift l c).HasLargeGap (10 * Fintype.card n ^ 5) :=
      HasGap.mono' (hasGap_shift hg hinj)
    obtain ⟨-, -, -, hcone⟩ := Orbital.exists_kType_multiplicity_eq_finrank
      (l := shift l c) (A := 10 * Fintype.card n ^ 5) hdom
    have := hcone (by exact_mod_cast hne)
    rw [lowestKType_shift hord, ← hord.rootCone_eq] at this
    exact ⟨c, Or.inl (by rwa [sub_add_eq_sub_sub] at this)⟩
  · obtain ⟨j, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA
    rw [multSeries_sub_single hs hl hμ' j] at hne
    split_ifs at hne with hdom
    · obtain ⟨-, -, -, hcone⟩ := Orbital.exists_kType_multiplicity_eq_finrank
        (l := l) (A := 10 * Fintype.card n ^ 5) hdom
      exact ⟨j, Or.inl (by rw [sub_right_comm]; exact hcone (by exact_mod_cast hne))⟩
    · exact absurd rfl hne

open Classical in
/-- **Lemma COH**. For `l` of gap `500 N³ + 10 N⁵ + 2` and dominant `μ` with
`|μ - Λ(l)|_∞ ≤ 1`: `∑_{j : μ - e_j dom} m_l(μ - e_j) = ∑_{c ∈ Reg⁺(l)} m_{l + 2 e_c}(μ)`. -/
theorem sum_mult_sub_single [Nonempty n]
    (hg : l.HasGap (gapThreshold n (10 * Fintype.card n ^ 5) + 2)) {μ : n → ℤ}
    (hμ : IsKDominant ε (-l) μ) (hwin : ∀ i, |μ i - l.lowestKType i| ≤ 1) :
    ∑ j with IsKDominant ε (-l) (μ - Pi.single j 1),
        Module.finrank ℂ (l.kHighestSpace (μ - Pi.single j 1)) =
      ∑ c ∈ regSet l, Module.finrank ℂ ((shift l c).kHighestSpace μ) := by
  have hl : l.Injective := hg.injective
  have hg0 : l.HasLargeGap (10 * Fintype.card n ^ 5) := HasGap.mono' (HasGap.mono' hg)
  choose s ν hν apply_eq using exists_sign_isKDominant hl
  have hs : IsStraightening l s ν := ⟨hν, apply_eq⟩
  have hU := eq_zero_of_rootProd_pow_mul_eq_zero hg0 (isWeylAntisymm_cohSeries hg hs)
    (cohSeries_annihilated hg hs) (cohSeries_support hg hs) hμ hwin
  simp only [cohSeries, sub_eq_zero] at hU
  rw [Finset.sum_congr rfl fun j _ ↦ multSeries_sub_single hs hl hμ j,
    Finset.sum_congr (s₁ := regSet l) rfl fun c hc ↦ (show multSeries (shift l c) s ν
        (μ + l.lowerCount Eq) = (Module.finrank ℂ ((shift l c).kHighestSpace μ) : ℂ) by
      have hinj := mem_regSet.1 hc
      have hord := sameOrder_shift hg hinj
      rw [hord.lowerCount_eq]
      exact multSeries_add_lowerCount (hord.isStraightening hs) hinj ((hord.isKDominant_iff μ).1 hμ)),
    ← Finset.sum_filter] at hU
  exact_mod_cast hU

end COH

end New.KZ
