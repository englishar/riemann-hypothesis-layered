module

public import Strip.New.Strip.KZTrace

set_option autoImplicit false

/-!
# Lemmas COH and TR for the dual `V*`

`χ_{V*} = ∑_j x_j⁻¹`, `Reg⁻(l) = {c | l - 2 e_c injective}`, `𝔈⁻ = ∑_j θ_j x_j⁻¹`. Here
`X⁻ = ∑_j x_j⁻¹ θ_j` kills `x_a - x_b`, so `𝔈⁻` commutes with `D₀`. For `l` of gap
`500 N³ + 10 N⁵ + 2` and dominant `μ` with `|μ - Λ(l)|_∞ ≤ 1`:

* COH⁻ `∑_{j : μ + e_j dom} m_l(μ + e_j) = ∑_{c ∈ Reg⁻} m_{l - 2 e_c}(μ)`;
* TR⁻ `∑_{j : μ + e_j dom} (μ + δ)_j m_l(μ + e_j) = ∑_{c ∈ Reg⁻} (κ_c - 1) m_{l - 2 e_c}(μ)`.
-/

@[expose] public section

noncomputable section

namespace New.KZ

open Finset AddMonoidAlgebra New.Orbital

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}

/-! ### Laurent identities -/

variable (n) in
/-- The character `χ_{V*} = ∑_j x_j⁻¹`. -/
def stdCharInv : ℂ[n → ℤ] := ∑ j : n, single (-Pi.single j 1) 1

lemma coeff_stdCharInv_mul (A : ℂ[n → ℤ]) (γ : n → ℤ) :
    (stdCharInv n * A).coeff γ = ∑ j : n, A.coeff (Pi.single j 1 + γ) := by
  simp only [stdCharInv, Finset.sum_mul, coeff_sum, Finsupp.finsetSum_apply,
    coeff_single_one_mul_shift, neg_neg]

/-- `χ_{V*} · alt_ε(x^κ) = ∑_c alt_ε(x^{κ - e_c})`. -/
lemma stdCharInv_mul_alternant (κ : n → ℤ) :
    stdCharInv n * alternant ε κ = ∑ c : n, alternant ε (κ - Pi.single c 1) := by
  have hcomp : ∀ (w : Equiv.Perm n) (c : n),
      (κ - Pi.single c 1) ∘ w = κ ∘ w + -Pi.single (w.symm c) 1 := fun w c ↦ by
    funext i; simp [Pi.single_apply, Equiv.eq_symm_apply, sub_eq_add_neg]
  simp only [stdCharInv, alternant, Finset.sum_mul, Finset.mul_sum, mul_ite, mul_zero,
    single_mul_single, one_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  split_ifs with hw
  · simp only [hw, ite_true, hcomp]
    conv_rhs => rw [← Equiv.sum_comp w]
    simp only [Equiv.symm_apply_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm]
  · simp [hw]

/-! ### The shifted parameter `l - 2 e_c` -/

/-- The shifted parameter `l - 2 e_c`. -/
def shiftNeg (l : HCParam ε) (c : n) : HCParam ε := l - 2 • Pi.single c 1

lemma shiftNeg_apply (l : HCParam ε) (c i : n) :
    shiftNeg l c i = l i - 2 * (Pi.single c 1 : n → ℤ) i := by
  simp [shiftNeg]

lemma sameOrder_shiftNeg {l : HCParam ε} {h : ℕ} (hg : l.HasGap h) {c : n}
    (hinj : Function.Injective (shiftNeg l c)) : SameOrder l (shiftNeg l c) := by
  intro i j
  have pi := Int.even_iff.1 (hg.parity i)
  have pj := Int.even_iff.1 (hg.parity j)
  by_cases hij : i = j
  · subst hij; simp
  have h1 := hg.injective.ne hij
  have h2 := hinj.ne hij
  simp only [shiftNeg_apply] at h2 ⊢
  by_cases hic : i = c <;> by_cases hjc : j = c
  · exact absurd (hic.trans hjc.symm) hij
  · subst hic; simp only [Pi.single_apply, hjc, ite_false, ite_true] at h2 ⊢; omega
  · subst hjc; simp only [Pi.single_apply, hic, ite_false, ite_true] at h2 ⊢; omega
  · simp only [Pi.single_apply, hic, hjc, ite_false] at h2 ⊢; omega

lemma hasGap_shiftNeg {l : HCParam ε} {h : ℕ} (hg : l.HasGap (h + 1)) {c : n}
    (hinj : Function.Injective (shiftNeg l c)) :
    HasGap (ε := ε) (shiftNeg l c) h := by
  refine ⟨hinj, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have := Int.even_iff.1 (hg.parity i)
    refine Int.even_iff.2 ?_
    simp only [shiftNeg_apply]
    rcases single_one_cases c i with ⟨hi, -⟩ | ⟨hi, -⟩ <;> rw [hi] <;> omega
  · have hgap := hg.gap i j hij
    simp only [shiftNeg_apply]
    push_cast at hgap ⊢
    rw [le_abs] at hgap ⊢
    rcases single_one_cases c i with ⟨hi, -⟩ | ⟨hi, -⟩ <;>
      rcases single_one_cases c j with ⟨hj, -⟩ | ⟨hj, -⟩ <;> rw [hi, hj] <;> omega

lemma lowestKType_shiftNeg {l : HCParam ε} {c : n} (hord : SameOrder l (shiftNeg l c)) :
    HCParam.lowestKType (ε := ε) (shiftNeg l c) = l.lowestKType - Pi.single c 1 := by
  funext i
  simp only [lowestKType, paramAddRho, Pi.sub_apply, ← hord.twoRho_eq, shiftNeg_apply]
  rcases single_one_cases c i with ⟨hi, -⟩ | ⟨hi, -⟩ <;> rw [hi] <;> omega

lemma numeratorExponent_shiftNeg {l : HCParam ε} {c : n}
    (hord : SameOrder l (shiftNeg l c)) :
    numeratorExponent (ε := ε) (shiftNeg l c) = numeratorExponent l - Pi.single c 1 := by
  have h1 : ∀ i, (-(shiftNeg l c)).compactForm.lowerCount Eq i =
      (-l).compactForm.lowerCount Eq i :=
    fun i ↦ congrFun ((SameOrder.neg (ε := (1 : n → ℤˣ)) (l := l) (l' := shiftNeg l c)
      hord).lowerCount_eq Eq).symm i
  funext i
  simp only [numeratorExponent, Pi.add_apply, Pi.sub_apply]
  rw [h1 i]
  simp only [paramAddRho, ← hord.twoRho_eq, shiftNeg_apply]
  rcases single_one_cases c i with ⟨hi, -⟩ | ⟨hi, -⟩ <;> rw [hi] <;> omega

lemma alternant_shiftNeg_eq_zero {l : HCParam ε} {h : ℕ} (hg : l.HasGap (h + 2)) {c : n}
    (hc : ¬ Function.Injective (shiftNeg l c)) :
    alternant ε (numeratorExponent l - Pi.single c 1) = 0 := by
  have hl := hg.injective
  obtain ⟨j, hjc, hj⟩ : ∃ j, j ≠ c ∧ l j = l c - 2 := by
    simp only [Function.Injective, not_forall] at hc
    obtain ⟨a, b, hab, hne⟩ := hc
    simp only [shiftNeg_apply] at hab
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
    rw [hj, show l c - 2 - l c = -2 by ring] at this
    norm_num at this
    omega
  have k1 := two_mul_numeratorExponent hg j
  have k2 := two_mul_numeratorExponent hg c
  refine alternant_eq_zero_of_eq hjc hε ?_
  simp only [Pi.sub_apply, Pi.single_apply, hjc, ite_false, ite_true]
  omega

/-! ### The multiplicity series at `μ + δ + e_j` -/

section Mult

variable {l : HCParam ε} {s : (n → ℤ) → ℤ} {ν : (n → ℤ) → n → ℤ}

/-- If `μ` is dominant and `μ + e_j` is not, then `μ + δ + e_j` has two equal entries of one sign:
at `j` and at the index of the sign of `j` just above it. -/
lemma exists_eq_of_not_isKDominant_add (hl : l.Injective) {μ : n → ℤ}
    (hμ : IsKDominant ε (-l) μ) {j : n} (h : ¬ IsKDominant ε (-l) (μ + Pi.single j 1)) :
    ∃ y, y ≠ j ∧ ε y = ε j ∧
      (μ + l.lowerCount Eq + Pi.single j 1 : n → ℤ) y =
        (μ + l.lowerCount Eq + Pi.single j 1 : n → ℤ) j := by
  classical
  simp only [IsKDominant, not_forall, Pi.neg_apply, neg_lt_neg_iff, not_le] at h
  obtain ⟨x, y, hxy, hlt, hgt⟩ := h
  have hμxy := hμ x y hxy (neg_lt_neg hlt)
  simp only [Pi.add_apply, Pi.single_apply] at hgt
  have hyx : y ≠ x := fun h ↦ (lt_irrefl _ (h ▸ hlt))
  have hyj : y = j := by
    by_contra hne
    simp only [hne, ite_false] at hgt
    split_ifs at hgt <;> omega
  subst hyj
  simp only [hyx.symm, ite_false, ite_true] at hgt
  let S : Finset n := {z | ε z = ε y ∧ l y < l z}
  obtain ⟨y', hy'S, hmin⟩ := S.exists_min_image l ⟨x, by simp [S, hxy, hlt]⟩
  simp only [S, mem_filter, mem_univ, true_and] at hy'S
  have hy'x : l y' ≤ l x := hmin x (by simp [S, hxy, hlt])
  have h1 : μ y' ≤ μ x := by
    rcases hy'x.lt_or_eq with h | h
    · exact hμ x y' (hxy.trans hy'S.1.symm) (neg_lt_neg h)
    · rw [hl h]
  have h2 : μ y ≤ μ y' := hμ y' y hy'S.1 (neg_lt_neg hy'S.2)
  have hδ : l.lowerCount Eq y' = l.lowerCount Eq y + 1 := by
    simp only [HCParam.lowerCount]
    have : ({b | ε y' = ε b ∧ l b < l y'} : Finset n) =
        insert y ({b | ε y = ε b ∧ l b < l y} : Finset n) := by
      ext b
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨hb1, hb2⟩
        by_cases hby : b = y
        · exact Or.inl hby
        · right
          refine ⟨hy'S.1.symm.trans hb1, ?_⟩
          by_contra! hle
          rcases hle.lt_or_eq with h | h
          · have := hmin b (by simp [S, hy'S.1.symm.trans hb1 |>.symm, h])
            omega
          · exact hby (hl h.symm)
      · rintro (rfl | ⟨hb1, hb2⟩)
        · exact ⟨hy'S.1, hy'S.2⟩
        · exact ⟨hy'S.1.trans hb1, hb2.trans hy'S.2⟩
    rw [this, card_insert_of_notMem (by simp)]
    push_cast; ring
  have hy'y : y' ≠ y := fun h ↦ lt_irrefl _ (h ▸ hy'S.2)
  refine ⟨y', hy'y, hy'S.1, ?_⟩
  simp only [Pi.add_apply, Pi.single_apply, hy'y, ite_false, ite_true]
  omega

open Classical in
lemma multSeries_add_single (hs : IsStraightening l s ν) (hl : l.Injective) {μ : n → ℤ}
    (hμ : IsKDominant ε (-l) μ) (j : n) :
    multSeries l s ν (Pi.single j 1 + (μ + l.lowerCount Eq)) =
      if IsKDominant ε (-l) (μ + Pi.single j 1) then
        (Module.finrank ℂ (l.kHighestSpace (μ + Pi.single j 1)) : ℂ) else 0 := by
  split_ifs with hdom
  · rw [show Pi.single j 1 + (μ + l.lowerCount Eq) = μ + Pi.single j 1 + l.lowerCount Eq by abel]
    exact multSeries_add_lowerCount hs hl hdom
  · obtain ⟨y, hyj, hε, heq⟩ := exists_eq_of_not_isKDominant_add hl hμ hdom
    have := StraighteningFacts.eq_zero_of_eq hs hl hyj hε heq
    rw [show Pi.single j 1 + (μ + l.lowerCount Eq) = μ + l.lowerCount Eq + Pi.single j 1 by abel]
    simp [multSeries, this]

end Mult

/-! ### Euler operators for `V*` -/

/-- `X⁻ P = ∑_j x_j⁻¹ θ_j P`. -/
def xopInv (P : ℂ[n → ℤ]) : ℂ[n → ℤ] := ∑ j : n, single (-Pi.single j 1) 1 * theta j P

/-- `𝔈⁻ P = ∑_j θ_j (x_j⁻¹ P)`. -/
def eopInv (P : ℂ[n → ℤ]) : ℂ[n → ℤ] := ∑ j : n, theta j (single (-Pi.single j 1) 1 * P)

lemma xopInv_mul (P Q : ℂ[n → ℤ]) : xopInv (P * Q) = xopInv P * Q + P * xopInv Q := by
  unfold xopInv
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [theta_mul]; ring

lemma xopInv_sub (P Q : ℂ[n → ℤ]) : xopInv (P - Q) = xopInv P - xopInv Q := by
  simp only [xopInv, theta_sub, mul_sub, Finset.sum_sub_distrib]

lemma xopInv_one : xopInv (1 : ℂ[n → ℤ]) = 0 := by
  have : xopInv (1 * 1 : ℂ[n → ℤ]) = xopInv 1 + xopInv 1 := by rw [xopInv_mul]; simp
  simpa using this

lemma xopInv_prod_eq_zero {ι : Type*} (s : Finset ι) (f : ι → ℂ[n → ℤ])
    (h : ∀ i ∈ s, xopInv (f i) = 0) : xopInv (∏ i ∈ s, f i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [xopInv_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, xopInv_mul, h a (mem_insert_self a s),
      ih fun i hi ↦ h i (mem_insert_of_mem hi)]
    ring

lemma xopInv_single_one (a : n) : xopInv (single (Pi.single a 1) (1 : ℂ)) = 1 := by
  simp only [xopInv, theta_single]
  rw [Finset.sum_eq_single a]
  · simp [single_mul_single, AddMonoidAlgebra.one_def]
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp

/-- `X⁻` kills `D₀`: `X⁻(x_a - x_b) = 1 - 1`. -/
lemma xopInv_rootProd (l : HCParam ε) (r : ℤˣ → ℤˣ → Prop) [DecidableRel r] :
    xopInv (l.rootProd r) = 0 := by
  rw [HCParam.rootProd]
  refine xopInv_prod_eq_zero _ _ fun a _ ↦ xopInv_prod_eq_zero _ _ fun b _ ↦ ?_
  rw [xopInv_sub, xopInv_single_one, xopInv_single_one, sub_self]

lemma xopInv_pow_eq_zero {P : ℂ[n → ℤ]} (h : xopInv P = 0) (k : ℕ) : xopInv (P ^ k) = 0 := by
  induction k with
  | zero => simp [xopInv_one]
  | succ k ih => rw [pow_succ, xopInv_mul, ih, h]; ring

lemma coeff_eopInv (P : ℂ[n → ℤ]) (γ : n → ℤ) :
    (eopInv P).coeff γ = ∑ j : n, (γ j : ℂ) * P.coeff (Pi.single j 1 + γ) := by
  simp only [eopInv, coeff_sum, Finsupp.finsetSum_apply, coeff_theta, coeff_single_one_mul_shift,
    neg_neg]

lemma eopInv_mul (P Q : ℂ[n → ℤ]) : eopInv (P * Q) = xopInv P * Q + P * eopInv Q := by
  unfold eopInv xopInv
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_left_comm, theta_mul]; ring

/-- `𝔈⁻ alt_ε(x^κ) = ∑_c (κ_c - 1) alt_ε(x^{κ - e_c})`. -/
lemma eopInv_alternant (κ : n → ℤ) :
    eopInv (alternant ε κ) = ∑ c : n, ((κ c - 1 : ℤ) : ℂ) • alternant ε (κ - Pi.single c 1) := by
  have hcomp : ∀ (w : Equiv.Perm n) (c : n),
      (κ - Pi.single c 1) ∘ w = κ ∘ w + -Pi.single (w.symm c) 1 := fun w c ↦ by
    funext i; simp [Pi.single_apply, Equiv.eq_symm_apply, sub_eq_add_neg]
  simp only [eopInv, alternant, Finset.mul_sum, mul_ite, mul_zero, single_mul_single, one_mul,
    theta_sum, Finset.smul_sum, smul_ite, smul_zero]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : ε ∘ w = ε
  · simp only [hw, ite_true, hcomp]
    conv_rhs => rw [← Equiv.sum_comp w]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Equiv.symm_apply_apply, theta_single, smul_single, smul_eq_mul]
    rw [add_comm (κ ∘ w)]
    congr 1
    simp only [Pi.add_apply, Pi.neg_apply, Function.comp_apply, Pi.single_eq_same]
    push_cast; ring
  · simp [hw, theta_zero]

/-- `𝔈⁻` on formal series: `(𝔈⁻ f)(γ) = ∑_j γ_j f(γ + e_j)`. -/
def eopFInv (f : (n → ℤ) → ℂ) (γ : n → ℤ) : ℂ := ∑ j : n, (γ j : ℂ) * f (Pi.single j 1 + γ)

lemma eopFInv_coeff (A : ℂ[n → ℤ]) : eopFInv A.coeff = (eopInv A).coeff := by
  funext γ; rw [eopFInv, coeff_eopInv]

lemma conv_xopInv (P : ℂ[n → ℤ]) (f : (n → ℤ) → ℂ) (γ : n → ℤ) :
    conv (xopInv P) f γ =
      P.coeff.sum fun β x ↦ x * ∑ j : n, (β j : ℂ) * f (-β + (Pi.single j 1 + γ)) := by
  rw [xopInv, conv_sum_left]
  simp only [conv_single_one_mul, conv_theta, neg_neg, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

lemma eopFInv_conv (P : ℂ[n → ℤ]) (f : (n → ℤ) → ℂ) (γ : n → ℤ) :
    eopFInv (conv P f) γ = conv (xopInv P) f γ + conv P (eopFInv f) γ := by
  rw [conv_xopInv]
  simp only [eopFInv, conv, Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show Pi.single j 1 + (-β + γ) = -β + (Pi.single j 1 + γ) by abel]
  simp only [Pi.add_apply, Pi.neg_apply]
  push_cast; ring

/-! ### COH⁻ and TR⁻ -/

section Dual

variable {l : HCParam ε} {s : (n → ℤ) → ℤ} {ν : (n → ℤ) → n → ℤ}

open Classical in
/-- `Reg⁻(l)`: the `c` with `l - 2 e_c` injective. -/
def regSetNeg (l : HCParam ε) : Finset n := univ.filter fun c ↦ Function.Injective (shiftNeg l c)

lemma mem_regSetNeg {c : n} : c ∈ regSetNeg l ↔ Function.Injective (shiftNeg l c) := by
  classical
  simp [regSetNeg]

/-- `γ ↦ ∑_j g_j(γ) f(γ + e_j)` is antisymmetric when `f` is and the weights are equivariant. -/
lemma isWeylAntisymm_weighted_sum_add {f : (n → ℤ) → ℂ} (hf : IsWeylAntisymm ε f)
    (g : n → (n → ℤ) → ℂ) (hg : ∀ w : Equiv.Perm n, ε ∘ w = ε → ∀ j γ, g j (γ ∘ w) = g (w j) γ) :
    IsWeylAntisymm ε fun γ ↦ ∑ j, g j γ * f (Pi.single j 1 + γ) := by
  intro w hw γ
  have e1 : ∀ j, Pi.single j 1 + γ ∘ w = (Pi.single (w j) 1 + γ) ∘ w := fun j ↦ by
    funext i; simp [Pi.single_apply, w.injective.eq_iff]
  show ∑ j, g j (γ ∘ w) * f (Pi.single j 1 + γ ∘ w) = _ * ∑ j, g j γ * f (Pi.single j 1 + γ)
  calc ∑ j, g j (γ ∘ w) * f (Pi.single j 1 + γ ∘ w)
      = ∑ j, ((w.sign : ℤ) : ℂ) * (g (w j) γ * f (Pi.single (w j) 1 + γ)) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [e1 j, hf w hw, hg w hw]; ring
    _ = ∑ j, ((w.sign : ℤ) : ℂ) * (g j γ * f (Pi.single j 1 + γ)) :=
        Equiv.sum_comp w (fun j ↦ ((w.sign : ℤ) : ℂ) * (g j γ * f (Pi.single j 1 + γ)))
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- The dual series with weights: `∑_j g_j(γ) t_l(γ + e_j) - ∑_{c ∈ Reg⁻} v_c t_{l - 2e_c}(γ)`. -/
def dualSeries (g : n → (n → ℤ) → ℂ) (v : n → ℂ) (l : HCParam ε) (s : (n → ℤ) → ℤ)
    (ν : (n → ℤ) → n → ℤ) (γ : n → ℤ) : ℂ :=
  ∑ j, g j γ * multSeries l s ν (Pi.single j 1 + γ) -
    ∑ c ∈ regSetNeg l, v c * multSeries (shiftNeg l c) s ν γ

lemma isWeylAntisymm_dualSeries {h : ℕ} (hg : l.HasGap h) (hs : IsStraightening l s ν)
    (g : n → (n → ℤ) → ℂ) (hgw : ∀ w : Equiv.Perm n, ε ∘ w = ε → ∀ j γ, g j (γ ∘ w) = g (w j) γ)
    (v : n → ℂ) : IsWeylAntisymm ε (dualSeries g v l s ν) := by
  intro w hw γ
  have h1 := isWeylAntisymm_weighted_sum_add (isWeylAntisymm_multSeries hs hg.injective) g hgw w hw γ
  have h2 : ∑ c ∈ regSetNeg l, v c * multSeries (shiftNeg l c) s ν (γ ∘ w) =
      (w.sign : ℂ) * ∑ c ∈ regSetNeg l, v c * multSeries (shiftNeg l c) s ν γ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hinj := mem_regSetNeg.1 hc
    rw [isWeylAntisymm_multSeries ((sameOrder_shiftNeg hg hinj).isStraightening hs) hinj w hw γ]
    ring
  simp only [dualSeries] at h1 ⊢
  rw [h1, h2, mul_sub]

lemma dualSeries_support [Nonempty n]
    (hg : l.HasGap (gapThreshold n (10 * Fintype.card n ^ 5) + 2)) (hs : IsStraightening l s ν)
    (g : n → (n → ℤ) → ℂ) (v : n → ℂ)
    (μ' : n → ℤ) (hμ' : IsKDominant ε (-l) μ') (hu0 : dualSeries g v l s ν (μ' + l.lowerCount Eq) ≠ 0) :
    ∃ j, μ' - l.lowestKType - Pi.single j 1 ∈ l.rootCone ∨
      μ' - l.lowestKType + Pi.single j 1 ∈ l.rootCone := by
  classical
  have hl : l.Injective := hg.injective
  simp only [dualSeries] at hu0
  by_cases hA : ∑ j, g j (μ' + l.lowerCount Eq) *
      multSeries l s ν (Pi.single j 1 + (μ' + l.lowerCount Eq)) = 0
  · rw [hA, zero_sub, neg_ne_zero] at hu0
    obtain ⟨c, hc, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu0
    have hne' := right_ne_zero_of_mul hne
    have hinj := mem_regSetNeg.1 hc
    have hord := sameOrder_shiftNeg hg hinj
    have hdom : IsKDominant ε (-shiftNeg l c) μ' := (hord.isKDominant_iff μ').1 hμ'
    rw [hord.lowerCount_eq, multSeries_add_lowerCount (hord.isStraightening hs) hinj hdom] at hne'
    have : (shiftNeg l c).HasLargeGap (10 * Fintype.card n ^ 5) :=
      HasGap.mono' (hasGap_shiftNeg hg hinj)
    obtain ⟨-, -, -, hcone⟩ := Orbital.exists_kType_multiplicity_eq_finrank
      (l := shiftNeg l c) (A := 10 * Fintype.card n ^ 5) hdom
    have := hcone (by exact_mod_cast hne')
    rw [lowestKType_shiftNeg hord, ← hord.rootCone_eq] at this
    exact ⟨c, Or.inr (by rwa [sub_sub_eq_add_sub, add_sub_right_comm] at this)⟩
  · obtain ⟨j, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA
    have hne' := right_ne_zero_of_mul hne
    have hg0 : l.HasLargeGap (10 * Fintype.card n ^ 5) := HasGap.mono' (HasGap.mono' hg)
    rw [multSeries_add_single hs hl hμ' j] at hne'
    split_ifs at hne' with hdom
    · obtain ⟨-, -, -, hcone⟩ := Orbital.exists_kType_multiplicity_eq_finrank
        (l := l) (A := 10 * Fintype.card n ^ 5) hdom
      exact ⟨j, Or.inr (by rw [sub_add_eq_add_sub]; exact hcone (by exact_mod_cast hne'))⟩
    · exact absurd rfl hne'

lemma conv_dualSeries (g : n → (n → ℤ) → ℂ) (v : n → ℂ) (P : ℂ[n → ℤ]) (γ : n → ℤ) :
    conv P (dualSeries g v l s ν) γ =
      P.coeff.sum (fun β x ↦ x * ∑ j, g j (-β + γ) *
        multSeries l s ν (-β + (Pi.single j 1 + γ))) -
      ∑ c ∈ regSetNeg l, v c * conv P (multSeries (shiftNeg l c) s ν) γ := by
  simp only [conv, dualSeries, Finsupp.sum, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show Pi.single j 1 + (-β + γ) = -β + (Pi.single j 1 + γ) by abel]
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring

/-- (CH) for the `l - 2 e_c`, and the singular ones vanish. -/
lemma conv_shiftNeg_eq [Nonempty n]
    (hg : l.HasGap (gapThreshold n (10 * Fintype.card n ^ 5) + 2)) (hs : IsStraightening l s ν)
    {c : n} (hc : c ∈ regSetNeg l) :
    conv ((-l).rootProd Ne ^ (4 * Fintype.card n ^ 2 + 1)) (multSeries (shiftNeg l c) s ν) =
      ((-l).rootProd Ne ^ (4 * Fintype.card n ^ 2) *
        alternant ε (numeratorExponent l - Pi.single c 1)).coeff := by
  funext γ'
  have hinj := mem_regSetNeg.1 hc
  have hord := sameOrder_shiftNeg hg hinj
  have := coeff_pow_mul_alternant_eq_multSeries (HasGap.mono' (hasGap_shiftNeg hg hinj))
    (hord.isStraightening hs) γ'
  rw [← (hord.neg).rootProd_eq Ne, numeratorExponent_shiftNeg hord] at this
  exact this.symm

lemma cohSeriesNeg_annihilated [Nonempty n]
    (hg : l.HasGap (gapThreshold n (10 * Fintype.card n ^ 5) + 2)) (hs : IsStraightening l s ν)
    (γ : n → ℤ) :
    ((-l).rootProd Ne ^ (4 * Fintype.card n ^ 2 + 1)).coeff.sum
      (fun β x ↦ x * dualSeries (fun _ _ ↦ 1) (fun _ ↦ 1) l s ν (-β + γ)) = 0 := by
  have hg0 : l.HasLargeGap (10 * Fintype.card n ^ 5) := HasGap.mono' (HasGap.mono' hg)
  have CH := coeff_pow_mul_alternant_eq_multSeries hg0 hs
  change conv _ _ γ = 0
  rw [conv_dualSeries]
  simp only [one_mul]
  have hsum : ((-l).rootProd Ne ^ (4 * Fintype.card n ^ 2 + 1)).coeff.sum
      (fun β x ↦ x * ∑ j, multSeries l s ν (-β + (Pi.single j 1 + γ))) =
      ∑ j, ((-l).rootProd Ne ^ (4 * Fintype.card n ^ 2) *
        alternant ε (numeratorExponent l)).coeff (Pi.single j 1 + γ) := by
    simp only [CH, Finsupp.sum, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hsum, Finset.sum_congr (s₁ := regSetNeg l) rfl fun c hc ↦ by rw [conv_shiftNeg_eq hg hs hc],
    ← coeff_stdCharInv_mul, mul_left_comm, stdCharInv_mul_alternant, Finset.mul_sum, coeff_sum,
    Finsupp.finsetSum_apply, sub_eq_zero]
  classical
  rw [regSetNeg]
  refine (Finset.sum_filter_of_ne fun c _ hc ↦ ?_).symm
  by_contra hnc
  exact hc (by rw [alternant_shiftNeg_eq_zero hg hnc]; simp)

lemma trSeriesNeg_annihilated [Nonempty n]
    (hg : l.HasGap (gapThreshold n (10 * Fintype.card n ^ 5) + 2)) (hs : IsStraightening l s ν)
    (γ : n → ℤ) :
    ((-l).rootProd Ne ^ (4 * Fintype.card n ^ 2 + 1)).coeff.sum
      (fun β x ↦ x * dualSeries (fun j γ ↦ (γ j : ℂ))
        (fun c ↦ ((numeratorExponent l c - 1 : ℤ) : ℂ)) l s ν (-β + γ)) = 0 := by
  have hg0 : l.HasLargeGap (10 * Fintype.card n ^ 5) := HasGap.mono' (HasGap.mono' hg)
  set N' := 4 * Fintype.card n ^ 2 with hN'
  set D := (-l).rootProd Ne with hD
  set κ := numeratorExponent l with hκ
  set A : ℂ[n → ℤ] := D ^ N' * alternant ε κ with hA
  have CH : conv (D ^ (N' + 1)) (multSeries l s ν) = A.coeff := by
    funext γ'; exact (coeff_pow_mul_alternant_eq_multSeries hg0 hs γ').symm
  change conv _ _ γ = 0
  rw [conv_dualSeries]
  -- the first term is `conv D (𝔈⁻ t) = 𝔈⁻ (conv D t) - conv (X⁻ D) t = (𝔈⁻ A).coeff`
  have h1 : (D ^ (N' + 1)).coeff.sum (fun β x ↦ x * ∑ j, ((-β + γ) j : ℂ) *
      multSeries l s ν (-β + (Pi.single j 1 + γ))) = (eopInv A).coeff γ := by
    have := eopFInv_conv (D ^ (N' + 1)) (multSeries l s ν) γ
    rw [xopInv_pow_eq_zero (xopInv_rootProd _ _), CH, eopFInv_coeff] at this
    rw [this]
    simp only [conv, eopFInv, zero_add, AddMonoidAlgebra.coeff_zero, Finsupp.sum_zero_index]
    refine Finsupp.sum_congr fun β _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show Pi.single j 1 + (-β + γ) = -β + (Pi.single j 1 + γ) by abel]
  have hsing : ∀ c ∉ regSetNeg l, (D ^ N' * alternant ε (κ - Pi.single c 1)).coeff γ = 0 := by
    intro c hc
    rw [hκ, alternant_shiftNeg_eq_zero hg (fun h ↦ hc (mem_regSetNeg.2 h))]
    simp
  rw [h1, hA, eopInv_mul, xopInv_pow_eq_zero (xopInv_rootProd _ _), zero_mul, zero_add,
    eopInv_alternant, Finset.mul_sum, coeff_sum, Finsupp.finsetSum_apply,
    Finset.sum_congr (s₁ := regSetNeg l) rfl fun c hc ↦ by rw [conv_shiftNeg_eq hg hs hc]]
  have hsub : ∑ c, (D ^ N' * (((κ c - 1 : ℤ) : ℂ) • alternant ε (κ - Pi.single c 1))).coeff γ =
      ∑ c ∈ regSetNeg l, ((κ c - 1 : ℤ) : ℂ) * (D ^ N' * alternant ε (κ - Pi.single c 1)).coeff γ := by
    rw [Finset.sum_congr rfl fun c _ ↦ by rw [mul_smul_comm, coeff_smul, Finsupp.smul_apply,
      smul_eq_mul]]
    exact (Finset.sum_subset (Finset.subset_univ (regSetNeg l)) fun c _ hc ↦ by
      rw [hsing c hc, mul_zero]).symm
  rw [hsub, sub_self]

open Classical in
/-- **Lemma COH⁻**: for `l` of gap `500 N³ + 10 N⁵ + 2` and dominant `μ` with
`|μ - Λ(l)|_∞ ≤ 1`: `∑_{j : μ + e_j dom} m_l(μ + e_j) = ∑_{c ∈ Reg⁻(l)} m_{l - 2 e_c}(μ)`. -/
theorem sum_mult_add_single [Nonempty n]
    (hg : l.HasGap (gapThreshold n (10 * Fintype.card n ^ 5) + 2)) {μ : n → ℤ}
    (hμ : IsKDominant ε (-l) μ) (hwin : ∀ i, |μ i - l.lowestKType i| ≤ 1) :
    ∑ j with IsKDominant ε (-l) (μ + Pi.single j 1),
        Module.finrank ℂ (l.kHighestSpace (μ + Pi.single j 1)) =
      ∑ c ∈ regSetNeg l, Module.finrank ℂ ((shiftNeg l c).kHighestSpace μ) := by
  have hl : l.Injective := hg.injective
  have hg0 : l.HasLargeGap (10 * Fintype.card n ^ 5) := HasGap.mono' (HasGap.mono' hg)
  choose s ν hν apply_eq using exists_sign_isKDominant hl
  have hs : IsStraightening l s ν := ⟨hν, apply_eq⟩
  have hU := eq_zero_of_rootProd_pow_mul_eq_zero hg0
    (isWeylAntisymm_dualSeries hg hs (fun _ _ ↦ 1) (fun _ _ _ _ ↦ rfl) fun _ ↦ 1)
    (cohSeriesNeg_annihilated hg hs) (dualSeries_support hg hs _ _) hμ hwin
  simp only [dualSeries, sub_eq_zero, one_mul] at hU
  rw [Finset.sum_congr rfl fun j _ ↦ multSeries_add_single hs hl hμ j,
    Finset.sum_congr (s₁ := regSetNeg l) rfl fun c hc ↦ (show multSeries (shiftNeg l c) s ν
        (μ + l.lowerCount Eq) = (Module.finrank ℂ ((shiftNeg l c).kHighestSpace μ) : ℂ) by
      have hinj := mem_regSetNeg.1 hc
      have hord := sameOrder_shiftNeg hg hinj
      rw [hord.lowerCount_eq]
      exact multSeries_add_lowerCount (hord.isStraightening hs) hinj
        ((hord.isKDominant_iff μ).1 hμ)),
    ← Finset.sum_filter] at hU
  exact_mod_cast hU

open Classical in
/-- **Lemma TR⁻**:
`∑_{j : μ + e_j dom} (μ + δ)_j m_l(μ + e_j) = ∑_{c ∈ Reg⁻} (κ_c - 1) m_{l - 2 e_c}(μ)`. -/
theorem sum_mult_add_single_mul [Nonempty n]
    (hg : l.HasGap (gapThreshold n (10 * Fintype.card n ^ 5) + 2)) {μ : n → ℤ}
    (hμ : IsKDominant ε (-l) μ) (hwin : ∀ i, |μ i - l.lowestKType i| ≤ 1) :
    ∑ j with IsKDominant ε (-l) (μ + Pi.single j 1),
        (((μ + l.lowerCount Eq) j : ℤ) : ℂ) *
          Module.finrank ℂ (l.kHighestSpace (μ + Pi.single j 1)) =
      ∑ c ∈ regSetNeg l, ((numeratorExponent l c - 1 : ℤ) : ℂ) *
        Module.finrank ℂ ((shiftNeg l c).kHighestSpace μ) := by
  have hl : l.Injective := hg.injective
  have hg0 : l.HasLargeGap (10 * Fintype.card n ^ 5) := HasGap.mono' (HasGap.mono' hg)
  choose s ν hν apply_eq using exists_sign_isKDominant hl
  have hs : IsStraightening l s ν := ⟨hν, apply_eq⟩
  have hU := eq_zero_of_rootProd_pow_mul_eq_zero hg0
    (isWeylAntisymm_dualSeries hg hs (fun j γ ↦ (γ j : ℂ)) (fun _ _ _ _ ↦ rfl)
      fun c ↦ ((numeratorExponent l c - 1 : ℤ) : ℂ))
    (trSeriesNeg_annihilated hg hs) (dualSeries_support hg hs _ _) hμ hwin
  simp only [dualSeries, sub_eq_zero] at hU
  rw [Finset.sum_congr rfl fun j _ ↦ by rw [multSeries_add_single hs hl hμ j],
    Finset.sum_congr (s₁ := regSetNeg l) rfl fun c hc ↦ (show
      ((numeratorExponent l c - 1 : ℤ) : ℂ) * multSeries (shiftNeg l c) s ν (μ + l.lowerCount Eq) =
      ((numeratorExponent l c - 1 : ℤ) : ℂ) *
        (Module.finrank ℂ ((shiftNeg l c).kHighestSpace μ) : ℂ) by
      have hinj := mem_regSetNeg.1 hc
      have hord := sameOrder_shiftNeg hg hinj
      rw [hord.lowerCount_eq,
        multSeries_add_lowerCount (hord.isStraightening hs) hinj ((hord.isKDominant_iff μ).1 hμ)])]
    at hU
  simp only [mul_ite, mul_zero] at hU
  rw [← Finset.sum_filter] at hU
  exact_mod_cast hU

end Dual

end New.KZ
