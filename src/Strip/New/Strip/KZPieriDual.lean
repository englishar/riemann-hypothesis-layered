module

public import Strip.New.Strip.KZPieriTrace
public import Strip.New.Strip.KZDual

set_option autoImplicit false

/-!
# The dual: `V* ⊗ U` (block F)

* `New.KZ.negT σ`: the twist `X ↦ σ(-Xᵀ)`; `E_ab ↦ -E_ba`, highest vectors of weight `ν` for `l`
  are the highest vectors of weight `-ν` for `-l` (`New.KZ.hiSpace_negT`), and the Casimirs of
  symmetric relations are unchanged (`New.KZ.negT_casimir`).
* `New.KZ.dualTensor σ = (stdTensor (negT σ)).negT`: `V* ⊗ U`, `(E_ab ξ)_i = -δ_ib ξ_a + E_ab ξ_i`.
* **KP\*** (`New.KZ.finrank_hiSpace_dualTensor`): `finrank (V* ⊗ U)[μ-hi] = ∑_j finrank U[(μ+e_j)-hi]`.
* **CT\*** (`New.KZ.trace_casimirHiDual`): for `Ω^U = κ`,
  `tr(Ω | (V* ⊗ U)[μ-hi]) = ∑_j finrank U[(μ+e_j)-hi] · (κ + N - 2 - 2(μ+δ)_j)`.
-/

@[expose] public section

noncomputable section

namespace New.KZ

open Finset Module

variable {n : Type} [Fintype n] [DecidableEq n] {M : Type*} [AddCommGroup M] [Module ℂ M]
  {ε : n → ℤˣ}

/-- The twist `σᵗ(X) = σ(-Xᵀ)`. -/
def negT (σ : GlModule n M) : GlModule n M where
  ρ := σ.ρ ∘ₗ (-(Matrix.transposeLinearEquiv n n ℂ ℂ).toLinearMap)
  map_bracket X Y := by
    change σ.ρ (-(X * Y - Y * X).transpose) = σ.ρ (-X.transpose) * σ.ρ (-Y.transpose) -
      σ.ρ (-Y.transpose) * σ.ρ (-X.transpose)
    rw [show -(X * Y - Y * X).transpose = (-X.transpose) * (-Y.transpose) -
        (-Y.transpose) * (-X.transpose) by
      simp [Matrix.transpose_mul, Matrix.transpose_sub]]
    exact σ.map_bracket _ _

variable {σ : GlModule n M}

/-- (N1) -/
lemma negT_E (a b : n) : (negT σ).E a b = -σ.E b a := by
  change σ.ρ (-(Matrix.single a b (1 : ℂ)).transpose) = _
  rw [Matrix.transpose_single, map_neg]

/-- (N2) -/
lemma isKHighest_negT {l : HCParam ε} {ν : n → ℤ} {x : M} :
    l.IsKHighest (negT σ) ν x ↔ HCParam.IsKHighest (ε := ε) (-l) σ (-ν) x := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun a ↦ ?_, fun a b hab hlt ↦ ?_⟩
    · have := h1 a
      rw [negT_E, LinearMap.neg_apply] at this
      rw [Pi.neg_apply, Int.cast_neg, neg_smul, ← this, neg_neg]
    · have := h2 b a hab.symm (by simpa using hlt)
      rw [negT_E, LinearMap.neg_apply] at this
      exact neg_eq_zero.1 this
  · rintro ⟨h1, h2⟩
    refine ⟨fun a ↦ ?_, fun a b hab hlt ↦ ?_⟩
    · rw [negT_E, LinearMap.neg_apply, h1 a, Pi.neg_apply, Int.cast_neg, neg_smul, neg_neg]
    · rw [negT_E, LinearMap.neg_apply, h2 b a hab.symm (by simpa using hlt), neg_zero]

lemma hiSpace_negT (l : HCParam ε) (ν : n → ℤ) :
    hiSpace (negT σ) l ν = hiSpace σ (-l) (-ν) := by
  ext x; exact isKHighest_negT

/-- (N3) -/
lemma negT_casimir (r : n → n → Prop) [DecidableRel r] (hr : Symmetric r) :
    (negT σ).casimir r = σ.casimir r := by
  simp only [GlModule.casimir, negT_E, neg_mul_neg, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases h : r a b
  · rw [if_pos h, if_pos (hr h)]
  · rw [if_neg h, if_neg (fun h' ↦ h (hr h'))]

lemma negT_casimirK_one : (negT σ).casimirK 1 = σ.casimirK 1 :=
  negT_casimir _ (fun _ _ h ↦ h.symm)

omit [DecidableEq n] in
/-- (N4) -/
lemma isKDominant_neg_iff {l : HCParam ε} {μ : n → ℤ} :
    IsKDominant ε (-(-l)) (-μ) ↔ IsKDominant ε (-l) μ := by
  simp only [IsKDominant, neg_neg, Pi.neg_apply, neg_le_neg_iff, neg_lt_neg_iff]
  exact ⟨fun h i j hij hlt ↦ h j i hij.symm hlt, fun h i j hij hlt ↦ h j i hij.symm hlt⟩

omit [DecidableEq n] in
lemma lowerCount_neg {l : HCParam ε} (hl : Function.Injective l) (j : n) :
    HCParam.lowerCount (ε := ε) (-l) Eq j = ((#{c | ε c = ε j} : ℕ) : ℤ) - 1 - l.lowerCount Eq j := by
  classical
  rw [← card_above hl j]
  simp only [HCParam.lowerCount, Pi.neg_apply, neg_lt_neg_iff]
  congr 2
  ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ ⟨h.1.symm, h.2⟩, fun h ↦ ⟨h.1.symm, h.2⟩⟩

/-- `V* ⊗ U`. -/
def dualTensor (σ : GlModule n M) : GlModule n (n → M) := negT (stdTensor (negT σ))

lemma dualTensor_E_apply (a b : n) (ξ : n → M) (i : n) :
    (dualTensor σ).E a b ξ i = -(if i = b then ξ a else 0) + σ.E a b (ξ i) := by
  rw [dualTensor, negT_E, LinearMap.neg_apply, Pi.neg_apply, stdTensor_E_apply, negT_E,
    LinearMap.neg_apply, neg_add, neg_neg]

lemma dualTensor_casimirK_one :
    (dualTensor σ).casimirK 1 = (stdTensor (negT σ)).casimirK 1 :=
  negT_casimirK_one (σ := stdTensor (negT σ))

lemma hiSpace_dualTensor (l : HCParam ε) (μ : n → ℤ) :
    hiSpace (dualTensor σ) l μ = hiSpace (stdTensor (negT σ)) (-l) (-μ) :=
  hiSpace_negT l μ

lemma hiSpace_negT_sub_single (l : HCParam ε) (μ : n → ℤ) (j : n) :
    hiSpace (negT σ) (-l) (-μ - Pi.single j 1) = hiSpace σ l (μ + Pi.single j 1) := by
  rw [hiSpace_negT, neg_neg, neg_sub, sub_neg_eq_add, add_comm]

variable {l : HCParam ε} {μ : n → ℤ}
  [hfin : ∀ j, Module.Finite ℂ (hiSpace σ l (μ + Pi.single j 1))]

include hfin in
lemma finite_negT (j : n) : Module.Finite ℂ (hiSpace (negT σ) (-l) (-μ - Pi.single j 1)) := by
  rw [hiSpace_negT_sub_single]; infer_instance

include hfin in
/-- **Lemma KP\***: `finrank (V* ⊗ U)[μ-hi] = ∑_j finrank U[(μ+e_j)-hi]`. -/
theorem finrank_hiSpace_dualTensor (hl : Function.Injective l) (hμ : IsKDominant ε (-l) μ) :
    finrank ℂ (hiSpace (dualTensor σ) l μ) = ∑ j, finrank ℂ (hiSpace σ l (μ + Pi.single j 1)) := by
  haveI := finite_negT (σ := σ) (l := l) (μ := μ)
  have hl' : Function.Injective (-l) := fun a b h ↦ hl (by simpa using h)
  rw [hiSpace_dualTensor, finrank_hiSpace_stdTensor hl'
    (isKDominant_neg_iff.2 hμ)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hiSpace_negT_sub_single]

lemma casimirK_one_mem_hiSpace_dual {ξ : n → M} (hξ : ξ ∈ hiSpace (dualTensor σ) l μ) :
    (dualTensor σ).casimirK 1 ξ ∈ hiSpace (dualTensor σ) l μ := by
  rw [dualTensor_casimirK_one]
  rw [hiSpace_dualTensor] at hξ ⊢
  exact casimirK_one_mem_hiSpace hξ

variable (σ l μ) in
/-- `Ω^{V*⊗U}` restricted to `(V* ⊗ U)[μ-hi]`. -/
def casimirHiDual : Module.End ℂ (hiSpace (dualTensor σ) l μ) :=
  ((dualTensor σ).casimirK 1).restrict fun _ hξ ↦ casimirK_one_mem_hiSpace_dual hξ

include hfin in
/-- **Lemma CT\***: `tr(Ω | (V* ⊗ U)[μ-hi]) = ∑_j finrank U[(μ+e_j)-hi] · (κ + N - 2 - 2(μ+δ)_j)`. -/
theorem trace_casimirHiDual (hl : Function.Injective l) (hμ : IsKDominant ε (-l) μ) {κ : ℂ}
    (hΩ : ∀ v, σ.casimirK 1 v = κ • v) :
    LinearMap.trace ℂ _ (casimirHiDual σ l μ) =
      ∑ j, (finrank ℂ (hiSpace σ l (μ + Pi.single j 1)) : ℂ) *
        (κ + Fintype.card n - 2 - 2 * (((μ j + l.lowerCount Eq j : ℤ)) : ℂ)) := by
  haveI := finite_negT (σ := σ) (l := l) (μ := μ)
  have hΩ' : ∀ v, (negT σ).casimirK 1 v = κ • v := fun v ↦ by rw [negT_casimirK_one, hΩ]
  have hl' : Function.Injective (-l) := fun a b h ↦ hl (by simpa using h)
  have hT := trace_casimirHi (σ := negT σ) (l := -l) (μ := -μ) hl'
    (isKDominant_neg_iff.2 hμ) hΩ'
  have hW := hiSpace_dualTensor (σ := σ) l μ
  let e := LinearEquiv.ofEq _ _ hW
  have hconj : casimirHiDual σ l μ = e.symm.conj (casimirHi (negT σ) (-l) (-μ)) := by
    refine LinearMap.ext fun w ↦ Subtype.ext ?_
    simp only [casimirHiDual, casimirHi, LinearEquiv.conj_apply_apply, LinearMap.restrict_coe_apply]
    rw [dualTensor_casimirK_one]
    rfl
  rw [hconj, LinearMap.trace_conj', hT]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hiSpace_negT_sub_single, lowerCount_neg hl]
  simp only [Pi.neg_apply]
  push_cast
  ring

/-! ### The Casimir values of the shifted parameters -/

section CasimirShift

open New.Orbital

variable {l : HCParam ε} {h : ℕ}

lemma casimirValue_add_single (l l' : HCParam ε) (hord : SameOrder l l') (c : n) (s : ℤ)
    (hl' : l' = l + s • Pi.single c 1) :
    l'.casimirValue = l.casimirValue + ((2 * s * l c + s ^ 2 : ℤ) : ℝ) / 4 := by
  unfold HCParam.casimirValue
  rw [← hord.twoRho_eq ⊤]
  have : ∀ i, ((l' i : ℝ) ^ 2 - (twoRho l ⊤ i : ℝ) ^ 2) / 4 =
      ((l i : ℝ) ^ 2 - (twoRho l ⊤ i : ℝ) ^ 2) / 4 +
        if i = c then ((2 * s * l c + s ^ 2 : ℤ) : ℝ) / 4 else 0 := by
    intro i
    subst hl'
    by_cases hic : i = c
    · subst hic; simp; ring
    · simp [Pi.single_apply, hic]
  rw [Finset.sum_congr rfl fun i _ ↦ this i, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- `κ(l) - N + 2κ_c + 2 = κ(shift l c)`. -/
lemma casimirValue_shift (hg : l.HasGap h) {c : n} (hord : SameOrder l (shift l c)) :
    (shift l c).casimirValue =
      l.casimirValue - Fintype.card n + 2 * (numeratorExponent l c : ℝ) + 2 := by
  rw [casimirValue_add_single l (shift l c) hord c 2 (by simp [shift])]
  have h2 := two_mul_numeratorExponent hg c
  have : (2 * (numeratorExponent l c : ℝ)) = (l c : ℝ) + Fintype.card n - 1 := by
    exact_mod_cast h2.symm
  rw [mul_comm] at this ⊢
  push_cast
  linarith

/-- `κ(l) + N - 2κ_c = κ(shiftNeg l c)`. -/
lemma casimirValue_shiftNeg (hg : l.HasGap h) {c : n} (hord : SameOrder l (shiftNeg l c)) :
    (shiftNeg l c).casimirValue =
      l.casimirValue + Fintype.card n - 2 * (numeratorExponent l c : ℝ) := by
  rw [casimirValue_add_single l (shiftNeg l c) hord c (-2)
    (by simp [shiftNeg, sub_eq_add_neg])]
  have h2 := two_mul_numeratorExponent hg c
  have : (2 * (numeratorExponent l c : ℝ)) = (l c : ℝ) + Fintype.card n - 1 := by
    exact_mod_cast h2.symm
  push_cast
  linarith

end CasimirShift

end New.KZ
