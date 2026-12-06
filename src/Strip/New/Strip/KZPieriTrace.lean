module

public import Strip.New.Strip.KZPieriEq

set_option autoImplicit false

/-!
# Lemma CT: the Casimir trace on `(V ⊗ U)[μ-hi]` (blocks D–E)

* `New.KZ.tens σ r`: `(tens σ r ξ)_i = ∑_{c : r c i} E_ci ξ_c`; `T_K = tens σ (ε· = ε·)`,
  `T_𝔭 = tens σ (ε· ≠ ε·)`.
* (T1) `New.KZ.stdTensor_casimir_apply`: `Ω^{V⊗U} = #{b | r i b} + 2 tens σ r + 1 ⊗ Ω^U` (symmetric `r`).
* (T2) `New.KZ.tens_compact_apply`, (T3) `New.KZ.tens_compact_pieriVec`: `T_K` acts on the `j`-th
  Pieri vectors by `(μ+δ)_j - N_j`.
* (T4) `New.KZ.signProj_comm_comm_tens`: `[D, [D, T_𝔭]] = T_𝔭` for the projection `D` on `V₊ ⊗ U`.
* **Lemma CT** (`New.KZ.trace_casimirHi`): for `Ω^U = κ`,
  `tr(Ω | (V ⊗ U)[μ-hi]) = ∑_j finrank U[(μ-e_j)-hi] · (κ + N + 2((μ+δ)_j - N_j))`,
  and the `oppCount` form `New.KZ.trace_casimirHi'`.
-/

@[expose] public section

noncomputable section

namespace New.KZ

open Finset Module

variable {n : Type} [Fintype n] [DecidableEq n] {M : Type*} [AddCommGroup M] [Module ℂ M]
  {ε : n → ℤˣ}

/-- `(tens σ r ξ)_i = ∑_{c : r c i} E_ci ξ_c`. -/
def tens (σ : GlModule n M) (r : n → n → Prop) [DecidableRel r] : Module.End ℂ (n → M) where
  toFun ξ i := ∑ c with r c i, σ.E c i (ξ c)
  map_add' ξ η := by funext i; simp [Finset.sum_add_distrib]
  map_smul' c ξ := by funext i; simp [Finset.smul_sum]

lemma tens_apply (σ : GlModule n M) (r : n → n → Prop) [DecidableRel r] (ξ : n → M) (i : n) :
    tens σ r ξ i = ∑ c with r c i, σ.E c i (ξ c) := rfl

variable {σ : GlModule n M} {l : HCParam ε} {μ : n → ℤ}

/-- (T1) -/
lemma stdTensor_casimir_apply (r : n → n → Prop) [DecidableRel r] (hr : Symmetric r)
    (ξ : n → M) (i : n) :
    (stdTensor σ).casimir r ξ i =
      ((#{b | r i b} : ℕ) : ℂ) • ξ i + (2 : ℂ) • tens σ r ξ i + σ.casimir r (ξ i) := by
  have hterm : ∀ a b, ((stdTensor σ).E a b * (stdTensor σ).E b a) ξ i =
      (if i = a then ξ a + σ.E b a (ξ b) else 0) + (if i = b then σ.E a b (ξ a) else 0) +
        σ.E a b (σ.E b a (ξ i)) := by
    intro a b
    rw [Module.End.mul_apply]; simp only [stdTensor_E_apply]
    split_ifs <;> subst_vars <;> simp [map_add] <;> try abel
  simp only [GlModule.casimir, LinearMap.coe_sum, Finset.sum_apply, hterm,
    Finset.sum_add_distrib]
  have h1 : ∑ a, ∑ b with r a b, (if i = a then ξ a + σ.E b a (ξ b) else 0) =
      ((#{b | r i b} : ℕ) : ℂ) • ξ i + tens σ r ξ i := by
    rw [Finset.sum_eq_single i (fun a _ hai ↦ by simp [Ne.symm hai]) (by simp)]
    simp only [if_true, Finset.sum_add_distrib, Finset.sum_const, tens_apply]
    rw [Nat.cast_smul_eq_nsmul]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨fun h ↦ hr h, fun h ↦ hr h⟩
  have h2 : ∑ a, ∑ b with r a b, (if i = b then σ.E a b (ξ a) else 0) = tens σ r ξ i := by
    rw [tens_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_ite_eq]
    simp
  have h3 : ∑ a, ∑ b with r a b, σ.E a b (σ.E b a (ξ i)) =
      ∑ a, ∑ b with r a b, (σ.E a b * σ.E b a) (ξ i) := rfl
  rw [h1, h2, h3, two_smul]
  abel

omit [DecidableEq n] in
/-- (C2): `#{c of the sign of i above i} = N_i - 1 - δ_i`. -/
lemma card_above (hl : Function.Injective l) (i : n) :
    ((#{c | ε c = ε i ∧ l i < l c} : ℕ) : ℤ) =
      ((#{c | ε c = ε i} : ℕ) : ℤ) - 1 - l.lowerCount Eq i := by
  classical
  simp only [HCParam.lowerCount, Finset.card_filter]
  push_cast
  have h1 : (1 : ℤ) = ∑ c : n, if c = i then 1 else 0 := by simp
  rw [h1, eq_sub_iff_add_eq, eq_sub_iff_add_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hci : c = i
  · subst hci; simp
  · have hne : l c ≠ l i := fun h ↦ hci (hl h)
    by_cases hc : ε c = ε i
    · rw [hc]; simp only [true_and, hci, if_false]
      split_ifs <;> omega
    · have hc' : ¬ ε i = ε c := fun h ↦ hc h.symm
      simp [hc, hc', hci]

/-- (T2) -/
lemma tens_compact_apply (hl : Function.Injective l) {μ : n → ℤ} {ξ : n → M}
    (hξ : l.IsKHighest (stdTensor σ) μ ξ) (i : n) :
    tens σ (fun c i ↦ ε c = ε i) ξ i =
      (((μ i + l.lowerCount Eq i - ((#{c | ε c = ε i} : ℕ) : ℤ) : ℤ)) : ℂ) • ξ i +
        ∑ c with ε c = ε i ∧ l c < l i, σ.E c i (ξ c) := by
  have habove : ∀ c, ε c = ε i → l i < l c → σ.E c i (ξ c) = -ξ i := by
    intro c hc hlt
    have := congrFun (hξ.2 c i hc hlt) c
    rw [stdTensor_E_apply, if_pos rfl, Pi.zero_apply] at this
    exact eq_neg_of_add_eq_zero_right this
  have hself : σ.E i i (ξ i) = ((μ i : ℂ) - 1) • ξ i := by
    have := congrFun (hξ.1 i) i
    rw [stdTensor_E_apply, if_pos rfl, Pi.smul_apply] at this
    rw [sub_smul, one_smul, ← this]; abel
  rw [tens_apply]
  have hsplit : ∑ c with ε c = ε i, σ.E c i (ξ c) =
      ∑ c with ε c = ε i ∧ l i < l c, σ.E c i (ξ c) + σ.E i i (ξ i) +
        ∑ c with ε c = ε i ∧ l c < l i, σ.E c i (ξ c) := by
    have hi : σ.E i i (ξ i) = ∑ c, if c = i then σ.E c i (ξ c) else 0 := by simp
    rw [hi]
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hci : c = i
    · subst hci; simp
    · have hne : l c ≠ l i := fun h ↦ hci (hl h)
      by_cases hc : ε c = ε i
      · rcases lt_or_gt_of_ne hne with h | h
        · simp [hc, h, h.not_gt, hci]
        · simp [hc, h, h.not_gt, hci]
      · simp [hc, hci]
  rw [hsplit, Finset.sum_congr rfl (g := fun _ ↦ -ξ i) (fun c hc ↦ by
    rw [Finset.mem_filter] at hc; exact habove c hc.2.1 hc.2.2), Finset.sum_const, hself]
  have hc := card_above (ε := ε) hl i
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  have : ((#{c | ε c = ε i ∧ l i < l c} : ℕ) : ℂ) =
      (((#{c | ε c = ε i} : ℕ) : ℤ) - 1 - l.lowerCount Eq i : ℤ) := by
    rw [← hc]; push_cast; rfl
  rw [this]
  push_cast
  congr 1
  module

/-- (T3): `T_K` acts on the `j`-th Pieri vectors by `(μ+δ)_j - N_j`. -/
lemma tens_compact_pieriVec (hl : Function.Injective l) {μ : n → ℤ} {j : n}
    (hd : ∀ i, ε i = ε j → l j < l i → pieriDen l μ j i ≠ 0) {u : M}
    (hu : l.IsKHighest σ (μ - Pi.single j 1) u) :
    tens σ (fun c i ↦ ε c = ε i) (pieriVec σ l μ j u) =
      (((μ j + l.lowerCount Eq j - ((#{c | ε c = ε j} : ℕ) : ℤ) : ℤ)) : ℂ) •
        pieriVec σ l μ j u := by
  set ξ := pieriVec σ l μ j u
  have hξ : l.IsKHighest (stdTensor σ) μ ξ := isKHighest_pieriVec hl hd hu
  have hS0 : ∀ i, ¬(ε i = ε j ∧ l j ≤ l i) → ξ i = 0 := fun i h ↦ pieriVec_eq_zero h u
  funext i
  rw [tens_compact_apply hl hξ i, Pi.smul_apply]
  by_cases hS : ε i = ε j ∧ l j ≤ l i
  · have hsub : pieriBelow l j i ⊆ ({c | ε c = ε i ∧ l c < l i} : Finset n) := by
      intro c hc
      rw [mem_pieriBelow] at hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hc.1.trans hS.1.symm, hc.2.2⟩
    rw [← Finset.sum_subset hsub (fun c hc hcn ↦ by
      rw [hS0 c (fun h ↦ hcn (mem_pieriBelow.2 ⟨h.1, h.2, ?_⟩)), map_zero]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      exact hc.2)]
    rw [sum_E_pieriVec hl hS.1 hS.2
      (fun hij ↦ hd i hS.1 (lt_of_le_of_ne hS.2 (fun h ↦ hij (hl h).symm))) u]
    rw [hS.1]
    simp only [pieriDen]
    push_cast
    module
  · rw [hS0 i hS, smul_zero, smul_zero, zero_add]
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rw [hS0 c (fun h ↦ hS ⟨hc.1.symm.trans h.1, by
      by_contra hlt; push_neg at hlt; have := h.2; omega⟩), map_zero]

/-! ### (T4) -/

/-- `χ_i = [ε_i = 1]`. -/
def signInd (ε : n → ℤˣ) (i : n) : ℂ := if ε i = 1 then 1 else 0

/-- `D`: the projection on `V₊ ⊗ U`. -/
def signProj (ε : n → ℤˣ) : Module.End ℂ (n → M) where
  toFun ξ i := signInd ε i • ξ i
  map_add' ξ η := by funext i; simp
  map_smul' c ξ := by funext i; simp [smul_comm c]

omit [DecidableEq n] in
lemma signProj_apply (ξ : n → M) (i : n) : signProj ε ξ i = signInd ε i • ξ i := rfl

omit [DecidableEq n] in
lemma signInd_sub_sq {i c : n} (h : ε c ≠ ε i) : (signInd ε i - signInd ε c) ^ 2 = 1 := by
  rcases Int.units_eq_one_or (ε i) with hi | hi <;>
    rcases Int.units_eq_one_or (ε c) with hc | hc <;> simp_all [signInd]

lemma signProj_comm_E {a b : n} (hab : ε a = ε b) (ξ : n → M) :
    (stdTensor σ).E a b (signProj ε ξ) = signProj ε ((stdTensor σ).E a b ξ) := by
  funext i
  simp only [stdTensor_E_apply, signProj_apply, smul_add, map_smul]
  by_cases hia : i = a
  · subst hia; simp [signInd, hab]
  · simp [hia]

lemma signProj_mem_hiSpace {μ : n → ℤ} {ξ : n → M} (hξ : ξ ∈ hiSpace (stdTensor σ) l μ) :
    signProj ε ξ ∈ hiSpace (stdTensor σ) l μ :=
  ⟨fun a ↦ by rw [signProj_comm_E rfl, hξ.1 a, map_smul],
    fun a b hab hlt ↦ by rw [signProj_comm_E hab, hξ.2 a b hab hlt, map_zero]⟩

/-- (T4): `[D, [D, T_𝔭]] = T_𝔭`. -/
lemma signProj_comm_comm_tens :
    signProj ε * (signProj ε * tens σ (fun c i ↦ ε c ≠ ε i) - tens σ (fun c i ↦ ε c ≠ ε i) *
        signProj ε) -
      (signProj ε * tens σ (fun c i ↦ ε c ≠ ε i) - tens σ (fun c i ↦ ε c ≠ ε i) *
        signProj ε) * signProj ε = (tens σ (fun c i ↦ ε c ≠ ε i) : Module.End ℂ (n → M)) := by
  refine LinearMap.ext fun ξ ↦ funext fun i ↦ ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, Pi.sub_apply, signProj_apply, tens_apply,
    map_smul, Finset.smul_sum, ← Finset.sum_sub_distrib, smul_sub]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
  have h := signInd_sub_sq hc
  simp only [smul_smul, ← sub_smul]
  have : signInd ε i * signInd ε i - signInd ε i * signInd ε c -
      (signInd ε i * signInd ε c - signInd ε c * signInd ε c) = 1 := by
    rw [← h]; ring
  rw [this, one_smul]

/-! ### Block E: Lemma CT -/

lemma casimirK_one_mem_hiSpace {μ : n → ℤ} {ξ : n → M} (hξ : ξ ∈ hiSpace (stdTensor σ) l μ) :
    (stdTensor σ).casimirK 1 ξ ∈ hiSpace (stdTensor σ) l μ := by
  have hc : ∀ a b : n, Commute ((stdTensor σ).E a b) ((stdTensor σ).casimirK 1) :=
    fun a b ↦ GlModule.commute_E_casimirK (ε := (1 : n → ℤˣ)) rfl
  refine ⟨fun a ↦ ?_, fun a b hab hlt ↦ ?_⟩
  · rw [← Module.End.mul_apply, (hc a a).eq, Module.End.mul_apply, hξ.1 a, map_smul]
  · rw [← Module.End.mul_apply, (hc a b).eq, Module.End.mul_apply, hξ.2 a b hab hlt, map_zero]

variable (σ l) in
/-- `Ω^{V⊗U}` restricted to `(V ⊗ U)[μ-hi]`. -/
def casimirHi (μ : n → ℤ) : Module.End ℂ (hiSpace (stdTensor σ) l μ) :=
  ((stdTensor σ).casimirK 1).restrict fun _ hξ ↦ casimirK_one_mem_hiSpace hξ

/-- `Ω^{V⊗U} = N + Ω^U + 2 T_K + 2 T_𝔭`, componentwise. -/
lemma stdTensor_casimirK_one_apply (ξ : n → M) (i : n) :
    (stdTensor σ).casimirK 1 ξ i =
      ((Fintype.card n : ℕ) : ℂ) • ξ i + (2 : ℂ) • tens σ (fun c i ↦ ε c = ε i) ξ i +
        (2 : ℂ) • tens σ (fun c i ↦ ε c ≠ ε i) ξ i + σ.casimirK 1 (ξ i) := by
  rw [GlModule.casimirK, stdTensor_casimir_apply _ (fun _ _ h ↦ h.symm)]
  have h1 : #{b | (1 : n → ℤˣ) i = (1 : n → ℤˣ) b} = Fintype.card n := by
    simp
  have h2 : tens σ (fun a b ↦ (1 : n → ℤˣ) a = (1 : n → ℤˣ) b) ξ i =
      tens σ (fun c i ↦ ε c = ε i) ξ i + tens σ (fun c i ↦ ε c ≠ ε i) ξ i := by
    simp only [tens_apply, Pi.one_apply]
    rw [Finset.filter_true_of_mem (fun _ _ ↦ trivial), ← Finset.sum_filter_add_sum_filter_not univ (fun c ↦ ε c = ε i)]
  rw [h1, h2, smul_add]
  abel

omit [DecidableEq n] in
lemma card_sign_add_oppCount (j : n) :
    ((#{c | ε c = ε j} : ℕ) : ℂ) + oppCount ε j = Fintype.card n := by
  unfold oppCount
  rw [← Nat.cast_add, Finset.card_filter_add_card_filter_not, Finset.card_univ]

/-- The trace of a diagonal operator on a finite product. -/
lemma trace_pi_diag {ι : Type} [Fintype ι] [DecidableEq ι] (V : ι → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, Module.Finite ℂ (V j)] (t : ι → ℂ) :
    LinearMap.trace ℂ (∀ j, V j) (LinearMap.pi fun j ↦ t j • LinearMap.proj j) =
      ∑ j, t j * finrank ℂ (V j) := by
  have hdiag : (LinearMap.pi fun j ↦ t j • LinearMap.proj j : Module.End ℂ (∀ j, V j)) =
      ∑ j, t j • (LinearMap.single ℂ V j ∘ₗ LinearMap.proj j) := by
    refine LinearMap.ext fun u ↦ funext fun j' ↦ ?_
    simp only [LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.coe_single]
    rw [Finset.sum_eq_single j']
    · simp
    · intro b _ hb; simp [Pi.single_eq_of_ne' hb]
    · simp
  rw [hdiag, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, LinearMap.trace_comp_comm', LinearMap.proj_comp_single_same, LinearMap.trace_id,
    smul_eq_mul]

variable [hfin : ∀ j, Module.Finite ℂ (hiSpace σ l (μ - Pi.single j 1))]

include hfin in
/-- **Lemma CT**: `tr(Ω | (V ⊗ U)[μ-hi]) = ∑_j finrank U[(μ-e_j)-hi] · (κ + N + 2((μ+δ)_j - N_j))`
for `Ω^U = κ`. -/
theorem trace_casimirHi (hl : Function.Injective l) (hμ : IsKDominant ε (-l) μ) {κ : ℂ}
    (hΩ : ∀ v, σ.casimirK 1 v = κ • v) :
    LinearMap.trace ℂ _ (casimirHi σ l μ) =
      ∑ j, (finrank ℂ (hiSpace σ l (μ - Pi.single j 1)) : ℂ) *
        (κ + Fintype.card n +
          2 * (((μ j + l.lowerCount Eq j - ((#{c | ε c = ε j} : ℕ) : ℤ) : ℤ)) : ℂ)) := by
  haveI := finite_hiSpace_stdTensor (σ := σ) (μ := μ) hl
  set W := hiSpace (stdTensor σ) l μ
  set Φ := pieriEquiv σ hl hμ
  set t : n → ℂ := fun j ↦ (((μ j + l.lowerCount Eq j - ((#{c | ε c = ε j} : ℕ) : ℤ) : ℤ)) : ℂ)
  set diag : Module.End ℂ (∀ j, hiSpace σ l (μ - Pi.single j 1)) :=
    LinearMap.pi fun j ↦ t j • LinearMap.proj j
  set A : Module.End ℂ W := Φ.conj diag
  have hd : ∀ j i, ε i = ε j → l j < l i → pieriDen l μ j i ≠ 0 :=
    fun j i hε hlt ↦ (pieriDen_pos hl hμ hε hlt).ne'
  have hA : ∀ w : W, (A w : n → M) = tens σ (fun c i ↦ ε c = ε i) w := by
    intro w
    obtain ⟨u, rfl⟩ := Φ.surjective w
    simp only [A, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    rw [pieriEquiv_apply, pieriEquiv_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [tens_compact_pieriVec hl (hd j) (u j).2]
    simp [diag, t]
  set D : Module.End ℂ W := (signProj ε).restrict fun _ hξ ↦ signProj_mem_hiSpace hξ
  set B : Module.End ℂ W := (1 / 2 : ℂ) • (casimirHi σ l μ - ((Fintype.card n : ℂ) + κ) • 1 -
    (2 : ℂ) • A)
  have hB : ∀ w : W, (B w : n → M) = tens σ (fun c i ↦ ε c ≠ ε i) w := by
    intro w
    funext i
    simp only [B, LinearMap.smul_apply, LinearMap.sub_apply, Submodule.coe_smul,
      Submodule.coe_sub, Pi.smul_apply, Pi.sub_apply, Module.End.one_apply, casimirHi,
      LinearMap.restrict_coe_apply, hA]
    rw [stdTensor_casimirK_one_apply, hΩ]
    module
  have hDB : ⁅D, ⁅D, B⁆⁆ = B := by
    simp only [Ring.lie_def]
    refine LinearMap.ext fun w ↦ Subtype.ext ?_
    have h := congrArg (fun f : Module.End ℂ (n → M) ↦ f w) (signProj_comm_comm_tens (σ := σ) (ε := ε))
    simp only [LinearMap.sub_apply, Module.End.mul_apply] at h
    simp only [LinearMap.sub_apply, Module.End.mul_apply, Submodule.coe_sub, hB, D,
      LinearMap.restrict_coe_apply]
    exact h
  have htrB : LinearMap.trace ℂ W B = 0 := by
    rw [← hDB, LinearMap.trace_lie]
  have hsplit : casimirHi σ l μ = ((Fintype.card n : ℂ) + κ) • 1 + (2 : ℂ) • A + (2 : ℂ) • B := by
    simp only [B, smul_smul]
    norm_num
    try abel
  have htrA : LinearMap.trace ℂ W A = ∑ j, t j * finrank ℂ (hiSpace σ l (μ - Pi.single j 1)) := by
    rw [LinearMap.trace_conj', trace_pi_diag]
  rw [hsplit, map_add, map_add, map_smul, map_smul, map_smul, htrA, htrB, LinearMap.trace_one,
    finrank_hiSpace_stdTensor hl hμ, smul_zero, add_zero, smul_eq_mul, smul_eq_mul, Nat.cast_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [t]
  ring

include hfin in
/-- **Lemma CT**, the `oppCount` form (the left side of TR⁺, `sum_mult_sub_single_mul`). -/
theorem trace_casimirHi' (hl : Function.Injective l) (hμ : IsKDominant ε (-l) μ) {κ : ℂ}
    (hΩ : ∀ v, σ.casimirK 1 v = κ • v) :
    LinearMap.trace ℂ _ (casimirHi σ l μ) =
      ∑ j, (finrank ℂ (hiSpace σ l (μ - Pi.single j 1)) : ℂ) *
        (κ - Fintype.card n + 2 * ((((μ + l.lowerCount Eq) j : ℤ) : ℂ) + oppCount ε j)) := by
  rw [trace_casimirHi hl hμ hΩ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have := card_sign_add_oppCount (ε := ε) j
  simp only [Pi.add_apply]
  push_cast
  linear_combination (-2 * (finrank ℂ (hiSpace σ l (μ - Pi.single j 1)) : ℂ)) * this

end New.KZ
