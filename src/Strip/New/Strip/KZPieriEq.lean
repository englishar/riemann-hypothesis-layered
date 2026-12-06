module

public import Strip.New.Strip.KZPieri
public import Strip.New.Strip.KZTrace

set_option autoImplicit false

/-!
# K-Pieri with equality, by explicit Pieri vectors (blocks A–C)

* `New.KZ.pieriOp σ l μ j i`, `New.KZ.pieriVec σ l μ j`: the Pieri vector `ξ` with `ξ_j = u` and
  `ξ_i = -d_j(i)⁻¹ ∑_{c ∈ B_j(i)} E_ci ξ_c` for the same-sign indices `i` above `j`
  (`d_j(i) = (μ+δ)_i - (μ+δ)_j`, `B_j(i)` the same-sign indices `c` with `l_j ≤ l_c < l_i`).
* **Lemma PV** (`New.KZ.isKHighest_pieriVec`): for `u` highest of weight `μ - e_j`, `ξ` is highest
  of weight `μ` in `V ⊗ U`.
* **Lemma KP, equality** (`New.KZ.finrank_hiSpace_stdTensor`):
  `finrank (V ⊗ U)[μ-hi] = ∑_j finrank U[(μ - e_j)-hi]` for `μ` K-dominant, and the linear
  equivalence `New.KZ.pieriEquiv`.
-/

@[expose] public section

noncomputable section

namespace New.KZ

open Finset Module

variable {n : Type} [Fintype n] [DecidableEq n] {M : Type*} [AddCommGroup M] [Module ℂ M]
  {ε : n → ℤˣ}

/-! ### Block A: counts, the denominators and the operators -/

/-- `d_j(i) = (μ+δ)_i - (μ+δ)_j`, with `δ = l.lowerCount Eq`. -/
def pieriDen (l : HCParam ε) (μ : n → ℤ) (j i : n) : ℤ :=
  (μ i + l.lowerCount Eq i) - (μ j + l.lowerCount Eq j)

/-- `B_j(i)`: the indices of the sign of `j` with `l_j ≤ l_c < l_i`. -/
def pieriBelow (l : HCParam ε) (j i : n) : Finset n := {c | ε c = ε j ∧ l j ≤ l c ∧ l c < l i}

omit [DecidableEq n] in
lemma mem_pieriBelow {l : HCParam ε} {j i c : n} :
    c ∈ pieriBelow l j i ↔ ε c = ε j ∧ l j ≤ l c ∧ l c < l i := by
  simp [pieriBelow]

/-- (C1): `#{c of the sign of i, l_b < l_c < l_i} = δ_i - δ_b - 1`. -/
lemma card_between {l : HCParam ε} (hl : Function.Injective l) {i b : n} (hε : ε b = ε i)
    (hlt : l b < l i) :
    ((#{c | ε c = ε i ∧ l b < l c ∧ l c < l i} : ℕ) : ℤ) =
      l.lowerCount Eq i - l.lowerCount Eq b - 1 := by
  simp only [HCParam.lowerCount, Finset.card_filter]
  push_cast
  have h1 : (1 : ℤ) = ∑ c : n, if c = b then 1 else 0 := by simp
  rw [h1, eq_sub_iff_add_eq, eq_sub_iff_add_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hcb : c = b
  · subst hcb; simp [hε, hlt]
  · have hne : l c ≠ l b := fun h ↦ hcb (hl h)
    by_cases hc : ε c = ε i
    · rw [hc, hε]; simp only [true_and, hcb, if_false]
      split_ifs <;> omega
    · have hc' : ¬ ε i = ε c := fun h ↦ hc h.symm
      rw [hε]; simp [hc, hc', hcb]

/-- (C3): the denominators are positive above `j` for `μ` K-dominant. -/
lemma pieriDen_pos {l : HCParam ε} (hl : Function.Injective l) {μ : n → ℤ}
    (hμ : IsKDominant ε (-l) μ) {i j : n} (hε : ε i = ε j) (hlt : l j < l i) :
    0 < pieriDen l μ j i := by
  have h1 : μ j ≤ μ i := hμ i j hε (by simpa using hlt)
  have h2 := card_between hl hε.symm hlt
  have h3 : (0 : ℤ) ≤ ((#{c | ε c = ε i ∧ l j < l c ∧ l c < l i} : ℕ) : ℤ) := Nat.cast_nonneg _
  unfold pieriDen; omega

/-- The operators `P_i` with `ξ_i = P_i u`. -/
def pieriOp (σ : GlModule n M) (l : HCParam ε) (μ : n → ℤ) (j i : n) : Module.End ℂ M :=
  if i = j then 1
  else if ε i = ε j ∧ l j < l i then
    -((pieriDen l μ j i : ℂ))⁻¹ • ∑ c ∈ (pieriBelow l j i).attach, σ.E c.1 i * pieriOp σ l μ j c.1
  else 0
termination_by (l i - l j).toNat
decreasing_by
  have h := c.2
  rw [mem_pieriBelow] at h
  omega

/-- The Pieri vector `u ↦ ξ`, `ξ_i = P_i u`. -/
def pieriVec (σ : GlModule n M) (l : HCParam ε) (μ : n → ℤ) (j : n) : M →ₗ[ℂ] (n → M) :=
  LinearMap.pi fun i ↦ pieriOp σ l μ j i

section PV

variable {σ : GlModule n M} {l : HCParam ε} {μ : n → ℤ} {j : n}

lemma pieriVec_apply (u : M) (i : n) : pieriVec σ l μ j u i = pieriOp σ l μ j i u := rfl

/-- (D1) -/
lemma pieriVec_self (u : M) : pieriVec σ l μ j u j = u := by
  rw [pieriVec_apply, pieriOp]; simp

/-- (D1) -/
lemma pieriVec_eq_zero {i : n} (h : ¬(ε i = ε j ∧ l j ≤ l i)) (u : M) :
    pieriVec σ l μ j u i = 0 := by
  rw [pieriVec_apply, pieriOp]
  have hij : i ≠ j := by rintro rfl; exact h ⟨rfl, le_rfl⟩
  have : ¬(ε i = ε j ∧ l j < l i) := fun h' ↦ h ⟨h'.1, h'.2.le⟩
  simp [hij, this]

/-- (D2) -/
lemma sum_E_pieriVec (hl : Function.Injective l) {i : n} (hε : ε i = ε j) (hle : l j ≤ l i)
    (hd : i ≠ j → pieriDen l μ j i ≠ 0) (u : M) :
    ∑ c ∈ pieriBelow l j i, σ.E c i (pieriVec σ l μ j u c) =
      -(pieriDen l μ j i : ℂ) • pieriVec σ l μ j u i := by
  by_cases hij : i = j
  · subst hij
    have : pieriBelow l i i = ∅ := by
      ext c; simp only [mem_pieriBelow, Finset.notMem_empty, iff_false]
      rintro ⟨-, h1, h2⟩; omega
    simp [this, pieriDen]
  · have hlt : l j < l i := lt_of_le_of_ne hle (fun h ↦ hij (hl h).symm)
    have hd' : (pieriDen l μ j i : ℂ) ≠ 0 := by exact_mod_cast hd hij
    rw [pieriVec_apply u i, pieriOp]
    simp only [hij, ite_false, hε, hlt, and_self, ite_true, LinearMap.smul_apply,
      smul_smul, neg_mul_neg, mul_inv_cancel₀ hd', one_smul]
    rw [LinearMap.sum_apply,
      Finset.sum_attach (pieriBelow l j i) (fun c ↦ (σ.E c i * pieriOp σ l μ j c) u)]
    rfl

/-- **Lemma PV.** The Pieri vector of a highest vector of weight `μ - e_j` is highest of weight
`μ` in `V ⊗ U`. -/
theorem isKHighest_pieriVec (hl : Function.Injective l)
    (hd : ∀ i, ε i = ε j → l j < l i → pieriDen l μ j i ≠ 0) {u : M}
    (hu : l.IsKHighest σ (μ - Pi.single j 1) u) :
    l.IsKHighest (stdTensor σ) μ (pieriVec σ l μ j u) := by
  set ξ := pieriVec σ l μ j u with hξdef
  have hS0 : ∀ i, ¬(ε i = ε j ∧ l j ≤ l i) → ξ i = 0 := fun i h ↦ pieriVec_eq_zero h u
  have hD2 : ∀ i, ε i = ε j → l j ≤ l i →
      ∑ c ∈ pieriBelow l j i, σ.E c i (ξ c) = -(pieriDen l μ j i : ℂ) • ξ i :=
    fun i hε hle ↦ sum_E_pieriVec hl hε hle
      (fun hij ↦ hd i hε (lt_of_le_of_ne hle (fun h ↦ hij (hl h).symm))) u
  have key : ∀ k : ℕ, ∀ i, (l i - l j).toNat = k → ε i = ε j → l j ≤ l i →
      (∀ a, σ.E a a (ξ i) = ((μ a : ℂ) - if a = i then 1 else 0) • ξ i) ∧
      (∀ a b, ε a = ε b → l b < l a → σ.E a b (ξ i) = -(if i = a then ξ b else 0)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro i hk hεi hle
    by_cases hij : i = j
    · subst hij
      have hξi : ξ i = u := pieriVec_self u
      refine ⟨fun a ↦ ?_, fun a b hab hlt ↦ ?_⟩
      · rw [hξi, hu.1 a]
        by_cases hai : a = i
        · subst hai; simp
        · simp [Pi.single_apply, hai]
      · rw [hξi, hu.2 a b hab hlt]
        by_cases hia : i = a
        · subst hia
          rw [if_pos rfl, hS0 b (fun h ↦ by have := h.2; omega), neg_zero]
        · simp [hia]
    have hlt : l j < l i := lt_of_le_of_ne hle (fun h ↦ hij (hl h).symm)
    set B := pieriBelow l j i with hB
    set d := pieriDen l μ j i with hd_def
    have hd' : (-(d : ℂ)) ≠ 0 := neg_ne_zero.2 (by exact_mod_cast hd i hεi hlt)
    have hsum : ∑ c ∈ B, σ.E c i (ξ c) = -(d : ℂ) • ξ i := hD2 i hεi hle
    have ihB : ∀ c ∈ B,
        (∀ a, σ.E a a (ξ c) = ((μ a : ℂ) - if a = c then 1 else 0) • ξ c) ∧
        (∀ a b, ε a = ε b → l b < l a → σ.E a b (ξ c) = -(if c = a then ξ b else 0)) := by
      intro c hc
      rw [mem_pieriBelow] at hc
      exact ih _ (by omega) c rfl hc.1 hc.2.1
    refine ⟨fun a ↦ ?_, fun a b hab hlab ↦ ?_⟩
    · -- (W_i)
      refine smul_right_injective M hd' ?_
      simp only
      rw [← map_smul, ← hsum, smul_comm, ← hsum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hci : c ≠ i := by
        rintro rfl; rw [mem_pieriBelow] at hc; omega
      rw [GlModule.E_apply_E_apply, (ihB c hc).1 a, map_smul]
      by_cases hac : a = c
      · subst hac
        have : a ≠ i := hci
        (simp [this, Ne.symm this, sub_smul]) <;> abel
      · by_cases hai : a = i
        · subst hai
          (simp [hac, Ne.symm hac, sub_smul]) <;> abel
        · (simp [hac, hai, Ne.symm hai]) <;> abel
    · -- (R_i)
      have hR : ∀ c ∈ B, σ.E a b (σ.E c i (ξ c)) =
          -(if c = a then σ.E a i (ξ b) else 0) + (if b = c then σ.E a i (ξ b) else 0) -
            (if i = a then σ.E c b (ξ c) else 0) := by
        intro c hc
        rw [GlModule.E_apply_E_apply, (ihB c hc).2 a b hab hlab]
        by_cases hca : c = a
        · subst hca
          by_cases hbc : b = c
          · subst hbc; exact absurd hlab (lt_irrefl _)
          · by_cases hia : i = c <;> simp [hbc, hia] <;> abel
        · by_cases hbc : b = c
          · subst hbc
            by_cases hia : i = a <;> simp [hca, hia] <;> abel
          · by_cases hia : i = a <;> simp [hca, hbc, hia] <;> abel
      have hmain : -(d : ℂ) • σ.E a b (ξ i) =
          -(if a ∈ B then σ.E a i (ξ b) else 0) + (if b ∈ B then σ.E a i (ξ b) else 0) -
            (if i = a then ∑ c ∈ B, σ.E c b (ξ c) else 0) := by
        rw [← map_smul, ← hsum, map_sum, Finset.sum_congr rfl hR, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq]
        congr 1
        by_cases hia : i = a <;> simp [hia]
      refine smul_right_injective M hd' ?_
      simp only
      rw [hmain]
      have hBmem : ∀ c, c ∈ B ↔ ε c = ε j ∧ l j ≤ l c ∧ l c < l i := fun c ↦ mem_pieriBelow
      by_cases hia : i = a
      · subst hia
        have hiB : i ∉ B := fun h ↦ by rw [hBmem] at h; omega
        have hεb : ε b = ε j := hab.symm.trans hεi
        rw [if_neg hiB, if_pos rfl, if_pos rfl]
        by_cases hbB : b ∈ B
        · rw [if_pos hbB]
          have hbB' := (hBmem b).1 hbB
          have hW := (ihB b hbB).1 i
          have hbi : i ≠ b := fun h ↦ by subst h; exact lt_irrefl _ hlab
          rw [if_neg hbi] at hW
          rw [hW]
          have hcard : B.filter (fun c ↦ l b < l c) =
              ({c | ε c = ε i ∧ l b < l c ∧ l c < l i} : Finset n) := by
            ext c
            rw [Finset.mem_filter, hBmem, Finset.mem_filter, hεi]
            simp only [Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨h1, -, h3⟩, h4⟩; exact ⟨h1, h4, h3⟩
            · rintro ⟨h1, h4, h3⟩; exact ⟨⟨h1, by omega, h3⟩, h4⟩
          have hrest : B.filter (fun c ↦ ¬ l b < l c) = insert b (pieriBelow l j b) := by
            ext c
            simp only [Finset.mem_filter, hBmem, Finset.mem_insert, mem_pieriBelow]
            constructor
            · rintro ⟨⟨h1, h2, h3⟩, h4⟩
              by_cases hcb : c = b
              · exact .inl hcb
              · exact .inr ⟨h1, h2, lt_of_le_of_ne (not_lt.1 h4) (fun h ↦ hcb (hl h))⟩
            · rintro (rfl | ⟨h1, h2, h3⟩)
              · exact ⟨hbB', lt_irrefl _⟩
              · exact ⟨⟨h1, h2, by omega⟩, by omega⟩
          have hbnot : b ∉ pieriBelow l j b := fun h ↦ by rw [mem_pieriBelow] at h; omega
          have hsplit : ∑ c ∈ B, σ.E c b (ξ c) =
              (-(((#{c | ε c = ε i ∧ l b < l c ∧ l c < l i} : ℕ) : ℤ) : ℂ) + ((μ b : ℂ) - 1) -
                (pieriDen l μ j b : ℂ)) • ξ b := by
            rw [← Finset.sum_filter_add_sum_filter_not B (fun c ↦ l b < l c), hrest,
              Finset.sum_insert hbnot, hD2 b hbB'.1 hbB'.2.1, (ihB b hbB).1 b, if_pos rfl]
            rw [Finset.sum_congr rfl (g := fun _ ↦ -ξ b) (fun c hc ↦ by
              rw [Finset.mem_filter] at hc
              rw [(ihB c hc.1).2 c b (((hBmem c).1 hc.1).1.trans hεb.symm) hc.2, if_pos rfl]),
              Finset.sum_const, hcard]
            simp only [Int.cast_natCast, add_smul, sub_smul, neg_smul, one_smul]
            rw [← Nat.cast_smul_eq_nsmul ℂ, smul_neg]
            abel
          rw [hsplit, card_between hl hab.symm hlab]
          simp only [hd_def, pieriDen]
          push_cast
          module
        · rw [if_neg hbB]
          have hnot : ¬ l j ≤ l b := fun h ↦ hbB ((hBmem b).2 ⟨hεb, h, hlab⟩)
          have hb0 : ξ b = 0 := hS0 b (fun h ↦ hnot h.2)
          have h0 : ∑ c ∈ B, σ.E c b (ξ c) = 0 := Finset.sum_eq_zero fun c hc ↦ by
            have hc' := (hBmem c).1 hc
            rw [(ihB c hc).2 c b (hc'.1.trans hεb.symm) (by omega), if_pos rfl, hb0, neg_zero]
          rw [h0, hb0]; simp
      · simp only [if_neg hia, neg_zero, smul_zero, sub_zero]
        by_cases haB : a ∈ B
        · have haB' := (hBmem a).1 haB
          by_cases hbB : b ∈ B
          · simp [haB, hbB]
          · have hnot : ¬ l j ≤ l b := fun h ↦ hbB ((hBmem b).2 ⟨hab.symm.trans haB'.1, h, by omega⟩)
            have hb0 : ξ b = 0 := hS0 b (fun h ↦ hnot h.2)
            simp [haB, hbB, hb0]
        · by_cases hbB : b ∈ B
          · have hbB' := (hBmem b).1 hbB
            have hεa : ε a = ε i := (hab.trans hbB'.1).trans hεi.symm
            have hla : l i < l a := by
              have h1 : ¬ l a < l i := fun h ↦ haB ((hBmem a).2 ⟨hεa.trans hεi, by omega, h⟩)
              exact lt_of_le_of_ne (not_lt.1 h1) (fun h ↦ hia (hl h))
            have hba : b ≠ a := fun h ↦ by subst h; exact lt_irrefl _ hlab
            have hX : σ.E a i (ξ b) = 0 := by
              rw [(ihB b hbB).2 a i hεa hla, if_neg hba, neg_zero]
            simp [haB, hbB, hX]
          · simp [haB, hbB]
  refine ⟨fun a ↦ funext fun i ↦ ?_, fun a b hab hlt ↦ funext fun i ↦ ?_⟩
  · rw [stdTensor_E_apply, Pi.smul_apply]
    by_cases hS : ε i = ε j ∧ l j ≤ l i
    · rw [(key _ i rfl hS.1 hS.2).1 a]
      by_cases hia : i = a
      · subst hia; simp only [if_true]; module
      · simp [hia, Ne.symm hia]
    · rw [hS0 i hS]
      by_cases hia : i = a
      · subst hia; simp [hS0 i hS]
      · simp [hia]
  · rw [stdTensor_E_apply, Pi.zero_apply]
    by_cases hS : ε i = ε j ∧ l j ≤ l i
    · rw [(key _ i rfl hS.1 hS.2).2 a b hab hlt]; simp
    · rw [hS0 i hS, map_zero, add_zero]
      split_ifs with hia
      · subst hia
        exact hS0 b (fun h ↦ hS ⟨hab.trans h.1, by omega⟩)
      · rfl

end PV

/-! ### Block C: Lemma KP with equality -/

section KP

variable {σ : GlModule n M} {l : HCParam ε} {μ : n → ℤ}

lemma pieriVec_mem (hl : Function.Injective l) (hμ : IsKDominant ε (-l) μ) (j : n)
    (u : hiSpace σ l (μ - Pi.single j 1)) : pieriVec σ l μ j u ∈ hiSpace (stdTensor σ) l μ :=
  isKHighest_pieriVec hl (fun _ hε hlt ↦ (pieriDen_pos hl hμ hε hlt).ne') u.2

variable (σ) in
/-- `Φ : ⊕_j U[(μ - e_j)-hi] → (V ⊗ U)[μ-hi]`, `u ↦ ∑_j ξ^{(j)}(u_j)`. -/
def pieriSum (hl : Function.Injective l) (hμ : IsKDominant ε (-l) μ) :
    (∀ j, hiSpace σ l (μ - Pi.single j 1)) →ₗ[ℂ] hiSpace (stdTensor σ) l μ where
  toFun u := ⟨∑ j, pieriVec σ l μ j (u j),
    Submodule.sum_mem _ fun j _ ↦ pieriVec_mem hl hμ j (u j)⟩
  map_add' u v := by ext1; simp [Finset.sum_add_distrib]
  map_smul' c u := by ext1; simp [Finset.smul_sum]

lemma pieriSum_apply (hl : Function.Injective l) (hμ : IsKDominant ε (-l) μ)
    (u : ∀ j, hiSpace σ l (μ - Pi.single j 1)) :
    (pieriSum σ hl hμ u : n → M) = ∑ j, pieriVec σ l μ j (u j) := rfl

open Classical in
lemma pieriSum_injective (hl : Function.Injective l) (hμ : IsKDominant ε (-l) μ) :
    Function.Injective (pieriSum σ hl hμ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  by_contra hne
  have hS : (univ.filter fun j ↦ u j ≠ 0).Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
    exact ⟨j, by simpa using hj⟩
  obtain ⟨j, hj, hmin⟩ := (univ.filter fun j ↦ u j ≠ 0).exists_min_image l hS
  rw [Finset.mem_filter] at hj
  have h0 := congrFun (congrArg Subtype.val hu) j
  rw [pieriSum_apply, Finset.sum_apply, Finset.sum_eq_single j] at h0
  · rw [pieriVec_self] at h0
    exact hj.2 (Subtype.ext (by simpa using h0))
  · intro j' _ hj'
    by_cases hz : u j' = 0
    · rw [hz]; simp
    · apply pieriVec_eq_zero
      rintro ⟨-, hle⟩
      have := hmin j' (by simp [hz])
      exact hj' (hl (le_antisymm hle this))
  · simp

variable [hfin : ∀ j, Module.Finite ℂ (hiSpace σ l (μ - Pi.single j 1))]

include hfin in
lemma finite_hiSpace_stdTensor (hl : Function.Injective l) :
    Module.Finite ℂ (hiSpace (stdTensor σ) l μ) := by
  rw [← Module.rank_lt_aleph0_iff]
  refine (rank_hiSpace_stdTensor_le hl μ).trans_lt ?_
  simp_rw [← Module.finrank_eq_rank]
  rw [← Nat.cast_sum]
  exact Cardinal.natCast_lt_aleph0

include hfin in
/-- **Lemma KP, equality**: `finrank (V ⊗ U)[μ-hi] = ∑_j finrank U[(μ - e_j)-hi]`. -/
theorem finrank_hiSpace_stdTensor (hl : Function.Injective l) (hμ : IsKDominant ε (-l) μ) :
    finrank ℂ (hiSpace (stdTensor σ) l μ) = ∑ j, finrank ℂ (hiSpace σ l (μ - Pi.single j 1)) := by
  haveI := finite_hiSpace_stdTensor (σ := σ) (μ := μ) hl
  apply le_antisymm
  · have h := rank_hiSpace_stdTensor_le (σ := σ) hl μ
    simp_rw [← Module.finrank_eq_rank] at h
    rw [← Nat.cast_sum] at h
    exact_mod_cast h
  · have := LinearMap.finrank_le_finrank_of_injective (pieriSum_injective (σ := σ) hl hμ)
    rwa [Module.finrank_pi_fintype] at this

variable (σ) in
/-- `Φ` as a linear equivalence. -/
def pieriEquiv (hl : Function.Injective l) (hμ : IsKDominant ε (-l) μ) :
    (∀ j, hiSpace σ l (μ - Pi.single j 1)) ≃ₗ[ℂ] hiSpace (stdTensor σ) l μ :=
  haveI := finite_hiSpace_stdTensor (σ := σ) (μ := μ) hl
  LinearMap.linearEquivOfInjective (pieriSum σ hl hμ) (pieriSum_injective hl hμ)
    (by rw [Module.finrank_pi_fintype, finrank_hiSpace_stdTensor hl hμ])

lemma pieriEquiv_apply (hl : Function.Injective l) (hμ : IsKDominant ε (-l) μ)
    (u : ∀ j, hiSpace σ l (μ - Pi.single j 1)) :
    (pieriEquiv σ hl hμ u : n → M) = ∑ j, pieriVec σ l μ j (u j) := rfl

end KP

section KPUnitary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {τ : GlModule n H}
  {l : HCParam ε} {μ : n → ℤ}

end KPUnitary

end New.KZ
