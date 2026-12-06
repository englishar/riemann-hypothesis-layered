module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.RingTheory.SimpleRing.Principal
public import Strip.Lib.DiscreteSeries.Rigidity.RepresentationsAndCasimirs

set_option autoImplicit false

/-!
# `V ⊗ U` and K-Pieri, the upper bound

* `New.KZ.stdTensor σ`: the tensor product `V ⊗ U` of the standard representation `V = ℂⁿ` with a
  `gl n`-module `σ` on `U`, realised on `n → U`: `(X ξ)_i = ∑_j X_ij ξ_j + σ(X) ξ_i`.
* `New.KZ.hiSpace σ l ν`: the `K`-highest vectors of weight `ν`.
* **K-Pieri, upper bound** (`New.KZ.rank_hiSpace_stdTensor_le`):
  `rank (V ⊗ U)[μ-hi] ≤ ∑_j rank U[(μ - e_j)-hi]`, by the filtration: order the indices by `l`; on the highest vectors whose components below `j` vanish,
  the component at `j` is `K`-highest of weight `μ - e_j`, with kernel the next step.

The reverse inequality (classical Pieri for `U(p) × U(q)`) is not proved here.
-/

@[expose] public section

noncomputable section

namespace New.KZ

open Finset Module

variable {n : Type} [Fintype n] [DecidableEq n] {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The action of `X` on `V ⊗ U = n → U`. -/
def tensorAct (σ : GlModule n M) (X : Matrix n n ℂ) : Module.End ℂ (n → M) where
  toFun ξ i := ∑ j, X i j • ξ j + σ X (ξ i)
  map_add' ξ η := by
    funext i; simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, map_add]; abel
  map_smul' c ξ := by
    funext i; simp only [Pi.smul_apply, RingHom.id_apply, smul_add, Finset.smul_sum, map_smul]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _

lemma tensorAct_apply (σ : GlModule n M) (X : Matrix n n ℂ) (ξ : n → M) (i : n) :
    tensorAct σ X ξ i = ∑ j, X i j • ξ j + σ X (ξ i) := rfl

/-- `V ⊗ U` with the tensor action. -/
def stdTensor (σ : GlModule n M) : GlModule n (n → M) where
  ρ :=
    { toFun := tensorAct σ
      map_add' X Y := by
        refine LinearMap.ext fun ξ ↦ funext fun i ↦ ?_
        simp [tensorAct_apply, add_smul, Finset.sum_add_distrib, map_add]; abel
      map_smul' c X := by
        refine LinearMap.ext fun ξ ↦ funext fun i ↦ ?_
        simp [tensorAct_apply, smul_smul, Finset.smul_sum, map_smul] }
  map_bracket X Y := by
    refine LinearMap.ext fun ξ ↦ funext fun i ↦ ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply, LinearMap.sub_apply,
      Pi.sub_apply, tensorAct_apply, σ.map_bracket, Matrix.sub_apply, Matrix.mul_apply, sub_smul,
      Finset.sum_smul, Finset.sum_sub_distrib, map_add, map_sum, map_smul, smul_add,
      Finset.smul_sum, smul_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun x y ↦ (X i y * Y y x) • ξ x),
      Finset.sum_comm (f := fun x y ↦ (Y i y * X y x) • ξ x)]
    abel

variable {ε : n → ℤˣ}

/-- All `K`-highest vectors of weight `ν` of a `gl n`-module. -/
def hiSpace (σ : GlModule n M) (l : HCParam ε) (ν : n → ℤ) : Submodule ℂ M where
  carrier := {v | l.IsKHighest σ ν v}
  add_mem' {v w} hv hw := ⟨fun a ↦ by rw [map_add, hv.1 a, hw.1 a, smul_add],
    fun a b hab hlt ↦ by rw [map_add, hv.2 a b hab hlt, hw.2 a b hab hlt, add_zero]⟩
  zero_mem' := ⟨fun a ↦ by simp, fun a b _ _ ↦ by simp⟩
  smul_mem' c v hv := ⟨fun a ↦ by rw [map_smul, hv.1 a, smul_comm],
    fun a b hab hlt ↦ by rw [map_smul, hv.2 a b hab hlt, smul_zero]⟩

lemma mem_hiSpace {σ : GlModule n M} {l : HCParam ε} {ν : n → ℤ} {v : M} :
    v ∈ hiSpace σ l ν ↔ l.IsKHighest σ ν v := Iff.rfl

lemma stdTensor_E_apply (σ : GlModule n M) (a b : n) (ξ : n → M) (i : n) :
    (stdTensor σ).E a b ξ i = (if i = a then ξ b else 0) + σ.E a b (ξ i) := by
  change tensorAct σ _ ξ i = _
  rw [tensorAct_apply]
  congr 1
  rw [Finset.sum_eq_single b]
  · by_cases h : i = a
    · subst h; simp [Matrix.single_apply]
    · simp [Matrix.single_apply, h, Ne.symm h]
  · intro j _ hj; simp [Matrix.single_apply, Ne.symm hj]
  · simp

variable {σ : GlModule n M} {l : HCParam ε}

/-- On a highest vector whose components below `j` vanish, the component at `j` is highest of
weight `μ - e_j`. -/
lemma component_isKHighest {μ : n → ℤ} {ξ : n → M} (hξ : l.IsKHighest (stdTensor σ) μ ξ) {j : n}
    (hlow : ∀ i, l i < l j → ξ i = 0) : l.IsKHighest σ (μ - Pi.single j 1) (ξ j) := by
  refine ⟨fun a ↦ ?_, fun a b hab hlt ↦ ?_⟩
  · have := congrFun (hξ.1 a) j
    rw [stdTensor_E_apply] at this
    simp only [Pi.smul_apply] at this
    by_cases hja : j = a
    · subst hja
      simp only [ite_true] at this
      simp only [Pi.sub_apply, Pi.single_eq_same]
      push_cast
      rw [sub_smul, one_smul, ← this]
      abel
    · simp only [hja, ite_false, zero_add] at this
      simp [Pi.sub_apply, Pi.single_apply, Ne.symm hja, this]
  · have := congrFun (hξ.2 a b hab hlt) j
    rw [stdTensor_E_apply] at this
    simp only [Pi.zero_apply] at this
    by_cases hja : j = a
    · subst hja
      simpa [hlow b hlt] using this
    · simpa [hja] using this

/-- The step `F(T)`: highest vectors of weight `μ` supported on `T`. -/
def stepSpace (σ : GlModule n M) (l : HCParam ε) (μ : n → ℤ) (T : Finset n) :
    Submodule ℂ (n → M) where
  carrier := {ξ | l.IsKHighest (stdTensor σ) μ ξ ∧ ∀ i ∉ T, ξ i = 0}
  add_mem' {v w} hv hw := ⟨(hiSpace (stdTensor σ) l μ).add_mem hv.1 hw.1,
    fun i hi ↦ by simp [hv.2 i hi, hw.2 i hi]⟩
  zero_mem' := ⟨(hiSpace (stdTensor σ) l μ).zero_mem, fun _ _ ↦ rfl⟩
  smul_mem' c v hv := ⟨(hiSpace (stdTensor σ) l μ).smul_mem c hv.1,
    fun i hi ↦ by simp [hv.2 i hi]⟩

theorem rank_stepSpace_le (hl : Function.Injective l) (μ : n → ℤ) (T : Finset n) :
    Module.rank ℂ (stepSpace σ l μ T) ≤
      ∑ j ∈ T, Module.rank ℂ (hiSpace σ l (μ - Pi.single j 1)) := by
  induction T using Finset.strongInduction with
  | H T ih =>
    rcases T.eq_empty_or_nonempty with rfl | hT
    · have : stepSpace σ l μ ∅ = ⊥ := by
        ext ξ
        simp only [Submodule.mem_bot]
        constructor
        · rintro ⟨-, h⟩; funext i; exact h i (Finset.notMem_empty i)
        · rintro rfl; exact (stepSpace σ l μ ∅).zero_mem
      rw [this, rank_bot]; simp
    obtain ⟨j, hjT, hjmin⟩ := T.exists_min_image l hT
    have hlow : ∀ ξ ∈ stepSpace σ l μ T, ∀ i, l i < l j → ξ i = 0 := by
      intro ξ hξ i hi
      by_contra hne
      have hiT : i ∈ T := by
        by_contra hiT; exact hne (hξ.2 i hiT)
      exact absurd (hjmin i hiT) (not_le.2 hi)
    let f : stepSpace σ l μ T →ₗ[ℂ] hiSpace σ l (μ - Pi.single j 1) :=
      { toFun ξ := ⟨ξ.val j, component_isKHighest ξ.property.1 (hlow ξ ξ.property)⟩
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    have hker : (LinearMap.ker f).map (stepSpace σ l μ T).subtype = stepSpace σ l μ (T.erase j) := by
      ext ξ
      simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.subtype_apply]
      constructor
      · rintro ⟨⟨η, hη⟩, hfη, rfl⟩
        have hj : η j = 0 := congrArg Subtype.val hfη
        refine ⟨hη.1, fun i hi ↦ ?_⟩
        by_cases hij : i = j
        · subst hij; exact hj
        · exact hη.2 i (by simpa [hij] using hi)
      · intro hξ
        refine ⟨⟨ξ, hξ.1, fun i hi ↦ hξ.2 i (by simp [hi])⟩, ?_, rfl⟩
        exact Subtype.ext (hξ.2 j (by simp))
    have hrk := LinearMap.rank_range_add_rank_ker f
    have h1 : Module.rank ℂ (LinearMap.range f) ≤ Module.rank ℂ (hiSpace σ l (μ - Pi.single j 1)) :=
      Submodule.rank_le _
    have h2 : Module.rank ℂ (LinearMap.ker f) = Module.rank ℂ (stepSpace σ l μ (T.erase j)) := by
      rw [← hker]
      exact (LinearEquiv.rank_eq (Submodule.equivMapOfInjective _ Subtype.val_injective _))
    have h3 := ih (T.erase j) (Finset.erase_ssubset hjT)
    rw [← hrk, ← Finset.add_sum_erase T _ hjT, h2]
    exact add_le_add h1 h3

/-- **K-Pieri, upper bound**: `rank (V ⊗ U)[μ-hi] ≤ ∑_j rank U[(μ - e_j)-hi]`. -/
theorem rank_hiSpace_stdTensor_le (hl : Function.Injective l) (μ : n → ℤ) :
    Module.rank ℂ (hiSpace (stdTensor σ) l μ) ≤
      ∑ j, Module.rank ℂ (hiSpace σ l (μ - Pi.single j 1)) := by
  have : hiSpace (stdTensor σ) l μ = stepSpace σ l μ univ := by
    ext ξ; exact ⟨fun h ↦ ⟨h, fun i hi ↦ absurd (mem_univ i) hi⟩, fun h ↦ h.1⟩
  rw [this]
  exact rank_stepSpace_le hl μ univ

/-! ### Highest vectors of non-dominant weight vanish in unitary modules -/

section Unitary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {τ : GlModule n H}

open scoped InnerProductSpace in
/-- In a module with a `𝔲(ε)`-invariant inner product, a `K`-highest vector of non-dominant weight
is `0` (`‖E_ji x‖² = (ν_i - ν_j) ‖x‖²` for the compact raising `E_ij`). -/
theorem IsKHighest.eq_zero_of_not_isKDominant (hτ : IsUnitaryCasimirGe l τ) {ν : n → ℤ} {x : H}
    (hx : l.IsKHighest τ ν x) (hν : ¬ IsKDominant ε (-l) ν) : x = 0 := by
  simp only [IsKDominant, not_forall, Pi.neg_apply, neg_lt_neg_iff, not_le] at hν
  obtain ⟨i, j, hij, hlt, hνij⟩ := hν
  have hkill : τ.E i j x = 0 := hx.2 i j hij hlt
  have hcomm := GlModule.E_apply_E_apply (ρ := τ) i j j i x
  simp only [hkill, map_zero, zero_add, ite_true] at hcomm
  rw [hx.1 i, hx.1 j] at hcomm
  have hsign : ((ε j * ε i : ℤˣ) : ℤ) = 1 := by rw [hij]; simp
  have hnorm : ⟪τ.E j i x, τ.E j i x⟫_ℂ = ((ν i : ℂ) - ν j) * ⟪x, x⟫_ℂ := by
    rw [hτ.inner_E_left, hsign, hcomm, inner_sub_right, inner_smul_right, inner_smul_right]
    push_cast; ring
  have h1 : 0 ≤ (⟪τ.E j i x, τ.E j i x⟫_ℂ).re := inner_self_nonneg (𝕜 := ℂ)
  rw [hnorm] at h1
  have h2 : (((ν i : ℂ) - ν j) * ⟪x, x⟫_ℂ).re = ((ν i : ℝ) - ν j) * ‖x‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; simp only [Complex.mul_re]; simp; left; norm_cast
  rw [h2] at h1
  have h3 : ((ν i : ℝ) - ν j) < 0 := by have : ν i < ν j := hνij; exact_mod_cast sub_neg.2 this
  have : ‖x‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖x‖]
  exact norm_eq_zero.1 (by nlinarith [norm_nonneg x])

lemma hiSpace_eq_bot_of_not_isKDominant (hτ : IsUnitaryCasimirGe l τ) {ν : n → ℤ}
    (hν : ¬ IsKDominant ε (-l) ν) : hiSpace τ l ν = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hx ↦ IsKHighest.eq_zero_of_not_isKDominant hτ hx hν

end Unitary

end New.KZ
