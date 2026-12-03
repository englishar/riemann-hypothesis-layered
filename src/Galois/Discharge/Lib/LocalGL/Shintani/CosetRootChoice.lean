module

public import Strip.Lib.General.Groups.CharacterTheory
import Strip.Lib.General.Descent.TameActions
public import TauCeti.GroupTheory.SemidirectProduct
public import Strip.Lib.LocalGL.Shintani.CosetRootChoice

/-! # `Strip.Lib.LocalGL.Shintani.CosetRootChoice`: `Galois.Discharge` part

The `Galois.Discharge`-layer declarations of `Strip.Lib.LocalGL.Shintani.CosetRootChoice`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.LocalGL.Shintani.CosetRootChoice` for the overview. -/

@[expose] public section

namespace New

section CosetRoots

open Finset Function Subgroup ComplexConjugate SemidirectProduct AddMonoidAlgebra
  ZMod

attribute [local instance low] Fintype.ofFinite

variable {E E' Γ G G' : Type*} [Group E] [Group E'] [Group Γ] [Group G] [Group G'] [Finite E]
  [Finite E'] [Finite G] [Finite G'] (π : E →* Γ) (σ : Γ)

attribute [local grind] New.IsRootChoice

variable {π σ} {j : G →* E} {r : G → E} {ρ : E' →* E} {h : E' → ℂ} {g : E → ℂ} {α : Γ →* MulAut G}
  {Y : G → ℂ}

/-! ### Semidirect products: existence of roots, extension of characters -/

open scoped Classical in
/-- On a semidirect product `G ⋊ Γ`, take the function equal to `u` on `G` and to `w` off `G`. Its
mean is the mean of `w` plus the difference of the means of `u` and `w` over `G`, divided by
`|Γ|`. -/
@[simp]
lemma finMean_ite [Finite Γ] (u w : G ⋊[α] Γ → ℂ) :
    finMean (fun x : G ⋊[α] Γ ↦ if x.right = 1 then u x else w x) =
      finMean w +
        (finMean (fun g : G ↦ u (inl g)) - finMean (fun g : G ↦ w (inl g))) / Nat.card Γ := by
  -- The difference of the two sums is carried by the copy of G, and |G ⋊ Γ| = |G| |Γ|. The mean
  -- over `G ⋊ Γ` is moved to `G × Γ` (`↓`) before `finMean` is unfolded.
  simp [↓finMean_equiv equivProd.symm, finMean, ite_sub, ← sub_eq_iff_eq_add', ← sum_sub_distrib,
    field, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  rfl

open scoped Classical in
/-- Let `G` and `Γ` be finite groups with an action `α : Γ →* MulAut G`, let `Y : G → ℂ` be an
irreducible character of `G` (`IsIrreducibleChar Y`, hence a character `IsChar Y`), and let
`χ : G ⋊[α] Γ → ℂ` be a character of the semidirect product (`IsChar χ`). Let `I : G ⋊[α] Γ → ℂ` be
the function equal to `Y x.left` when `x.right = 1` and `0` otherwise. If `classInner χ I ≠ 0` and
`y : G` satisfies `χ 1 * classInner χ (fun x ↦ I (x * inl y)) = classInner χ I * χ (inl y)`, then
`χ (inl y) = χ 1 / Y 1 * Y y`. -/
private lemma apply_inl_eq_div_mul_of_convolution [Finite Γ] (hY : IsIrreducibleChar Y)
    (hY_char : IsChar Y) {χ : G ⋊[α] Γ → ℂ} (hχ : IsChar χ)
    (h_ne : classInner χ (fun x : G ⋊[α] Γ ↦ if x.right = 1 then Y x.left else 0) ≠ 0) {y : G}
    (h_conv :
      χ 1 * classInner χ
          (fun x : G ⋊[α] Γ ↦ if (x * inl y).right = 1 then Y (x * inl y).left else 0) =
        classInner χ (fun x : G ⋊[α] Γ ↦ if x.right = 1 then Y x.left else 0) * χ (inl y)) :
    χ (inl y) = χ 1 / Y 1 * Y y := by
  -- `IsIrreducibleChar.mul_classInner_translate` for χ|G at y⁻¹, translated by y and conjugated
  have h_convY : conj (Y 1 * finMean fun t ↦ conj (Y (t * y)) * χ (inl (t * y * y⁻¹))) =
      conj (classInner Y (χ ∘ inl) * Y y⁻¹) := by
    rw [← hY.mul_classInner_translate (hχ.comp inl).isClassFunction]
    congr 2
    exact (finMean_equiv (.mulRight y) (by simp)).symm
  have h_conv_g : χ 1 * (finMean fun t : G ↦ conj (χ (inl t)) * Y (t * y)) =
      (finMean fun t : G ↦ conj (χ (inl t)) * Y t) * χ (inl y) := by
    simpa [← finMean_conj, ← hY_char.apply_inv, field, classInner] using h_conv
  have h_convY_g : Y 1 * (finMean fun t : G ↦ conj (χ (inl t)) * Y (t * y)) =
      (finMean fun t : G ↦ conj (χ (inl t)) * Y t) * Y y := by
    simp only [mul_comm (conj (χ _))]
    simpa [← finMean_conj, ← hY_char.apply_inv, classInner] using h_convY
  have h_pair_ne : (finMean fun t : G ↦ conj (χ (inl t)) * Y t) ≠ 0 := by
    simpa [← finMean_conj, ← hY_char.apply_inv, field, classInner] using h_ne
  have hY_one_ne : Y 1 ≠ 0 := fun h_zero ↦ by
    simpa [h_zero] using hY.re_apply_one_pos
  -- the two identities share the left mean: eliminate it and cancel the pairing
  field_simp
  refine mul_left_cancel₀ h_pair_ne ?_
  linear_combination χ 1 * h_convY_g - Y 1 * h_conv_g

open scoped Classical in
/-- Let Y be a Γ-invariant irreducible character of G, Φ a virtual character of G⋊Γ with
|Γ|⟨Φ,Φ⟩ = ⟨Φ|G,Φ|G⟩+|Γ|−1 and ⟨Y,Φ|G⟩ = 1+|Γ|m, m ∈ ℤ. Then the function equal to Y on G
and Φ off G is an irreducible character of G⋊Γ. -/
lemma IsIrreducibleChar.extend_semidirect [Finite Γ] (hY : IsIrreducibleChar Y)
    (h_stable : ∀ (σ : Γ) (g : G), Y (α σ g) = Y g)
    {Φ : G ⋊[α] Γ → ℂ} (hΦ : Φ ∈ virtualChars ℤ (G ⋊[α] Γ))
    (h_self : Nat.card Γ * classInner Φ Φ = classInner (Φ ∘ inl) (Φ ∘ inl) + (Nat.card Γ - 1))
    (m : ℤ) (h_pair : classInner Y (Φ ∘ inl) = 1 + Nat.card Γ * m) :
    IsIrreducibleChar fun x : G ⋊[α] Γ ↦ if x.right = 1 then Y x.left else Φ x := by
  -- Apply `IsClassFunction.isIrreducibleChar_of_classInner_eq_intCast` to the function
  -- f of the statement, with the test function I equal to Y on G and to 0 off G. It asks that f and
  -- I be class functions, ⟨I, f⟩ ≠ 0, ⟨f, f⟩ = 1, 0 ≤ re f(1), and ⟨χ, f⟩ ∈ ℤ for every character χ
  -- with ⟨χ, I⟩ ≠ 0 and χ(1) ⟨χ, I(· y)⟩ = ⟨χ, I⟩ χ(y). Means over G ⋊ Γ are split by the simp
  -- lemma `finMean_ite`.
  have hY_char := hY.isChar
  have hY_norm := hY.classInner_self
  have hf_class : IsClassFunction fun x : G ⋊[α] Γ ↦ if x.right = 1 then Y x.left else Φ x := by
    simp +contextual [hY_char.isClassFunction, isClassFunction_of_mem_virtualChars hΦ, h_stable]
  have hI_class : IsClassFunction fun x : G ⋊[α] Γ ↦ if x.right = 1 then Y x.left else 0 := by
    simp +contextual [hY_char.isClassFunction, h_stable]
  have h_card_ne : (Nat.card Γ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  refine hf_class.isIrreducibleChar_of_classInner_eq_intCast hI_class ?_ ?_ ?_
    fun χ hχ h_ne h_conv ↦ ?_
  · -- the pairing with I is ⟨Y, Y⟩ / |Γ|
    have h_inner :
        classInner (fun x : G ⋊[α] Γ ↦ if x.right = 1 then Y x.left else 0)
            (fun x : G ⋊[α] Γ ↦ if x.right = 1 then Y x.left else Φ x) =
          classInner Y Y / Nat.card Γ := by
      simp only [classInner]
      have h_fun :
          (fun x : G ⋊[α] Γ ↦
              conj (if x.right = 1 then Y x.left else 0) *
                if x.right = 1 then Y x.left else Φ x) =
            fun x : G ⋊[α] Γ ↦ if x.right = 1 then conj (Y x.left) * Y x.left else 0 := by
        ext x
        split_ifs <;> simp
      rw [h_fun, finMean_ite]
      simp [finMean_eq]
    rw [h_inner, hY_norm]
    exact div_ne_zero one_ne_zero h_card_ne
  · -- norm one: by `finMean_ite`, ⟨f, f⟩ = ⟨Φ, Φ⟩ + (⟨Y, Y⟩ - ⟨Φ|G, Φ|G⟩) / |Γ|; then `h_self`
    have h_split : classInner (fun x : G ⋊[α] Γ ↦ if x.right = 1 then Y x.left else Φ x)
          (fun x : G ⋊[α] Γ ↦ if x.right = 1 then Y x.left else Φ x) =
        classInner Φ Φ + (classInner Y Y - classInner (Φ ∘ inl) (Φ ∘ inl)) / Nat.card Γ := by
      simp +contextual [classInner]
    rw [h_split, hY_norm]
    field_simp
    linear_combination h_self
  · simpa using hY.re_apply_one_pos.le
  -- χ meets I, so its restriction to G is a multiple of Y (`apply_inl_eq_div_mul_of_convolution`)
  have h_res (g : G) : χ (inl g) = χ 1 / Y 1 * Y g :=
    apply_inl_eq_div_mul_of_convolution hY hY_char hχ h_ne (h_conv (inl g))
  -- with N = ⟨χ|G, Y⟩ and M = ⟨χ, Φ⟩, the pairing is M + N (1 - ⟨Y, Φ|G⟩) / |Γ| = M - N m
  obtain ⟨N, hN⟩ : ∃ N : ℤ, classInner (χ ∘ inl) Y = algebraMap ℤ ℂ N :=
    (hχ.comp inl).exists_classInner_eq hY_char.mem_virtualChars
  obtain ⟨M, hM⟩ : ∃ M : ℤ, classInner χ Φ = algebraMap ℤ ℂ M := hχ.exists_classInner_eq hΦ
  refine ⟨M - N * m, ?_⟩
  -- by `finMean_ite`, ⟨χ, f⟩ = ⟨χ, Φ⟩ + (⟨χ|G, Y⟩ - ⟨χ|G, Φ|G⟩) / |Γ|
  have h_split : classInner χ (fun x : G ⋊[α] Γ ↦ if x.right = 1 then Y x.left else Φ x) =
      classInner χ Φ + (classInner (χ ∘ inl) Y - classInner (χ ∘ inl) (Φ ∘ inl)) / Nat.card Γ := by
    simp +contextual [classInner]
  -- on `G`, `χ` is `χ 1 / Y 1` times `Y`, so pairings with `χ|G` are `conj (χ 1 / Y 1)` times those
  -- with `Y`
  have h_scale (ψ : G → ℂ) : classInner (χ ∘ inl) ψ = conj (χ 1 / Y 1) * classInner Y ψ := by
    simp only [classInner, comp_apply, h_res, map_mul, mul_assoc, finMean_const_mul]
  have hN_eq : conj (χ 1 / Y 1) = N := by simpa [h_scale, hY_norm] using hN
  rw [h_split, hM, h_scale, h_scale, hY_norm, h_pair, hN_eq, eq_intCast]
  field_simp
  push_cast
  ring

end CosetRoots

end New
