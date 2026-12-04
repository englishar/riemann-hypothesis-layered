module

public import Mathlib.Analysis.Complex.Circle
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Topology.Algebra.Star.Unitary
public import Strip.Lib.ClassField.Places.Ideles
import Strip.Lib.Adelic.Adeles.StrongApproximation
import Strip.Lib.General.Algebra.AbsIntegrallyClosed
import Strip.Lib.General.Groups.ProfiniteCharacters
import Strip.Lib.General.Descent.UnitaryGroups
public import Strip.Lib.ClassField.HeckeCharacter.Basic

/-! # `Strip.Lib.ClassField.HeckeCharacter.Basic`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.ClassField.HeckeCharacter.Basic`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.ClassField.HeckeCharacter.Basic` for the overview. -/

@[expose] public section

noncomputable section

section CharacterExistence

open NumberField Units QuotientGroup Unitary Subgroup Circle CStarRing Function

namespace New

variable {E : Type*} [Field E] [CMType E] {ψ ψ' : ∀ w : FinPlace E, MulChar (ResField w) ℂ}
  (u : unitary (𝔸 E)) {S : Finset (FinPlace E)} {μ ν : AutChar E} {e e' : InfinitePlace E → ℤ}

namespace AutChar

/-! ### Existence and finiteness -/

/-- For a finite set S of finite places, the group of pairs (μ, ψ): μ a character of U(1)(𝔸) of
weight 0 with tame part ψ, and ψ trivial outside S. -/
noncomputable def tameChars (S : Finset (FinPlace E)) :
    Subgroup (AutChar E × ∀ w : FinPlace E, MulChar (ResField w) ℂ) :=
  ofDiv {μ : AutChar E × ((w : FinPlace E) → MulChar (ResField w) ℂ) |
    HasWeight μ.1 0 μ.2 ∧ ∀ w ∉ S, μ.2 w = 1} ⟨1, HasWeight.one, by simp⟩
    fun _ ⟨hμ, _⟩ _ ⟨hν, _⟩ ↦ ⟨(hμ.mul hν.inv :), by simp_all⟩

/-- Let `χ` be a complex character of the class group `U(1)(𝔸) / (rationalU1 ⊔ integralU1 S)` of
level `S`. Its pullback to `U(1)(𝔸)` is a continuous unitary character of weight 0 whose tame part
is trivial outside `S`. That is, some pair `(μ, ψ)` in `New.AutChar.tameChars S` has `μ u = χ ↑u`
for all `u`, where `↑u` is the class of `u`. -/
lemma exists_mem_tameChars (χ : unitary (𝔸 E) ⧸ (rationalU1 ⊔ integralU1 S) →* ℂ) :
    -- `μ.val.fst` is the character of the pair `μ`, and `↑u` is the class of `u`
    ∃ μ : tameChars S, ∀ u : unitary (𝔸 E),
      ((μ.val.fst : unitary (𝔸 E) →ₜ* Circle) u : ℂ) = χ ↑u := by
  classical
  -- χ kills the integral points that are 1 modulo `S`, so on integral points it comes from a
  -- character θ of the product of the residue unit groups at `S`, that is, from a family φ.
  obtain ⟨θ, -, hθ⟩ :
      ∃ θ : (∀ w : S, (ResField (w : FinPlace E))ˣ) →* ℂˣ,
        ⊥ ≤ θ.ker ∧
        ∀ u : integralU1 (∅ : Finset (FinPlace E)),
          θ (fun w ↦ reduceU1 (w : FinPlace E) u) = χ.toHomUnits (u : unitary (𝔸 E)) := by
    refine exists_monoidHom_extend (.pi fun w : S ↦ reduceU1 (w : FinPlace E))
      ((χ.toHomUnits.comp (mk' _)).domRestrict _) ⊥ fun u hu ↦ ?_
    -- `u` reduces to 1 at every place of `S`, so it lies in `integralU1 S`, which χ kills.
    have h_mem : (u : unitary (𝔸 E)) ∈ integralU1 S := ⟨snd_mem_Ô_of_mem_integralU1 u.property,
      fun w hw ↦ congrArg Units.val (congrFun (Subgroup.mem_bot.1 hu) ⟨w, hw⟩)⟩
    exact ext (le_comap_mk' _ χ.ker (mem_sup_right h_mem))
  let e_pi := Pi.monoidHomMulEquiv (fun w : S ↦ (ResField (w : FinPlace E))ˣ) ℂˣ
  obtain ⟨φ, rfl⟩ := e_pi.symm.surjective θ
  -- The tame part is φ on `S` and trivial elsewhere.
  let ψ : ∀ w : FinPlace E, MulChar (ResField w) ℂ := updateFinset 1 S fun w ↦ .ofUnitHom (φ w)
  have hψ : ∀ w : FinPlace E, w ∉ S → ψ w = 1 := by simp +contextual [ψ, updateFinset]
  have h_rat : rationalU1 ≤ (χ.comp (mk' _)).ker := le_sup_left.trans (le_comap_mk' _ χ.ker)
  have h_formula : ∀ (u : unitary (𝔸 E)) (hu : (u : 𝔸 E).snd ∈ Ô E),
      χ.comp (mk' _) u = (∏ v : InfinitePlace E, (u : 𝔸 E).fst v ^ (0 : InfinitePlace E → ℤ) v) *
        ∏ᶠ w : FinPlace E, ψ w (reduceAt w ⟨(u : 𝔸 E).snd, hu⟩) := by
    intro u hu
    -- At `u`, χ is θ at the reductions of `u`, that is, the product of the `φ_w` over `S`.
    have hu_int : u ∈ integralU1 (∅ : Finset (FinPlace E)) := mem_integralU1_empty_of_snd_mem_Ô hu
    have h_χ_u : χ.comp (mk' _) u =
        (e_pi.symm φ (fun w ↦ reduceU1 (w : FinPlace E) ⟨u, hu_int⟩) : ℂ) :=
      (congrArg Units.val (hθ ⟨u, hu_int⟩)).symm
    rw [finprod_tame_eq_prod_reduceU1 u hψ, h_χ_u]
    simp [e_pi, ψ, updateFinset, ← S.prod_coe_sort, Pi.monoidHomMulEquiv]
  obtain ⟨μ, hμ, hμχ⟩ := exists_hasWeight (e := 0) _ h_rat hψ h_formula
  exact ⟨⟨(μ, ψ), hμ, hψ⟩, hμχ⟩

/-- Let `μ` be a character of `U(1)(𝔸)` of weight 0 whose tame part `ψ` is trivial outside a finite
set `S` of finite places. Then `μ` is the pullback of a character `χ` of the class group
`U(1)(𝔸) / (rationalU1 ⊔ integralU1 S)` of level `S`: `χ ↑u = μ u` for all `u`, where `↑u` is the
class of `u`. This is the converse of `New.AutChar.exists_mem_tameChars`. -/
lemma exists_classGroup_char_eq_of_hasWeight_zero {S : Finset (FinPlace E)}
    {ψ : ∀ w : FinPlace E, MulChar (ResField w) ℂ} {μ : AutChar E} (hμ : μ.HasWeight 0 ψ)
    (hS : ∀ w : FinPlace E, w ∉ S → ψ w = 1) :
    ∃ χ : unitary (𝔸 E) ⧸ (rationalU1 ⊔ integralU1 S) →* Circle,
      ∀ u : unitary (𝔸 E), χ ↑u = μ.val u := by
  -- On integral points `μ` is the product of the `ψ_w` at the reductions, which is 1 if the point
  -- is 1 modulo the places of `S`.
  have h_int : integralU1 S ≤ μ.val.toMonoidHom.ker := fun u hu ↦
    Circle.ext (by simpa using eq_of_mem_integralU1 hS hμ.apply_eq u hu)
  have h_ker : rationalU1 ⊔ integralU1 S ≤ μ.val.toMonoidHom.ker := sup_le μ.property h_int
  exact ⟨lift _ μ.val.toMonoidHom h_ker, lift_mk _ h_ker⟩

/-- There are finitely many characters of weight `0` and given tame level. -/
instance finite_tameChars : Finite (tameChars S) := by
  -- Such a character comes from a character of the finite class group of level `S`; its tame part
  -- is determined by its finitely many components at the places of `S`.
  choose θ hθ using fun χ : tameChars S ↦
    exists_classGroup_char_eq_of_hasWeight_zero χ.property.1 χ.property.2
  let data (χ : tameChars S) :
      (AdelicU1ClassGroup S →* ℂˣ) × ∀ w : S, MulChar (ResField w.val) ℂ :=
    (toUnits.comp (θ χ), S.restrict χ.val.2)
  refine .of_injective data fun χ χ' h ↦ ?_
  ext w
  · rw [← hθ χ w, ← hθ χ' w]
    congrm $h.1 w
  · by_cases hw : w ∈ S
    · congrm $h.2 ⟨w, hw⟩ _
    · rw [χ.property.2 w hw, χ'.property.2 w hw]

/-- There are finitely many characters `μ` of `U(1)(𝔸)` of a given weight `e` and tame part `ψ`.
These satisfy `μ u = ∏_v u_v^{e(v)} · ∏_w ψ_w(u mod w)` for all `u` with integral finite part. -/
lemma finite_setOf_hasWeight (e : InfinitePlace E → ℤ)
    (ψ : ∀ w : FinPlace E, MulChar (ResField w) ℂ) :
    {μ : AutChar E | μ.HasWeight e ψ}.Finite := by
  -- Division by one such character `ν` gives characters of weight `0` and trivial tame part.
  obtain h_empty | ⟨ν, hν⟩ := {μ : AutChar E | μ.HasWeight e ψ}.eq_empty_or_nonempty
  · rw [h_empty]
    exact Set.finite_empty
  have h_quot (μ : {μ : AutChar E | μ.HasWeight e ψ}) :
      (μ.val * ν⁻¹, 1) ∈ tameChars (∅ : Finset (FinPlace E)) :=
    ⟨by simpa using HasWeight.mul μ.prop (HasWeight.inv (h := hν)), fun _ _ ↦ rfl⟩
  let quot (μ : {μ : AutChar E | μ.HasWeight e ψ}) : tameChars (∅ : Finset (FinPlace E)) :=
    ⟨_, h_quot μ⟩
  refine Finite.of_injective quot fun μ μ' h_eq ↦ ?_
  have h_mul : μ.val * ν⁻¹ = μ'.val * ν⁻¹ := congrArg (fun χ ↦ χ.val.fst) h_eq
  exact Subtype.ext (mul_right_cancel h_mul)

end AutChar

end New

end CharacterExistence

/-! ## Galois conjugates of characters of U(1) -/

namespace New.AutChar.HasWeight

variable {E : Type*} [Field E] [CMType E]
  {μ : AutChar E} {e : NumberField.InfinitePlace E → ℤ}
  {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}

/-- Let μ have weight e and tame part ψ, and let σ be an automorphism of ℂ that permutes the
embeddings of the CM type through a permutation p of the infinite places: σ ∘ Φ_v = Φ_{p(v)}.
Then some character ν has weight e ∘ p⁻¹ and tame part w ↦ σ ∘ ψ_w, and ν(u) = σ(μ(u)) for every
u with archimedean component 1. -/
lemma exists_conj (h : μ.HasWeight e ψ) {σ : ℂ ≃+* ℂ}
    {p : NumberField.InfinitePlace E ≃ NumberField.InfinitePlace E}
    (hσp : ∀ (v : NumberField.InfinitePlace E) (x : E), σ (Φ v x) = Φ (p v) x) :
    ∃ ν : AutChar E,
      -- (a) the weight is permuted by p and the tame part is composed with σ
      HasWeight ν (e ∘ p.symm) (fun w : FinPlace E ↦ (ψ w).ringHomComp σ) ∧
      -- (b) where the archimedean part is 1, the values are those of μ moved by σ
      ∀ u : unitary (𝔸 E), (u : 𝔸 E).fst = 1 → ν.val u = σ (μ.val u) := by
  -- Permute the archimedean monomial by p and apply σ to the rest of μ.
  let χ : unitary (𝔸 E) →* ℂ :=
    { toFun u := (∏ v, (u : 𝔸 E).fst (p v) ^ e v) * σ (μ.val u / ∏ v, (u : 𝔸 E).fst v ^ e v)
      map_one' := by simp
      map_mul' x y := by
        simp [mul_zpow, Finset.prod_mul_distrib]
        ring }
  have hχ (u : unitary (𝔸 E)) :
      χ u = (∏ v, (u : 𝔸 E).fst (p v) ^ e v) * σ (μ.val u / ∏ v, (u : 𝔸 E).fst v ^ e v) :=
    rfl
  -- On a rational point μ is 1 and σ permutes the embeddings, so the two monomials cancel.
  have h_rat : rationalU1 ≤ χ.ker := by
    intro u hu
    obtain ⟨y, hy⟩ := exists_unitary_of_mem_rationalU1 hu
    have hμ_u : μ.val u = 1 := μ.property u hu
    have h_arch (v : NumberField.InfinitePlace E) : (u : 𝔸 E).fst v = Φ v (y : E) := by
      simp [← hy]
    simp [hχ, hμ_u, h_arch, hσp, norm_map_unitary _ y, ← norm_ne_zero_iff]
  have h_level : ∀ w : FinPlace E, w ∉ h.finite_ramification.toFinset →
      (ψ w).ringHomComp (σ : ℂ →+* ℂ) = 1 := by
    simp +contextual
  -- `exists_hasWeight` makes χ a unitary character once it has the right formula on integral
  -- points; there μ divided by its monomial is the tame product.
  have h_formula : ∀ (u : unitary (𝔸 E)) (hu : (u : 𝔸 E).snd ∈ Ô E),
      χ u = (∏ v : NumberField.InfinitePlace E, (u : 𝔸 E).fst v ^ (e ∘ p.symm) v) *
        ∏ᶠ w : FinPlace E, (ψ w).ringHomComp (σ : ℂ →+* ℂ) (reduceAt w ⟨(u : 𝔸 E).snd, hu⟩) := by
    intro u hu
    rw [hχ, ← p.symm.prod_comp]
    simp [h.apply_eq u hu, ← norm_ne_zero_iff, MulEquivClass.map_finprod]
  obtain ⟨ν, hν, hνχ⟩ := exists_hasWeight (e := e ∘ p.symm) χ h_rat h_level h_formula
  exact ⟨ν, hν, fun u hu ↦ by simp [hνχ, hχ, hu]⟩

end New.AutChar.HasWeight

end
