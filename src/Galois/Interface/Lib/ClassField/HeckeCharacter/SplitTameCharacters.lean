module

public import Strip.Lib.Adelic.Adeles.SemilocalProducts
public import Strip.Lib.Weil.DualPair.Defs
public import Strip.Lib.Adelic.Reduction.FiniteVolume
public import Strip.Lib.ClassField.HeckeL.EulerProduct
import Strip.Lib.Adelic.Unitary.CongruenceLevels
public import Strip.Lib.ClassField.HeckeCharacter.SplitTameCharacters

/-! # `Strip.Lib.ClassField.HeckeCharacter.SplitTameCharacters`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.ClassField.HeckeCharacter.SplitTameCharacters`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.ClassField.HeckeCharacter.SplitTameCharacters` for the overview. -/

@[expose] public section

noncomputable section

section SplittingCharOnU1

open NumberField Finset Valued Complex OneMemClass

namespace New

variable {E : Type*} [Field E] [CMType E]
  {w : FinPlace E} {μ : AutChar E} {e : InfinitePlace E → ℤ}
  {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}

/-! ### Base change at local units -/

namespace AutChar.HasWeight

variable (hμ : μ.HasWeight e ψ)
include hμ

/-- Let μ be a continuous circle-valued character of U(1)(𝔸), the norm-one adeles of the CM field E,
trivial on elements of E. Suppose μ has weight e and tame part ψ, i.e. μ(u) = ∏_v u_v^{e(v)} · ∏_w
ψ_w(u mod w) when u has integral finite part. If w is a finite place with w̄ = w and ψ_w trivial,
then the base change y ↦ μ(y/ȳ) is trivial on E_w^×, viewed as finite ideles supported at w. -/
lemma baseChange_finPart_locIdele_eq_one (hw : star w = w) (hψ : ψ w = 1) (x : (LocField w)ˣ) :
    μ.baseChange.finPart (locIdele w x) = 1 := by
  have hψ_star : ψ (star w) = 1 := by rwa [hw]
  obtain ⟨h_int, h_eq⟩ :=
    hμ.exists_baseChange_finPart_locIdele hψ_star x fun h_split ↦ absurd hw h_split
  -- The value is that of the trivial character `ψ w` at the reduction of `x / x̄`, a unit.
  exact Units.ext (by simpa [hψ, MulChar.one_apply] using h_eq)

end AutChar.HasWeight

end New

end SplittingCharOnU1

/-! ## Characters of given weight on determinants of integral unitary points -/

namespace New.AutChar.HasWeight

open Matrix Prod IsIntMatrix

variable {E n : Type _} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {μ : AutChar E} {e : NumberField.InfinitePlace E → ℤ}
  {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} {s : n → ℤˣ}

/-- Let `μ` have weight `e` and tame part `ψ`, trivial at the places of `A` and their conjugates.
Then `μ` is trivial on `det k` for every integral point `k` supported on `A` and its conjugate. -/
lemma apply_det_eq_one_of_supportedOn (h : μ.HasWeight e ψ) {A : Set (FinPlace E)}
    (hψ : ∀ w ∈ A.conjClosure, ψ w = 1) {k : Gf E n} (hk : k ∈ stdLevel E n ⊓ Gf.supportedOn n A) :
    μ.val (detFin s k) = 1 := by
  -- `μ (det k)` is a product over the places where `ψ` is not trivial, and there `k` is `1`.
  obtain ⟨k_int, k_supp⟩ := hk
  let : Fintype {w : FinPlace E | ψ w ≠ 1} := h.finite_ramification.fintype
  have h_red (w : FinPlace E) (hw : ψ w ≠ 1) : stdLevel.reduceAt w ⟨k, k_int⟩ = 1 := by
    obtain ⟨h_not, h_star_not⟩ : w ∉ A ∧ star w ∉ A := not_or.1 fun h_mem ↦ hw (hψ w h_mem)
    exact stdLevel.reduceAt_eq_one_of_atPlace (Gf.mem_supportedOn.1 k_supp w h_not h_star_not)
  have h_prod : (μ.val (detFin s k) : ℂ) =
      ∏ w : {w : FinPlace E | ψ w ≠ 1}, ψ w (stdLevel.reduceAt w.val ⟨k, k_int⟩).val.det :=
    h.apply_det_eq_prod Subtype.val_injective (by simp) ⟨k, k_int⟩
  exact Circle.ext (h_prod.trans (Finset.prod_eq_one fun w _ ↦ by simp [h_red w.val w.property]))

end New.AutChar.HasWeight

end
