module

public import Strip.Lib.General.Algebra.AbsIntegrallyClosed
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Rat
public import Strip.Lib.ClassField.Cohomology.ShapiroCorestriction
public import Strip.Lib.ClassField.Places.DecompositionCyclotomic
public import Strip.Lib.General.Groups.ProfiniteCharacters
import TauCeti.FieldTheory.Normal.Embeddings
import Strip.Lib.Adelic.Hecke.ClassSums
import Strip.Lib.ClassField.Places.LocalFields
import TauCeti.FieldTheory.GaloisCohomology.Hilbert90
public import Strip.Lib.ClassField.Cohomology.KummerCyclicClasses

/-! # `Strip.Lib.ClassField.Cohomology.KummerCyclicClasses`: `Galois.Discharge` part

The `Galois.Discharge`-layer declarations of `Strip.Lib.ClassField.Cohomology.KummerCyclicClasses`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.ClassField.Cohomology.KummerCyclicClasses` for the overview. -/

@[expose] public section

noncomputable section

/-!
## Elementary lemmas on the multiplicative group written additively

`New.DiscreteUnits Ω` is the group `Ωˣ` written additively, and `(x.toMul : Ω)` is the field element
underlying `x`.
-/

namespace New.DiscreteUnits

variable {Ω Γ K : Type*} [Field Ω] (x : DiscreteUnits Ω)
  (a : Ω) [Group Γ] [Field K] [Algebra K Ω] [MulSemiringAction Γ Ω] [SMulCommClass Γ K Ω]

/-- A non-zero element a of the field Ω, viewed as an element of the additively written
multiplicative group `New.DiscreteUnits` Ω. -/
def ofNeZero (ha : a ≠ 0) : DiscreteUnits Ω := Units.mk0 a ha

@[simp]
theorem val_ofNeZero (ha : a ≠ 0) : ((ofNeZero a ha).toMul : Ω) = a := rfl

end New.DiscreteUnits

/-!
## Cup products, Hom modules and orders of annihilators

Orders are `Nat.card`, which is `0` for infinite groups.

* `New.DiscreteModule.cartierDual`: additive maps `M → Ωˣ` for finite `M`, with
  `g • f = g ∘ f ∘ g⁻¹`.
-/

namespace New

open Function AddSubgroup QuotientAddGroup AddMonoidHom DFunLike Nat DiscreteModule

variable {R R' S : Type}
  (Γ : Type) [CommRing R] [CommRing R'] [CommRing S] [Group Γ] [TopologicalSpace Γ]
  {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [MulSemiringAction Γ Ω] [IsAlgClosed Ω]
  [IsProGalois Γ K Ω] {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- Additive maps from a finite group `A` to `Ωˣ` (written additively) form a finite set. -/
instance instFiniteAddMonoidHomDiscreteUnits [Finite A] : Finite (A →+ DiscreteUnits Ω) :=
  .of_equiv (Multiplicative A →* Ωˣ) toMultiplicativeLeft.symm

variable {Γ}
  (W : DiscreteModule S Γ) (M : DiscreteModule R Γ) (N : DiscreteModule R' Γ) (b : A →+ B →+ C)

/-! ### Annihilators -/

/-- For a biadditive pairing b : A × B → C and a subgroup L of A, the subgroup of y in B with
b(x, y) = 0 for all x in L. -/
def pairingAnnihilator (L : AddSubgroup A) : AddSubgroup B :=
  (b.comp (AddSubgroup.subtype L)).flip.ker.copy {y : B | ∀ x ∈ L,
    b x y = 0} (by aesop (add simp ext_iff))

/-- Let `β : A × B → C` be biadditive and let `e` identify ℚ/ℤ (`New.QZ`) with `C`. The index in
`B` of the right kernel `{y | ∀ x, β x y = 0}` divides the index in `A` of the left kernel
`{x | ∀ y, β x y = 0}`. -/
lemma index_ker_flip_dvd (e : QZ ≃+ C) (β : A →+ B →+ C) : β.flip.ker.index ∣ β.ker.index := by
  by_cases! h_inf : Infinite (A ⧸ β.ker)
  · -- an infinite index is `0`, which every number divides
    simp [index_eq_zero_iff_infinite.mpr h_inf]
  -- `f` maps `B` to the dual of the finite group `A ⧸ β.ker`, which has `β.ker.index` elements
  let f : B →+ (A ⧸ β.ker →+ QZ) := (kerLift β).flip.compr₂ e.symm
  have h_ker_le : f.ker ≤ β.flip.ker := fun y hy ↦ by simpa [f, ext_iff, forall_mk] using hy
  calc
    β.flip.ker.index ∣ f.ker.index := index_dvd_of_le h_ker_le
    _ ∣ Nat.card (A ⧸ β.ker →+ QZ) := card_dvd_of_injective (kerLift f) (kerLift_injective f)
    _ = β.ker.index := card_hom_QZ (A ⧸ β.ker)

/-- Let `b : A × B → C` be biadditive and let `e` identify ℚ/ℤ (`New.QZ`) with `C`. For a subgroup
`L` of `A` with annihilator `L^⊥ = pairingAnnihilator b L` in `B`,
`#L^⊥ · #L = #B · #(L ∩ left kernel of b)`, where `#` is `Nat.card` (`0` for infinite groups). -/
lemma card_pairingAnnihilator_mul_card (b : A →+ B →+ C) (e : QZ ≃+ C) (L : AddSubgroup A) :
    Nat.card (pairingAnnihilator b L) * Nat.card L = Nat.card B * Nat.card ↥(b.ker ⊓ L) := by
  -- Restrict `b` to `β : L × B → C`. Its two kernels have the same index (duality), the right
  -- kernel is the annihilator, and the left kernel is `b.ker ⊓ L` seen inside `L`.
  let β : L →+ B →+ C := b.comp L.subtype
  have h_index : β.flip.ker.index = b.ker.relIndex L :=
    dvd_antisymm (index_ker_flip_dvd e β) (index_ker_flip_dvd e β.flip)
  have h_left : Nat.card ↥(b.ker ⊓ L) * b.ker.relIndex L = Nat.card L := by
    simpa only [bot_inf_eq, relIndex_bot_left] using relIndex_inf_mul_relIndex ⊥ b.ker L
  rw [show pairingAnnihilator b L = β.flip.ker from β.flip.ker.copy_eq _ _, ← h_left,
    ← β.flip.ker.card_mul_index, h_index]
  ring

/-- For a biadditive pairing of finite abelian groups, let `X` and `W` be orthogonal subgroups.
If their product of orders is largest among orthogonal pairs, each is the full annihilator of the
other. -/
lemma eq_pairingAnnihilators_of_card_mul_max [Finite A] [Finite B] (b : A →+ B →+ C)
    {X : AddSubgroup A} {W : AddSubgroup B} (h_orth : W ≤ pairingAnnihilator b X)
    (h_max : ∀ (Y : AddSubgroup A) (Z : AddSubgroup B), Y ≤ pairingAnnihilator b.flip Z →
      Nat.card Y * Nat.card Z ≤ Nat.card X * Nat.card W) :
    X = pairingAnnihilator b.flip W ∧ W = pairingAnnihilator b X := by
  -- The orthogonality of `X` and `W`, read from the side of `X`.
  have h_orth' : X ≤ pairingAnnihilator b.flip W := fun x hx w hw ↦ h_orth hw x hx
  -- `X` pairs to zero with everything that annihilates it.
  have h_double : X ≤ pairingAnnihilator b.flip (pairingAnnihilator b X) :=
    fun x hx w hw ↦ hw x hx
  exact ⟨eq_of_le_of_card_ge h_orth' (le_of_mul_le_mul_right (h_max _ _ le_rfl) card_pos),
    eq_of_le_of_card_ge h_orth (le_of_mul_le_mul_left (h_max _ _ h_double) (card_pos (α := X)))⟩

/-- For a biadditive pairing with values in a group isomorphic to `ℚ/ℤ`, suppose `Z` annihilates
`Y`, `X` contains the part of `Y` in the left kernel, and `W` contains the annihilator of `X`.
Then `#Z * #Y` divides `#W * #X`, where `#` denotes `Nat.card`. -/
lemma card_mul_dvd_of_pairingAnnihilator_le (b : A →+ B →+ C) (e : QZ ≃+ C)
    {Y X : AddSubgroup A} {Z W : AddSubgroup B} (h_orth : Z ≤ pairingAnnihilator b Y)
    (h_ker : b.ker ⊓ Y ≤ X) (hW : pairingAnnihilator b X ≤ W) :
    Nat.card Z * Nat.card Y ∣ Nat.card W * Nat.card X := by
  calc
    Nat.card Z * Nat.card Y ∣ Nat.card (pairingAnnihilator b Y) * Nat.card Y :=
      mul_dvd_mul_right (card_dvd_of_le h_orth) _
    _ = Nat.card B * Nat.card ↥(b.ker ⊓ Y) := card_pairingAnnihilator_mul_card b e Y
    _ ∣ Nat.card B * Nat.card ↥(b.ker ⊓ X) :=
      mul_dvd_mul_left _ (card_dvd_of_le (le_inf inf_le_left h_ker))
    _ = Nat.card (pairingAnnihilator b X) * Nat.card X :=
      (card_pairingAnnihilator_mul_card b e X).symm
    _ ∣ Nat.card W * Nat.card X := mul_dvd_mul_right (card_dvd_of_le hW) _

/-! ### Hom modules and cup products -/

/-- Additive maps between two groups carry the discrete topology. -/
instance instTopologicalSpaceAddMonoidHom_lib : TopologicalSpace (A →+ B) := ⊥

instance instDiscreteTopologyAddMonoidHom_lib : DiscreteTopology (A →+ B) := ⟨rfl⟩

/-- For a finite discrete Γ-module `M`, the discrete Γ-module `Hom(M, Ω^×)` of additive maps to
`New.unitsModule`, on which `g` acts by `(g f)(m) = g f(g⁻¹ m)`. -/
abbrev DiscreteModule.cartierDual [Finite M] : DiscreteModule ℤ Γ :=
  let W : DiscreteModule ℤ Γ := unitsModule Γ
  of (V := M →+ W)
      -- `g` sends `f` to `g ∘ f ∘ g⁻¹`.
      { toFun g :=
          toIntLinearMap
            (AddMonoidHom.mk'
              (fun f : M →+ W ↦ AddMonoidHom.comp (W.ρ g) (AddMonoidHom.comp f (M.ρ g⁻¹)))
              (by simp [ext_iff]))
        map_one' := by simp [ext_iff]
        map_mul' := by simp [ext_iff] } <| by
    -- A map from the finite set `M` is a finite tuple of values, each continuous in `g`.
    refine .congr ?_ fun _ ↦ leftInverse_invFun coe_injective _
    simp [continuous_prod_of_discrete_right]
    fun_prop

variable (b : M →+ N →+ W)
  (e : ∀ (g : Γ) (x : M.V) (y : N.V), b (M.ρ g x) (N.ρ g y) = W.ρ g (b x y))

/-- For a finite discrete Γ-module `M`, the cup product `Z¹(Hom(M, Ω^×)) × Z¹(M) → H²(Ω^×)` of the
evaluation pairing `(f, m) ↦ f m` (`Hom(M, Ω^×)` is `New.DiscreteModule.cartierDual`). -/
abbrev DiscreteModule.evalCup [Finite M] :
    ↥(Z1 M.cartierDual.ρ) →+ ↥(Z1 M.ρ) →+ (unitsModule Γ).H2 :=
  cupProduct (unitsModule Γ) M.cartierDual M (AddMonoidHom.id M.cartierDual.V) (by simp)

end New

/-! ## Galois descent from a subgroup of finite index -/

section GaloisDescentSpan

open Submodule Subgroup FixedPoints QuotientGroup Quotient MulDistribMulAction MulAction Pi

/-- Galois descent. Let `G` act on the field `A`, let `τ` be semilinear along `j : Γ →* G`, and let
`U` have finite index in `G` and be the fixer of its own fixed scalars. A vector `y` fixed by every
`g` with `j g ∈ U` lies in the `A`-span of the vectors fixed by all of `Γ`. -/
lemma New.Period.mem_span_fixed {G Γ A V R : Type*} [Group G] [Group Γ] [Field A]
    [AddCommGroup V] [Module A V] [MulSemiringAction G A] [Semiring R] [Module R V] (j : Γ →* G)
    {U : Subgroup G} [Finite (G ⧸ U)] (τ : Representation R Γ V)
    (h_semilin : ∀ (g : Γ) (a : A) (x : V), τ g (a • x) = (j g • a) • τ g x) {y : V}
    (hy : ∀ g : Γ, j g ∈ U → τ g y = y) (h_fixer : fixingSubgroup G (fixedPoints U A) ≤ U) :
    y ∈ span A {x : V | ∀ g : Γ, τ g x = x} := by
  classical
  -- Let `q` run over the cosets of `U' = j⁻¹ U`, and let `Λ` send coefficients `c` to
  -- `∑ q, c q • τ q y`. The vectors `(j q • b)_q`, for `U`-fixed scalars `b`, span all coefficients
  -- and go to invariant vectors; the unit vector at the trivial coset goes to `y`.
  set U' : Subgroup Γ := U.comap j
  let h_fintype : Fintype (Γ ⧸ U') := fintypeOfIndexNeZero ((U.index_comap j).trans_ne
    (mt index_eq_zero_of_relIndex_eq_zero index_ne_zero_of_finite))
  let Λ : (Γ ⧸ U' → A) →ₗ[A] V := (basisFun A _).constr A fun q ↦ τ q.out y
  let χ (q : Γ ⧸ U') : submonoid U A →* A := (toMonoidHom A (j q.out)).domRestrict _
  -- Representatives with the same character differ by an element whose image under `j` fixes
  -- all `U`-fixed scalars, so by an element of `U'`.
  have χ_inj : χ.Injective := by
    intro q r h_eq
    have h_fix : j (q.out⁻¹ * r.out) ∈ fixingSubgroup G (fixedPoints U A) := by
      refine (mem_fixingSubgroup_iff G).mpr fun b hb ↦ ?_
      rw [map_mul, map_inv, mul_smul, inv_smul_eq_iff]
      simpa [χ] using (DFunLike.congr_fun h_eq ⟨b, hb⟩).symm
    exact out_equiv_out.mp (leftRel_apply.mpr (mem_comap.mpr (h_fixer h_fix)))
  -- Dedekind's lemma: distinct characters are linearly independent.
  have h_span : span A (.range fun (b : submonoid U A) (q : Γ ⧸ U') ↦ χ q b) = ⊤ :=
    span_flip_eq_top_iff_linearIndependent.mpr ((linearIndependent_monoidHom _ A).comp χ χ_inj)
  -- The image of `(j q • b)_q` is the trace `∑ q, τ q (b • y)`, unchanged by left translation.
  have h_trace (b : submonoid U A) (g : Γ) : τ g (Λ fun q ↦ χ q b) = Λ fun q ↦ χ q b := by
    have h_Λ : (Λ fun q ↦ χ q b) = ∑ q : Γ ⧸ U', τ q.out ((b : A) • y) := by
      simp [Λ, χ, h_semilin]
    -- `γ ↦ τ γ (b • y)` is right `U'`-invariant, since `U'` fixes both `b` and `y`
    have h_right_inv : ∀ x : Γ, ∀ u ∈ U', τ (x * u) ((b : A) • y) = τ x ((b : A) • y) := by
      intro x u hu
      have h_b_fixed : j u • (b : A) = b := b.property ⟨j u, hu⟩
      rw [map_mul, mul_apply_eq_comp, h_semilin u, h_b_fixed, hy u hu]
    calc τ g (Λ fun q ↦ χ q b) = ∑ q : Γ ⧸ U', τ (g * q.out) ((b : A) • y) := by simp [h_Λ]
      _ = ∑ q : Γ ⧸ U', τ q.out ((b : A) • y) :=
          sum_mul_out U' (fun γ : Γ ↦ τ γ ((b : A) • y)) h_right_inv g
      _ = Λ fun q ↦ χ q b := h_Λ.symm
  have h_one : Λ (single ⟦1⟧ 1) = y := by
    obtain ⟨⟨u, hu⟩, h_out⟩ := mk_out_eq_mul U' 1
    simpa [Λ, h_out] using hy u hu
  -- The vectors `(χ q b)_q` span everything and go to invariants, so `y = Λ (single ⟦1⟧ 1)` is
  -- in the span of the invariants.
  have h_image_le : (span A (.range fun (b : submonoid U A) (q : Γ ⧸ U') ↦ χ q b)).map Λ ≤
      span A {x : V | ∀ g : Γ, τ g x = x} :=
    (map_span_le Λ _ _).mpr (Set.forall_mem_range.mpr fun b ↦ subset_span (h_trace b))
  exact h_image_le ⟨single ⟦1⟧ 1, h_span.ge Submodule.mem_top, h_one⟩

end GaloisDescentSpan

end
