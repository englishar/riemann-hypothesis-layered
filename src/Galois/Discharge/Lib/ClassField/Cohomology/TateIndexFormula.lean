module

public import Mathlib.RepresentationTheory.Invariants
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
public import Strip.Lib.Speed
import Strip.Lib.ClassField.Places.ProfiniteGalois
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Module.Torsion.EulerQuotient
import TauCeti.GroupTheory.Index.Exact
public import Strip.Lib.ClassField.Cohomology.TateIndexFormula

/-! # `Strip.Lib.ClassField.Cohomology.TateIndexFormula`: `Galois.Discharge` part

The `Galois.Discharge`-layer declarations of `Strip.Lib.ClassField.Cohomology.TateIndexFormula`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.ClassField.Cohomology.TateIndexFormula` for the overview. -/

@[expose] public section

/-! ## The coker/ker index and equivariant maps from lattices to projective modules -/

namespace New

variable {l : ℕ}
  {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C)

open Nat Function LinearMap Submodule Module Matrix AddSubgroup Representation MonoidAlgebra

attribute [local instance low] Fintype.ofFinite

variable [NeZero l] [Module.Finite ℤ A]

variable (l)
  {Δ V Z : Type} [Group Δ] [Fintype Δ] [AddCommGroup V] [MulAction Δ Z] [Fact l.Prime]
  {σ : Representation ℤ Δ V} {τ : V →+ V}

omit [NeZero l] in
/-- Let `L` be a free `ℤ`-module of finite rank with basis `b` and `Δ`-action `ρ`, and `V` an
`𝔽_l`-space (`l` prime) with basis `c` and `Δ`-action `σ`. If `τ` satisfies
`∑ g, σ g ∘ τ ∘ σ g⁻¹ = id` (`hτ`), the averaging operator `π f = ∑ g, σ g ∘ τ ∘ f ∘ ρ g⁻¹` projects
`Hom(L, V)` onto the equivariant maps. So their number is `l ^ m`, with `m` the multiplicity of `1`
as a root modulo `l` of the characteristic polynomial of an integral lift of `π`, built from the
transposed matrices of `ρ g⁻¹` and integral lifts `T g` of the matrices of `σ g ∘ τ`. -/
lemma card_invariants_linHom (hτ : ∀ a : V, ∑ g : Δ, σ g (τ (σ g⁻¹ a)) = a) [Module (ZMod l) V]
    {ι κ L : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [AddCommGroup L]
    (c : Basis κ (ZMod l) V) {T : Δ → Matrix κ κ ℤ}
    (hT : ∀ (g : Δ) (i j : κ), T g i j = c.repr (σ g (τ (c j))) i) (b : Basis ι ℤ L)
    (ρ : Representation ℤ Δ L) :
    Nat.card (linHom ρ σ).invariants =
      Nat.card (ZMod l) ^
        ((∑ g : Δ, (toMatrix b b (ρ g⁻¹))ᵀ.kronecker (T g)).charpoly.map
            (algebraMap ℤ (ZMod l))).rootMultiplicity 1 := by
  -- The matrix of `π` in the basis `e` built from `b` and `c` is the integral lift modulo `l`.
  let π : (L →ₗ[ℤ] V) →ₗ[ZMod l] L →ₗ[ℤ] V :=
    ((∑ g, ρ.linHom σ g) ∘ₗ .compRight ℤ τ.toIntLinearMap).toAddMonoidHom.toZModLinearMap l
  let e : Basis (ι × κ) (ZMod l) (L →ₗ[ℤ] V) :=
    ((Pi.basis fun _ ↦ c).reindex (.sigmaEquivProd ι κ)).map (b.constr (ZMod l))
  have matrix_eq : (∑ g : Δ, (toMatrix b b (ρ g⁻¹))ᵀ.kronecker (T g)).map (algebraMap ℤ (ZMod l)) =
      toMatrix e e π := by
    aesop (add simp Pi.single_apply) (add simp [Matrix.sum_apply, toMatrix_apply])
  have h_finite_hom : Module.Finite (ZMod l) (L →ₗ[ℤ] V) := Module.Finite.of_basis e
  have h_π_fixed (x : L →ₗ[ℤ] V) (hx : x ∈ (linHom ρ σ).invariants) : π x = x := by
    ext y
    simp_all [π, isIntertwiningMap_iff]
  have π_mem (x : L →ₗ[ℤ] V) : π x ∈ (linHom ρ σ).invariants := fun g ↦ self_norm_apply _ g _
  -- If `(π - 1) ^ (k + 1)` kills `x`, then `π x - x` is invariant by induction, hence so is `x`.
  have mem_of_pow (k : ℕ) (x : L →ₗ[ℤ] V)
      (hx : ((π - (1 : ZMod l) • 1 : End (ZMod l) (L →ₗ[ℤ] V)) ^ k) x = 0) :
      x ∈ (linHom ρ σ).invariants := by
    induction k generalizing x with
    | zero => simp_all
    | succ k ih =>
      simpa using sub_mem (π_mem x) (ih (π x - x) (by simpa [pow_succ] using hx))
  -- So the invariants are the generalised eigenspace of `π` for the eigenvalue `1`.
  rw [← charpoly_map, matrix_eq, π.charpoly_toMatrix, ← finrank_maxGenEigenspace_eq,
    ← natCard_eq_pow_finrank]
  congr! 3 with x
  rw [End.mem_maxGenEigenspace]
  exact ⟨fun hx ↦ ⟨1, by simp [h_π_fixed x hx]⟩, fun ⟨k, hk⟩ ↦ mem_of_pow k x hk⟩

omit [AddCommGroup V] [Fact l.Prime] in
/-- Let `Δ` act on the lattice `L` by `ρ` and suppose that some real basis `γ` of `Hom(L, ℝ)` is
permuted as `Δ` permutes `Z`. For integral matrices `T g`, the sum of the Kronecker products of
the transposed matrices of `ρ g⁻¹` with `T g` then has the same characteristic polynomial as the
same sum for the permutation representation on `ℤ[Z]`. -/
private lemma charpoly_sum_kronecker_eq_of_perm {ι κ L : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype Z] [DecidableEq Z] [AddCommGroup L] (b : Basis ι ℤ L)
    (ρ : Representation ℤ Δ L) (γ : Basis Z ℝ (L →ₗ[ℤ] ℝ))
    (hγ : ∀ (g : Δ) (z : Z), (ρ g⁻¹).lcomp ℝ ℝ (γ z) = γ (g • z)) (T : Δ → Matrix κ κ ℤ) :
    (∑ g : Δ, (toMatrix b b (ρ g⁻¹))ᵀ.kronecker (T g)).charpoly =
      (∑ g : Δ, (toMatrix (MonoidAlgebra.basis Z ℤ) (MonoidAlgebra.basis Z ℤ)
        (ofMulAction ℤ Δ Z g⁻¹))ᵀ.kronecker (T g)).charpoly := by
  -- Both are matrices of one real operator `Φ`, taking on the first tensor factor the basis dual
  -- to `b` or the basis `γ`.
  let Φ : Module.End ℝ (TensorProduct ℝ (L →ₗ[ℤ] ℝ) (κ → ℝ)) :=
    ∑ g, TensorProduct.map (lcomp ℝ ℝ (ρ g⁻¹)) (toLin' ((T g).map (algebraMap ℤ ℝ)))
  simp_rw [← (Polynomial.map_injective _ (algebraMap ℤ ℝ).injective_int).eq_iff, ← charpoly_map]
  let e_b := ((Pi.basisFun ℝ ι).map (b.constr ℝ)).tensorProduct (Pi.basisFun ℝ κ)
  let e_γ := γ.tensorProduct (Pi.basisFun ℝ κ)
  have h_mat_b : (∑ g, (toMatrix b b (ρ g⁻¹))ᵀ.kronecker (T g)).map (algebraMap ℤ ℝ) =
      toMatrix e_b e_b Φ := by
    ext ⟨⟩ ⟨⟩
    simp [e_b, Φ, Pi.single_apply, mul_comm, Matrix.sum_apply, toMatrix_apply]
  have h_mat_γ : (∑ g, (toMatrix (MonoidAlgebra.basis Z ℤ) (MonoidAlgebra.basis Z ℤ)
      (ofMulAction ℤ Δ Z g⁻¹))ᵀ.kronecker (T g)).map (algebraMap ℤ ℝ) = toMatrix e_γ e_γ Φ := by
    ext ⟨⟩ ⟨⟩
    simp [e_γ, Φ, mul_comm, hγ, basis, Finsupp.single_apply, eq_inv_smul_iff, eq_comm,
      Matrix.sum_apply, toMatrix_apply]
  have : Module.Finite ℝ (L →ₗ[ℤ] ℝ) := Module.Finite.of_basis γ
  rw [h_mat_b, h_mat_γ, Φ.charpoly_toMatrix, Φ.charpoly_toMatrix]

omit [NeZero l] in
/-- Let the finite `𝔽_l[Δ]`-module `V` be projective in Higman's sense: some additive `τ` has
`∑ g, g τ g⁻¹ = 1`. Let `A` be a finitely generated `ℤ[Δ]`-module of rank at most `#Z` with real
linear forms `Λ z` that are linearly independent over `ℝ` and permuted by `Δ` as `Z` is. Then there
are as many equivariant maps `A → V` that kill torsion as equivariant maps `Z → V`. The proof lifts
the averaging projector to an integral matrix and reads its characteristic polynomial over `ℝ`. -/
lemma card_hom_lattice_eq_card_equivariant [Finite V] (hτ : ∀ a : V, ∑ g : Δ, σ g (τ (σ g⁻¹ a)) = a)
    [Module (ZMod l) V] {ρ : Representation ℤ Δ A} {Λ : Z → A →ₗ[ℤ] ℝ}
    (hΛ : ∀ (g : Δ) (z : Z) (y : A), Λ z (ρ g⁻¹ y) = Λ (g • z) y) (h_indep : LinearIndependent ℝ Λ)
    (h_rank : finrank ℤ A ≤ Nat.card Z) :
    Nat.card {f : IntertwiningMap ρ σ // torsion ℤ A ≤ ker f.toLinearMap} =
      Nat.card {F : Z → V // ∀ (g : Δ) (z : Z), F (g • z) = σ g (F z)} := by
  classical
  -- Both sides count invariants of `Hom(L, V)`, for `L = A / torsion` and for `L = ℤ[Z]`. The two
  -- integral matrices of `card_invariants_linHom` become conjugate over `ℝ`.
  let c := finBasis (ZMod l) V
  let T (g : Δ) : Matrix (Fin (finrank (ZMod l) V)) (Fin (finrank (ZMod l) V)) ℤ :=
    of fun i j ↦ (c.repr (σ g (τ (c j))) i).val
  have hT (g : Δ) (i j : Fin (finrank (ZMod l) V)) : T g i j = c.repr (σ g (τ (c j))) i := by
    simp [T]
  -- `ρ` keeps torsion, and the forms `Λ z` kill it, as `ℝ` has no torsion.
  have h_torsion_stable (g : Δ) : torsion ℤ A ≤ (torsion ℤ A).comap (ρ g) :=
    (ρ g).le_comap_torsion
  have h_torsion_ker (z : Z) : torsion ℤ A ≤ (Λ z).ker := (Λ z).torsion_le_ker
  let ρ' : Representation ℤ Δ (A ⧸ torsion ℤ A) := ρ.quotient (torsion ℤ A) h_torsion_stable
  -- So the forms `Λ z` descend to independent forms on `A / torsion`.
  let Λ' (z : Z) : A ⧸ torsion ℤ A →ₗ[ℤ] ℝ := liftQ _ (Λ z) (h_torsion_ker z)
  have indep : LinearIndependent ℝ Λ' := h_indep.of_comp (lcomp ℝ ℝ (mkQ _))
  have h_finite_Z : Finite Z := indep.finite
  -- By `h_rank` they are a basis `γ` of `Hom(A / torsion, ℝ)`, and `Δ` permutes it as it does `Z`.
  let γ : Basis Z ℝ (A ⧸ torsion ℤ A →ₗ[ℤ] ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank' Λ' indep (indep.fintype_card_le_finrank.antisymm
      (by simp_all [finrank_linearMap, finrank_quotient_eq_of_le_torsion]))
  have γ_perm (g : Δ) (z : Z) : (ρ' g⁻¹).lcomp ℝ ℝ (γ z) = γ (g • z) := by
    -- On the class of `y : A` both sides are `Λ z (ρ g⁻¹ y) = Λ (g • z) y`.
    ext y
    have h_ρ'_mk : ρ' g⁻¹ (Submodule.Quotient.mk y) = Submodule.Quotient.mk (ρ g⁻¹ y) := rfl
    simpa [γ, Λ', h_ρ'_mk] using hΛ g z y
  let b := finBasis ℤ (A ⧸ torsion ℤ A)
  let b₀ := MonoidAlgebra.basis Z ℤ
  let ρ₀ : Representation ℤ Δ (MonoidAlgebra ℤ Z) := ofMulAction ℤ Δ Z
  -- An equivariant map on `A` that kills the torsion is an equivariant map on `A / torsion`.
  let descend :
      {f : IntertwiningMap ρ σ // torsion ℤ A ≤ ker f.toLinearMap} ≃ IntertwiningMap ρ' σ :=
    { toFun f := ⟨liftQ (torsion ℤ A) f.val.toLinearMap f.property,
        fun g ↦ linearMap_qext _ (f.val.isIntertwining' g)⟩
      invFun x := ⟨x.comp ⟨mkQ (torsion ℤ A), fun _ ↦ rfl⟩, le_comap_mkQ _ x.toLinearMap.ker⟩ }
  calc
    _ = Nat.card (linHom ρ' σ).invariants :=
      card_congr (descend.trans (invariantsEquivIntertwiningMap ρ' σ).symm.toEquiv)
    _ = Nat.card (linHom ρ₀ σ).invariants := by
      rw [card_invariants_linHom l hτ c hT b, card_invariants_linHom l hτ c hT b₀,
        charpoly_sum_kronecker_eq_of_perm b ρ' γ γ_perm T]
    -- An equivariant map on `ℤ[Z]` is given by its values on the basis `Z`.
    _ = Nat.card {F : Z → V // ∀ (g : Δ) (z : Z), F (g • z) = σ g (F z)} := by
      refine card_congr ((b₀.constr ℕ).symm.subtypeEquiv fun F ↦ ?_)
      -- Invariance under every `g⁻¹`, read on the basis, is equivariance of the values.
      refine inv_surjective.forall.trans ?_
      simp [b₀, ρ₀, MonoidAlgebra.lhom_ext'_iff, LinearMap.ext_ring_iff, inv_apply_eq_iff]

end New
