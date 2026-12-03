module

import Mathlib.Algebra.Order.Star.Rat
public import Strip.Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms
import Strip.Lib.Adelic.Reduction.DefiniteClassSums
import Galois.Discharge.Lib.Cohomology.Etale.Basic
import Strip.Lib.GLn.SchurModule.SchurNorm
import Strip.Lib.GLn.SchurModule.WeylKernel
public import Twist.Lib.Adelic.AutomorphicForms.HeckeEigenforms
public import Galois.Glue.Lib.Adelic.Hecke.ClassSums
public import Galois.Discharge.Lib.Weil.Unramified.SplitHecke
public import Galois.Glue.Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms
public import Twist.Lib.Adelic.Unitary.ComponentsAndBlockSums
public import Galois.Discharge.Lib.GaloisRep.Main.Defs

/-! # `Strip.Lib.Adelic.AutomorphicForms.HeckeEigenforms`: `Galois.Discharge` part

The `Galois.Discharge`-layer declarations of `Strip.Lib.Adelic.AutomorphicForms.HeckeEigenforms`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Adelic.AutomorphicForms.HeckeEigenforms` for the overview. -/

@[expose] public section

/-! ## Unitarity of right translation and finiteness at open level -/

section FormRepresentation

open Submodule Subgroup ComplexOrder

namespace New.Space

variable {E n : Type} [Field E] [Fintype n] [DecidableEq n] [CMType E] (V : Space E n 1)
  (κ : Weight E)

/-- For a definite hermitian space `V` and a weight `κ`, the forms of weight `κ` on `V` carry a
sesquilinear form `B` that is positive definite and invariant under right translation by the finite
adelic unitary group (`New.IsUnitary`). -/
lemma exists_isUnitary_formTranslation :
    ∃ B : V.forms κ →ₗ⋆[ℂ] V.forms κ →ₗ[ℂ] ℂ, IsUnitary (V.formTranslation κ) B := by
  -- The inner product is the mean over `Γ \ G_f` of the Gram pairing of the values.
  refine ⟨smoothPairing _ fun _ ↦ gramForm_conjWeylRep _, fun φ hφ ↦ ?_,
    smoothPairing_formTranslation _⟩
  -- Positivity: `f g = ⟨φ g, φ g⟩` is nonnegative and positive at some `g`.
  let f : Gf E n → ℂ := fun g ↦ gramForm (φ.val g) (φ.val g)
  obtain ⟨hf_left, hf_open⟩ : f ∈ smoothInvariants V.Γf :=
    pairing_mem_smoothInvariants (fun _ ↦ gramForm_conjWeylRep _) φ φ
  obtain ⟨g, hg⟩ : ∃ g : Gf E n, φ.val g ≠ 0 := Function.ne_iff.1 fun h ↦ hφ (Subtype.ext h)
  have hf_nonneg : ∀ g : Gf E n, 0 ≤ f g := by simp [f, gramForm, weylGramOver_posDef.posSemidef]
  have hf_pos : 0 < f g := by simp [f, gramForm, weylGramOver_posDef.dotProduct_mulVec_pos hg]
  -- The mean is a positive multiple of the class sum at the level `rightStabilizer f ⊓ stdLevel`
  -- fixing `f`.
  have : HasFiniteType V.Γf (rightStabilizer f ⊓ stdLevel E n) :=
    .of_le inf_le_right (hf_open.and isOpen_stdLevel)
  have h_sum : 0 < classSum V.Γf (rightStabilizer f ⊓ stdLevel E n) f :=
    classSum_pos hf_nonneg ((apply_doubleCoset_out hf_left inf_le_left g).trans_gt hf_pos)
  change 0 < classIntegral V.Γf (stdLevel E n) f
  exact smul_pos (by positivity [isCompact_stdLevel.relIndex_ne_zero hf_open]) h_sum

/-- For an open subgroup K of the finite adelic points and a character χ of K, the forms of
weight κ on a positive definite V on which K acts through χ form a finite-dimensional
complex vector space. -/
lemma finite_formTranslation_levelSpace {K : Subgroup (Gf E n)} (hK : K.IsOpen) (χ : K →* ℂ := 1) :
    Module.Finite ℂ (levelSpace (V.formTranslation κ) K χ) := by
  -- The level `K ⊓ stdLevel` is open in `stdLevel`, so it inherits `HasFiniteType` and has a
  -- finite-dimensional eigenspace, which contains the eigenforms of level `K`.
  have h_fin : HasFiniteType V.embFin.range (K ⊓ stdLevel E n) :=
    .of_le inf_le_right (hK.and isOpen_stdLevel)
  let χ' : (K ⊓ stdLevel E n : Subgroup (Gf E n)) →* ℂ := χ.comp (Subgroup.inclusion inf_le_left)
  have : Module.Finite ℂ (levelSpace (V.formTranslation κ) (K ⊓ stdLevel E n) χ') :=
    finite_levelSpace_smoothFormRep (H := h_fin)
  have h_le : levelSpace (V.formTranslation κ) K χ ≤
      levelSpace (V.formTranslation κ) (K ⊓ stdLevel E n) χ' :=
    fun _ h k ↦ h ⟨k, k.property.left⟩
  exact finiteDimensional_of_le h_le

end New.Space

end FormRepresentation

/-!
## Hecke polynomials and spanning by eigenforms for forms spherical off a finite set

The forms here live on a definite unitary space and have maximal level off a finite set `S`.

`New.Gf` is the finite adelic unitary group, `New.stdLevel` its integral points,
`New.maxCompactAt n w` those supported at `w, w̄`, `New.Gf.trivialOn n S` the elements trivial at
`S`.
-/

namespace New

open Submodule Gf

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]

variable {V : Space E n 1} {κ : Weight E} {S : Finset (FinPlace E)} {f : V.forms κ} {w : FinPlace E}

/-- A form f has Hecke polynomial P at a split place w (`New.HasHeckePolyAt`) if and only if f is in
`sphericalAt` at w (is fixed by the integral points K_w supported at w, w̄) and there are scalars
t_j with T_{w,j} f = t_j f for the Hecke operators T_{w,j} = `heckeSplit (V.formTranslation κ) hw j`
at w acting on forms (they commute with the inclusion of forms in functions) and P = Σ_{j ≤ N}
(−1)^j q_w^{j(j−1)/2} t_j X^{N−j} with N = `Fintype.card n`, which is `heckePoly w.q N t`. -/
lemma hasHeckePolyAt_iff (hw : star w ≠ w) {P : Polynomial ℂ} :
    HasHeckePolyAt f.val w hw P ↔
      f ∈ sphericalAt (V.formTranslation κ) w ∧
        ∃ t : ℕ → ℂ, P = heckePoly w.q (Fintype.card n) t ∧
          ∀ j : ℕ, heckeSplit (V.formTranslation κ) hw j f = t j • f := by
  -- The inclusion of forms in functions commutes with the Hecke operators.
  have h_map (j : ℕ) : heckeSplit (rightRegular ℂ (Gf E n) (WeylIndex n κ.1 → ℂ)) hw j f.val =
      (heckeSplit (V.formTranslation κ) hw j f).val :=
    (map_heckeSplit hw j (V.forms κ).subtype fun _ _ ↦ rfl).symm
  simp [HasHeckePolyAt, h_map, Subtype.ext_iff]

/-- For a split place `w` and an open subgroup `H`, the preimage of `H` under the endomorphism of
the finite adelic unitary group that replaces the components at `w` and `w̄` by `1`. -/
noncomputable def offPartComap (hw : star w ≠ w) (H : OpenSubgroup (Gf E n)) :
    OpenSubgroup (Gf E n) :=
  H.comap
    (MonoidHom.mk' (fun g ↦ g * (ofSplitPlace hw (g.atPlace w))⁻¹) (by
      simp [(commute_supportedOn_trivialOn (ofSplitPlace_mem_supportedOn _ _) _).inv_left.eq,
        mul_assoc]))
    (by simp; fun_prop)

/-- Let `V` be a definite hermitian space, `κ` a weight, `S` a finite set of finite places and `M` a
finite-dimensional space of forms of weight `κ` on `V`. Suppose that the integral points trivial at
`S` (`stdLevel E n ⊓ trivialOn n S`) fix `M` pointwise, and that `M` is stable under the Hecke
operators `T_{w,j} = heckeSplit _ hw j` at all split `w` with `w, w̄ ∉ S`. Then `M` is spanned by
its elements f with `IsSphericalOff S f P` for some `P`: f is nonzero, fixed by
`stdLevel E n ⊓ trivialOn n S`, and has a Hecke polynomial `P w` at each such `w`. -/
lemma le_span_isSphericalOff (M : Submodule ℂ (V.forms κ))
    (h_level : M ≤ levelSpace (V.formTranslation κ) (stdLevel E n ⊓ trivialOn n S) 1)
    [Module.Finite ℂ M]
    (h_hecke : ∀ (w : FinPlace E) (hw : w.IsSplit), w ∉ S → star w ∉ S →
      ∀ j : ℕ, ∀ f ∈ M, heckeSplit (V.formTranslation κ) hw j f ∈ M) :
    M ≤ span ℂ {f ∈ M | ∃ P : FinPlace E → Polynomial ℂ, IsSphericalOff S f.val P} := by
  -- Right translation is unitary for an inner product `B`, so the spectral theorem applies at the
  -- set `T` of split places `w` with `w, w̄ ∉ S`: `M` is spanned by joint eigenvectors.
  obtain ⟨B, hB⟩ := V.exists_isUnitary_formTranslation κ
  let T : Set (FinPlace E) := {w | w.IsSplit ∧ w ∉ S ∧ star w ∉ S}
  have h_star : ∀ w ∈ T, star w ∈ T :=
    fun w ⟨hw, hS, hS_star⟩ ↦ ⟨hw.star, hS_star, by rwa [star_star]⟩
  have h_span : M ≤ span ℂ {f ∈ M | ∃ t : FinPlace E → ℕ → ℂ,
      ∀ w (hw : w ∈ T) (j : ℕ), heckeSplit (V.formTranslation κ) hw.left j f = t w j • f} :=
    hB.le_span_joint_eigenvectors (fun w (hw : w ∈ T) ↦ hw.left) h_star
      (fun w ⟨_, hS, hS_star⟩ ↦ h_level.trans (levelSpace_le_sphericalAt hS hS_star))
      fun w ⟨hw, hS, hS_star⟩ ↦ h_hecke w hw hS hS_star
  refine h_span.trans (span_le.2 ?_)
  -- A nonzero joint eigenvector has at `w` the Hecke polynomial formed from its eigenvalues.
  rintro f ⟨hf, t, h_eigen⟩
  obtain rfl | hf_ne := eq_or_ne f 0
  · exact zero_mem _
  have h_fixed : ∀ k ∈ stdLevel E n ⊓ trivialOn n S, rightRegular ℂ (Gf E n) _ k f.val = f.val :=
    fun k hk ↦ by simpa using congrArg Subtype.val (h_level hf ⟨k, hk⟩)
  have h_poly (w : FinPlace E) (hw : star w ≠ w) (hS : w ∉ S) (hS_star : star w ∉ S) :
      HasHeckePolyAt f.val w hw (heckePoly w.q (Fintype.card n) (t w)) :=
    (hasHeckePolyAt_iff hw).2 ⟨levelSpace_le_sphericalAt hS hS_star (h_level hf), t w, rfl,
      h_eigen w ⟨hw, hS, hS_star⟩⟩
  exact subset_span ⟨hf, _, by simpa using hf_ne, h_fixed, h_poly⟩

end New
