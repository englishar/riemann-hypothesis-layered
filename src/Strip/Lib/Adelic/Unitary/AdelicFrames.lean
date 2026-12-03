module

import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.RingTheory.Coalgebra.CoassocSimps
public import Strip.Lib.Analytic.ThetaTori.AppellHumbertData
public import Strip.Lib.Adelic.Adeles.Basic
import Strip.Lib.Adelic.Adeles.StrongApproximation
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Strip.Lib.General.Algebra.AbsIntegrallyClosed
import Strip.Lib.General.Measure.HaarModulus

/-! # `Galois.Discharge.Lib.Shimura.Uniformisation.AdelicFrames`: `Strip` part

The `Strip`-layer declarations of `Galois.Discharge.Lib.Shimura.Uniformisation.AdelicFrames`, split out of it in the layered
refactor (stage 3). See `Galois.Discharge.Lib.Shimura.Uniformisation.AdelicFrames` for the overview. -/

@[expose] public section

noncomputable section

/-!
## Adelic frames, the similitude group and the signature condition

* `New.Variety.GU`, `New.Variety.GUPlus`: the finite adelic similitudes, and those whose inverse is
  integral.
* `New.Variety.IsSignedFrame.mul`: `New.Variety.IsSignedFrame x J` is kept by
  `(x, J) ↦ (z x g, z J z⁻¹)` for `z ∈ GL_n(E)` and a similitude `g`.
-/

section Frames

open NumberField ConjAct Matrix GeneralLinearGroup ComplexOrder Pointwise

namespace New

variable (E : Type) [Field E] [NumberField E] (n : Type) [Fintype n] [IsCMField E]

/-- The torsion `𝓞 E`-module `(𝔸f E / Ô E)ⁿ`: `n`-tuples of finite adeles of `E` modulo integral
ones, an adelic model of `(E / 𝓞 E)ⁿ`. -/
def AdelicTorsion : Type :=
  (n → 𝔸f E) ⧸ Submodule.pi Set.univ fun _ : n ↦
      -- `Ô E` as an `𝓞 E`-subalgebra, then as a submodule
      Subalgebra.toSubmodule (R := 𝓞 E) ⟨(Ô E).toSubsemiring, (algebraMap_mem_Ô.2 ·.property)⟩
  deriving AddCommGroup, Module (𝓞 E)

end New

namespace New.Variety

variable {E : Type} [Field E] {n : Type} [Fintype n] [DecidableEq n] (J : Matrix n n ℂ)

/-- The `𝓞 E`-linear map sending a vector of finite adeles to its class in `(𝔸f E / Ô E)ⁿ`. -/
def torsionClass {E : Type} [Field E] [NumberField E] : (n → 𝔸f E) →ₗ[𝓞 E] AdelicTorsion E n :=
  Submodule.mkQ _

/-! ### Reflections and the signature condition -/

/-- The diagonal embedding of `GL n E` in `GL n (𝔸f E)`. -/
abbrev toFinGL {E : Type} [Field E] [NumberField E] : GL n E →* GL n (𝔸f E) :=
  GeneralLinearGroup.map (algebraMap E (𝔸f E))

end New.Variety

end Frames

/-!
## Torsion classes of adelic vectors

* `New.torsionClass_eq_iff`: two vectors have the same class exactly when their difference is
  integral at every entry.
-/

namespace New

open Matrix Variety QuotientAddGroup

variable {E n : Type} [Field E] [NumberField E] {x y : n → 𝔸f E} {h : Matrix n n (𝔸f E)}

/-- Two adelic vectors have equal torsion class iff their difference has integral components. -/
lemma torsionClass_eq_iff : torsionClass x = torsionClass y ↔ ∀ i : n, x i - y i ∈ Ô E :=
  eq_iff_sub_mem.trans (by aesop)

/-- An adelic vector has vanishing torsion class iff all of its components are integral. -/
@[simp]
lemma torsionClass_eq_zero : torsionClass x = 0 ↔ ∀ i : n, x i ∈ Ô E :=
  torsionClass_eq_iff.trans (by simp)

/-- Induction on torsion classes: a property of all classes `torsionClass y` holds for every element
of `AdelicTorsion E n`. -/
lemma torsionClass_induction {p : AdelicTorsion E n → Prop} :
    (∀ y : n → 𝔸f E, p (torsionClass y)) → ∀ s : AdelicTorsion E n, p s := Quot.ind

variable [Fintype n]

lemma exists_nsmul_adelicTorsion_eq_zero (s : AdelicTorsion E n) : ∃ m : ℕ, m ≠ 0 ∧ m • s = 0 := by
  -- Take a common denominator of the entries of a representative (`exists_forall_mul_mem_Ô`).
  induction s using torsionClass_induction
  simp [← map_nsmul, exists_forall_mul_mem_Ô _]

/-- `AdelicTorsion E n` is discrete: the preimage of every set under `torsionClass` is open. -/
lemma isOpen_preimage_torsionClass (s : Set (AdelicTorsion E n)) :
    IsOpen (torsionClass (E := E) (n := n) ⁻¹' s) :=
  -- The quotient by the open subgroup Ôⁿ is discrete, so every subset of it is open.
  (discreteTopology (isOpen_set_pi (by simp) fun _ _ ↦ isOpen_Ô)).eq_bot.le s trivial

end New

section ModuliPoint

open NumberField Matrix

namespace New.Variety

variable (E n : Type) [Field E] [Fintype n] [DecidableEq n]

/-! ### The real space and points at infinite level -/

/-- The space `(E ⊗ ℝ)ⁿ`, written as `n`-tuples of elements of the product of copies of `ℂ` over
the infinite places of `E`. -/
abbrev RealVectors : Type := n → InfinitePlace E → ℂ

variable {E n} {V : Type} [FinComplexSpace.{0} V] (ℓ : Matrix n n ℂ) (Q : RealVectors E n ≃L[ℝ] V)
  {ν : ℕ} (z : GL n E)

/-! ### Rational vectors, frames and lattices -/

/-- The ring homomorphism `x ↦ (Φ_v(x))_v` from `E` to the product of copies of `ℂ` over the
infinite places `v`, given by the CM type `Φ`. -/
abbrev cmEmbedding {E : Type} [Field E] [CMType E] : E →+* InfinitePlace E → ℂ := RingHom.pi Φ

/-- The additive map `Eⁿ → (∏_v ℂ)ⁿ` applying the CM embedding `x ↦ (Φ_v(x))_v` to each
coordinate. -/
@[simps!]
def toRealVectors {E : Type} [Field E] [CMType E] : (n → E) →+ n → InfinitePlace E → ℂ :=
  (cmEmbedding (E := E)).toAddMonoidHom.compLeft n

section

variable {E : Type} [Field E] [NumberField E] (g : GL n (𝔸f E))

/-- The coordinates of a rational vector in the adelic frame `g`: the `E`-linear map `y ↦ g⁻¹ y`
from `Eⁿ` to `n`-tuples of finite adeles. -/
def frameCoords : (n → E) →ₗ[E] n → 𝔸f E :=
  g⁻¹.val.mulVecLin.restrictScalars E ∘ₗ (Algebra.linearMap E (𝔸f E)).compLeft n

/-- The `𝓞 E`-linear map sending `y` in `Eⁿ` to the class of the adelic vector `g⁻¹ y` in the
torsion module `(𝔸f / Ô)ⁿ`. -/
@[simps! -isSimp apply]
def frameTorsionClass : (n → E) →ₗ[𝓞 E] AdelicTorsion E n :=
  torsionClass ∘ₗ (frameCoords g).restrictScalars (𝓞 E)

end

variable {E : Type} [Field E] [CMType E] (g : GL n (𝔸f E)) (S : AddSubgroup (AdelicTorsion E n))
  (Q : RealVectors E n ≃L[ℝ] V) in
/-- The image in `V`, under the CM embedding followed by `Q`, of the group of `y` in `Eⁿ` such that
the class of `g⁻¹ y` in `(𝔸f / Ô)ⁿ` lies in `S`. -/
def classLattice : Submodule ℤ V :=
  ((S.comap (frameTorsionClass g)).map
    ((Q : RealVectors E n →+ V).comp toRealVectors)).toIntSubmodule

end New.Variety

end ModuliPoint

section PeriodLattice

open NumberField Matrix Function Submodule Set

namespace New.Variety

section

variable {E n : Type} [Field E] [NumberField E] [Fintype n] [DecidableEq n] {g : GL n (𝔸f E)}

/-! ### Torsion classes of rational vectors -/

/-- The coordinates `g⁻¹ y` of the rational vectors `y` are dense in `(𝔸f E)ⁿ`. -/
lemma denseRange_frameCoords : DenseRange (frameCoords g) :=
  -- `frameCoords g` is the coordinatewise map `E → 𝔸f E`, of dense range, followed by `g⁻¹`.
  (MulAction.surjective g⁻¹).denseRange.comp (.piMap fun _ ↦ denseRange_algebraMap_finAdele)
    (by fun_prop)

/-- Every class in `(𝔸f / Ô)ⁿ` is the class of `g⁻¹ y` for a rational vector `y`. -/
lemma frameTorsionClass_surjective : Surjective (frameTorsionClass g) := fun t ↦
  -- each fibre of `torsionClass` is open and nonempty, so it meets the dense range of
  -- `frameCoords g`
  denseRange_frameCoords.exists_mem_open (isOpen_preimage_torsionClass {t}) (Quot.exists_rep t)

end

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {g g' : GL n (𝔸f E)}
  {V : Type} {S : AddSubgroup (AdelicTorsion E n)} {A : Matrix n n E} {y : n → E}
  [FinComplexSpace V] {Q : RealVectors E n ≃L[ℝ] V}

/-! ### The embedding by the CM type and the lattices -/

omit [Fintype n] [DecidableEq n] in
lemma toRealVectors_injective : Injective (toRealVectors (E := E) (n := n)) :=
  (cmEmbedding (E := E)).injective.comp_left

/-- `x` lies in `classLattice g S Q` if and only if it is `Q` of the CM embedding of a rational
vector `y` whose class lies in `S`. -/
lemma mem_classLattice {x : V} :
    x ∈ classLattice g S Q ↔ ∃ y : n → E, frameTorsionClass g y ∈ S ∧ Q (toRealVectors y) = x :=
  .rfl

omit [Fintype n] [DecidableEq n] in
/-- The image of `Eⁿ` under the CM embedding is dense in `(E ⊗ ℝ)ⁿ`. -/
lemma denseRange_toRealVectors : DenseRange (toRealVectors (E := E) (n := n)) :=
  .piMap fun _ ↦ denseRange_Φ

/-- The lattice `classLattice g ⊥ Q` of rational vectors `y` with `g⁻¹ y` integral is discrete in
`V`. -/
instance instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion : DiscreteTopology (classLattice g ⊥ Q) := by
  -- Restrict the finite coordinate to its compact integral box before projecting.
  let K : Set (n → 𝔸f E) := {x | ∀ j, x j ∈ Ô E}
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp
    (isCompact_pi_infinite fun _ : n ↦ isCompact_Ô)
  let f (p : V × K) (j : n) : (InfinitePlace E → ℂ) × 𝔸f E :=
    (Q.symm p.fst j, ((g : Matrix n n (𝔸f E)) *ᵥ p.snd.val) j)
  have hf : Continuous f := by
    dsimp only [f]
    fun_prop
  have h_inj : Function.Injective f := by
    intro p q h
    refine Prod.ext (Q.symm.injective (funext fun j ↦ congrArg Prod.fst (congrFun h j))) ?_
    apply Subtype.ext
    exact (Matrix.mulVec_injective_of_isUnit g.isUnit)
      (funext fun j ↦ congrArg Prod.snd (congrFun h j))
  let _ : DiscreteTopology (ratVectors E n) := isCovolOneLattice_ratVectors.toDiscreteTopology
  have h_rat : IsDiscrete (ratVectors E n : Set (n → 𝔸 E)) := ⟨inferInstance⟩
  have h_closed : IsClosed (ratVectors E n : Set (n → 𝔸 E)) :=
    AddSubgroup.isClosed_of_discreteTopology
  refine ((isDiscrete_image_of_isClosedMap (h_rat.preimage hf.continuousOn h_inj)
    (h_closed.preimage hf) isClosedMap_fst_of_compactSpace).mono ?_).to_subtype
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨(Q (toRealVectors y), ⟨frameCoords g y, torsionClass_eq_zero.mp hy⟩), ⟨y, ?_⟩, rfl⟩
  aesop (add simp frameCoords)

/-- A discrete `classLattice g S Q` is a full lattice in `V`: it spans `V` over `ℝ`. -/
instance instIsZLatticeRealClassLattice [DiscreteTopology (classLattice g S Q)] : IsZLattice ℝ (classLattice g S Q) := by
  -- The real span is closed, so it is enough to reach the dense set of rational points; each has
  -- a nonzero multiple in the lattice, since its class is torsion. The `w` with `Q w` in the
  -- real span form the preimage of a finite-dimensional subspace, hence a closed set.
  have h_closed : IsClosed ((span ℝ (classLattice g S Q : Set V)).comap
      (Q : RealVectors E n →ₗ[ℝ] V) : Set (RealVectors E n)) :=
    Submodule.isClosed_of_finiteDimensional _
  refine ⟨eq_top_iff'.mpr (Q.surjective.forall.mpr
    (isClosed_property denseRange_toRealVectors h_closed fun y ↦ ?_))⟩
  obtain ⟨m, hm, hy⟩ := exists_nsmul_adelicTorsion_eq_zero (frameTorsionClass g y)
  -- `m y` is a lattice vector, and `Q (m y) = m Q y`
  have h_class : frameTorsionClass g (m • y) ∈ S := by simp only [map_nsmul, hy, zero_mem]
  have h_image : ((Q : RealVectors E n →+ V).comp toRealVectors) (m • y) =
      (m : ℝ) • Q (toRealVectors y) := by
    simp [map_nsmul, Nat.cast_smul_eq_nsmul, -nsmul_eq_mul]
  exact (smul_mem_iff (span ℝ (classLattice g S Q : Set V)) (Nat.cast_ne_zero.mpr hm)).mp
    (subset_span ⟨m • y, h_class, h_image⟩)

end New.Variety

end PeriodLattice

end
