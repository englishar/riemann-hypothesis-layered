module

import Mathlib.Algebra.Order.Star.Rat
public import Strip.Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms
import Strip.Lib.Adelic.Reduction.DefiniteClassSums
import Strip.Lib.GLn.SchurModule.SchurNorm
import Strip.Lib.GLn.SchurModule.WeylKernel
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic

/-!
# Algebraic modular forms: delta forms, unitary translation and spanning by Hecke eigenforms

This file concerns algebraic modular forms. These are functions on a group that transform on the
left by a representation of a group `Γ` embedded in it, and on the right by a character of a level.
`New.levelSpace π K χ` is the space of vectors on which `K` acts through `χ`.

## Main definitions and results

* `New.deltaForm`: the form supported on one double coset, made from a vector. Its values are sums
  over the finite sets `New.transporter` (`New.deltaForm_apply`); `New.classSum_deltaForm` gives the
  class sum of its values under an invariant family of additive maps `W →+ ℂ`.
* `New.freeLevelEquiv`, `New.finrank_levelSpace_smoothFormRep`: at a sufficiently small level, also
  called free (all `New.classAut` trivial), forms are arbitrary families of values, so the dimension
  is the class number times `finrank ℂ W`.
* `New.Space.exists_isUnitary_formTranslation`: right translation `New.Space.formTranslation` on the
  forms `New.Space.forms` of weight `κ` has an invariant positive definite scalar product.
* `New.Space.finite_formTranslation_levelSpace`: the eigenforms of an open level for
  `New.Space.formTranslation` form a finite-dimensional space.
* `New.hasHeckePolyAt_iff`: a form has a Hecke polynomial at a split place exactly when it is
  spherical there and an eigenvector of the Hecke operators there, the polynomial being formed from
  the eigenvalues.
* `New.le_span_isSphericalOff`: a finite-dimensional Hecke-stable space of forms fixed by the
  integral points trivial at `S` is spanned by simultaneous eigenforms.

Notions from other files:
* `New.Space E n ε`: a hermitian space with a point, given by a matrix J over a field E with a CM
  structure (`CMType E`) and x in GL_n(𝔸) with xᴴJx equal to diag(ε) at the infinite places and 1 at
  the finite places; the signs `ε = 1` give the definite spaces.
* `New.Space.forms`: Algebraic modular forms of weight κ on a definite space V: functions f on G_f
  with open right stabiliser and f(γg) = ρ_κ(γ)f(g) for rational γ, ρ_κ = `New.Space.weightRep` for
  a weight κ : `New.Weight E`; values lie in `WeylIndex n κ.1 → ℂ`.
* `New.HasFiniteType Γ K`: `K` is compact and open, `Γ \ G / K` is finite and every group
  `New.classAut Γ K g`, which is `Γ ∩ g K g⁻¹`, is finite.
* `New.classSum Γ K f`: the sum over the classes `c`, with representative `g_c`, of
  `f g_c / #(Γ ∩ g_c K g_c⁻¹)`.

## Relation to the literature

Known result: Finite dimension of spaces of algebraic modular forms and the Hecke eigenforms
spanning them. Related files: `Strip.Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms` and, for congruence
subgroups and level structures, `Strip.Lib.Adelic.Unitary.CongruenceLevels`.
-/

@[expose] public section

/-!
## Algebraic forms of a level: delta forms, values on classes, dimension

Algebraic forms on a group `G` are defined for a homomorphism `e : Γ →* G` (assumed injective from
the delta forms on), a representation `ρ` of `Γ` on a complex vector space `W`, a level `K ≤ G` and
a character `χ` of `K`. They are the vectors of `New.levelSpace` for the representation
`New.smoothFormRep` of `G` by right translation. Each form is a smooth function `φ : G → W`. For an
element `φ` of the subtype `levelSpace (smoothFormRep e ρ) K χ`, `φ.val.val` is the function.
-/

namespace New

open DoubleCoset Finset Function LinearMap HasFiniteType Module

variable {G Γ W : Type*} [Group G] [Group Γ] {K : Subgroup G} [AddCommGroup W] [Module ℂ W]
  {e : Γ →* G} {ρ : Representation ℂ Γ W} {χ : K →* ℂ} [TopologicalSpace G]

/-- Let `φ : G → W` be a smooth form (left equivariant for `e` and `ρ`, with open right stabiliser)
on which `K` acts by right translation through `χ`. Then `φ (e γ * g * k) = χ k • ρ γ (φ g)`. -/
lemma levelSpace_smoothFormRep_apply [IsTopologicalGroup G] {φ : SmoothForm e ρ}
    (hφ : φ ∈ levelSpace (smoothFormRep e ρ) K χ) (γ : Γ) (g : G) (k : K) :
    φ.val (e γ * g * k) = χ k • ρ γ (φ.val g) := by
  rw [← φ.property.right γ g]
  exact congrFun (congrArg Subtype.val (hφ k)) (e γ * g)

/-- Let `e : Γ →* G` be a homomorphism, `ρ` a representation of `Γ` on `W` and `χ` a character of
the subgroup `K`, and let `r` be a system of representatives of the double cosets `e(Γ) \ G / K`.
Two forms of level `(K, χ)`, that is, smooth `φ : G → W` with `φ (e γ * g * k) = χ k • ρ γ (φ g)`,
are equal if they agree at every representative `r c`. -/
lemma levelSpace_ext_doubleCosets [IsTopologicalGroup G] {r : DoubleCosets e.range K → G}
    (hr : ∀ c : DoubleCosets e.range K, DoubleCoset.mk e.range K (r c) = c)
    {φ ψ : levelSpace (smoothFormRep e ρ) K χ}
    (h_rep : ∀ c : DoubleCosets e.range K, φ.val.val (r c) = ψ.val.val (r c)) : φ = ψ := by
  -- Every `y` is some `e γ * r c * k`, and `levelSpace_smoothFormRep_apply` gives the value there
  -- from that at `r c`.
  ext y
  obtain ⟨c, γ, k, rfl⟩ := exists_eq_map_mul_rep_mul e K hr y
  simp [levelSpace_smoothFormRep_apply φ.property, levelSpace_smoothFormRep_apply ψ.property, h_rep]

variable (e ρ χ) in
/-- For points `r c` of `G` indexed by the double cosets `c` in `e(Γ) \ G / K`, the linear map
sending a form `φ` of level `(K, χ)` to the family of its values `c ↦ φ (r c)`. -/
def evalClassReps [IsTopologicalGroup G] (r : DoubleCosets e.range K → G) :
    levelSpace (smoothFormRep e ρ) K χ →ₗ[ℂ] DoubleCosets e.range K → W :=
  ((funLeft ℂ W r).domRestrict (SmoothForm e ρ)).domRestrict (levelSpace (smoothFormRep e ρ) K χ)

/-- Evaluation of forms of level `(K, χ)` at representatives `r c` of the double cosets `c` in
`e(Γ) \ G / K` is injective. -/
lemma evalClassReps_injective [IsTopologicalGroup G] {r : DoubleCosets e.range K → G}
    (hr : ∀ c : DoubleCosets e.range K, DoubleCoset.mk e.range K (r c) = c) :
    Function.Injective (evalClassReps e ρ χ r) :=
  fun _ _ h_eval ↦ levelSpace_ext_doubleCosets hr (congrFun h_eval)

/-- The trivial character is trivial near `1`. -/
instance instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_lib : Fact ((1 : K →* ℂ) =ᶠ[nhds 1] 1) := ⟨.rfl⟩

variable (e ρ χ)
  [o : Fact (χ =ᶠ[nhds 1] 1)] -- `χ` is trivial near `1`
  [H : HasFiniteType e.range K] -- `K` is compact open, with finitely many classes and finite
                                -- stabilisers
  [i : Fact (Injective e)] -- `e` is injective

omit H i in
/-- Let `K` be an open subgroup of `G` and `χ` a character of `K` that is trivial near `1` (given as
a `Fact`). A function `f : G → W` on which each `k ∈ K` acts by right translation (`rightRegular`)
as multiplication by `χ k` is smooth, that is, has an open right stabiliser. -/
lemma mem_smoothFunctions_of_eigen [IsTopologicalGroup G] (hK : IsOpen (K : Set G)) {f : G → W}
    (hf : ∀ k : K, rightRegular ℂ G W k f = χ k • f) :
    f ∈ (smoothFunctions ℂ).toSubmodule := by
  -- The elements of `K` near `1` have `χ k = 1`, so they fix `f`; and `K` is open in `G`.
  have h_fix : ∀ᶠ k : K in nhds 1, (k : G) ∈ rightStabilizer f := by
    filter_upwards [o.out] with k (hk : χ k = 1) g
    simpa [hk] using congrFun (hf k) g
  exact (rightStabilizer f).isOpen_of_mem_nhds (hK.isOpenMap_subtypeVal.nhds_le 1 h_fix)

/-! ### Forms supported on one class -/

variable (K) in
/-- For injective `e` and `K` of finite type for `e(Γ)`, the finite set of the `γ : Γ` with
`x⁻¹ * e γ * y ∈ K`. -/
noncomputable def transporter (x y : G) : Finset Γ :=
  (exists_transporter e.range i.out .rfl K x y).choose

open scoped Classical in
variable {e} in
/-- The two properties of `transporter K e x y` given by `exists_transporter`: its elements and
their number. -/
lemma mem_transporter_iff_and_card (x y : G) :
    (∀ γ : Γ, γ ∈ transporter K e x y ↔ e γ ∈ e.range ∧ x⁻¹ * e γ * y ∈ K) ∧
      #(transporter K e x y) = if DoubleCoset.mk e.range K x = DoubleCoset.mk e.range K y then
        Nat.card (classAut e.range K x) else 0 :=
  (exists_transporter e.range i.out e.coe_range.subset K x y).choose_spec

variable {e} in
/-- Characterises membership in `transporter K e x y` as `x⁻¹ * e γ * y ∈ K`
when `e` is injective. -/
lemma mem_transporter {x y : G} {γ : Γ} : γ ∈ transporter K e x y ↔ x⁻¹ * e γ * y ∈ K := by
  rw [(mem_transporter_iff_and_card x y).left γ, and_iff_right ⟨γ, rfl⟩]

open scoped Classical in
/-- Let `e` be injective and `(e(Γ), K)` of finite type. Then the set `transporter K e x y` of the
`γ : Γ` with `x⁻¹ * e γ * y ∈ K` has as many elements as the stabiliser
`classAut e.range K x = e(Γ) ∩ x K x⁻¹` if `x` and `y` lie in the same double coset. It is empty
otherwise. -/
lemma card_transporter (x y : G) :
    #(transporter K e x y) = if DoubleCoset.mk e.range K x = DoubleCoset.mk e.range K y then
      Nat.card (classAut e.range K x) else 0 :=
  (mem_transporter_iff_and_card x y).right

open scoped Classical in
/-- The function `y ↦ ∑ χ (x⁻¹ * e γ * y) • ρ γ⁻¹ v`, summed over the `γ` with
`x⁻¹ * e γ * y ∈ K`, as a linear map in `v`. -/
noncomputable def deltaFun (x : G) : W →ₗ[ℂ] G → W :=
  .pi fun y : G ↦ ∑ γ ∈ transporter K e x y,
    if h : x⁻¹ * e γ * y ∈ K then χ ⟨x⁻¹ * e γ * y, h⟩ • ρ γ⁻¹ else 0

open scoped Classical in
omit o in
/-- The value of `deltaFun e ρ χ x v` at `y`, as a sum over the `γ` with `x⁻¹ * e γ * y ∈ K`. -/
lemma deltaFun_apply (x : G) (v : W) (y : G) :
    deltaFun e ρ χ x v y = ∑ γ ∈ transporter K e x y,
      if h : x⁻¹ * e γ * y ∈ K then χ ⟨x⁻¹ * e γ * y, h⟩ • ρ γ⁻¹ v else 0 := by
  simp [deltaFun, DFunLike.dite_apply]

omit o in
/-- Right translation by `k ∈ K` multiplies `deltaFun e ρ χ x v` by `χ k`. -/
lemma rightRegular_deltaFun (x : G) (v : W) (k : K) :
    rightRegular ℂ G W k (deltaFun e ρ χ x v) = χ k • deltaFun e ρ χ x v := by
  ext y
  have h_mem (γ : Γ) : x⁻¹ * e γ * (y * k) ∈ K ↔ x⁻¹ * e γ * y ∈ K := by
    rw [← mul_assoc, K.mul_mem_cancel_right k.property]
  have h_set : transporter K e x (y * k) = transporter K e x y := by
    simp [Finset.ext_iff, mem_transporter, h_mem]
  rw [rightRegular_apply_apply, Pi.smul_apply, deltaFun_apply, deltaFun_apply, h_set, smul_sum]
  refine sum_congr rfl fun γ hγ ↦ ?_
  have h_char : χ ⟨x⁻¹ * e γ * (y * k), (h_mem γ).2 (mem_transporter.1 hγ)⟩ =
      χ k * χ ⟨x⁻¹ * e γ * y, mem_transporter.1 hγ⟩ := by
    rw [mul_comm, ← map_mul]
    exact congrArg χ (Subtype.ext (mul_assoc _ y k.val).symm)
  simp [mem_transporter.1 hγ, (h_mem γ).2 (mem_transporter.1 hγ), h_char, mul_smul]

omit o in
/-- The function `deltaFun e ρ χ x v` is left equivariant under `Γ`. -/
lemma deltaFun_map_mul (x : G) (v : W) (γ : Γ) (y : G) :
    deltaFun e ρ χ x v (e γ * y) = ρ γ (deltaFun e ρ χ x v y) := by
  -- Right multiplication by `γ` matches the terms at `e γ * y` with those at `y`.
  rw [deltaFun_apply, deltaFun_apply, _root_.map_sum]
  refine sum_equiv (.mulRight γ) (fun δ ↦ by simp [mem_transporter, mul_assoc]) fun δ hδ ↦ ?_
  simp_all [mem_transporter, mul_assoc]

variable [IsTopologicalGroup G]

/-- The linear map sending `v` to the form of level `(K, χ)` supported on the double coset
`e(Γ) x K` whose value at `y` is the sum of `χ (x⁻¹ * e γ * y) • ρ γ⁻¹ v` over the `γ` with
`x⁻¹ * e γ * y ∈ K`. With `γ⁻¹` in place of `γ`, this is the sum of `χ (x⁻¹ * e γ⁻¹ * y) • ρ γ v`
over the `γ` with `x⁻¹ * e γ⁻¹ * y ∈ K`. -/
noncomputable def deltaForm (x : G) : W →ₗ[ℂ] levelSpace (smoothFormRep e ρ) K χ :=
  .codRestrict (levelSpace (smoothFormRep e ρ) K χ)
    (.codRestrict (SmoothForm e ρ) (deltaFun e ρ χ x) fun v ↦
      ⟨mem_smoothFunctions_of_eigen χ H.isOpen (rightRegular_deltaFun e ρ χ x v),
        deltaFun_map_mul e ρ χ x v⟩)
    fun v k ↦ Subtype.ext (rightRegular_deltaFun e ρ χ x v k)

open scoped Classical in
/-- The value at `y` of `deltaForm e ρ χ x v`, the form of level `(K, χ)` supported on `e(Γ) x K`,
is a sum over the `γ` in `transporter K e x y`, the finite set of `γ : Γ` with `x⁻¹ * e γ * y ∈ K`.
The summand is `χ (x⁻¹ * e γ * y) • ρ γ⁻¹ v`. -/
lemma deltaForm_apply (x : G) (v : W) (y : G) :
    (deltaForm e ρ χ x v).val.val y = ∑ γ ∈ transporter K e x y,
      if h : x⁻¹ * e γ * y ∈ K then χ ⟨x⁻¹ * e γ * y, h⟩ • ρ γ⁻¹ v else 0 :=
  deltaFun_apply e ρ χ x v y

/-- If every stabiliser `classAut e.range K g = e(Γ) ∩ g K g⁻¹` is trivial (a free level) and `r` is
a system of representatives of `e(Γ) \ G / K`, the sum over the classes `c` of the forms
`deltaForm e ρ χ (r c) (f c)` supported on `c` takes the value `f d` at `r d`. -/
lemma sum_deltaForm_apply_rep (h_free : ∀ g : G, classAut e.range K g = ⊥)
    {r : DoubleCosets e.range K → G}
    (hr : ∀ c : DoubleCosets e.range K, DoubleCoset.mk e.range K (r c) = c)
    (f : DoubleCosets e.range K → W) (d : DoubleCosets e.range K) :
    (∑ c : DoubleCosets e.range K, deltaForm e ρ χ (r c) (f c)).val.val (r d) = f d := by
  -- The value is a sum over the classes `c` and the `γ` with `(r c)⁻¹ * e γ * r d ∈ K`. Only the
  -- term `c = d`, `γ = 1` is there.
  have h_off (c : DoubleCosets e.range K) (hc : c ≠ d) : transporter K e (r c) (r d) = ∅ := by
    rw [← card_eq_zero, card_transporter, ite_eq_right (by rwa [hr, hr])]
  have h_diag : transporter K e (r d) (r d) = {1} := (eq_of_subset_of_card_le
    (by simp [mem_transporter]) (by rw [card_transporter, ite_eq_left rfl]; simp [h_free])).symm
  simp only [Submodule.coe_sum, Finset.sum_apply, deltaForm_apply]
  rw [Fintype.sum_eq_single d fun c hc ↦ by rw [h_off c hc, sum_empty], h_diag]
  simp [← K.one_def]

/-- If every stabiliser `classAut e.range K g` is trivial, evaluation at representatives `r c` of
the double cosets `c` in `e(Γ) \ G / K` is a linear isomorphism from the forms of level `(K, χ)` to
the `W`-valued functions on the double cosets. The inverse sends `f` to the sum of the forms
`deltaForm e ρ χ (r c) (f c)`. -/
noncomputable def freeLevelEquiv (h_free : ∀ g : G, classAut e.range K g = ⊥)
    {r : DoubleCosets e.range K → G}
    (hr : ∀ c : DoubleCosets e.range K, DoubleCoset.mk e.range K (r c) = c) :
    levelSpace (smoothFormRep e ρ) K χ ≃ₗ[ℂ] DoubleCosets e.range K → W where
  toLinearMap := evalClassReps e ρ χ r
  invFun f := ∑ c : DoubleCosets e.range K, deltaForm e ρ χ (r c) (f c)
  left_inv φ :=
    levelSpace_ext_doubleCosets hr (sum_deltaForm_apply_rep e ρ χ h_free hr
      (evalClassReps e ρ χ r φ))
  right_inv f := funext (sum_deltaForm_apply_rep e ρ χ h_free hr f)

variable {e ρ χ}

/-! ### Dimension -/

/-- Forms embed in the `W`-valued functions on the finite set of classes, by their values at
representatives, so they span a finite-dimensional space. -/
instance finite_levelSpace_smoothFormRep [Module.Finite ℂ W] :
    Module.Finite ℂ (levelSpace (smoothFormRep e ρ) K χ) :=
  .of_injective (evalClassReps e ρ χ Quot.out) (evalClassReps_injective Quot.out_eq)

/-- Let `e : Γ →* G` be injective, `K` a level of finite type for `e(Γ)` (`New.HasFiniteType`), `χ`
a character of `K` trivial near `1` and `ρ` a finite-dimensional representation of `Γ` on `W`. If
all stabilisers `classAut e.range K g = e(Γ) ∩ g K g⁻¹` are trivial, the space of smooth
`φ : G → W` with `φ (e γ * g * k) = χ k • ρ γ (φ g)` has dimension the number of double cosets
`e(Γ) \ G / K` times the dimension of `W`. -/
lemma finrank_levelSpace_smoothFormRep [Module.Finite ℂ W]
    (h_free : ∀ g : G, classAut e.range K g = ⊥) :
    finrank ℂ (levelSpace (smoothFormRep e ρ) K χ) =
      Nat.card (DoubleCosets e.range K) * finrank ℂ W := by
  simp [(freeLevelEquiv e ρ χ h_free Quot.out_eq).finrank_eq, finrank_pi_fintype]

end New
