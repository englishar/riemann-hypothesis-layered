module

import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Topology.MetricSpace.Ultra.Pi
public import Strip.Lib.Adelic.AutomorphicForms.HeckeEigenforms
public import Strip.Lib.Adelic.Adeles.StrongApproximation
public import Strip.Lib.Adelic.Reduction.DefiniteClassSums
public import Strip.Lib.GLn.SchurModule.GramMatrix
import Strip.Lib.GLn.SchurModule.SchurNorm
import Strip.Lib.GLn.SchurModule.WeylKernel
import Strip.Lib.General.LinearAlgebra.MatrixNormBounds
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import TauCeti.NumberTheory.Padics.Cardinality
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.Topology.Algebra.Nonarchimedean.Completion
import TauCeti.RingTheory.Huber.Pair
import TauCeti.RingTheory.Perfectoid.Integral.Basic
import TauCeti.RingTheory.Perfectoid.PreTilt.Map
import TauCeti.RingTheory.WittVector.Cyclotomic
public import Twist.Lib.Adelic.AutomorphicForms.PAdicGauge
public import Galois.Interface.Lib.GLn.SchurModule.WeylKernel

/-! # `Strip.Lib.Adelic.AutomorphicForms.PAdicGauge`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.Adelic.AutomorphicForms.PAdicGauge`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Adelic.AutomorphicForms.PAdicGauge` for the overview. -/

@[expose] public section

noncomputable section

namespace New

open Matrix NumberField MvPolynomial ComplexConjugate ComplexOrder Subgroup Real «GL» Finset

section

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]

/-! ### Forms of a level and the class sum metric -/

/-- The Cauchy–Schwarz inequality for class sums of any level `K`. Let `σ` be an automorphism of
`ℂ` and `σ' = conj ∘ σ ∘ conj`. The image under `σ` of the class sum of the Gram pairings of `φ g`
and `φ' g` has absolute value at most the norm of `φ` at `σ'` times the norm of `φ'` at `σ`; the
norm at `σ` is the square root of the class sum of the squared norms of the images under `σ`. -/
lemma norm_map_stdClassSum_gramForm_le {κ : InfinitePlace E → ℕ → ℕ} (K : Subgroup (Gf E n))
    [IsLevel K] (σ : ℂ ≃+* ℂ) (φ φ' : Gf E n → WeylIndex n κ → ℂ) :
    ‖σ (stdClassSum K fun g : Gf E n ↦ gramForm (φ g) (φ' g))‖ ≤
      √(stdClassSum K fun g : Gf E n ↦
          weylNormSq (((starRingAut.trans σ).trans starRingAut) ∘ φ g)) *
        √(stdClassSum K fun g : Gf E n ↦ weylNormSq (σ ∘ φ' g)) := by
  set σ' : ℂ ≃+* ℂ := (starRingAut.trans σ).trans starRingAut with hσ'
  -- The Gram matrix has integer entries, so `σ` passes through the pairing.
  have h_map (u v : WeylIndex n κ → ℂ) : σ (gramForm u v) = gramForm (σ' ∘ u) (σ ∘ v) := by
    simp [hσ', gramForm_apply, dotProduct, mulVec]
  have h_nonneg (N : ℕ) (ξ : WeylIndex n κ → ℂ) : 0 ≤ (N : ℚ)⁻¹ • weylNormSq ξ := by
    simp [Rat.smul_def, mul_nonneg]
  -- Cauchy–Schwarz for the Gram matrix at each class, then for the sum over the classes.
  have h_class (N : ℕ) (u v : WeylIndex n κ → ℂ) : ‖σ ((N : ℚ)⁻¹ • gramForm u v)‖ ≤
      √((N : ℚ)⁻¹ • weylNormSq (σ' ∘ u)) * √((N : ℚ)⁻¹ • weylNormSq (σ ∘ v)) := by
    have h_cs : ‖gramForm (σ' ∘ u) (σ ∘ v)‖ ^ 2 ≤ weylNormSq (σ ∘ v) * weylNormSq (σ' ∘ u) := by
      simpa [weylNormSq, gramForm_apply] using
        posDef_cauchy_schwarz weylGramOver_posDef (σ' ∘ u) (σ ∘ v)
    rw [← sqrt_mul (h_nonneg N _)]
    refine le_sqrt_of_sq_le ?_
    calc ‖σ ((N : ℚ)⁻¹ • gramForm u v)‖ ^ 2
      _ = (N : ℝ)⁻¹ ^ 2 * ‖gramForm (σ' ∘ u) (σ ∘ v)‖ ^ 2 := by
        simp [h_map, Rat.smul_def, mul_pow]
      _ ≤ (N : ℝ)⁻¹ ^ 2 * (weylNormSq (σ ∘ v) * weylNormSq (σ' ∘ u)) := by gcongr
      _ = _ := by simp only [Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]; ring
  let m (c : DoubleCosets (stdSpace E n).Γf K) : ℕ := Nat.card (classAut (stdSpace E n).Γf K c.out)
  simp_rw [classSum, finsum_eq_sum_of_fintype, map_sum]
  calc
    _ ≤ ∑ c, √((m c : ℚ)⁻¹ • weylNormSq (σ' ∘ φ c.out)) *
          √((m c : ℚ)⁻¹ • weylNormSq (σ ∘ φ' c.out)) :=
      (norm_sum_le _ _).trans (sum_le_sum fun c _ ↦ h_class (m c) _ _)
    _ ≤ _ := sum_sqrt_mul_sqrt_le _ (fun _ ↦ h_nonneg _ _) fun _ ↦ h_nonneg _ _

end

namespace LevelPlaces

section

variable {E : Type} [Field E] [NumberField E] [IsCMField E] (P : LevelPlaces E)

/-- The level places are disjoint from their complex conjugates. -/
lemma isConjDisjoint_places : P.places.IsConjDisjoint := Set.disjoint_left.2
  fun {_} ⟨i, hi⟩ ⟨j, hj⟩ ↦ P.apart.star_ne i j ((congrArg star hi).trans hj.symm)

end

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {S : LevelPlaces E}
  {H : Subgroup (∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i)))} {χ : H →* ℂ}
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}

section InnerProduct

variable (σ : ℂ ≃+* ℂ) (φ φ' : S.LevelForm H χ κ e)

/-- A form is spherical (fixed by every element of `New.maxCompactAt n w`) at every place `w` such
that neither `w` nor `w̄` is a place of `S`. -/
lemma LevelForm.mem_sphericalAt {w : FinPlace E} (hS : w ∉ S.places.conjClosure) :
    φ.val ∈ sphericalAt (algFormRep κ e) w := by
  intro k
  simp [φ.algFormRep_eq_self_of_mem (maxCompactAt_le_levelOf hS k.property)]

/-- Evaluates a level form `φ` at `g` as `Rows.evalForm g φ` by definition. -/
lemma _root_.New.Rows.apply_eq_evalForm (g : Gf E n) : φ g = Rows.evalForm g φ := rfl

/-- The character `χ` of the finite group `H`, read on the level, has values of finite order. -/
lemma isOfFinOrder_level_char (k : levelOf S.placeAt H) :
    IsOfFinOrder (χ.comp (levelOf.reduction S.placeAt H) k) :=
  χ.isOfFinOrder (isMulTorsion_of_finite _)

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {S : LevelPlaces E}
  {H : Subgroup (∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i)))} {χ : H →* ℂ} in
instance instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall : Fact (χ.comp (levelOf.reduction S.placeAt H) =ᶠ[nhds 1] 1) := by
  -- The character is trivial on the open level of the trivial subgroup.
  refine ⟨.mono (((isOpen_levelOf (w := S.placeAt) (H := ⊥)).preimage
    continuous_subtypeVal).mem_nhds (by simp)) fun k hk ↦ ?_⟩
  simp [show levelOf.reduction S.placeAt H k = 1 from Subtype.ext (mem_levelOf.mp hk).2]

/-- Let φ, ψ be forms of the level cut out by H, σ ∈ Aut ℂ, p a permutation of the infinite places
carrying the diagrams κ of φ to those of ψ, and write p also for the induced bijection of the
coordinate indices. If for all g, i we have σ(φ(g)_i) = c·a(g)·ψ(g)_{p i},
conj σ(conj φ(g)_i) = c'·a'(g)·ψ(g)_{p i} and a(g)·conj a'(g) = 1, then
σ⟨φ, φ⟩ = conj(c')·c·⟨ψ, ψ⟩. -/
lemma map_inner_self_eq {χ' : H →* ℂ} {e' : InfinitePlace E → ℤ}
    {p : InfinitePlace E ≃ InfinitePlace E} {c c' : ℂ}
    {ψ : S.LevelForm H χ' (fun τ : InfinitePlace E ↦ κ (p.symm τ)) e'} {a a' : Gf E n → ℂ}
    (hφ : ∀ (g : Gf E n) (i : WeylIndex n κ), σ (φ g i) = c * a g * ψ g (p.piCongrLeft' _ i))
    (hφ_star : ∀ (g : Gf E n) (i : WeylIndex n κ),
      star (σ (star (φ g i))) = c' * a' g * ψ g (p.piCongrLeft' _ i))
    (ha : ∀ g : Gf E n, a g * star (a' g) = 1) :
    σ (inner ℂ φ φ) = star c' * c * inner ℂ ψ ψ := by
  set f : WeylIndex n κ ≃ WeylIndex n fun τ : InfinitePlace E ↦ κ (p.symm τ) := p.piCongrLeft' _
  -- Expand both class sums in coordinates, reindexed by `f`, which preserves the Gram matrix;
  -- the factors `a g` and `star (a' g)` cancel.
  have h_star (g : Gf E n) (i : WeylIndex n κ) :
      σ (conj (φ g i)) = conj c' * conj (a' g) * conj (ψ g (f i)) := by
    simpa [f] using congrArg star (hφ_star g i)
  have h_gram (g : Gf E n) :
      σ (gramForm (φ g) (φ g)) = star c' * c * gramForm (ψ g) (ψ g) := by
    simp only [gramForm_apply, dotProduct, mulVec, mul_sum, reindex_equiv f, map_sum, map_mul,
      map_intCast, Matrix.map_apply, Pi.star_apply, RCLike.star_def,
      weylGram_eq_submatrix κ p, Matrix.submatrix_apply, hφ, h_star]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    have ha_conj : a g * conj (a' g) = 1 := ha g
    linear_combination (conj c' * c * conj (ψ g (f x)) *
      (weylGram (fun _ ↦ n) (fun τ ↦ κ (p.symm τ)) (f x) (f y) : ℂ) * ψ g (f y)) * ha_conj
  simp_rw [LevelForm.inner_eq_stdClassSum, map_classSum, mul_classSum, h_gram]

end InnerProduct

namespace LevelForm

section Sizes

variable (φ φ' : S.LevelForm H χ κ e) (σ : ℂ ≃+* ℂ) {l : ℕ} [Fact l.Prime] (j : PadicPlace l)

/-! ### Archimedean and l-adic sizes of inner products -/

/-- Cauchy–Schwarz for conjugates: for forms φ, φ' of one level and σ ∈ Aut ℂ, we have |σ⟨φ',
φ⟩| ≤ ‖φ‖_σ·‖φ'‖_{σ'}, where σ' = conj ∘ σ ∘ conj and ‖φ‖²_σ = `φ.normSqAt σ` is the class sum of
the squared Gram norms of the vectors σ(φ(g)). This is `New.norm_map_stdClassSum_gramForm_le` for
the values of the two forms. -/
lemma norm_map_inner_le :
    ‖σ (inner ℂ φ' φ)‖ ≤
      √(φ.normSqAt σ) * √(φ'.normSqAt ((starRingAut.trans σ).trans starRingAut)) := by
  rw [inner_eq_stdClassSum, mul_comm]
  exact norm_map_stdClassSum_gramForm_le (levelOf S.placeAt H) σ φ' φ

end Sizes

end LevelForm

end LevelPlaces

end New

/-!
## Integrality and size of class sums

Arithmetic of class sums `New.classSum Γ K f = ∑ f g / #Aut g` over `Γ \ G / K`, for functions with
values in a weight module `New.WeylIndex V κ → ℂ`.
-/

namespace New.Rows

open NumberField HasFiniteType Nat

variable {E V : Type} [Field E] [CMType E] [Fintype V] [DecidableEq V] {p : ℕ} [Fact p.Prime]
  {κ : InfinitePlace E → ℕ → ℕ} {G : Type*} [Group G] [TopologicalSpace G] {Γ K : Subgroup G}
  [HasFiniteType Γ K] {B : ℝ} {f : G → WeylIndex V κ → ℂ}

/-- If every `c • f x` has gauge at most one at `g` and `A` is divisible by the orders of all
stabilisers `classAut Γ K x`, then `A * c` times the class sum of `f` has gauge at most one at
`g`. -/
lemma weylGauge_classSum_le_one (g : Gf E V) {e : InfinitePlace E → ℤ} {A : ℕ} [PadicPlace p]
    (hA : ∀ x : G, Nat.card (classAut Γ K x) ∣ A) {c : ℂ}
    (hf : ∀ x : G, weylGauge κ e g (c • f x) ≤ 1) :
    weylGauge κ e g ((A * c) • classSum Γ K f) ≤ 1 := by
  -- The vectors `ξ` with `c • ξ` of gauge at most one form an additive submonoid, because the
  -- gauge is ultrametric, and `A` clears the denominators of the class sum (`smul_classSum_mem`).
  let S : AddSubmonoid (WeylIndex V κ → ℂ) :=
    { carrier := {ξ | weylGauge κ e g (c • ξ) ≤ 1}
      add_mem' := fun {ξ η} hξ hη ↦ by
        simpa [smul_add] using (weylGauge_add_le_max g (c • ξ) (c • η)).trans (max_le hξ hη)
      zero_mem' := by simp [weylGauge] }
  rw [mul_comm, mul_smul, cast_smul_eq_nsmul]
  exact smul_classSum_mem S hA hf

/-- If the conjugate by `σ` of every `f x` has norm at most `B`, that of the class sum of `f` has
norm at most `B` times the number of double cosets. -/
lemma sqrt_weylNormSq_classSum_le (σ : ℂ ≃+* ℂ) (hf : ∀ x : G, √(weylNormSq (σ ∘ f x)) ≤ B) :
    √(weylNormSq (σ ∘ classSum Γ K f)) ≤ Nat.card (DoubleCosets Γ K) * B := by
  -- Triangle inequality over the classes; the rational weight `1 / #classAut` is fixed by `σ`,
  -- comes out of the norm as a factor, and is at most one.
  calc
    _ ≤ ∑ c : DoubleCosets Γ K,
        (Nat.card (classAut Γ K c.out) : ℝ)⁻¹ * √(weylNormSq (σ ∘ f c.out)) := by
      grw [classSum, finsum_eq_sum_of_fintype, sqrt_weylNormSq_sum_le]
      simp [← algebraMap_smul ℂ]
    _ ≤ ∑ _ : DoubleCosets Γ K, 1 * B := by grw [cast_inv_le_one, hf]
    _ = _ := by simp

end New.Rows

end
