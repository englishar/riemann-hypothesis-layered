module

public import Mathlib.Topology.Connected.Separation
public import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Data.Finset.Functor
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.NumberTheory.NumberField.Countable
public import Strip.New.Spanning.Frames.StandardLevel
public import Twist.New.Spanning.MainTerm.GlobalSieve
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Strip.Lib.General.Algebra.AbsIntegrallyClosed
public import Strip.New.Spanning.MainTerm.FillingLevel
public import Twist.Lib.Adelic.Adeles.SemilocalProducts

/-! # `Strip.New.Spanning.MainTerm.FillingLevel`: `Twist` part

The `Twist`-layer declarations of `Strip.New.Spanning.MainTerm.FillingLevel`, split out of it in the layered
refactor (stage 3). See `Strip.New.Spanning.MainTerm.FillingLevel` for the overview. -/

@[expose] public section

namespace New.Filling

open NumberField MeasureTheory Matrix ENNReal Fintype Floors FloorGroups Function
  ComplexOrder SemilocalField Measure Filter Complex Set

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape}

/-! ### Orbit sums, the set of entries and the projection to `T` -/

section

variable (S : Filling E 𝔰) (T : Finset (FinPlace E)) [T.StarStable]

/-- The sum of the amplitudes of `u γ u'⁻¹`, for the Bessel function named by `side` (full or cut),
over the pairs `(u, u')` of rational points of the unipotent group 𝖴 for which `u γ u'⁻¹` lies over
the block `(c, s, c')`. -/
noncomputable def cosetAmplitude (side : FullOrCut) (c : S.Classes) (s : S.ResidueGL)
    (c' : S.Classes) (γ : S.G E) : EuclideanSpace ℂ (S.BesselCoord × S.BesselCoord) :=
  ∑' x : (S.ratMiddle E).besselU × (S.ratMiddle E).besselU,
    (S.termsOver c s c').indicator (S.amplitude side c c') (x.1.val * γ * x.2.val⁻¹)

/-- The nonzero integers `δ` of `E` with `‖δ‖ ^ 2 ≤ b ^ (270 n ^ 2)` at every infinite place. The
nonzero leading minors of a term with nonzero cut amplitude are such integers
(`New.Filling.leadingMinor_mem_boundedNonzeroIntegers`). -/
def boundedNonzeroIntegers : Set E :=
  {δ : E | δ ≠ 0 ∧ IsIntegral ℤ δ ∧ ∀ v : InfinitePlace E, ‖Φ v δ‖ ^ 2 ≤ S.b ^ (270 * 𝔰.n ^ 2)}

/-- The set `S.boundedNonzeroIntegers` is finite. It consists of the nonzero integers `δ` of `E`
with `‖δ‖ ^ 2 ≤ b ^ (270 n ^ 2)` at every infinite place of `E`. -/
lemma finite_boundedNonzeroIntegers : S.boundedNonzeroIntegers.Finite := by
  refine (Embeddings.finite_of_norm_le E ℂ √(S.b ^ (270 * 𝔰.n ^ 2))).subset ?_
  rintro δ ⟨-, h_int, h_le⟩
  refine ⟨h_int, fun φ ↦ Real.le_sqrt_of_sq_le ?_⟩
  rw [← InfinitePlace.apply, ← mk_Φ (InfinitePlace.mk φ), InfinitePlace.apply]
  exact h_le _

/-- There are finitely many quotients of two elements of `boundedNonzeroIntegers`. -/
lemma finite_quotient_boundedNonzeroIntegers :
    {t : Eˣ | ∃ δ ∈ S.boundedNonzeroIntegers, ∃ δ' ∈ S.boundedNonzeroIntegers, δ / δ' = t}.Finite :=
  Finite.preimage (f := Units.val) Units.val_injective.injOn
    (S.finite_boundedNonzeroIntegers.image2 (fun δ δ' : E ↦ δ / δ') S.finite_boundedNonzeroIntegers)

/-- The finite set 𝒯 of entries: the quotients of two elements of `boundedNonzeroIntegers`. -/
noncomputable def entrySet : Finset Eˣ := S.finite_quotient_boundedNonzeroIntegers.toFinset

/-- A finite adele is integral off T for all sufficiently large finite sets T of finite places. -/
lemma eventually_mem_integralOff (a : 𝔸f E) :
    ∀ᶠ T : Finset (FinPlace E) in Filter.atTop, a ∈ integralOff T := by
  -- It suffices that `T` contain the finitely many places where `a` is not integral.
  obtain ⟨S, hS⟩ := IsDedekindDomain.FiniteAdeleRing.exists_finset_mem_sIntegralAdeles a
  exact (eventually_ge_atTop S).mono fun _ hT ↦
    IsDedekindDomain.FiniteAdeleRing.sIntegralAdeles_mono (𝓞 E) E (Finset.coe_subset.mpr hT) hS

/-- For a finite set `T₀` of nonzero elements of `E` there is a finite set `T` of places, stable
under conjugation, off which the elements of `T₀` are units and the following are integral: the
inverse of the modulus `M`, the lattice basis with its inverse, and the inverse of the natural
number `S.N`. Here `ratIntegralOff T` is the ring of `T`-integers of `E`. -/
theorem exists_places_integralOff (T₀ : Finset Eˣ) :
    ∃ T : Finset (FinPlace E),
      T.StarStable ∧
      (∀ t ∈ T₀, t.val ∈ ratIntegralOff T ∧ t⁻¹.val ∈ ratIntegralOff T) ∧
      Fact (S.ideleM⁻¹.val ∈ integralOff T) ∧
      S.latticeBasis ∈ intGL 𝔰.BesselIndex (integralOff T) ∧
      (S.N : E)⁻¹ ∈ ratIntegralOff T := by
  classical
  -- Every `T` lies in the stable set `T ∪ star T`.
  have h_star : ∃ᶠ T : Finset (FinPlace E) in .atTop, T.StarStable := by
    refine frequently_atTop.2 fun T ↦ ⟨T ∪ T.image star, Finset.subset_union_left, ⟨?_⟩⟩
    intro w hw
    rcases Finset.mem_union.1 hw with hw | hw
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem star hw)
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
      rw [star_star]
      exact Finset.mem_union_left _ hv
  -- The other conditions ask finitely many adeles to be integral off `T`.
  refine (h_star.and_eventually ?_).exists
  simp [mem_intGL, eventually_mem_integralOff, fact_iff, -eventually_atTop, -Sum.forall]

end

variable [WeilData E] {S : Filling E 𝔰} {T : Finset (FinPlace E)} [T.StarStable] {x : S.GFin}

section

omit [WeilData E]

/-- Let `w_p = weylElem 𝔰.ϱ p` be the Weyl element with `e_a ↦ p_a e*_a` and `e*_a ↦ e_a / p̄_a` on
the `𝔰.ϱ` hyperbolic pairs of the hermitian space of `S`. At an infinite place `v` with chosen
embedding `Φ v`, its rescaled image `ratToInf` is `w_q`, where `q i` is `Φ v (p i)` times the square
`frameScaleSq v i` of the scale of the `i`-th frame vector, read as a unit by `unitOrOne`. -/
lemma ratToInf_weylElem (p : ℕ → Eˣ) (v : InfinitePlace E) :
    S.ratToInf (weylElem 𝔰.ϱ p) v =
      weylElem 𝔰.ϱ (fun i : ℕ ↦ unitOrOne (S.frameScaleSq v i * Φ v (p i))) := by
  -- Compare entries column by column; each column has one nonzero entry. Conjugating by the scales
  -- `basisScale` multiplies the entries on the pair of floor `a` by `S.frameScaleSq v a` or by its
  -- inverse, and keeps the others.
  ext i j
  simp only [ratToInf_apply, weylElem, weylOn, Matrix.of_apply, Units.isUnit, and_true, and_self]
  rcases j with a | (a | a) | a
  all_goals
    simp [BesselIndex.level, basisScale, frameScaleSq, unitOrOne, two_mul,
      pow_add, Nat.add_sub_assoc, Nat.Prime.ne_zero]
    split_ifs with hi
    · simp [field, ← Complex.ofReal_pow, hi, Nat.Prime.ne_zero]
    · simp

/-- At an infinite place `v`, the rescaled image of `w_p σ` is `w_q` times the rescaled image of
`σ`, where `q i` is `Φ v (p i)` times the squared scale `frameScaleSq v i`. -/
lemma ratToInf_weylElem_mul {σ : S.G E} {p : ℕ → Eˣ} (v : InfinitePlace E) :
    S.ratToInf (weylElem 𝔰.ϱ p * σ) v =
      weylElem 𝔰.ϱ (fun i : ℕ ↦ unitOrOne (S.frameScaleSq v i * Φ v (p i))) * S.ratToInf σ v := by
  rw [map_mul, Pi.mul_apply, ratToInf_weylElem]

end

end New.Filling
