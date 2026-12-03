module

public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Norm
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm
public import Strip.Lib.General.NumberTheory.ImaginaryQuadraticField
public import Strip.Lib.Adelic.Unitary.AdelicFrames
public import Strip.Lib.Weil.Unramified.HeckeGL
public import Strip.Lib.Adelic.Adeles.IdeleModulus
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.FiniteGrp
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.LocallyConstant.Algebra
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Strip.Lib.General.Algebra.AbsIntegrallyClosed
import Strip.Lib.Adelic.Adeles.StrongApproximation

/-! # `Galois.Discharge.Lib.Shimura.HeckeTower.HeckeData`: `Strip` part

The `Strip`-layer declarations of `Galois.Discharge.Lib.Shimura.HeckeTower.HeckeData`, split out of it in the layered
refactor (stage 3). See `Galois.Discharge.Lib.Shimura.HeckeTower.HeckeData` for the overview. -/

@[expose] public section

noncomputable section

/-!
## The Hecke algebra inside the group ring, acting on fixed vectors

* `New.Variety.cosetFn`: the map `k[G] → k[G / K]`, `[g] ↦ [gK]`.
-/

section GroupRingOperators

open MonoidAlgebra Submodule QuotientGroup Representation

namespace New.Variety

variable {G : Type*} (k : Type*) [Group G] [CommRing k] (K : Subgroup G)

variable {k} {a b : k[G]} {W : Type*} [AddCommGroup W] [Module k W]

lemma asAlgebraHom_eq_sum_support (π : Representation k G W) :
    π.asAlgebraHom a = ∑ g ∈ a.coeff.support, a.coeff g • π g :=
  rfl

end New.Variety

end GroupRingOperators

section NeatLevel

open NumberField Fintype Matrix Multiset Ideal ComplexOrder AddMonoidHom Rat RingHom Module Algebra

namespace New.Variety

variable {E : Type} [Field.{0} E] {n : Type} [Fintype.{0} n] [DecidableEq n] {ℓ : Matrix n n ℂ}
  {ℓ' : Matrix n n ℂ} [Nonempty n] {c : ℚ} {ι : Type*} [Fintype ι]

/-! ### Uniqueness of the form, and automorphisms -/

variable {E : Type} [Field.{0} E] [NumberField E] {x : GL n (𝔸f E)} {y : GL n E} in
omit [Nonempty n] in
/-- If `x⁻¹ y x` is congruent to `1` modulo the ideal `J` of `Ô E`, and `J` meets `𝓞 E` inside the
ideal `I`, then the trace of `y - 1` is an algebraic integer `t` that lies in `I`. -/
private lemma exists_eq_trace_sub_one_mem_of_mem_congruenceGL {I : Ideal (𝓞 E)} {J : Ideal (Ô E)}
    (h_cong : x⁻¹ * toFinGL y * x ∈
      congruenceGL (Submodule.map (Algebra.linearMap (Ô E) (𝔸f E)) J) id)
    (hJI : under (𝓞 E) J ≤ I) :
    ∃ t : 𝓞 E, (t : E) = (y.val - 1).trace ∧ t ∈ I := by
  obtain ⟨-, h_row⟩ := h_cong
  -- The trace is invariant under conjugation by `x`, and the diagonal entries lie in `J`.
  have h_conj : ((x⁻¹ * toFinGL y * x).val - 1).trace ∈
      Submodule.map (Algebra.linearMap (Ô E) (𝔸f E)) J :=
    Submodule.sum_mem _ fun i _ ↦ h_row i i
  have h_mem : algebraMap E (𝔸f E) (y.val - 1).trace ∈
      Submodule.map (Algebra.linearMap (Ô E) (𝔸f E)) J := by
    simpa [map_trace, trace_mul_cycle] using h_conj
  obtain ⟨⟨a, ha_int⟩, ha_mem, ⟨⟩⟩ := h_mem
  exact ⟨⟨(y.val - 1).trace, algebraMap_mem_Ô.1 ha_int⟩, rfl, hJI ha_mem⟩

section

variable {E : Type} [Field.{0} E] [NumberField E] [IsCMField E] {x : GL n (𝔸f E)} {y : GL n E}
  {β : Matrix n n E}

omit [Nonempty n] in
/-- Let `x⁻¹ y x` be congruent to `1` modulo the ideal `J` of `Ô E`, where `J` meets `𝓞 E` inside an
ideal `I` of norm above `(2 * card n) ^ [E : ℚ]`. If the images of the trace of `y - 1` under all
the embeddings `Φ v` have modulus at most `2 * card n`, then the trace of `y` is `card n`. -/
private lemma trace_eq_card_of_mem_congruenceGL {E : Type} [Field.{0} E] [CMType E]
    {x : GL n (𝔸f E)} {y : GL n E} {I : Ideal (𝓞 E)} {J : Ideal (Ô E)}
    (h_cong : x⁻¹ * toFinGL y * x ∈
      congruenceGL (Submodule.map (Algebra.linearMap (Ô E) (𝔸f E)) J) id)
    (hJI : under (𝓞 E) J ≤ I) (h_large : (2 * card n) ^ finrank ℚ E < absNorm I)
    (h_conj_le : ∀ v : InfinitePlace E, ‖Φ v (y.val - 1).trace‖ ≤ 2 * card n) :
    y.val.trace = card n := by
  obtain ⟨t, ht_eq, ht_mem⟩ : ∃ t : 𝓞 E, (t : E) = (y.val - 1).trace ∧ t ∈ I :=
    exists_eq_trace_sub_one_mem_of_mem_congruenceGL h_cong hJI
  have h_norm_lt : |Algebra.norm ℤ t| < absNorm I := by
    rify at h_large ⊢
    rw [← ht_eq] at h_conj_le
    refine (NumberField.RingOfIntegers.abs_norm_le_pow t (fun σ ↦ ?_)).trans_lt h_large
    simpa only [PlaceEmbedding.norm_mk_eq] using h_conj_le (.mk σ)
  -- The norm of `t` is a multiple of `absNorm I` and smaller in absolute value, hence `0`.
  have h_zero : t = 0 := Algebra.norm_eq_zero_iff.1
    (Int.eq_zero_of_abs_lt_dvd (absNorm_dvd_norm_of_mem ht_mem) h_norm_lt)
  simpa [h_zero, sub_eq_zero] using ht_eq.symm

omit [Nonempty n] in
/-- Let `β` be positive definite at the infinite place `w`. If `y` preserves `β` (`yᴴ β y = β`) and
the trace of `y` is `card n`, then `y = 1`: the positive definite form `A ↦ tr (β⁻¹ Aᴴ β A)` at
`w` takes the value `n - n - n + n = 0` at `A = y - 1`. -/
private lemma eq_one_of_conjTranspose_mul_mul_eq_of_trace_eq {E : Type} [Field.{0} E] [CMType E]
    {y : GL n E} {β : Matrix n n E} (w : InfinitePlace E)
    (h_pos : (β.map (Φ w)).PosDef) (h_form : y.valᴴ * β * y.val = β)
    (h_trace : y.val.trace = card n) :
    y = 1 := by
  refine Units.ext (map_injective (Φ w).injective ?_)
  -- `vec_sub` is left out: it would split `vec (y - 1)` before the form is evaluated.
  simpa [kronecker_mulVec_vec, star_vec_dotProduct_vec, sub_mul, ← mul_assoc,
    ← map_conjTranspose_mul_mul, -vec_sub, h_pos.det_pos.ne', ← map_trace, h_form, h_trace,
    sub_eq_zero, trace_mul_cycle] using
    (h_pos.inv.transpose.kronecker h_pos).dotProduct_mulVec_pos (x := vec (y.map (Φ w) - 1))

end

/-! ### Neat levels and freeness -/

omit [Nonempty n]

/-- Freeness for the definite space `stdSpace E n`: let `E` be a CM field with at least two infinite
places, and let the `w i` be distinct finite places whose norms have product above
`(2 * card n) ^ [E : ℚ]`. Let `γ` be a rational unitary element and `g` lie in G_f. If the conjugate
`g⁻¹ γ g` (with γ embedded in G_f) lies in the integral level `stdLevel E n`, which is
G_f ∩ GL_n(Ô E) (hypothesis `hk`), and reduces to `1` modulo every `w i`, then `γ = 1`. -/
lemma eq_one_of_reduceAt_eq_one {E : Type} [Field.{0} E] [CMType E] {w : ι → FinPlace E}
    (hw : w.Injective)
    (h_large : (2 * card n) ^ finrank ℚ E < ∏ i : ι, (w i).q)
    {γ : U (stdSpace E n).J} {g : Gf E n}
    (hk : g⁻¹ * (stdSpace E n).embFin γ * g ∈ stdLevel E n)
    (h_red : ∀ i : ι, stdLevel.reduceAt (w i) ⟨g⁻¹ * (stdSpace E n).embFin γ * g, hk⟩ = 1) :
    γ = 1 := by
  -- The number `tr (γ - 1) = tr (g⁻¹ γ g - 1)` lies in the product of the `w i`, and its conjugates
  -- have modulus at most `2 * card n`. Comparing norms shows that it is `0`, and then
  -- `tr (γ - 1)ᴴ (γ - 1) = 0`.
  let y : GL n E := γ
  have h_isom : y.valᴴ * (1 : Matrix n n E) * y.val = 1 := mem_unitaryGroupOf_iff.1 γ.property
  have h_conj_le (v : InfinitePlace E) : ‖Φ v (y.val - 1).trace‖ ≤ 2 * card n := by
    -- The image of `y` under `Φ v` is unitary, so its entries have modulus at most `1`.
    have h_unitary : y.val.map (Φ v) ∈ unitaryGroup n ℂ := by
      simpa [mem_unitaryGroup_iff', star_eq_conjTranspose,
        ← conjTranspose_map (Φ v) (map_star_complex (Φ v))] using
        congrArg (fun A : Matrix n n E ↦ A.map (Φ v)) h_isom
    have h_entry (i : n) : ‖Φ v (y.val i i) - 1‖ ≤ 1 + 1 :=
      norm_sub_le_of_le (entry_norm_bound_of_unitary h_unitary i i) norm_one.le
    calc ‖Φ v (y.val - 1).trace‖
      _ = ‖∑ i : n, (Φ v (y.val i i) - 1)‖ := by simp [Matrix.trace]
      _ ≤ ∑ _i : n, (1 + 1 : ℝ) := norm_sum_le_of_le _ fun i _ ↦ h_entry i
      _ = 2 * card n := by simp [two_mul]
  -- The kernel `J` of reduction at all the `w i` meets `𝓞 E` in the product of the `w i`.
  let J : Ideal (Ô E) := ⨅ i : ι, ker (reduceAt (w i))
  have h_cong : g.val⁻¹ * toFinGL y * g.val ∈
      congruenceGL (Submodule.map (Algebra.linearMap (Ô E) (𝔸f E)) J) id := by
    rw [← stdSpace_embFin γ]
    -- The entries of `g⁻¹ γ g - 1` reduce to `0` at every `w a`, so they lie in `J`.
    refine ⟨hk, fun i j ↦ ?_⟩
    let k : intGL n (Ô E) := ⟨(g⁻¹ * (stdSpace E n).embFin γ * g).val, hk⟩
    have h_entry_mem : intGL.toMatrix k i j - intGL.toMatrix (1 : intGL n (Ô E)) i j ∈ J :=
      mem_iInf.2 fun a ↦ intGL.map_eq_one.1 (h_red a) i j
    exact Submodule.mem_map_of_mem h_entry_mem
  have h_under : under (𝓞 E) J ≤ ∏ i : ι, (w i).asIdeal := by
    simp [J, IsConcreteLE.le_iff, mem_prod_finPlace_iff hw]
  have h_trace : y.val.trace = card n :=
    trace_eq_card_of_mem_congruenceGL h_cong h_under (by rwa [map_prod]) h_conj_le
  obtain ⟨v⟩ : Nonempty (InfinitePlace E) := inferInstance
  have h_pos : ((1 : Matrix n n E).map (Φ v)).PosDef := by simpa using PosDef.one
  exact Subtype.ext (eq_one_of_conjTranspose_mul_mul_eq_of_trace_eq v h_pos h_isom h_trace)

/-- Let `E` be a CM field with at least two infinite places. Let the `w i` be distinct finite places
whose norms have product above `(2 * card n) ^ [E : ℚ]`. Let `K` be a subgroup of the finite adelic
unitary group `Gf E n` whose elements are integral and reduce to `1` modulo every `w i`. Then for
`g` in `Gf E n`, the stabiliser of the coset `g K` is trivial. The stabiliser is taken in the
unitary group over `E` of the definite form `stdSpace E n` (identity matrix, sum of norms of
coordinates), embedded in `Gf E n`. A case of Minkowski's lemma on integral matrices of finite
order. -/
lemma classAut_eq_bot {E : Type} [Field.{0} E] [CMType E] {w : ι → FinPlace E}
    (hw : w.Injective)
    (h_large : (2 * card n) ^ finrank ℚ E < ∏ i : ι, (w i).q)
    {K : Subgroup (Gf E n)} (hK : K ≤ levelOf w ⊥) (g : Gf E n) :
    classAut (stdSpace E n).Γf K g = ⊥ := by
  refine bot_unique ?_
  rintro _ ⟨⟨γ, rfl⟩, hγ⟩
  obtain ⟨hk, h_red⟩ := mem_levelOf.1 (hK hγ)
  simp [eq_one_of_reduceAt_eq_one hw h_large hk fun a ↦ congrFun h_red a]

end New.Variety

end NeatLevel

end
