module

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
import TauCeti.MeasureTheory.Group.Prod
import TauCeti.Topology.Algebra.Group.Units
public import Strip.Lib.DiscreteSeries.Bruhat.FloorMeasures
public import Strip.Lib.SiegelWeil.Mass
public import Strip.Lib.Adelic.Adeles.LocalFactors
import Strip.Lib.General.LinearAlgebra.HermiteForm
import Strip.Lib.General.Measure.HaarNormalisation

/-!
# Local measure bounds and local densities at a finite place

Local measure estimates at a finite place, and Fourier inversion for local densities near a
hermitian quadric. A finite place `New.Floors.IntegralPlace A` is a place `New.Floors.Place A` (a
ring with involution, Haar measure, modulus `modulus`, character `ψ`, an element `τ` with
`τ + star τ = 1`, a skew unit δ = `skewUnit` and a Haar measure ν = `skewMeasure` on the skew
elements) with a compact open ring of integers `R` of volume `1`.

## Main definitions and results

* `New.Floors.IntegralPlace.exists_content`, `New.Floors.IntegralPlace.contentIndex`: the content of
  a vector with a unit entry, and its index.
* `New.Floors.IntegralPlace.lintegral_contentIndex_pow_le`: if `New.idealZeta integers μ ≤ 2` and
  the dimension is large enough, the integral of a power of the index of a block of coordinates over
  the vectors v with βv integral is at most `New.idealZeta integers μ` times a power of
  `(modulus β)⁻¹`.
* `New.Floors.IntegralPlace.topEichler`, `New.Floors.IntegralPlace.orbitPoint_topEichler`: an
  explicit isometry `g` of `T.splitGram` with `FloorGroups.orbitPoint 𝔰.top g` (that is `g⁻¹ z` for
  the last frame vector `z`) equal to `e`. With `l` the index of `z`, it is built from a vector `u`
  such that h(u, y) = `y l` for all `y` and `u l = 0`. The equation holds if h(e, e) = h(z, z) and
  `e l` is a unit.
* `New.Floors.IntegralPlace.ascConv_mconv_unfolding`: the mass of a coset of the congruence subgroup
  `New.unitaryLevel`.
* `New.Floors.IntegralPlace.setIntegral_eq_slab`,
  `New.Floors.Place.IsDisintegration.setLIntegral_slab`: orthogonality of characters reduces the cut
  double integral to the mass of a slab, and that mass is an integral of masses of quadrics.
* `New.Floors.IntegralPlace.integral_skewMeasure_eq_toReal_lintegral`,
  `New.Floors.IntegralPlace.enorm_localDensity_le`: let `f ≥ 0` be continuous of compact support.
  Let `J` be hermitian, let the measures `l b` on the quadrics disintegrate Haar measure along
  `x ↦ x* J x` (`New.Floors.Place.IsDisintegration`), and let `ψ` be trivial on traces. If the outer
  integral converges absolutely, the local density of `f` at `δ⁻¹ t` is the integral of `f` against
  `l t`. Its norm is always at most this integral.

Notions from other files:
* `New.Shape.Form.splitGram`: The Gram matrix of ϱ hyperbolic planes and a middle space with Gram
  matrix T: identity blocks pair the first and last ϱ indices, T is the middle block, all else is
  zero.
* `New.idealZeta`: The ideal zeta sum ∑ [R : I]^(−s) over the ideals I of finite index in R, for a
  natural number s, with values in [0, ∞].
* `New.Shape.BesselIndex`: The index set of the basis e₁, …, e_ϱ, x_i (i in κ), z, e*₁, …, e*_ϱ.

## Relation to the literature

Known; see `Strip.Lib.SiegelWeil.OneVector.SiegelClassSum`, `Strip.Lib.Adelic.Adeles.Basic` and
`Strip.Lib.Adelic.Witt.IwasawaDecomposition` for sources.
-/

@[expose] public section

namespace New.Floors

open Matrix MeasureTheory Measure ENNReal Sum Ring Fintype FloorGroups Place Set Function
  SemilocalField

section Local

variable (A : Type) [SemilocalField A] [StarRing A]

/-- A finite place: a place `A` with its ring of integers `integers`, the subring `O` of the
semilocal field `A`. The subring `integers` is open and compact of volume `1`, is stable under
conjugation and locally a valuation ring (`New.IsAdelic`), and is self-dual for the character `ψ`.
The data of the place are normalised to `integers`: the element `element` of trace `1` is integral,
`skewUnit` is a unit of `integers`, the Plancherel constant `kernelBound` is `1`, and the skew
elements of `integers` have `skewMeasure` `1`. The modulus `modulus x` is the inverse of the
generalised index of `x integers` in `integers`. -/
class IntegralPlace extends Place A, isAdelic : IsAdelic (A := A) O where
  /-- The element `element` of trace `1` is integral. -/
  element_mem : element ∈ O
  /-- The skew unit is integral. -/
  skewUnit_mem : skewUnit.val ∈ O
  /-- The inverse of the skew unit is integral. -/
  skewUnit_inv_mem : skewUnit⁻¹.val ∈ O
  /-- The bound in the Plancherel kernel is `1`. -/
  kernelBound_eq_one : kernelBound = 1
  /-- The integral skew elements have measure `1`. -/
  skewMeasure_setOf_mem : skewMeasure {b : skewAdjoint A | b.val ∈ O} = 1
  /-- The ring of integers `R = O` is self-dual for `ψ`: the character `r ↦ ψ (r * a)` is trivial on
  `R` if and only if `a ∈ R`. -/
  self_dual (a : A) : (∀ r ∈ O, ψ (r * a) = 1) ↔ a ∈ O
  /-- The modulus `modulus x` is the inverse of the generalised index of `x integers` in
  `integers`. -/
  modulus_eq_inv_genIndex (x : A) : modulus x = (ENNReal.ofReal (genIndex x))⁻¹

variable {A}

namespace IntegralPlace

/-- The ring of integers of the finite place: the compact open subring O of A. -/
abbrev integers [IntegralPlace A] : Subring A := O

variable [P : IntegralPlace A]

/-- The data of a finite place are normalised to its ring of integers: `element`, `skewUnit` and its
inverse are integral, `kernelBound` is `1`, and the integral skew elements have measure `1`. -/
theorem data_normalised :
    P.element ∈ O ∧
    P.skewUnit.val ∈ O ∧
    P.skewUnit⁻¹.val ∈ O ∧
    P.kernelBound = 1 ∧
    P.skewMeasure {b : skewAdjoint A | b.val ∈ O} = 1 :=
  ⟨element_mem, skewUnit_mem, skewUnit_inv_mem, kernelBound_eq_one, skewMeasure_setOf_mem⟩

/-! ### Volumes of fractional ideals and lattices -/

/-- For a unit `u` of `A`, the set `u⁻¹ R` has volume `(modulus u)⁻¹`, where `R` is the ring of
integers (the subring `O`) and `modulus` the modulus of the place `P`. -/
@[simp]
theorem volume_setOf_mul_mem (u : Aˣ) : volume {x : A | u.val * x ∈ integers} =
  (P.modulus u)⁻¹ := by
  calc volume {x : A | u.val * x ∈ integers} = Measure.map (u.val * ·) volume
         (P.integers : Set A) :=
        (map_apply (measurable_const_mul u.val) isCompact_O.measurableSet).symm
    _ = (P.modulus u)⁻¹ := by simp [P.map_mul_volume, volume_O]

/-- For a unit `c` of `A` that lies in `R`, the set `c R` is an ideal of `R` of finite index
`(modulus c)⁻¹`. -/
theorem exists_ideal_cardQuot_eq (c : Aˣ) (hc_mem : ↑c ∈ P.integers) :
    ∃ I : Ideal P.integers,
      I.cardQuot ≠ 0 ∧
      integers.subtype '' I = {x : A | c⁻¹.val * x ∈ integers} ∧
      I.cardQuot = (P.modulus c)⁻¹ := by
  -- Take `I = c R`. Its index is `genIndex c`, which is not zero and equals `(P.modulus c)⁻¹`.
  have h_index : (Submodule.cardQuot (Ideal.span {(⟨c, hc_mem⟩ : P.integers)}) : ℝ) = genIndex
    c.val := by
    simp [genIndex_eq_card isOpen_O, Submodule.cardQuot_apply, hc_mem, isCompact_O]
  refine ⟨.span {⟨c, hc_mem⟩}, mod_cast h_index.trans_ne (genIndex_pos c).ne', ?_, ?_⟩
  · simp [Set.ext_iff, ← range_comp, Submodule.span_singleton_eq_range, ← c.eq_mul_inv_iff_mul_eq,
      mul_comm]
  · rw [modulus_eq_inv_genIndex, inv_inv, ← h_index, ofReal_natCast]

/-- For a self-adjoint unit `u`, the skew elements of `u⁻¹ O` have measure
`modulus u ^ (-1 / 2)`. -/
lemma skewMeasure_setOf_mul_mem (u : Aˣ) (h : star u.val = u) :
    P.skewMeasure {b : skewAdjoint A | u * b.val ∈ integers} = (P.modulus u ^ (2⁻¹ : ℝ))⁻¹ := by
  -- Evaluate `map_skewMeasure_mul_unit` on the integral skew elements, which have measure 1. As
  -- `element + star element = 1`, `star u = u` and `b` is skew, `skewPart` sends `element * u * b`
  -- to `u * b`.
  have h_scale : P.skewMeasure ((fun b ↦ skewPart (P.element * u * b.1)) ⁻¹' {b | b.1 ∈ P.integers})
    =
      ((P.modulus u ^ (2⁻¹ : ℝ))⁻¹ • P.skewMeasure) {b | b.val ∈ P.integers} := by
    rw [← map_skewMeasure_mul_unit u h]
    exact (map_apply (by fun_prop) isOpen_O.preimage_val.measurableSet).symm
  have h_part (b : skewAdjoint A) : P.element * u * b.1 - star (P.element * u * b.1) = u * b.1 := by
    simp [h, ← add_mul, skewAdjoint.star_val_eq]
  simpa only [preimage, mem_ofPred_eq, SetLike.mem_coe, h_part, smul_apply,
    skewMeasure_setOf_mem, smul_eq_mul, mul_one] using h_scale

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

omit [DecidableEq ι] in
/-- The lattice of integral vectors is open and compact, of volume `1`. -/
theorem isOpen_isCompact_volume_intVectors :
    let L : Set (ι → A) := intVectors P.integers ι
    IsOpen L ∧ IsCompact L ∧ volume L = 1 := by
  have h_eq : (intVectors P.integers ι : Set (ι → A)) = univ.pi fun _ : ι ↦
    (P.integers : Set A) := by
    simp [Set.ext_iff, intVectors]
  refine ⟨isOpen_intVectors isOpen_O, ?_, by simp [h_eq, volume_pi_pi, volume_O]⟩
  simpa [h_eq] using isCompact_univ_pi fun _ : ι ↦ isCompact_O

/-- A set that contains `u R` has volume at least `modulus u`. -/
theorem modulus_le_volume {u : Aˣ} {S : Set A} (h_mul_mem : ∀ r ∈ P.integers, u * r ∈ S) :
    P.modulus u ≤ volume S := by
  calc P.modulus u = volume {x | u⁻¹.val * x ∈ P.integers} := by simp [modulus_inv]
    _ ≤ volume S := measure_mono fun x hx ↦ by simpa using h_mul_mem _ hx

/-- A unit of `A` that lies in `R` has modulus at most `1`. -/
theorem modulus_le_one (u : Aˣ) (hu_mem : u.val ∈ integers) : P.modulus u ≤ 1 := by
  simp [modulus_eq_inv_genIndex, one_le_genIndex hu_mem]

/-- The principal congruence subgroups `unitaryLevel integers g J` (the `k` with `k`, `k⁻¹` and
`g⁻¹ (k - 1)` integral) of the unitary group `U J` of the matrix `J` are open for every unit `g`,
and the one of level `1` is compact. -/
theorem unitaryLevel_open_compact {J : Matrix ι ι A} :
    (∀ {g : Aˣ}, (unitaryLevel integers g J).IsOpen) ∧ IsCompact
      (unitaryLevel integers 1 J : Set (U J)) := by
  -- Both conditions, `k ∈ GL(integers)` and `g⁻¹ • (k - 1)` integral, are open because `integers`
  -- is.
  refine ⟨(isOpen_intGL isOpen_O).preimage_val.and isOpen_O.matrix.preimage_of_continuous, ?_⟩
  -- At level 1 the group is the trace of the compact `GL(O)` on the closed subgroup `U J`.
  rw [unitaryLevel_one]
  exact (isCompact_intGL isCompact_O).preimage_val (isClosed_unitaryGroupOf J)

/-- The determinant of a matrix in `GL(R)` has modulus `1`. -/
theorem modulus_det_eq_one {V : GL ι A} (hV : V ∈ intGL ι P.integers) : modulus V.val.det = 1 := by
  simp [modulus_eq_inv_genIndex, genIndex_det_eq_one isOpen_O, hV, isCompact_O]

/-! ### The content of a vector -/

/-- Content: if some entry of `p` is a unit of `A`, there are a unit `t` of `A` and a row `r` over
`integers` with `r ⬝ᵥ p = t` such that `c • p` is integral exactly when `t * c ∈ integers`. -/
theorem exists_content {p : ι → A} {i : ι} (h_unit : IsUnit (p i)) :
    ∃ t : Aˣ, ∃ r ∈ intVectors integers ι,
      r ⬝ᵥ p = t ∧
      ∀ c : A, (∀ j : ι, c * p j ∈ integers) ↔ t * c ∈ integers := by
  -- Hermite form of the column `p`: there is `V` in `GL(O)` such that `p` is a scalar times column
  -- `i` of `V`, the scalar being the product of row `i` of `V⁻¹` with `p`.
  obtain ⟨V, (hV : V ∈ intGL ι P.integers), _, -,
      (h_column : replicateCol Unit p = V.val.submatrix id (Embedding.punit i) * _), rfl⟩ :=
    P.isAdelic.isValuationPair.hermite (.punit i) (replicateCol Unit p)
  have h_col (j : ι) : p j = V.val j i * V⁻¹.val i ⬝ᵥ p := by
    simpa [Matrix.mul_apply, dotProduct, Embedding.punit, -coe_units_inv] using
      congrFun₂ h_column j ()
  -- The scalar divides the unit `p i`, so it is a unit `t`.
  have h_prod_unit : IsUnit (V.val i i * V⁻¹.val i ⬝ᵥ p) := by rwa [← h_col i]
  obtain ⟨t, ht⟩ : IsUnit (V⁻¹.val i ⬝ᵥ p) := isUnit_of_mul_isUnit_right h_prod_unit
  refine ⟨t, V⁻¹.val i, hV.isIntMatrix_inv i, ht.symm, fun c ↦ ⟨fun hc ↦ ?_, fun hc j ↦ ?_⟩⟩
  · have h_apply : (V⁻¹.val *ᵥ c • p) i = t * c := by
      simp [mulVec, ht, mul_comm c, -coe_units_inv]
    rw [← h_apply]
    exact hV.isIntMatrix_inv.mulVec (v := c • p) hc i
  · have h_int : V.val j i * (t * c) ∈ integers := mul_mem (hV.isIntMatrix j i) hc
    simpa [h_col j, ht, mul_comm c, mul_assoc] using h_int

/-- The volume of the set of c in A with cp integral if the entry p_i is a unit of A, and ∞
otherwise. -/
noncomputable def contentIndex (i : ι) (p : ι → A) : ℝ≥0∞ :=
  ⨅ _ : IsUnit (p i), volume {c : A | ∀ j : ι, c * p j ∈ integers}

omit [DecidableEq ι] in
/-- The content index at `i` is a measurable function of the vector. -/
@[fun_prop]
theorem measurable_contentIndex {i : ι} : Measurable (P.contentIndex i) := by
  classical
  unfold contentIndex
  simp_rw [iInf_eq_if]
  -- Where `p i` is a unit, the value is the volume of a fibre of the set of `(c, p)` with `c • p`
  -- integral; elsewhere it is constant.
  have h_units : MeasurableSet {p : ι → A | IsUnit (p i)} :=
    Units.measurableEmbedding_val.measurableSet_range.preimage (by fun_prop)
  have h_integral : MeasurableSet {q : A × (ι → A) | ∀ j, q.1 * q.2 j ∈ integers} :=
    measurable_smul isOpen_isCompact_volume_intVectors.1.measurableSet
  exact .ite h_units (measurable_measure_prodMk_right h_integral) measurable_const

/-- Let ζ_O(μ) ≤ 2, V ∈ GL_ι(O), β a unit, and single out the coordinates indexed by κ of Vᴴw,
through σ. Suppose |κ| = s + k with k ≥ μ, and put d = |n| + k, so that d = |ι| − s. The integral of
the s-th power of the content index (`New.Floors.IntegralPlace.contentIndex`) of these coordinates
over the w with βw integral is at most ζ_O(μ)·md(β)^(−d), where md is the modulus, O is the ring of
integers, GL_ι(O) is `intGL ι integers` and ζ_O is `New.idealZeta integers`. -/
theorem lintegral_contentIndex_pow_le {s μ : ℕ} (hμ : idealZeta P.integers μ ≤ 2) {n : Type*}
    {k d : ℕ} [Fintype n] (σ : n ⊕ κ ≃ ι) (i : κ) {V : GL ι A} (β : Aˣ) (hV : V ∈ intGL ι integers)
    (hd : card n + k = d ∧ card κ = s + k ∧ μ ≤ k) :
    ∫⁻ w : ι → A in {w : ι → A | ∀ j : ι, β.val * w j ∈ integers},
        contentIndex i (fun j : κ ↦ (V.valᴴ *ᵥ w) (σ (inr j))) ^ s ≤
      idealZeta P.integers μ * (P.modulus β)⁻¹ ^ d := by
  classical
  -- Put `y = Vᴴ w`, a change of variables that keeps the volume. If the singled out coordinates of
  -- `y` have content `t`, those of `β y` lie in the ideal `I = t β O`. Sum over `I`: by
  -- `lintegral_le_idealZeta_mul` it is enough to bound `[O : I] ^ μ` times the integrand times the
  -- volume of the box of `I`.
  obtain ⟨rfl, (hκ_card : card κ = s + k), (hμ_le : μ ≤ k)⟩ := hd
  have h_vol : MeasurePreserving V.valᴴ.mulVec :=
    P.measurePreserving_mulVec_of_modulus_det_one _ (by simp) (by simpa using modulus_det_eq_one hV)
  let box (I : Ideal P.integers) : Set (ι → A) :=
    univ.pi fun i ↦ (β.val * ·) ⁻¹' ite (σ.symm i).isLeft ↑P.integers (integers.subtype '' I)
  refine lintegral_le_idealZeta_mul hμ (fun I ↦ V.valᴴ.mulVec ⁻¹' box I) ?_
  filter_upwards [h_vol.quasiMeasurePreserving.ae (tendsto_eval_ae_ae.eventually ae_isUnit)]
    with w (hw_unit : IsUnit ((V.valᴴ *ᵥ w) (σ (inr i)))) hw_int
  obtain ⟨t, -, -, -, (ht : ∀ c : A, (∀ j : κ, c * (V.valᴴ *ᵥ w) (σ (inr j)) ∈ integers) ↔ t * c ∈
    integers)⟩ :=
    exists_content (p := fun j ↦ (V.valᴴ *ᵥ w) (σ (inr j))) hw_unit
  have hy_int (j : ι) : β.val * (V.valᴴ *ᵥ w) j ∈ P.integers := by
    simpa [mulVec_smul] using hV.isIntMatrix.conjTranspose.mulVec (v := β.val • w) hw_int j
  obtain ⟨I, hI_ne, hI_eq, hI_card⟩ := exists_ideal_cardQuot_eq (t * β) (by simp [← ht, hy_int])
  have h_box_eq : box I = univ.pi fun j : ι ↦
      (β.val * ·) ⁻¹' ite (σ.symm j).isLeft ↑P.integers {x : A | (t * β)⁻¹.val * x ∈ integers} := by
    simp only [box, hI_eq]
  refine ⟨I, hI_ne, by simp [h_box_eq, reindex_equiv σ, mul_mul_mul_comm, hy_int, ht], ?_⟩
  have h_index : contentIndex i (fun j ↦ (V.valᴴ *ᵥ w) (σ (inr j))) = (P.modulus t)⁻¹ := by
    simp only [contentIndex, iInf_pos hw_unit, ht, volume_setOf_mul_mem]
  have h_box : volume (box I) = (P.modulus β)⁻¹ ^ card n * P.modulus t ^ (s + k) := by
    simp [h_box_eq, volume_pi_pi, ← σ.prod_comp, preimage, mul_mul_mul_comm, modulus_inv, hκ_card]
  -- In the product of the indices of `I` and of the content with the volume of the box, the powers
  -- of `modulus t` cancel.
  grw [hμ_le, hI_card, h_vol.measure_preimage_le, h_box, h_index]
  · calc
      _ = ((P.modulus t)⁻¹ * (P.modulus β)⁻¹) ^ k *
          ((P.modulus t)⁻¹ ^ s * ((P.modulus β)⁻¹ ^ card n * P.modulus t ^ (s + k))) := by
        simp [ENNReal.mul_inv]
      _ = (P.modulus β)⁻¹ ^ (card n + k) * (P.modulus t * (P.modulus t)⁻¹) ^ (s + k) := by ring
      _ ≤ (P.modulus β)⁻¹ ^ (card n + k) := by grw [(P.modulus t).mul_inv_le_one, one_pow, mul_one]
  · exact_mod_cast hI_ne.pos

end IntegralPlace

end Local

namespace IntegralPlace

variable {A : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A] {𝔰 : Shape}

/-! ### Eichler maps to the last frame vector -/
/-- Let `z` be the last frame vector, `l` its index, `h` the form and `v = e - z`. This is the
matrix of the scaled Eichler map `1 + u h(v, ·) - (e l)⁻¹ (v + s u) h(u, ·)` along `u`, where
`s = h(v, e) - τ (h(e, e) - h(z, z))` and `τ = P.element`. It is the identity if `e l` is not a
unit. -/
noncomputable def topEichlerMatrix (T : 𝔰.Form A) (u e : 𝔰.BesselIndex → A) :
    Matrix 𝔰.BesselIndex 𝔰.BesselIndex A :=
  let l : 𝔰.BesselIndex := 𝔰.besselFrame 𝔰.top
  let z : 𝔰.BesselIndex → A := Pi.single l 1
  let h (x y : 𝔰.BesselIndex → A) : A := star x ⬝ᵥ T.splitGram *ᵥ y
  1 + inverse (e l) • (vecMulVec (e l • u) (star (e - z) ᵥ* T.splitGram) -
    vecMulVec (e - z + (h (e - z) e - P.element * (h e e - h z z)) • u) (star u ᵥ* T.splitGram))

variable {T : 𝔰.Form A} {e : 𝔰.BesselIndex → A} [H : IsHermitianUnit T.splitGram]

omit [IsHermitianUnit T.splitGram] in
/-- If the form pairs `u` with a vector by reading its last frame coordinate, the scaled Eichler
map acts by two corrections: a multiple of `u` from pairing with `e - z`, and a multiple of the
corrected displacement `e - z` from reading the last frame coordinate. -/
private lemma topEichlerMatrix_mulVec {u : 𝔰.BesselIndex → A}
    (hu_dual : star u ᵥ* T.splitGram = Pi.single (𝔰.besselFrame 𝔰.top) 1)
    (x : 𝔰.BesselIndex → A) :
    let l := 𝔰.besselFrame 𝔰.top
    let z : 𝔰.BesselIndex → A := Pi.single l 1
    let h (v w : 𝔰.BesselIndex → A) := star v ⬝ᵥ T.splitGram *ᵥ w
    topEichlerMatrix T u e *ᵥ x =
      x + inverse (e l) • (e l • h (e - z) x • u -
        x l • (e - z + (h (e - z) e - P.element * (h e e - h z z)) • u)) := by
  have h_dual : star u ⬝ᵥ T.splitGram *ᵥ x = x (𝔰.besselFrame 𝔰.top) := by
    simp [dotProduct_mulVec, hu_dual]
  simp [topEichlerMatrix, vecMulVec_mulVec, ← dotProduct_mulVec, ↓op_smul_eq_smul,
    h_dual, -mulVec_single, -Pi.star_single, add_mulVec, smul_mulVec, sub_mulVec]

/-- If pairing with `u` under the Gram matrix `T.splitGram` reads the coordinate at the last frame
vector `z` and this coordinate of `u` is zero, the scaled Eichler map attached to `e` along `u` is
an isometry of `T.splitGram`. -/
lemma gram_topEichlerMatrix {u : 𝔰.BesselIndex → A}
    (hu_dual : star u ᵥ* T.splitGram = Pi.single (𝔰.besselFrame 𝔰.top) 1)
    (hu_last : u (𝔰.besselFrame 𝔰.top) = 0) (e : 𝔰.BesselIndex → A) :
    (topEichlerMatrix T u e)ᴴ * T.splitGram * topEichlerMatrix T u e = T.splitGram := by
  have hJ : T.splitGram.IsHermitian := IsHermitianUnit.conjTranspose_eq
  have pair_left (y : 𝔰.BesselIndex → A) :
      star u ⬝ᵥ T.splitGram *ᵥ y = y (𝔰.besselFrame 𝔰.top) := by
    simp [dotProduct_mulVec, hu_dual]
  have pair_right (y : 𝔰.BesselIndex → A) :
      star y ⬝ᵥ T.splitGram *ᵥ u = star (y (𝔰.besselFrame 𝔰.top)) := by
    rw [← hJ.star_dotProduct_mulVec_comm, pair_left]
  -- It is enough that `h(Mx, My) = h(x, y)` for the matrix `M` of the map, a scalar identity. If
  -- `e l` is not a unit, its inverse is `0` and `M = 1`.
  have h_isometry (x y : 𝔰.BesselIndex → A) :
      star (topEichlerMatrix T u e *ᵥ x) ⬝ᵥ T.splitGram *ᵥ (topEichlerMatrix T u e *ᵥ y) =
        star x ⬝ᵥ T.splitGram *ᵥ y := by
    -- The rules that would evaluate `T.splitGram *ᵥ z` and `star z` are switched off.
    simp [topEichlerMatrix_mulVec hu_dual, pair_left, pair_right,
      -mulVec_single, -Pi.star_single, mulVec_add, mulVec_sub, mulVec_smul]
    grind [IsHermitian.star_dotProduct_mulVec_comm, IsHermitian, IsHermitianUnit.conjTranspose_eq,
      inverse_non_unit, besselFrame_top]
  ext i j
  have h_row : (topEichlerMatrix T u e)ᴴ i = star ((topEichlerMatrix T u e).col i) := rfl
  rw [mul_mul_apply, h_row]
  simpa [col] using h_isometry (Pi.single i 1) (Pi.single j 1)

section Eichler

variable {u : 𝔰.BesselIndex → A}
  (hu_dual : star u ᵥ* T.splitGram = Pi.single (𝔰.besselFrame 𝔰.top) 1)
  (hu_last : u (𝔰.besselFrame 𝔰.top) = 0)

include hu_dual hu_last

/-- The scaled Eichler map along `u` attached to `e`, as an element of the unitary group. -/
noncomputable def topEichler (e : 𝔰.BesselIndex → A) : T.G :=
  U.of IsHermitianUnit.isUnit (topEichlerMatrix T u e) (gram_topEichlerMatrix hu_dual hu_last e)

/-- The matrix of `topEichler` is `topEichlerMatrix`. -/
lemma coe_topEichler : (topEichler hu_dual hu_last e).val.val = topEichlerMatrix T u e := rfl

/-- If the entries of `e` of floor below `𝔰.ϱ` vanish, the scaled Eichler map along `u` attached to
`e` fixes every basis vector of floor below `𝔰.ϱ`. -/
lemma topEichler_mem_floorGroup (he : ∀ i : 𝔰.BesselIndex, floorOf i < 𝔰.ϱ → e i = 0) :
    topEichler hu_dual hu_last e ∈ T.floorGroup 𝔰.ϱ := by
  -- The basis vectors of floor below `𝔰.ϱ` are orthogonal to `e - z` and to `u`, so they are fixed.
  simp +contextual [mem_floorGroup, coe_topEichler, topEichlerMatrix, hu_dual, vecMulVec_apply, he]

/-- The scaled Eichler map takes `e` to `z` if `e` has the norm of `z` and its coordinate at `z` is
a unit. -/
lemma orbitPoint_topEichler (h_norm : star e ⬝ᵥ T.splitGram *ᵥ e = T.splitGram 𝔰.z 𝔰.z)
    (h_unit : IsUnit (e (𝔰.besselFrame 𝔰.top))) :
    orbitPoint 𝔰.top (topEichler hu_dual hu_last e) = e := by
  -- Put `v = e - z`. As `h(e, e) = h(z, z)`, the coefficient of `u` in the image of `e` cancels,
  -- and `e` goes to `e - v = z`.
  refine orbitPoint_eq_iff.2 ?_
  have norm_z : star (Pi.single 𝔰.z 1 : 𝔰.BesselIndex → A) ⬝ᵥ T.splitGram *ᵥ Pi.single 𝔰.z 1 =
      T.splitGram 𝔰.z 𝔰.z := by simp
  -- The rules that would evaluate `h(·, z)` (`mulVec_single`, `Pi.star_single`) are switched off.
  have h_image : topEichlerMatrix T u e *ᵥ e =
      e + inverse (e 𝔰.z) • e 𝔰.z • (Pi.single 𝔰.z 1 - e) := by
    simp [topEichlerMatrix_mulVec hu_dual, -mulVec_single, -Pi.star_single, h_norm, norm_z]
    module
  simp [coe_topEichler, h_image, smul_smul, inverse_mul_cancel _ (by simpa using h_unit)]

/-- The scaled Eichler map depends measurably on `e`. -/
lemma measurable_topEichler : Measurable (topEichler hu_dual hu_last) := by
  refine measurable_unitary_of_coe ?_
  simp only [coe_topEichler, topEichlerMatrix]
  fun_prop

end Eichler

/-! ### Cosets of congruence subgroups -/

/-- The group of units of R, as a subset of A. -/
def intUnits : Set A := {u ∈ P.integers | ∃ v : Aˣ, v⁻¹.val ∈ integers ∧ v = u}

omit [IsHermitianUnit T.splitGram] in
lemma measurableSet_unitaryLevel {g : Aˣ} :
    MeasurableSet (unitaryLevel integers g T.splitGram : Set T.G) :=
  unitaryLevel_open_compact.1.measurableSet

omit [IsHermitianUnit T.splitGram] in
/-- For a subgroup `S`, the set `S K c⁻¹` is measurable, where `K` is the congruence subgroup of
level `g`. -/
lemma measurableSet_exists_mul_mem_level {g : Aˣ} {c : T.G} {S : Subgroup T.G} :
    MeasurableSet {y : T.G | ∃ n ∈ S, n * (y * c) ∈ unitaryLevel integers g T.splitGram} := by
  -- It is a union of translates of the open set `K`.
  rw [ofPred_exists]
  exact (isOpen_iUnion fun _ ↦
    .and (by simp) unitaryLevel_open_compact.1.preimage_of_continuous).measurableSet

/-- Unfolding at a finite place: let η be the ascending convolution `ascConv heisenbergMeasure j` of
the measures on the first `j` Heisenberg groups, K the congruence subgroup of level `g`, θ an
s-finite measure and c an element of the unitary group. Then (η∗θ)(K c⁻¹) = η(K)·θ(N K c⁻¹), with
N = `unipotentBelow j` the unipotent group on the floors below `j`. -/
theorem ascConv_mconv_unfolding {g : Aˣ} {c : T.G} {θ : Measure T.G} [SFinite θ] {j : ℕ} :
    (ascConv heisenbergMeasure j ∗ₘ θ) {y : T.G | y * c ∈ unitaryLevel integers g T.splitGram} =
      ascConv heisenbergMeasure j (SetLike.coe (unitaryLevel integers g T.splitGram)) *
        θ {y : T.G | ∃ u ∈ unipotentBelow j, u * (y *
          c) ∈ unitaryLevel integers g T.splitGram} := by
  -- Write both sides as integrals over `y` against `θ` and compare the integrands.
  have h_level : MeasurableSet {y : T.G | y * c ∈ unitaryLevel integers g T.splitGram} :=
    measurable_mul_const c measurableSet_unitaryLevel
  rw [mconv_apply_eq_lintegral h_level,
    ← lintegral_indicator_const measurableSet_exists_mul_mem_level]
  refine lintegral_congr fun y ↦ ?_
  rw [indicator]
  split_ifs with hy
  · -- The measure is invariant under right translation by `u`, and `x * u * y * c` lies in the
    -- congruence subgroup exactly when `x` does.
    obtain ⟨u, hu_mem, hu_level⟩ := hy
    have h_inv : ascConv heisenbergMeasure j ∗ₘ dirac u = ascConv heisenbergMeasure j :=
      (ascConv_heisenbergMeasure_invariant hu_mem).1
    nth_rw 1 [← h_inv, mconv_dirac]
    simp [(measurableEmbedding_mulRight u).map_apply, mul_assoc, mul_mem_cancel_right hu_level]
  · -- The measure is carried by `unipotentBelow j`, which does not meet the set in question.
    have h_notMem : ∀ x ∈ T.unipotentBelow j, x * y * c ∉ unitaryLevel integers g T.splitGram := by
      simpa [mul_assoc] using hy
    exact compl_mem_ae_iff.1 (ae_ascConv_mem_unipotentBelow.mono h_notMem)

end IntegralPlace

end New.Floors
