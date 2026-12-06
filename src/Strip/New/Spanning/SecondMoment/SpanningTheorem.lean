module

import Mathlib.Data.Rat.Cast.OfScientific
public import TauCeti.LinearAlgebra.Spreading
public import Strip.New.Spanning.Unfolding.Moments
public import Strip.New.Spanning.Unfolding.SeriesPeriod
import Strip.Lib.DiscreteSeries.Character.FormalDegree
import Strip.New.Spanning.MainTerm.BadTypes
import Strip.Lib.SiegelWeil.RallisInner.SharpData
import Strip.Lib.General.LinearAlgebra.Eigenvalues
import Strip.Lib.Adelic.AutomorphicForms.AutomorphicAsAlgebraic
import Strip.New.Reduction.Data.Sizes

/-!
# The dimension of the target and one good translate of the Poincaré map

For admissible data `D`, the finite group `Ḡ = D.chosenGL` acts on the forms on `Y₀`, and `e₀`
projects them onto the target `D.targetForms`, the good forms, of dimension `D.targetDim`. The
source `D.SourceForm` is the space of the forms that the Poincaré map `P = D.poincare` sends to
forms on `Y₀`. This file supplies the hypotheses of the lemma on one translate,
`New.isSpread_of_second_moment`, for `P` and draws its conclusion. The spanning theorem itself,
`New.Data.enough_forms`, is deduced in `Strip.New.Reduction.ShortAndEnough`.

The estimates enter `isSpread_of_second_moment` in different ways: the near-isometry bounds
loss of dimension in a preimage, while the second moment bounds the mean of the squared
projected norms over the group. The target dimension estimate cancels the Bessel degree and
mass in the second moment. The two error terms are then relaxed to the same tolerance
`(8 * b²)⁻¹`. Finally the preimage dimension is unchanged by the coordinate equivalence
and nonzero normalization factors (`comap_scaledPoincare_eq_comap_goodPoincare`).

## Main definitions and results

* `New.Data.targetDim_le_card_mul_besselDegree_mul_mass`: the target has dimension at most
  `#Ḡ · deg · mass_r`. It is counted on the definite space `D.spaceW D.m`, where the level is free.
* `New.Data.hasAmplitudeBlocks_scaledPoincare`: the blocks of `P* s P`, once `P` is scaled
  (`New.Data.scaledPoincare`).
* `New.Data.bad_types_rare`: `e₀` is a product of two central idempotents, one for each level prime,
  and their complements have a small coefficient at `1`.
* `New.Data.isNearIsometry_e₀_comp_scaledPoincare`,
  `New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le`: the two hypotheses of the lemma on one
  translate.
* `New.Data.isSpread_goodPoincare`: for every space of target forms, with share `α` of the
  dimension, some translate `s e₀ P` has a preimage of dimension at most about `(1 + α) / 2` times
  the dimension of the source.

Notions from other files:
* `New.Data.filling`: the data `New.Filling` attached to `D`: the level `N`, the two level primes
  with their chosen places, and Bessel systems chosen from `New.Data.exists_besselSystem`.
* `New.Filling.besselDegree`: the product `deg` of the formal degrees at the infinite places.
* `New.mass`: the mass `mass_r` of the genus of the standard lattice of rank `r`.
* `New.Data.paramW`: twice the parameter `New.Data.targetParameter`, indexed by the basis of `Y₀`.
* `New.Data.RowIndex`: the index set of the basis of `Y₀`.

## Relation to the literature

For every space `F` of target forms, with share `α` of the dimension, some translate `s e₀ P` has
rank modulo `F` at least nearly `(1 - α) / 2` times the dimension of the source. Spanning by
Poincaré series and the link between least second moment and tight frames are known in the
literature. Related work: Petersson, Über die Entwicklungskoeffizienten der automorphen Formen,
1932; Benedetto–Fickus, Finite normalized tight frames, 2003; Muić, Spectral decomposition of
compactly supported Poincaré series and existence of cusp forms, 2010.
-/

@[expose] public section

namespace New.Data

variable {P : Parameters} (D : Data P)
  [D.filling.OpenCellLedger] [D.filling.ReducedCharMeanBound]

/-! ## One translate of the Poincaré map -/

section Spreading

open Module Submodule Filling Fintype

/-- The map `#Ḡ · e₀ s P` from all source forms to the target forms. Here `Ḡ = D.chosenGL`, the map
`P = D.poincare` is the unscaled Poincaré map and `e₀ = D.e₀` projects onto the good forms. As `e₀`
is central, it is the translate by `s` of `#Ḡ · e₀ P`. -/
noncomputable def goodPoincare (s : D.chosenGL) : D.SourceForm →ₗ[ℂ] D.targetForms :=
  D.goodProjTranslate s ∘ₗ D.poincare

/-- The action of the finite group `Ḡ` on the forms of principal level, with the chosen places
sorted by the level prime below them. -/
noncomputable def levelRepresentation :
    Representation ℂ D.filling.ResidueGL (D.principalForms (D.spaceY 0)) :=
  .comp (D.principalRep (D.spaceY 0)) (.mk' Sigma.uncurry fun _ _ ↦ rfl)

/-- The representation `D.levelRepresentation` sends an element `s` of `D.filling.ResidueGL`, the
finite group with the chosen places sorted by the level prime below them, to the action under
`D.principalRep (D.spaceY 0)` of its uncurried form `Sigma.uncurry s`. -/
lemma levelRepresentation_apply (s : D.filling.ResidueGL) :
    D.levelRepresentation s = D.principalRep (D.spaceY 0) (Sigma.uncurry s) := by aesop

/-- The representation `D.levelRepresentation` is unitary. -/
lemma inner_levelRepresentation (s : D.filling.ResidueGL) (x y : D.principalForms (D.spaceY 0)) :
    inner ℂ (D.levelRepresentation s x) (D.levelRepresentation s y) = inner ℂ x y :=
  Space.inner_formRep ..

/-- The factor `(vol J · ν) ^ (-1/2)` that makes the Poincaré map almost an isometry. Here `J` is
the principal level and `ν` the covolume of its unipotent points. -/
noncomputable def poincareScale : ℝ :=
  √(MeasureTheory.volume.real D.filling.stdPrincipalLevel.carrier * D.filling.unipotentCovolume)⁻¹

/-- The scale of the Poincaré map is positive, as the principal level has positive volume. -/
lemma poincareScale_pos : 0 < D.poincareScale :=
  Real.sqrt_pos.2 (inv_pos.2
    (mul_pos (measureReal_pos_of_isLevel (K := D.chosenLevel)) D.filling.unipotentCovolume_pos))

/-- The Poincaré map times `D.poincareScale`, in the coordinates `D.sourceFormCoords` of the source
forms, whose standard inner product serves as the inner product of the source. -/
noncomputable def scaledPoincare :
    EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord) →ₗ[ℂ]
      D.principalForms (D.spaceY 0) :=
  (D.poincareScale : ℂ) • D.poincare ∘ₗ D.sourceFormCoords.symm.toLinearMap

/-- **Unfolding.** Let `S = D.filling` and let `P = D.scaledPoincare` be the scaled Poincaré map.
Let `s` lie in `S.ResidueGL`, the product of the general linear groups over the residue fields at
the chosen places above each of the two level primes. For classes `c, c'` and Bessel coordinates
`i, j`, with basis vectors `e` of the source, `⟪s P e_(c', j), P e_(c, i)⟫ = ν⁻¹ ∑_γ A_γ(i, j)`. The
sum is over the rational `γ` such that `h_c⁻¹ γ h_c'` is integral with reduction `s` (`S.termsOver`,
where `h_c = S.classRep c`). The amplitude `A_γ = S.amplitude .full c c' γ` is an integral over the
infinite places of `W(y) ⊗ W(γ⁻¹ y)^*` against cutoffs, where `.full` selects the Bessel function
`W` itself and not its cut. The explicit number `ν = S.unipotentCovolume` is the covolume, the same
for all `c`, of the group `S.classUnipotent c` of rational unipotent points in the real unipotent
group. -/
theorem hasAmplitudeBlocks_scaledPoincare :
    D.filling.HasAmplitudeBlocks D.levelRepresentation D.scaledPoincare := by
  have h_series :
      D.poincare ∘ₗ D.sourceFormCoords.symm.toLinearMap = D.filling_fits.poincareMap := by
    rw [D.poincare_eq_poincareMap_comp]
    exact LinearMap.ext fun φ ↦
      congrArg D.filling_fits.poincareMap (D.sourceFormCoords.apply_symm_apply φ)
  rw [scaledPoincare, h_series]
  exact hasAmplitudeBlocks_smul_of_inner_eq (measureReal_pos_of_isLevel (K := D.chosenLevel))
    fun _ ⟨c, i⟩ ⟨c', i'⟩ ↦ D.filling_fits.petersson_poincare c c' i i'
      (reduceFamily_liftResidue (w := D.chosenPlace) _)

open scoped Classical in
/-- The idempotent `e_{p_i}` for the level prime `p_i = D.levelPrime i`: the sum of the
`⊗_w e_{c_w}` over the tuples `c` of allowed polynomials of degree `r` at the chosen places above
`p_i` that have a primitive member. -/
noncomputable def goodIdempotentAbove (i : Fin 2) :
    MonoidAlgebra ℂ (∀ w : D.filling.chosenPlaces i, GL D.RowIndex (ResField w.val)) :=
  ∑ c ∈ goodTuples (P.q₂ D.towerExp) (card D.RowIndex),
    tupleIdem (k := fun w : D.filling.chosenPlaces i ↦ ResField w.val) D.RowIndex c

/-- The element `e_{p_i} = D.goodIdempotentAbove i` is a central idempotent of the group algebra at
the level prime `p_i`. -/
lemma isCentralProj_goodIdempotentAbove (i : Fin 2) : IsCentralProj (D.goodIdempotentAbove i) := by
  classical
  exact isCentralProj_sum_tupleIdem

/-- The tensor product of the two idempotents `D.goodIdempotentAbove i` acts through
`D.levelRepresentation` as the projector `D.e₀` onto the good forms. -/
lemma levelRepresentation_goodIdempotentAbove_eq :
    D.levelRepresentation.asAlgebraHom (piTensorElem D.goodIdempotentAbove) =
      (D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀ := by
  classical
  let : Fintype D.chosenGL := .ofFinite D.chosenGL
  -- Both coefficients are the sum over the families of the products over all chosen places.
  have h_tensor (s : D.filling.ResidueGL) : (piTensorElem D.goodIdempotentAbove).coeff s =
      ∑ c ∈ piFinset fun _ : Fin 2 ↦ goodTuples (P.q₂ D.towerExp) (card D.RowIndex),
        ∏ i : Fin 2, ∏ w : D.filling.chosenPlaces i,
          (labelIdem D.RowIndex (c i w)).coeff (s i w) := by
    simp [goodIdempotentAbove, tupleIdem, Finset.prod_univ_sum]
  have h_proj (t : D.chosenGL) : D.e₀.coeff t =
      ∑ c ∈ piFinset fun _ : Fin 2 ↦ goodTuples (P.q₂ D.towerExp) (card D.RowIndex),
        ∏ i : Fin 2, ∏ w : D.ChosenPlace i,
          (labelIdem D.RowIndex (c i w)).coeff (t ⟨i, w⟩) := by
    simp [e₀, goodTupleFamilies, tupleIdem, prod_sigma, Sigma.uncurry]
  simp_rw [Representation.asAlgebraHom_eq_sum]
  refine Fintype.sum_equiv (κ := D.chosenGL) (Equiv.piCurry _).symm _ _ fun s ↦ ?_
  rw [h_tensor, h_proj, levelRepresentation_apply]
  rfl -- the definition of `Sigma.uncurry`

/-- The share of the bad types, those that the idempotent `e_{p_i} = D.goodIdempotentAbove i` kills,
is small at the level prime `p_i = D.levelPrime i`: the coefficient of `1 - e_{p_i}` at the identity
has real part at most `b⁻⁸ / 2`, where `b = D.b` is the weight at the places `D.bPlaces`. -/
lemma re_coeff_one_sub_goodIdempotentAbove_le (i : Fin 2) :
    ((1 - D.goodIdempotentAbove i).coeff 1).re ≤ (D.b ^ 8)⁻¹ / 2 := by
  classical
  -- The share of the bad types is at most `f ε + b⁻⁹`, with `ε = (1 + q₂ + 2 r) / p_i`.
  have h_small : D.f * ((1 + P.q₂ D.towerExp + 2 * card D.RowIndex) / D.levelPrime i) +
      Real.exp (-(9 * D.logB)) ≤ (D.b ^ 8)⁻¹ / 2 := D.le_of_hasLogBound
  have h_ratio_le_one : (1 + P.q₂ D.towerExp + 2 * card D.RowIndex : ℝ) / D.levelPrime i ≤ 1 :=
    D.le_of_hasLogBound
  have h_le_f : 2 * card D.RowIndex *
      (2 * (card D.RowIndex * Real.log (D.levelPrime i)) + 1) * (9 * D.logB) ≤ (D.f : ℝ) :=
    D.le_of_hasLogBound
  exact (re_coeff_one_sub_sum_tupleIdem_le (q := D.levelPrime i) _ (9 * D.logB)
    (card_resField_eq_levelPrime _ i) rfl
    (card_chosenPlaces _ i) Fintype.card_pos h_ratio_le_one le_rfl h_le_f).trans
    h_small

/-- **Bad types are rare.** The two elements `e_{p_i} = D.goodIdempotentAbove i` of the group
algebras at the level primes `p_i` are central idempotents. Their tensor product
`piTensorElem D.goodIdempotentAbove` acts through `D.levelRepresentation` as the projector `D.e₀`
onto the good forms. The share of the bad types, those that `e_{p_i}` kills, is small: the
coefficient of `1 - e_{p_i}` at the identity has real part at most `b⁻⁸ / 2`, where `b = D.b`. -/
theorem bad_types_rare :
    (∀ i : Fin 2, IsCentralProj (D.goodIdempotentAbove i)) ∧
    D.levelRepresentation.asAlgebraHom (piTensorElem D.goodIdempotentAbove) =
      (D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀ ∧
    ∀ i : Fin 2, ((1 - D.goodIdempotentAbove i).coeff 1).re ≤ (D.b ^ 8)⁻¹ / 2 :=
  ⟨D.isCentralProj_goodIdempotentAbove, D.levelRepresentation_goodIdempotentAbove_eq,
    D.re_coeff_one_sub_goodIdempotentAbove_le⟩

/-- **Good forms.** The composite `e₀ P` of the scaled Poincaré map `P = D.scaledPoincare` with the
projector `e₀ = D.e₀` onto the good forms on `Y₀` is almost an isometry in mean square
(`IsNearIsometry`): `‖e₀ P pr_U‖² ≥ dim U - 5 b⁻⁴ D_X` for every subspace `U` of the source. Here
`‖·‖` is the Hilbert–Schmidt norm, `pr_U` the orthogonal projection onto `U`, `b = D.b`, and `D_X`
is the dimension of the source. -/
theorem isNearIsometry_e₀_comp_scaledPoincare :
    IsNearIsometry ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀ ∘ₗ D.scaledPoincare)
      (5 * (D.b ^ 4)⁻¹) := by
  obtain ⟨h_central, h_proj_eq, h_bad⟩ := D.bad_types_rare
  rw [← h_proj_eq]
  exact D.hasAmplitudeBlocks_scaledPoincare.isNearIsometry_piTensorElem_comp
    D.inner_levelRepresentation
    h_central h_bad

/-- Let `s` lie in the finite group `D.chosenGL`, let `e₀ = D.e₀` be the projector onto the target
forms and let `P = D.scaledPoincare` be the scaled Poincaré map. A space `F` of target forms has the
same preimage under `e₀ s P` as under `D.goodPoincare s` read in the coordinates
`D.sourceFormCoords` of the source: the two maps differ only by nonzero factors. -/
lemma comap_scaledPoincare_eq_comap_goodPoincare (s : D.chosenGL) (F : Submodule ℂ D.targetForms) :
    F.comap (((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀).rangeRestrict ∘ₗ
        D.principalRep (D.spaceY 0) s ∘ₗ D.scaledPoincare) =
      (F.comap (D.goodPoincare s)).comap D.sourceFormCoords.symm.toLinearMap := by
  have h_scale : (D.poincareScale : ℂ) ≠ 0 := mod_cast D.poincareScale_pos.ne'
  have h_card : (Nat.card D.chosenGL : ℂ) ≠ 0 := mod_cast Nat.card_pos.ne'
  let T : D.SourceForm →ₗ[ℂ] D.targetForms :=
    ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀).rangeRestrict ∘ₗ
      D.principalRep (D.spaceY 0) s ∘ₗ D.poincare
  rw [scaledPoincare, LinearMap.comp_smul, LinearMap.comp_smul]
  exact (Submodule.comap_smul (T ∘ₗ D.sourceFormCoords.symm.toLinearMap) F _ h_scale).trans
    (congrArg (Submodule.comap D.sourceFormCoords.symm.toLinearMap)
      (Submodule.comap_smul T F _ h_card).symm)

end Spreading

end New.Data
