module

import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.NumberTheory.NumberField.Countable
public import Strip.New.Spanning.MainTerm.FillingLevel
public import Strip.New.Spanning.Unfolding.Climbing
public import Strip.New.Spanning.Frames.BesselVector
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
import Strip.Lib.Weil.DualPair.Defs
import Strip.Lib.Weil.Unramified.HeckeGL
import Strip.Lib.General.LinearAlgebra.TensorChains
import Strip.Lib.General.Measure.Group
import Strip.New.Spanning.Frames.FiniteDepth
import Strip.New.Spanning.Frames.FiniteShells

/-! # `Twist.New.Spanning.Frames.FixedLines`: `Strip` part

The `Strip`-layer declarations of `Twist.New.Spanning.Frames.FixedLines`, split out of it in the layered
refactor (stage 3). See `Twist.New.Spanning.Frames.FixedLines` for the overview. -/

@[expose] public section

namespace New.Filling

open NumberField Matrix Finset Fintype MeasureTheory Valued Floors ENNReal Subgroup Pi
  IntegralPlace

section OnePlace

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : Filling E 𝔰} {T : Finset (FinPlace E)}

/-! ### Few integers are not units -/

variable (S) in
open scoped Classical in
/-- The chosen places of the filling `S`, above both level primes, and their conjugates. -/
noncomputable def chosenPlacesAndConj : Finset (FinPlace E) :=
  univ.biUnion fun p : Σ i : Fin 2, S.chosenPlaces i ↦
    {(p.2 : FinPlace E), star (p.2 : FinPlace E)}

theorem mem_chosenPlacesAndConj {w : FinPlace E} :
    w ∈ S.chosenPlacesAndConj ↔
      ∃ (i : Fin 2) (s : FinPlace E), s ∈ S.chosenPlaces i ∧ (w = s ∨ w = star s) := by
  simp [chosenPlacesAndConj]

/-- Let `S` be a filling over `E` (the data of the filling theorem), whose chosen places
`S.chosenPlaces` lie above its two level primes. Suppose every place of `T` is a chosen place of `S`
or the conjugate of one. Then for each `w ∈ T` the residue field order `w.q` is at least
`S.b ^ 10`. -/
theorem b_pow_ten_le_q (hT : T ⊆ S.chosenPlacesAndConj) {w : FinPlace E} (hw : w ∈ T) :
    S.b ^ 10 ≤ w.q := by
  obtain ⟨i, s, hs, hws⟩ : ∃ (i : Fin 2) (s : FinPlace E),
      s ∈ S.chosenPlaces i ∧ (w = s ∨ w = star s) :=
    mem_chosenPlacesAndConj.1 (hT hw)
  have h_conj : w.q = s.q := by
    obtain rfl | rfl := hws
    · rfl
    · exact q_star s
  rw [h_conj, S.chosenPlaces_q i s hs]
  exact S.le_levelPrime i

/-- If every place of `T` is a chosen place of the filling `S` or the conjugate of one, then `T` has
at most `S.b` elements. -/
theorem card_le_b_of_subset_chosenPlacesAndConj (hT : T ⊆ S.chosenPlacesAndConj) :
    (#T : ℝ) ≤ S.b := by
  classical
  have h_chosen : card (Σ i : Fin 2, S.chosenPlaces i) = 2 * numInfPlaces E := by
    simp [S.card_chosenPlaces]
  have h_pairs : #T ≤ 2 * numInfPlaces E * 2 := by
    grw [hT, chosenPlacesAndConj, card_biUnion_le_card_mul _ _ 2 fun _ _ ↦ card_le_two, card_univ,
      h_chosen]
  have h_real : (#T : ℝ) ≤ 2 * numInfPlaces E * 2 := mod_cast h_pairs
  linarith [S.numInfPlaces_le_div, S.one_le_b]

variable [fT : T.StarStable] [P : IntegralPlace (LocProd T)]

open scoped Classical in
/-- Let `P.integers` be the ring of integers of the product `LocProd T` of the completions at `T`,
with units `P.intUnits`. Almost every integer that is not a unit is divisible by the uniformiser at
some place `w` of `T`. -/
private lemma integers_diff_intUnits_ae_le_iUnion :
    (P.integers \ P.intUnits : Set (LocProd T)) ≤ᵐ[volume]
      ⋃ w : T, {x : LocProd T | (MulEquiv.piUnits.symm
        (mulSingle w (uniformizer (w : FinPlace E))) : (LocProd T)ˣ)⁻¹.val * x ∈ integers} := by
  filter_upwards [P.ae_isUnit]
  rintro _ ⟨y, rfl⟩ ⟨hy_int, hy_nonunit⟩
  -- Some component of `y` lies in the maximal ideal, or `y⁻¹` would be integral.
  obtain ⟨j, hj⟩ : ∃ j : T, v (y.val j) < 1 := by
    by_contra! h_one_le
    refine hy_nonunit ⟨hy_int, y, mem_O_locProd.2 fun j ↦ ?_, rfl⟩
    have h_inv : y⁻¹.val j = (y.val j)⁻¹ := by simp
    rw [h_inv, map_inv₀]
    exact inv_le_one_of_one_le₀ (h_one_le j)
  refine Set.mem_iUnion.2 ⟨j, mem_O_locProd.2 fun i ↦ ?_⟩
  obtain rfl | hij : i = j ∨ i ≠ j := eq_or_ne i j
  · have h_comp : ((MulEquiv.piUnits.symm (mulSingle i (uniformizer (i : FinPlace E))) :
        (LocProd T)ˣ)⁻¹.val * y.val) i = (uniformizer (i : FinPlace E)).val⁻¹ * y.val i := by
      simp
    rw [h_comp]
    exact v_uniformizer_inv_mul_le_one_iff.2 hj
  · have h_comp : ((MulEquiv.piUnits.symm (mulSingle j (uniformizer (j : FinPlace E))) :
        (LocProd T)ˣ)⁻¹.val * y.val) i = y.val i := by simp [hij]
    rw [h_comp]
    exact mem_O_locProd.1 hy_int i

open scoped Classical in
/-- The elements of `LocProd T` that the uniformiser at the place `w` of `T` divides in the
integers have volume `1 / q`, with `q` the norm of `w`. -/
private lemma volume_setOf_uniformizer_inv_mul_mem_integers (w : T) :
    volume {x : LocProd T | (MulEquiv.piUnits.symm
        (mulSingle w (uniformizer (w : FinPlace E))) : (LocProd T)ˣ)⁻¹.val * x ∈ integers} =
      ENNReal.ofReal ((w : FinPlace E).q : ℝ)⁻¹ := by
  rw [volume_setOf_mul_mem, modulus_eq_inv_genIndex, genIndex_eq_inv_prod_norm,
    Fintype.prod_eq_single w]
  · simp [norm_locField_eq_q_zpow]
  · intro i hi
    simp [hi]

/-- Let `S` be an admissible filling with base `b = S.b`, let every place of `T` be a chosen place
of `S` or the conjugate of one, and let `P.integers` be the ring of integers of the product
`LocProd T` of the completions at `T`, with units `P.intUnits`. Then (a) `2 ≤ b ^ 9`, and (b) the
integers that are not units have volume at most `(b ^ 9)⁻¹`. -/
theorem volume_integers_diff_intUnits_le (hT : T ⊆ S.chosenPlacesAndConj) :
    2 ≤ ENNReal.ofReal (S.b ^ 9) ∧
    volume (P.integers \ P.intUnits : Set (LocProd T)) ≤ (ENNReal.ofReal (S.b ^ 9))⁻¹ := by
  -- Almost every element of `LocProd T` is a unit (`P.ae_isUnit`), and an integer that is a unit of
  -- `LocProd T` but not of `P.integers` is divisible by the uniformiser `c w` at some `w`. Each
  -- such set of multiples has volume `1 / q ≤ b⁻¹⁰`, and `T` has at most `4 * numInfPlaces E ≤ b`
  -- places.
  classical
  let c (w : T) : (LocProd T)ˣ :=
    MulEquiv.piUnits.symm (mulSingle w (uniformizer (w : FinPlace E)))
  have hb : 1000 ≤ S.b := S.thousand_le_b
  constructor
  · grw [← hb]
    bound
  have h_sub : (P.integers \ P.intUnits : Set (LocProd T)) ≤ᵐ[volume]
      ⋃ w : T, {x : LocProd T | (c w)⁻¹.val * x ∈ integers} :=
    integers_diff_intUnits_ae_le_iUnion
  have h_vol (w : T) :
      volume {x : LocProd T | (c w)⁻¹.val * x ∈ integers} ≤ ENNReal.ofReal (S.b ^ 10)⁻¹ := by
    have h_q : S.b ^ 10 ≤ (w : FinPlace E).q := b_pow_ten_le_q hT w.prop
    have h_eq : volume {x : LocProd T | (c w)⁻¹.val * x ∈ integers} =
        ENNReal.ofReal ((w : FinPlace E).q : ℝ)⁻¹ :=
      volume_setOf_uniformizer_inv_mul_mem_integers w
    rw [h_eq]
    gcongr
  have h_card : (#T : ℝ) ≤ S.b := card_le_b_of_subset_chosenPlacesAndConj hT
  calc volume (P.integers \ P.intUnits : Set (LocProd T))
    _ ≤ ∑ w : T, volume {x : LocProd T | (c w)⁻¹.val * x ∈ integers} :=
      (measure_mono_ae h_sub).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _ : T, ENNReal.ofReal (S.b ^ 10)⁻¹ := sum_le_sum fun w _ ↦ h_vol w
    _ = ENNReal.ofReal (#T * (S.b ^ 10)⁻¹) := by
      rw [sum_const, card_univ, card_coe, ← ofReal_nsmul, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (S.b * (S.b ^ 10)⁻¹) := by gcongr
    _ = (ENNReal.ofReal (S.b ^ 9))⁻¹ := by
      rw [← ofReal_inv_of_pos (by positivity)]
      congr 1
      field_simp

end OnePlace

end New.Filling
