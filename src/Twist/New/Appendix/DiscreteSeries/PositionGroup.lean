module

import Strip.Lib.General.Measure.Group
public import Strip.New.Appendix.DiscreteSeries.Positions
import Strip.Lib.DiscreteSeries.FlenstedJensen.PsiKTypes
import Strip.Lib.DiscreteSeries.FlenstedJensen.RightDerivatives
import Strip.Lib.DiscreteSeries.Haar.GramPolar
public import Strip.New.Appendix.DiscreteSeries.Periods
import Strip.New.Appendix.DiscreteSeries.StationaryPosition
public import Strip.New.Appendix.DiscreteSeries.PositionGroup
public import Twist.Lib.Adelic.Unitary.ComponentsAndBlockSums
public import Twist.New.Appendix.DiscreteSeries.Periods

/-! # `Strip.New.Appendix.DiscreteSeries.PositionGroup`: `Twist` part

The `Twist`-layer declarations of `Strip.New.Appendix.DiscreteSeries.PositionGroup`, split out of it in the layered
refactor (stage 3). See `Strip.New.Appendix.DiscreteSeries.PositionGroup` for the overview. -/

@[expose] public section

/-! ## Restriction to `U(ε)` -/

section RestrictionLemma

open Matrix Fintype MeasureTheory ComplexConjugate Norms.L2Operator

namespace New.DiscreteSeries

variable {n X : Type} [Fintype n] [DecidableEq n] [Fintype X] {ε : n → ℤˣ}

/-- Let `(v, i₀)` be a position of `U(ε)` in `U(ε ⊕ 1)` with one vector `v₁`, the only column of
`v`. If `v₁` has norm `1` for the form `ε ⊕ 1`, the matrix `(i₀, v₁)` preserves that form. -/
lemma IsPosition.gram_fromCols {v : Matrix (n ⊕ Unit) (Fin 1) ℂ} {i₀ : Matrix (n ⊕ Unit) n ℂ}
    (hP : IsPosition (Sum.elim ε 1) ε 0 v i₀)
    (h_norm : (vᴴ * signMatrix (Sum.elim ε (1 : Unit → ℤˣ)) * v) 0 0 = 1) :
    (fromCols i₀ (replicateCol Unit (v.col 0)))ᴴ * signMatrix (Sum.elim ε 1) *
      fromCols i₀ (replicateCol Unit (v.col 0)) = signMatrix (Sum.elim ε 1) := by
  have h_herm : ((fromCols i₀ (replicateCol Unit (v.col 0)))ᴴ * signMatrix (Sum.elim ε 1) *
      fromCols i₀ (replicateCol Unit (v.col 0))).IsHermitian :=
    isHermitian_conjTranspose_mul_mul _ (by simp [IsHermitian, signMatrix])
  refine Eq.trans ?_ (signMatrix_sum ε 1)
  -- The blocks: `i₀` is an isometry, `v₁` is orthogonal to its image (twice), `v₁` has norm `1`.
  ext (a | a) (b | b)
  · exact congrFun₂ hP.isometry a b
  · exact congrFun₂ hP.orthogonal a 0
  · rw [← h_herm.apply, fromBlocks_apply₂₁, Matrix.zero_apply, star_eq_zero]
    exact congrFun₂ hP.orthogonal b 0
  · exact h_norm.trans (by simp)

/-- For `w` in `U(ε ⊕ 1)` and `g` in `U(ε)`: `w (g ⊕ 1) w⁻¹ - 1 = w ((g - 1) ⊕ 0) w⁻¹`. -/
lemma conj_inl_sub_one (w : USign (Sum.elim ε (1 : Unit → ℤˣ))) (g : USign ε) :
    ((w * U.inl ε 1 g * w⁻¹ : USign (Sum.elim ε 1)) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) - 1 =
      (w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) * fromBlocks ((g : Matrix n n ℂ) - 1) 0 0 0 *
        (↑(w⁻¹) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) := by
  have h_block : (U.inl ε (1 : Unit → ℤˣ) g : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) - 1 =
      fromBlocks ((g : Matrix n n ℂ) - 1) 0 0 0 := by
    ext (a | a) (b | b) <;> simp [Matrix.one_apply]
  simp [← h_block, mul_sub_one, sub_mul]

/-- If `g` in `U(ε)` is within `1` of the identity, then `‖w (g ⊕ 1) w⁻¹‖ ≤ 1 + ‖w‖²` for `w` in
`U(ε ⊕ 1)`, in the `L²` operator norm. -/
lemma norm_conj_inl_le (w : USign (Sum.elim ε (1 : Unit → ℤˣ))) {g : USign ε}
    (hg : ‖(g : Matrix n n ℂ) - 1‖ ≤ 1) :
    ‖((w * U.inl ε 1 g * w⁻¹ : USign (Sum.elim ε 1)) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ ≤
      1 + ‖(w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ ^ 2 := by
  set W : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ := ↑w
  set Y : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ := fromBlocks ((g : Matrix n n ℂ) - 1) 0 0 0 with hY
  have hY_le : ‖Y‖ ≤ 1 := by rwa [hY, norm_fromBlocks_zero_zero, norm_zero,
    max_eq_left (norm_nonneg _)]
  calc ‖((w * U.inl ε 1 g * w⁻¹ : USign (Sum.elim ε 1)) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖
      = ‖1 + W * Y * (↑(w⁻¹) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ := by
        rw [← conj_inl_sub_one w g, add_sub_cancel]
    _ ≤ 1 + ‖W‖ * ‖Y‖ * ‖W‖ := (norm_add_le _ _).trans
        (add_le_add norm_one.le (norm_mul₃_le.trans_eq (by rw [U.norm_inv w])))
    _ ≤ 1 + ‖W‖ * 1 * ‖W‖ := by gcongr
    _ = 1 + ‖W‖ ^ 2 := by ring

/-- For `w` in `U(ε ⊕ 1)` and `g` in `U(ε)`: `(w (g ⊕ 1) w⁻¹ - 1) w = w ((g - 1) ⊕ 0)`. -/
lemma conj_inl_sub_one_mul (w : USign (Sum.elim ε (1 : Unit → ℤˣ))) (g : USign ε) :
    (((w * U.inl ε 1 g * w⁻¹ : USign (Sum.elim ε 1)) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) - 1) *
        (w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) =
      (w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) * fromBlocks ((g : Matrix n n ℂ) - 1) 0 0 0 :=
  (Units.eq_mul_inv_iff_mul_eq _).1 (conj_inl_sub_one w g)

omit [DecidableEq n] in
private lemma mul_frame_blocks_iff
    {Y W : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ} {D : Matrix n n ℂ}
    {A : Matrix (n ⊕ Unit) n ℂ} {b : Matrix (n ⊕ Unit) Unit ℂ} (hw : W = fromCols A b) :
    Y * W = W * fromBlocks D 0 0 0 ↔ Y * A = A * D ∧ Y * b = 0 := by
  simp [hw, mul_fromCols, fromCols_mul_fromBlocks, fromCols_ext_iff]

/-- Let `w = (i₀, v₁)` lie in `U(ε ⊕ 1)`, where `v₁` is the only column of `v`. For `g` in `U(ε)`
the element `w (g ⊕ 1) w⁻¹` fixes `v₁`: its difference with `1` lowers the flag of `v`, with sum of
coefficients `0`. -/
lemma lowersFlag_conj_inl_sub_one {v : Matrix (n ⊕ Unit) (Fin 1) ℂ} {i₀ : Matrix (n ⊕ Unit) n ℂ}
    {w : USign (Sum.elim ε (1 : Unit → ℤˣ))}
    (hw : (w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) = fromCols i₀ (replicateCol Unit (v.col 0)))
    (g : USign ε) :
    LowersFlag 0 v
      (((w * U.inl ε 1 g * w⁻¹ : USign (Sum.elim ε 1)) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) - 1)
      0 := by
  refine ⟨0, fun a ↦ a.elim0, ?_, Finset.sum_of_isEmpty _⟩
  rw [Matrix.mul_zero]
  ext i b
  obtain rfl : b = 0 := Fin.fin_one_eq_zero b
  exact congrFun₂ ((mul_frame_blocks_iff hw).mp (conj_inl_sub_one_mul w g)).2 i ()

/-- Let `w = (i₀, v₁)` lie in `U(ε ⊕ 1)`, where `v₁` is the only column of `v`. For `g` in `U(ε)`,
`InducesOn 0 v i₀` holds: `w (g ⊕ 1) w⁻¹ - 1` acts on the image of `i₀` as `g - 1`. So
`(w (g ⊕ 1) w⁻¹ - 1) i₀ = i₀ (g - 1)`. -/
lemma inducesOn_conj_inl_sub_one {v : Matrix (n ⊕ Unit) (Fin 1) ℂ} {i₀ : Matrix (n ⊕ Unit) n ℂ}
    {w : USign (Sum.elim ε (1 : Unit → ℤˣ))}
    (hw : (w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) = fromCols i₀ (replicateCol Unit (v.col 0)))
    (g : USign ε) :
    InducesOn 0 v i₀
      (((w * U.inl ε 1 g * w⁻¹ : USign (Sum.elim ε 1)) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) - 1)
      ((g : Matrix n n ℂ) - 1) := by
  exact ⟨0, by simpa using ((mul_frame_blocks_iff hw).mp (conj_inl_sub_one_mul w g)).1⟩

/-- Let `(v, i₀)` be a position of `U(ε)` in `U(ε ⊕ 1)` with `d = 0`: `v` has a single column `v₁`,
of norm `±1` for the form `ε ⊕ 1`, and `i₀` is an isometry of `(ℂ^n, ε)` into its orthogonal
complement. Let `w = (i₀, v₁)` lie in `U(ε ⊕ 1)`. Every element `g` of `positionGroup (ε ⊕ 1) v`,
the stabilizer of `v₁`, has the form `w (y ⊕ 1) w⁻¹` with `y` in `U(ε)`. -/
lemma IsPosition.exists_conj_inl_eq {v : Matrix (n ⊕ Unit) (Fin 1) ℂ} {i₀ : Matrix (n ⊕ Unit) n ℂ}
    {w : USign (Sum.elim ε (1 : Unit → ℤˣ))} (hP : IsPosition (Sum.elim ε 1) ε 0 v i₀)
    (hw : (w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) = fromCols i₀ (replicateCol Unit (v.col 0)))
    {g : USign (Sum.elim ε (1 : Unit → ℤˣ))} (hg : g ∈ positionGroup (Sum.elim ε 1) v) :
    ∃ y : USign ε, w * U.inl ε 1 y * w⁻¹ = g := by
  -- The element `g` acts on the image of `i₀` by some `y` in `U(ε)`, and it fixes `v₁`.
  let y : USign ε := hP.inducedHom ⟨g, hg⟩
  set Y : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ := (g : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) - 1
  have h_image : Y * i₀ = i₀ * ((y : Matrix n n ℂ) - 1) := by
    obtain ⟨C, hC⟩ : InducesOn 0 v i₀ Y ((y : Matrix n n ℂ) - 1) := hP.inducesOn ⟨g, hg⟩
    rw [hC, Subsingleton.elim C 0, Matrix.mul_zero, add_zero]
  have h_vec : Y * replicateCol Unit (v.col 0) = 0 := by
    obtain ⟨N, hN : Y * v = initCols v * N⟩ := exists_sub_one_mul_eq_initCols_mul ⟨g, hg⟩
    rw [Subsingleton.elim N 0, Matrix.mul_zero] at hN
    ext i b
    exact congrFun₂ hN i 0
  refine ⟨y, Subtype.ext (Units.ext (sub_left_injective (b := 1) ?_))⟩
  exact (Units.mul_left_inj _).1
    ((conj_inl_sub_one_mul w y).trans ((mul_frame_blocks_iff hw).mpr ⟨h_image, h_vec⟩).symm)

omit [Fintype X] [DecidableEq n] in
/-- If `l` has gap `h` and is steep (its weight is `0` on `X` and in `[-3 B, -B]` elsewhere),
the weight of the lowest `K`-type of `-l` lies in `[0, 3 B]`. -/
lemma IsSteep.lowestKType_neg_mem {B : ℝ} {l : HCParam ε} {M h : ℕ} {e : X ⊕ Fin M ≃ n}
    (h_steep : IsSteep l B e) (hl_gap : l.HasGap h) (hB : 0 ≤ B) (i : n) :
    ((-l).lowestKType i : ℝ) ∈ Set.Icc 0 (3 * B) := by
  obtain ⟨x | a, rfl⟩ := e.surjective i
  · simpa [h_steep.weight_eq_zero] using hB
  · obtain ⟨h_lower, h_upper⟩ := h_steep.weight_mem a
    have h_neg : ((-l).lowestKType (e (Sum.inr a)) : ℝ) = -l.lowestKType (e (Sum.inr a)) := by simp
    exact ⟨by linarith, by linarith⟩

/-- If the entries of `i₀` and of the only column of `v` have norm at most `R`, then the square
matrix `(i₀, v)` of size `card n + 1` has squared operator norm at most `(card n + 1)⁴ R²`. -/
lemma sq_norm_fromCols_le {v : Matrix (n ⊕ Unit) (Fin 1) ℂ} {i₀ : Matrix (n ⊕ Unit) n ℂ} {R : ℝ}
    (hv : ∀ (i : n ⊕ Unit) (a : Fin 1), ‖v i a‖ ≤ R)
    (hi₀ : ∀ (i : n ⊕ Unit) (a : n), ‖i₀ i a‖ ≤ R) :
    ‖fromCols i₀ (replicateCol Unit (v.col 0))‖ ^ 2 ≤ card (n ⊕ Unit) ^ 4 * R ^ 2 := by
  calc _ ≤ (card (n ⊕ Unit) * card (n ⊕ Unit) * R) ^ 2 := by
        gcongr
        refine l2_opNorm_le_of_apply fun i a ↦ ?_
        rcases a with a | a
        exacts [hi₀ i a, hv i 0]
    _ = card (n ⊕ Unit) ^ 4 * R ^ 2 := by ring

omit [Fintype X] in
/-- Let the integer vectors `l = 2 λ` for `U(ε)` and `-l'` for `U(ε ⊕ 1)` be steep with `B ≥ 1`: on
`X` the signs are `+1` and the weight of the lowest `K`-type is `0`; on the other `M`, resp.
`M + 1`, coordinates the signs are `+, -, +, …` and the weight decreases strictly in `[-3 B, -B]`.
Let `M` be even and let `λ` be a Harish-Chandra parameter with gap at least `h` between
entries of opposite signs. Then `-l'`, `-l` have a stationary position with one vector `v`: an
isometry `i₀` of `(ℂ^n, ε)` into the orthogonal complement of `v`, the identity on `ℂ^X`, with
`i₀† μ' i₀ = μ` for the weights `μ'`, `μ` of `-l'`, `-l` as diagonal matrices. The form of signs
`ε ⊕ 1` has value `1` at `v`, and the entries of `v`, `i₀` have modulus at most `(6 B) ^ (M + 1)`.
-/
lemma IsSteep.exists_isStationary_conjTranspose_mul_mul_eq_one {B : ℝ} {l : HCParam ε}
    {l' : HCParam (Sum.elim ε (1 : Unit → ℤˣ))} {M h : ℕ} {e : X ⊕ Fin M ≃ n}
    {e' : X ⊕ Fin (M + 1) ≃ n ⊕ Unit} (hM : Even M) (h_steep : IsSteep l B e)
    (h_steep' : IsSteep (-l') B e') (hB : 1 ≤ B) (hl_gap : l.HasGap h) :
    ∃ (v : Matrix (n ⊕ Unit) (Fin 1) ℂ) (i₀ : Matrix (n ⊕ Unit) n ℂ),
      IsStationary (-l') (-l) e' e 0 v i₀ ∧
      (vᴴ * signMatrix (Sum.elim ε (1 : Unit → ℤˣ)) * v) 0 0 = 1 ∧
      (∀ (i : n ⊕ Unit) (a : Fin 1), ‖v i a‖ ≤ (6 * B) ^ (M + 1)) ∧
      ∀ (i : n ⊕ Unit) (a : n), ‖i₀ i a‖ ≤ (6 * B) ^ (M + 1) := by
  classical
  have h_mono : StrictMono fun a : Fin M ↦ (-l).lowestKType (e (Sum.inr a)) := by
    simpa using h_steep.weight_strictAnti.neg
  obtain ⟨v, i₀, hP, h_norm, h_vec_le, h_isometry_le, -⟩ :=
    h_steep'.exists_isStationary (k := -l) (d := 0) hB rfl h_steep.sign_inl
      (by simp [h_steep.weight_eq_zero]) h_steep.sign_inr h_mono (by linarith) fun a ↦
        h_steep.lowestKType_neg_mem hl_gap (by linarith) (e (Sum.inr a))
  rw [show 6 * B = 3 * B + 3 * B by ring]
  -- The form takes the value `(-1) ^ M` at `v`, and `M` is even.
  exact ⟨v, i₀, hP, h_norm.trans hM.neg_one_pow, h_vec_le, h_isometry_le⟩

/-- **Restriction.** Let the parameter `l = 2 λ` of `U(ε)` be steep for `(X, M, B)` with `M` even
and `B ≥ 1`, and let `l' = 2 λ'` be a parameter of `U(ε ⊕ 1)` with `-l'` steep for `(X, M + 1, B)`.
With `n = card n`, let `HasLargeGap h` hold for both: the entries of `l` (resp. `l'`) are distinct
and of the parity of `n - 1` (resp. `n`), and two entries of `λ` (resp. `λ'`) at coordinates of
opposite sign differ by at least `500 n³ + h` (resp. `500 (n + 1)³ + h`). Let the entries of `l`,
`l'` be bounded by `L`, let `β ≥ 10¹²` bound `2 n + 1 + L` and `(n + 1)⁴ (6 B) ^ (2 M + 2)`, and let
`h ≥ 10³⁰ ((2 n + 1)² log β)³`.

Let `c_l`, `c_l'` be the discrete series coefficients `HCParam.dsCoeff`, given by Flensted-Jensen's
integral over the maximal compact subgroup, divided by the squared norm of the lowest `K`-type. The
measure `volume` on `U(ε)` is the Haar measure `haarU` made from Lebesgue measure by a Cayley chart,
with the compact dual normalisation. Then some `y` in `U(ε ⊕ 1)` with `‖y‖² ≤ β` has:
`β ^ (20 (2 n + 1)²)` times the modulus of the integral over `U(ε)` of
`c_l g * conj (c_l' (y⁻¹ (g ⊕ 1) y))` is at least the volume of `{g | ‖g - 1‖ ≤ 1}`. -/
theorem IsSteep.exists_volume_le_mul_norm_integral_dsCoeff [Nonempty n] {B β : ℝ} {l : HCParam ε}
    {l' : HCParam (Sum.elim ε (1 : Unit → ℤˣ))} {M L h : ℕ} {e : X ⊕ Fin M ≃ n}
    {e' : X ⊕ Fin (M + 1) ≃ n ⊕ Unit} (hM : Even M)
    (h_steep : IsSteep l B e) (h_steep' : IsSteep (-l') B e') (hB : 1 ≤ B)
    (hl : l.HasLargeGap h) (hl' : l'.HasLargeGap h)
    (hL : ∀ a : n, |l a| ≤ L) (hL' : ∀ a : n ⊕ Unit, |l' a| ≤ L) (hβ : 10 ^ 12 ≤ β)
    (hn : card (n ⊕ Unit) + card n + L ≤ β)
    (h_size : card (n ⊕ Unit) ^ 4 * (6 * B) ^ (2 * M + 2) ≤ β)
    (hh : 10 ^ 30 * ((card (n ⊕ Unit) + card n) ^ 2 * β.log) ^ 3 ≤ h) :
    ∃ y : USign (Sum.elim ε (1 : Unit → ℤˣ)),
      ‖(y : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ ^ 2 ≤ β ∧
      volume.real {g : USign ε | ‖(g : Matrix n n ℂ) - 1‖ ≤ 1} ≤
        β ^ (20 * (card (n ⊕ Unit) + card n) ^ 2) *
          ‖∫ g : USign ε, l.dsCoeff g *
            conj (l'.dsCoeff (y⁻¹ * U.inl ε 1 g * y : USign (Sum.elim ε 1)))‖ := by
  -- Take a stationary position `(v, i₀)` of `U(ε)` in `U(ε ⊕ 1)` for the parameters `-l'`, `-l`,
  -- put `w = (i₀, v)` and `y = w⁻¹`, and bound the period over its group `w U(ε) w⁻¹` from below.
  classical
  have h_mem (i : n) : ((-l).lowestKType i : ℝ) ∈ Set.Icc 0 (3 * B) :=
    h_steep.lowestKType_neg_mem hl (by linarith) i
  obtain ⟨v, i₀, hP, h_norm, h_vec_le, h_isometry_le⟩ :=
    h_steep.exists_isStationary_conjTranspose_mul_mul_eq_one hM h_steep' hB hl
  let w : USign (Sum.elim ε (1 : Unit → ℤˣ)) :=
    U.of IsHermitianInvolution.isUnit (fromCols i₀ (replicateCol Unit (v.col 0)))
      (hP.gram_fromCols h_norm)
  have hw : (w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) = fromCols i₀ (replicateCol Unit (v.col 0)) :=
    rfl
  have hw_norm : ‖(w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ ^ 2 ≤ β :=
    calc _ ≤ card (n ⊕ Unit) ^ 4 * ((6 * B) ^ (M + 1)) ^ 2 :=
          sq_norm_fromCols_le h_vec_le h_isometry_le
      _ ≤ β := le_of_eq_of_le (by ring) h_size
  -- The first component of `j g = (w (g ⊕ 1) w⁻¹, g)` maps `U(ε)` onto the group of the position.
  let j : USign ε →* USign (Sum.elim ε (1 : Unit → ℤˣ)) × USign ε :=
    ((MulAut.conj w).toMonoidHom.comp (U.inl ε 1)).prod (MonoidHom.id (USign ε))
  have h_proper : IsProperMap fun g : USign ε ↦ (j g).1 :=
    (Homeomorph.smul (ConjAct.toConjAct w)).isProperMap.comp isProperMap_inl
  have h_zero (x : X) : (-l).lowestKType (e (Sum.inl x)) = 0 := by simp [h_steep.weight_eq_zero]
  have h_lowers (g : USign ε) :
      LowersFlag 0 v (((j g).1 : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) - 1) 0 :=
    lowersFlag_conj_inl_sub_one hw g
  have h_induces (g : USign ε) : InducesOn 0 v i₀
      (((j g).1 : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) - 1) (((j g).2 : Matrix n n ℂ) - 1) :=
    inducesOn_conj_inl_sub_one hw g
  let Large : Set (USign ε) := {g : USign ε |
    ‖((j g).1 : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ ≤ β + 1 ∧ ‖((j g).2 : Matrix n n ℂ)‖ ≤ β + 1}
  have h_period : volume Large ≤ ENNReal.ofReal (β ^ (20 * (card (n ⊕ Unit) + card n) ^ 2) *
      ‖∫ g : USign ε, (-l').laplaceIntegrand (-l) j (fun _ ↦ 0 - conj 0) g‖) :=
    hP.period_lower_bound_of_surjective h_steep' hB h_steep.sign_inl h_zero
      (fun i ↦ mod_cast (h_mem i).left) (fun i _ _ ↦ (h_mem i).right) hl'.neg hl.neg
      (by simpa using hL') (by simpa using hL) hβ hn hh volume h_proper
      (fun _ ↦ hP.exists_conj_inl_eq hw) h_lowers h_induces
  -- The function `laplaceIntegrand` is the integrand of the pairing, and the ball `‖g - 1‖ ≤ 1`
  -- lies in the set whose volume `h_period` bounds.
  have h_integrand (g : USign ε) : (-l').laplaceIntegrand (-l) j (fun _ ↦ 0 - conj 0) g =
      l.dsCoeff g * conj (l'.dsCoeff (w * U.inl ε 1 g * w⁻¹ : USign (Sum.elim ε 1))) := by
    rw [HCParam.laplaceIntegrand, dsCoeff_neg hl, dsCoeff_neg hl']
    simp [j, mul_comm]
  have h_ball : {g : USign ε | ‖(g : Matrix n n ℂ) - 1‖ ≤ 1} ⊆ Large := fun g hg ↦
    ⟨(norm_conj_inl_le w hg).trans (by linarith),
      by
        change ‖(g : Matrix n n ℂ)‖ ≤ β + 1
        refine (norm_le_norm_add_norm_sub' _ 1).trans ?_
        rw [norm_one]
        exact add_le_add (by linarith) hg⟩
  refine ⟨w⁻¹, by rwa [U.norm_inv], ENNReal.toReal_le_of_le_ofReal (by positivity) ?_⟩
  simpa only [h_integrand, inv_inv] using (measure_mono h_ball).trans h_period

end New.DiscreteSeries

end RestrictionLemma
