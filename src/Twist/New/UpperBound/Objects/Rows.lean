module

import Mathlib.Algebra.Order.Star.Int
import Mathlib.Data.Rat.Cast.OfScientific
public import Twist.New.UpperBound.Objects.AuxiliaryPair
public import Strip.New.UpperBound.Objects.Columns
public import Strip.New.UpperBound.Objects.Parameters
import Strip.Lib.Adelic.AutomorphicForms.AutomorphicAsAlgebraic
import Strip.Lib.Adelic.AutomorphicForms.Cuspidality
import Twist.Lib.Weil.Seesaw
public import Strip.New.UpperBound.Objects.Rows
public import Twist.New.UpperBound.Objects.InsertBlock

/-! # `Strip.New.UpperBound.Objects.Rows`: `Twist` part

The `Twist`-layer declarations of `Strip.New.UpperBound.Objects.Rows`, split out of it in the layered
refactor (stage 3). See `Strip.New.UpperBound.Objects.Rows` for the overview. -/

@[expose] public section

noncomputable section

namespace New.Data

open Ideal Seesaw

variable {P : Parameters} (D : Data P) (ϑ : D.TameChar) (j : ℕ) {s : D.RowIndex → ℤˣ}
  (V : Space D.E D.RowIndex s) {w : FinPlace D.E}

/-! ### Forms and descent pairs -/

/-- The complex dimension of the space of target forms (`New.Data.targetForms`), the good forms on
Y₀. -/
abbrev targetDim : ℕ := Module.finrank ℂ D.targetForms

end New.Data

namespace New.Data

/-!
## Gaps of the target parameter and finiteness of spaces of forms

* `New.Data.hasGap_signsY_paramW`, `New.Data.hasGap_paramW`: for the signs of Y₀ and of W_j, entries
  of ς at indices of opposite sign differ by at least h (`New.HCParam.HasGap`).
-/

section RowKernel

variable {P : Parameters} (D : Data P) (j : ℕ) (v : D.Φ)

instance instIsStdERowIndexSpaceWM : (D.spaceW D.m).IsStd :=
  -- `D.posRank D.m = D.r`, so that every index has the sign `+1`
  isStd_signedSpace (funext fun i ↦ by simp [signsW, ← r_add_one])

/-- At each infinite place, the doubled target parameter 2ς is a parameter of gap h for the signs
`New.Data.signsW` of W_j. -/
instance hasGap_paramW : (toHCParam (D.signsW j) (D.paramW v)).HasGap D.gap :=
  { D.hasGap_signsY_paramW v with
    gap := by
      -- Entries of `targetParameter` at indices of opposite sign lie on either side of `-w_j`, at
      -- least `D.halfGap` from it.
      have h_far (p : ℕ) :
          if p < D.posRank j then D.halfGap ≤ D.targetParameter v p + D.liftWeight j v
          else D.targetParameter v p + D.liftWeight j v ≤ -D.halfGap :=
        D.targetParameter_add_liftWeight_gap j v p
      grind [paramW, signsW] }

end RowKernel

/-!
## Harish-Chandra parameters on the seesaw spaces and descent pairs

* `New.Data.isHCParam_paramY`: the parameters on Y_m are those of the weight of the algebraic forms
  on this space.

Parameters are doubled so as to be integers.
-/

section Parameters

open Finset Nat Fintype Exchange

variable {P : Parameters} (D : Data P)

attribute [-grind] m_even

lemma card_rowIndex_sum_fin : Fintype.card (D.RowIndex ⊕ Fin D.t) = D.r + D.t := by
  rw [Fintype.card_sum, card_rowIndex, Fintype.card_fin]

/-- If q singles out the basis indices whose number lies in [a, b), and b ≤ r, there are b − a of
them (natural subtraction). -/
lemma card_filter_basisNumber {q : D.RowIndex → Prop} [DecidablePred q] (a b : ℕ)
    (hq : ∀ x : D.RowIndex, q x ↔ ↑(D.basisNumber x) ∈ Ico a b) (hb : b ≤ D.r) :
    #{x : D.RowIndex | q x} = b - a := by
  -- The numbering `D.basisNumber` matches the set with the interval `Ico a b` inside `Fin D.r`.
  have h_lt : ∀ p ∈ Ico a b, p < D.r := fun p hp ↦ (mem_Ico.1 hp).right.trans_le hb
  calc #{x : D.RowIndex | q x}
    _ = #((Ico a b).attachFin h_lt) := card_equiv D.basisNumber (by simp [hq])
    _ = b - a := by rw [card_attachFin, card_Ico]

/-- For 1 ≤ j ≤ m, the space W_j has exactly m − j minus signs. -/
lemma negCount_signsW (j : D.LiftIndex) : negCount (D.signsW j) = D.m - j := by
  have h_neg (x : D.RowIndex) :
      D.signsW j x = -1 ↔ (D.basisNumber x : ℕ) ∈ Ico (D.posRank j) D.r := by
    simp [signsW]
  have h_rank : D.r + 1 = D.k + D.m := D.r_add_one
  have h_j : 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ D.m := j.prop
  rw [negCount, Fintype.card_subtype, D.card_filter_basisNumber _ _ h_neg le_rfl, posRank]
  omega

/-- Above height `D.posRank j`, the entry `ς_τ(i - 1)` lies below `-w_j - halfGap`, so
`colsPlus` vanishes. -/
private lemma colsPlus_descentPair_eq_zero (ϑ : D.TameChar) (τ : D.Φ) (j : D.LiftIndex)
    {i : ℕ} (hi : D.posRank j < i) : (D.descentPair ϑ j).colsPlus τ i = 0 := by
  have h_far := D.targetParameter_add_liftWeight_gap j τ (i - 1)
  rw [ite_eq_right (by omega)] at h_far
  dsimp only [descentPair]
  rw [Int.toNat_eq_zero]
  have h_le := le_max_right (D.targetParameter τ i) (D.t / 2 - D.liftWeight j τ : ℤ)
  omega

/-- When `D.r - i < D.posRank j`, the entry `ς_τ(r - i)` lies above `-w_j + halfGap`, so
`colsMinus` vanishes. -/
private lemma colsMinus_descentPair_eq_zero (ϑ : D.TameChar) (τ : D.Φ) (j : D.LiftIndex)
    {i : ℕ} (hi : D.r - i < D.posRank j) : (D.descentPair ϑ j).colsMinus τ i = 0 := by
  have h_far := D.targetParameter_add_liftWeight_gap j τ (D.r - i)
  rw [ite_eq_left hi] at h_far
  dsimp only [descentPair]
  rw [Int.toNat_eq_zero]
  have h_le := min_le_right (D.targetParameter τ (D.r - i - 1)) (-D.liftWeight j τ - D.t / 2 : ℤ)
  omega

/-- Let `ϑ` be a tame character, `τ` an infinite place and `1 ≤ j ≤ m`. The weight at `τ` of the
forms on the space `V_j` of the `j`-th descent pair, of rank `r + t = card (D.RowIndex ⊕ Fin D.t)`,
has `columnCount τ i = colsPlus τ i + colsMinus τ (r + t - i)` columns of height `i`. The number of
columns of height `i` with `D.posRank j < i < r + t`, where `D.posRank j = k + j - 1` is the number
of plus signs of `W_j`, is the sum of `colsMinus τ i` over `1 ≤ i < r + t`. -/
lemma sum_Ioo_posRank_columnCount_descentPair (ϑ : D.TameChar) (τ : D.Φ) (j : D.LiftIndex) :
    ∑ i ∈ Ioo (D.posRank j) (card (D.RowIndex ⊕ Fin D.t)), (D.descentPair ϑ j).columnCount τ i =
      ∑ i ∈ Ico 1 (card (D.RowIndex ⊕ Fin D.t)), (D.descentPair ϑ j).colsMinus τ i := by
  have h_card : card (D.RowIndex ⊕ Fin D.t) = D.r + D.t := D.card_rowIndex_sum_fin
  calc ∑ i ∈ Ioo (D.posRank j) (card (D.RowIndex ⊕ Fin D.t)), (D.descentPair ϑ j).columnCount τ i
    _ = ∑ i ∈ Ico 1 (card (D.RowIndex ⊕ Fin D.t)),
          (D.descentPair ϑ j).colsMinus τ (D.r + D.t - i) := by
      refine sum_subset_zero_on_sdiff (by grind) (fun i hi ↦ ?_) fun i hi ↦ ?_
      · -- For `i ≤ D.posRank j` the count `colsMinus` vanishes at height `r + t - i`.
        exact D.colsMinus_descentPair_eq_zero ϑ τ j (by grind [D.t_odd.pos])
      · -- For `D.posRank j < i` the count `colsPlus` vanishes at height `i`.
        rw [DescentPair.columnCount, mixedWeight, h_card,
          D.colsPlus_descentPair_eq_zero ϑ τ j (mem_Ioo.1 hi).1, zero_add]
    _ = ∑ i ∈ Ico 1 (card (D.RowIndex ⊕ Fin D.t)), (D.descentPair ϑ j).colsMinus τ i := by
      rw [sum_Ico_reflect ((D.descentPair ϑ j).colsMinus τ) 1 h_card.le.step, h_card]
      simp

/-- For an infinite place `τ` and lift index `j`, put `a = D.posRank j`, `ς = D.targetParameter τ`
and `w = D.liftWeight j τ`. Entry `p` of the doubled descent parameter is `D.r - 2 a + 2 ℓ`, where
`ℓ` is `ς_p + w` for `p < a`, `⌊D.t / 2⌋ - (p - a)` for `a ≤ p < a + D.t`, and
`ς_{p - D.t} + w` otherwise. -/
private def descentParameterEntry (τ : D.Φ) (j : D.LiftIndex) (p : ℕ) : ℤ :=
  let a := D.posRank j
  let ℓ : ℤ :=
    if p < a then D.targetParameter τ p + D.liftWeight j τ
    else if p < a + D.t then D.t / 2 - (p - a)
    else D.targetParameter τ (p - D.t) + D.liftWeight j τ
  D.r - 2 * a + 2 * ℓ

/-- Let `ϑ` be a tame character, `τ` an infinite place, `j` a lift index and `p + 1 < D.r + D.t`.
Then entry `p` of `D.descentParameterEntry τ j` is entry `p + 1` plus `2 κ (p + 1) + 2`, where
`κ` is the column count of `D.descentPair ϑ j` at `τ`. -/
private lemma descentPair_step (ϑ : D.TameChar) (τ : D.Φ) (j : D.LiftIndex) {p : ℕ}
    (hp : p + 1 < card (D.RowIndex ⊕ Fin D.t)) :
    D.descentParameterEntry τ j p = D.descentParameterEntry τ j (p + 1) +
      2 * (D.descentPair ϑ j).columnCount τ (p + 1) + 2 := by
  have h_card : card (D.RowIndex ⊕ Fin D.t) = D.r + D.t := D.card_rowIndex_sum_fin
  let a := D.posRank j
  -- Entries `ς_q + w` are at least `halfGap` for `q < a` and at most `-halfGap` otherwise, and
  -- `t / 2 < halfGap`. This decides each maximum, minimum and positive part in the column counts.
  have h_far (q : ℕ) : if q < a then D.halfGap ≤ D.targetParameter τ q + D.liftWeight j τ
      else D.targetParameter τ q + D.liftWeight j τ ≤ -D.halfGap :=
    D.targetParameter_add_liftWeight_gap j τ q
  have h_columnCount : (D.descentPair ϑ j).columnCount τ (p + 1) =
      (D.descentPair ϑ j).colsPlus τ (p + 1) +
        (D.descentPair ϑ j).colsMinus τ (D.r + D.t - (p + 1)) := by
    grind
  rw [h_columnCount]
  by_cases p < a
  · -- Only `colsPlus` counts: the step from `ς_p + w` to `ς_{p+1} + w` or to the string.
    have h_anti : D.targetParameter τ (p + 1) < D.targetParameter τ p :=
      D.targetParameter_strictAnti τ p.lt_add_one
    have h_minus : (D.descentPair ϑ j).colsMinus τ (D.r + D.t - (p + 1)) = 0 :=
      D.colsMinus_descentPair_eq_zero ϑ τ j (by have := D.t_odd.pos; omega)
    rw [h_minus]
    grind [descentParameterEntry, descentPair]
  have h_plus : (D.descentPair ϑ j).colsPlus τ (p + 1) = 0 :=
    D.colsPlus_descentPair_eq_zero ϑ τ j (by omega)
  rw [h_plus]
  -- Only `colsMinus` counts: inside the string there are no columns, and below it the step is to
  -- `ς_{p+1-t} + w` from the string or `ς_{p-t} + w`.
  have h_anti : D.targetParameter τ (p - D.t + 1) < D.targetParameter τ (p - D.t) :=
    D.targetParameter_strictAnti τ (p - D.t).lt_add_one
  grind [descentParameterEntry, descentPair]

/-- Let `ϑ` be a tame character, `τ` an infinite place, `j` a lift index and `p < r + t`. At `τ`,
entry `p` of twice the Harish-Chandra parameter (`hcParameter`) of the weight of forms on
`V = I_{r+t}` of the `j`-th descent pair `D.descentPair ϑ j` is `r - 2 a + 2 ℓ`. With
`a = D.posRank j`, `ς = D.targetParameter τ` and `w = D.liftWeight j τ`:
* `ℓ = ς_p + w` for `p < a`;
* `ℓ = ⌊t / 2⌋ - (p - a)` for `a ≤ p < a + t`;
* `ℓ = ς_{p - t} + w` for `a + t ≤ p`. -/
lemma hcParameter_descentPair (ϑ : D.TameChar) (τ : D.Φ) (j : D.LiftIndex) {p : ℕ}
    (hp : p < card (D.RowIndex ⊕ Fin D.t)) :
    hcParameter (D.descentPair ϑ j).columnCount (D.descentPair ϑ j).detExp
      (card (D.RowIndex ⊕ Fin D.t)) τ p =
      D.r - 2 * D.posRank j +
        2 * (if p < D.posRank j then D.targetParameter τ p + D.liftWeight j τ
          else if p < D.posRank j + D.t then D.t / 2 - (p - D.posRank j)
          else D.targetParameter τ (p - D.t) + D.liftWeight j τ : ℤ) := by
  have h_card : card (D.RowIndex ⊕ Fin D.t) = D.r + D.t := D.card_rowIndex_sum_fin
  let a : ℕ := D.posRank j
  let L := D.descentParameterEntry τ j
  have ha : a < card (D.RowIndex ⊕ Fin D.t) := by grind [j.prop, D.t_odd.pos, D.r_add_one]
  have h_agree : L a =
      hcParameter (D.descentPair ϑ j).columnCount (D.descentPair ϑ j).detExp
        (card (D.RowIndex ⊕ Fin D.t)) τ a := by
    -- The columns above height `a` cancel the exponent `detExp`.
    have h_odd : D.t % 2 = 1 := Nat.odd_iff.1 D.t_odd
    have hL : L a = D.r - 2 * a + 2 * (D.t / 2) := by
      simp [L, descentParameterEntry, a, D.t_odd.pos]
    rw [hL, hcParameter, diagramWeight_apply, sum_Ioo_posRank_columnCount_descentPair,
      DescentPair.detExp, mixedDetExp, h_card]
    omega
  -- The columns of `descentPair` are defined as the steps of the list `L`.
  exact hcParameter_eq_of_steps τ L (fun _ hq ↦ D.descentPair_step ϑ τ j hq) ha h_agree p hp

/-- The system of centres (`New.CentreSystem`) at τ for the j-th descent pair: its stem is the
doubled target parameter {2ς_p : p < r}, and its only centre is the down centre `.inr (j - 1)`, at
−w_j and with a block of length t. -/
def descentCentres (τ : D.Φ) (j : D.LiftIndex) : CentreSystem (ℕ ⊕ ℕ) :=
  { D.gridCentres τ false with centres := {.inr (j - 1)} }

/-- The value of the centre `.inr (j - 1)` of `D.descentCentres τ j` is `-D.liftWeight j τ`, minus
the weight at `τ` of the character of the `j`-th lift. -/
lemma descentCentres_centre (τ : D.Φ) (j : D.LiftIndex) :
    (D.descentCentres τ j).center (.inr (j - 1)) = -D.liftWeight j τ := by
  simp [descentCentres, gridCentres, Nat.sub_add_cancel j.prop.1]

/-- When the block of the only centre of `New.Data.descentCentres` is present, every entry has the
sign +. -/
lemma sign_descentCentres (τ : D.Φ) (j : D.LiftIndex) (y : ℤ) :
    (D.descentCentres τ j).sign (insert (.inr (j - 1)) ∅) y = 1 := by
  simp [CentreSystem.sign, descentCentres]

/-- The doubled parameter `D.paramW τ` (2ς on W_j), with signs `D.signsW j` and read as a vector by
`toHCParam`, is a parameter of the centre system `D.descentCentres τ j` with no block (∅) and global
sign 1. Its entries are those of the stem {2ς_p : p < r}, and the sign is − exactly at the entries
below −2w_j, with w_j = `D.liftWeight j τ`. -/
lemma isParam_paramW (τ : D.Φ) (j : D.LiftIndex) :
    (D.descentCentres τ j).IsParam ∅ 1 (toHCParam (D.signsW j) (D.paramW τ)) := by
  have h_lowering : (D.descentCentres τ j).lowering ∅ = 0 := by simp [CentreSystem.lowering]
  refine ⟨?_, ?_, fun x ↦ ?_⟩
  · rw [card_rowIndex, CentreSystem.rank, Finset.sum_empty]
    exact (D.card_stem_gridCentres τ false).symm
  · rw [h_lowering]
    ext y
    simp [CentreSystem.entries, descentCentres, gridCentres, paramW,
      D.basisNumber.exists_congr_left, Fin.exists_iff]
  · have h_pos : 0 < D.halfGap := D.nat_le_of_hasLogBound
    have h_counts : (D.descentCentres τ j).CountsFor (.inr (j - 1)) (D.paramW τ x) ↔
        D.posRank j ≤ D.basisNumber x := by
      have h_far : if D.basisNumber x < D.posRank j then
            D.halfGap ≤ D.targetParameter τ (D.basisNumber x) + D.liftWeight j τ
          else D.targetParameter τ (D.basisNumber x) + D.liftWeight j τ ≤ -D.halfGap :=
        D.targetParameter_add_liftWeight_gap j τ (D.basisNumber x)
      rw [CentreSystem.CountsFor, descentCentres_centre,
        ite_eq_right (by simp [descentCentres, gridCentres]), paramW]
      split_ifs at h_far <;> omega
    rw [h_lowering, add_zero, one_mul, signsW,
      CentreSystem.sign_eq_ite_sign_insert (mem_singleton_self _) (notMem_empty _),
        sign_descentCentres]
    exact if_congr h_counts.symm rfl rfl

/-- For p < r + t: entry p of the doubled parameter `hcParameter` of `D.descentPair ϑ j` at τ, in
decreasing order, lowered by 2u − 1 for u = m − j + w_j − (r − 1)/2. With a = `D.posRank j` and
ς = `D.targetParameter τ`, the entries are: first 2ς_p for p < a, then the t entries
2(−w_j) + t − 1 − 2(p − a) (the doubled block of length t centred at −w_j), then 2ς_(p−t). -/
lemma hcParameter_descentPair_sub (ϑ : D.TameChar) (τ : D.Φ) (j : D.LiftIndex) {p : ℕ}
    (hp : p < D.r + D.t) :
    hcParameter (D.descentPair ϑ j).columnCount (D.descentPair ϑ j).detExp
      (card (D.RowIndex ⊕ Fin D.t)) τ p -
        2 * (D.m - j + D.liftWeight j τ - D.r / 2) + 1 =
      if p < D.posRank j then 2 * D.targetParameter τ p
      else if p < D.posRank j + D.t then
        2 * -(D.liftWeight j τ : ℤ) + D.t - 1 - 2 * (p - D.posRank j : ℕ)
      else 2 * D.targetParameter τ (p - D.t) := by
  rw [D.hcParameter_descentPair ϑ τ j (hp.trans_eq D.card_rowIndex_sum_fin.symm)]
  grind [D.r_add_one, D.r_odd, D.t_odd]

/-- Adding one to the shifted parameter on `V_j` gives exactly the entries of the stem and the
inserted block of `D.descentCentres τ j`. -/
private lemma image_shifted_paramV_eq_descentEntries (ϑ : D.TameChar) (τ : D.Φ)
    (j : D.LiftIndex) :
    univ.image (fun x : D.RowIndex ⊕ Fin D.t ↦
      (D.descentPair ϑ j).paramV τ x - 2 * (D.m - j + D.liftWeight j τ - D.r / 2) + 1) =
      (D.descentCentres τ j).entries (insert (.inr (j - 1)) ∅) := by
  have h_posRank : D.posRank j ≤ D.r := by grind [j.prop, D.r_add_one]
  have h_card : card (D.RowIndex ⊕ Fin D.t) = D.r + D.t := D.card_rowIndex_sum_fin
  let shift (y : ℤ) : ℤ := y - 2 * (D.m - j + D.liftWeight j τ - D.r / 2) + 1
  have h_image : univ.image (shift ∘ (D.descentPair ϑ j).paramV τ) =
      (range (card (D.RowIndex ⊕ Fin D.t))).image
        (shift ∘ hcParameter (D.descentPair ϑ j).columnCount
        (D.descentPair ϑ j).detExp (card (D.RowIndex ⊕ Fin D.t)) τ) := by
    rw [← image_image, ← image_image, (D.descentPair ϑ j).isHCParam_paramV.image_eq τ]
  rw [CentreSystem.entries_insert, CentreSystem.block, descentCentres_centre]
  refine h_image.trans (Finset.ext fun y ↦ ?_)
  -- Unfold both sides to entries of the shifted parameter, of the stem and of the block.
  simp only [CentreSystem.entries, biUnion_empty, union_empty, descentCentres, gridCentres,
    mem_union, mem_image, Finset.mem_range, mem_centeredBlock, Function.comp_apply, Sum.elim_inr,
    Bool.toNat_false, Nat.sub_zero, Nat.cast_zero, add_zero, shift]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [D.hcParameter_descentPair_sub ϑ τ j (hp.trans_eq h_card)]
    split_ifs
    · exact .inl ⟨p, by omega, rfl⟩
    · exact .inr ⟨p - D.posRank j, by omega, rfl⟩
    · exact .inl ⟨p - D.t, by omega, rfl⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨b, hb, rfl⟩)
    · -- An entry of `ς` keeps its position above the block and moves down by `t` below it.
      by_cases h_above : p < D.posRank j
      · refine ⟨p, by omega, ?_⟩
        rw [D.hcParameter_descentPair_sub ϑ τ j (by omega), ite_eq_left h_above]
      · refine ⟨p + D.t, by omega, ?_⟩
        rw [D.hcParameter_descentPair_sub ϑ τ j (by omega)]
        grind
    · refine ⟨D.posRank j + b, by omega, ?_⟩
      rw [D.hcParameter_descentPair_sub ϑ τ j (by omega)]
      grind

/-- Let ϑ be a tame character, τ an infinite place, 1 ≤ j ≤ m, w_j = `D.liftWeight j τ` and
u = m − j + w_j − ⌊r/2⌋. Let l = `paramV τ` − 2u, where `paramV τ` is twice the Harish-Chandra
parameter at τ on the positive definite space V_j of rank r + t of the j-th descent pair. The system
`New.Data.descentCentres` has the stem {2ς_p : p < r}, with ς = `D.targetParameter τ`, and one
centre, with index `.inr (j - 1)`, value −w_j and block {−2w_j + t − 1 − 2b : b < t}. Then l is the
parameter of this system with the block present and common sign 1: the ranks agree, the numbers l
x + 1 are the entries of the stem and of the block, and each of them has the sign +. -/
lemma isParam_paramV (ϑ : D.TameChar) (τ : D.Φ) (j : D.LiftIndex) :
    (D.descentCentres τ j).IsParam (insert (.inr (j - 1)) ∅) 1
      (toHCParam 1 fun x : D.RowIndex ⊕ Fin D.t ↦
        (D.descentPair ϑ j).paramV τ x - 2 * (D.m - j + D.liftWeight j τ - D.r / 2)) := by
  have h_stem : #(D.descentCentres τ j).stem = D.r := D.card_stem_gridCentres τ false
  have h_lowering : (D.descentCentres τ j).lowering (insert (.inr (j - 1)) ∅) = 1 := by
    simp [CentreSystem.lowering, h_stem, D.r_odd]
  refine ⟨?_, ?_, fun x ↦ by rw [sign_descentCentres, one_mul, Pi.one_apply]⟩
  · rw [card_rowIndex_sum_fin, CentreSystem.rank, h_stem]
    simp [descentCentres, gridCentres]
  · simpa only [h_lowering] using D.image_shifted_paramV_eq_descentEntries ϑ τ j

/-- Let `ϑ` be a tame character and 1 ≤ j ≤ m. The doubled parameter 2ς = `D.paramW` on W_j (signs
`D.signsW j`) and the doubled parameter `paramV` of the j-th descent pair `D.descentPair ϑ j` on V_j
(all signs +) correspond: at every infinite place τ they satisfy the block rule `New.IsBlockRule`
for two weights. The first is the number `negCount (D.signsW j)` of minus signs of W_j, which is
m − j (`negCount_signsW`). The second is ⌊(r + t)/2⌋ − w_j(τ). -/
lemma paramsCorrespond_descentPair (ϑ : D.TameChar) (j : D.LiftIndex) :
    ParamsCorrespond (fun _ : D.Φ ↦ negCount (D.signsW j))
      (fun τ : D.Φ ↦ (card (D.RowIndex ⊕ Fin D.t) / 2 : ℕ) + -(D.liftWeight j τ : ℤ))
      D.paramW (D.descentPair ϑ j).paramV (D.signsW j) 1 := by
  intro τ
  let u : ℤ := D.m - j + D.liftWeight j τ - D.r / 2
  have : 500 * (D.r + (D.r + D.t)) ^ 3 + D.t + 2 ≤ D.gap := D.nat_le_of_hasLogBound
  -- Insert the block of the centre `-w_j`, then raise the first weight by `u`.
  have h_rule : IsBlockRule _ _ (toHCParam (D.signsW j) (D.paramW τ))
      (toHCParam 1 fun x ↦ (D.descentPair ϑ j).paramV τ x - 2 * u) :=
    (D.isParam_paramW τ j).isBlockRule_insert_of_down (D.isParam_paramV ϑ τ j) rfl
      ((D.isSeparated_gridCentres τ false).subset (singleton_subset_iff.2
        (by simpa [gridCentres] using Nat.sub_one_lt_of_le j.prop.1 j.prop.2)))
      (empty_subset _) (mem_singleton_self _) (notMem_empty _)
      (by grind [card_rowIndex_sum_fin, card_rowIndex]) rfl
  rw [show (negCount (D.signsW j) : ℤ) = -D.liftWeight j τ + card D.RowIndex / 2 + u by
    grind [negCount_signsW, card_rowIndex]]
  simpa [descentCentres_centre, add_comm] using h_rule.shift u 0

/-- The doubled parameter 2ς = `D.paramW` on W_j fits the j-th descent pair (W_j, V_j), that is:
* it corresponds to the doubled parameter `paramV` on V_j;
* at every infinite place, `numbering c` is the position, counted from 0, of the basis vector c of
  W_j among those of its sign, ordered by decreasing ς for the sign + and increasing ς for −;
* `colsPlus τ i` vanishes if i exceeds the number of basis vectors of sign +, and `colsMinus τ i`
  vanishes if i exceeds the number of basis vectors of sign −. -/
lemma fitsParams_descentPair (ϑ : D.TameChar) (j : D.LiftIndex) :
    (D.descentPair ϑ j).FitsParams D.paramW := by
  let a : ℕ := D.posRank j
  refine ⟨D.paramsCorrespond_descentPair ϑ j, fun τ c ↦ ?_, fun τ i hi ↦ ?_, fun τ i hi ↦ ?_⟩
  · -- As ς decreases, the vectors that precede c are those of its sign with a smaller number
    -- (sign 1) or a larger number (sign -1).
    dsimp [descentPair, signsW]
    split
    · have h_count :
          #{x : D.RowIndex | a ≤ D.basisNumber x ∧ D.basisNumber c < D.basisNumber x} =
            D.r - (D.basisNumber c + 1) :=
        D.card_filter_basisNumber _ _ (by grind) le_rfl
      simpa [a, paramW_lt_iff, tsub_tsub, add_comm] using h_count.symm
    · have h_count : #{x : D.RowIndex | D.basisNumber x < a ∧ D.basisNumber x < D.basisNumber c} =
          D.basisNumber c :=
        D.card_filter_basisNumber 0 _ (by grind) (D.basisNumber c).isLt.le
      simpa [a, paramW_lt_iff, lt_tsub_iff_right] using h_count.symm
  · -- There are `a` vectors of sign 1; above that height `ς_(i-1)` is at most `(t - 1) / 2 - w_j`.
    have h_card : Fintype.card {c : D.RowIndex // D.signsW j c = 1} = a := by
      grind [D.card_filter_basisNumber 0 a, signsW, units_ne_neg_self, Fintype.card_subtype]
    exact D.colsPlus_descentPair_eq_zero ϑ τ j (h_card.symm.trans_lt hi)
  · -- There are `m - j` vectors of sign -1; above that height `ς_(r-i)` is at least
    -- `-w_j - (t - 1) / 2`.
    have h_above : D.m - j < i := (D.negCount_signsW j).symm.trans_lt hi
    exact D.colsMinus_descentPair_eq_zero ϑ τ j (by grind [j.prop, D.r_add_one, D.k_pos])

end Parameters

end New.Data

end
