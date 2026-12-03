module

import Mathlib.Data.Rat.Cast.OfScientific
import Std.Tactic.BVDecide.Normalize.Bool
public import Strip.Lib.Weil.Lift
public import Strip.New.UpperBound.Objects.InsertBlock
public import Strip.New.UpperBound.Objects.LabelsAndIndexTypes
public import Strip.New.UpperBound.Objects.Parameters
public import Twist.New.UpperBound.Objects.InsertBlock

/-! # `Strip.New.UpperBound.Objects.Parameters`: `Twist` part

The `Twist`-layer declarations of `Strip.New.UpperBound.Objects.Parameters`, split out of it in the layered
refactor (stage 3). See `Strip.New.UpperBound.Objects.Parameters` for the overview. -/

@[expose] public section

noncomputable section

namespace New.Data

open Fintype Function Finset BlockIndex Exchange

section Nodes

variable {j : ℕ} {P : Parameters} (D : Data P) (z : Bool) (o i : ℕ) (τ : D.Φ)

/-- Grid `Y`: `D.gridParam false o i j τ` is twice `D.targetParameter τ` on the base, with blocks of
length `t` centred at `w_l` (`1 ≤ l ≤ i`) and at `-w_(o+l)` (`1 ≤ l ≤ j`). All entries are lowered
by `1` if `i + j` is odd. -/
lemma gridParam_false (x : D.GridIndex false i j) :
    D.gridParam false o i j τ x =
      (D.gridBlockEquiv x).elim
        (Sum.elim (fun n : Fin (D.r + false.toNat) ↦ 2 * D.targetParameter τ n.val)
          fun (l, b) ↦ (2 * D.liftWeight (l + 1) τ + D.t - 1 - 2 * b : ℤ))
        (fun (l, b) ↦ (-2 * D.liftWeight (l + 1 + o) τ + D.t - 1 - 2 * b : ℤ)) -
      (if (j + i) % 2 = 1 then 1 else 0) := by
  rw [gridParam, Bool.cond_false]
  rcases D.gridBlockEquiv x with (n | ⟨l, b⟩) | ⟨l, b⟩ <;> grind

/-- Grid `Ỹ`: `D.gridParam true o i j τ` is twice `D.targetParameter τ`, plus `1`, on the base, with
blocks of length `t + 1` centred at `w_l` (`1 ≤ l ≤ i`) and blocks of length `t - 1` centred at
`-w_(o+l)` (`1 ≤ l ≤ j`). -/
lemma gridParam_true (x : D.GridIndex true i j) :
    D.gridParam true o i j τ x =
      (D.gridBlockEquiv x).elim
        (Sum.elim (fun n : Fin (D.r + true.toNat) ↦ 2 * D.targetParameter τ n.val + 1)
          fun (l, b) ↦ (2 * D.liftWeight (l + 1) τ + (D.t + 1) - 1 - 2 * b : ℤ))
        fun (l, b) ↦ (-2 * D.liftWeight (l + 1 + o) τ + (D.t - 1) - 1 - 2 * b : ℤ) := by
  rw [gridParam, Bool.cond_true]
  rcases D.gridBlockEquiv x with (n | ⟨l, b⟩) | ⟨l, b⟩ <;> grind

/-- The doubled parameter of `Ỹ^j_i` is minus `gridParam true 0 i j`, entry by entry: minus twice
`D.targetParameter τ`, minus `1`, on the base, and rising blocks of length `t + 1` centred at `-w_l`
(`1 ≤ l ≤ i`) and of length `t - 1` centred at `w_l` (`1 ≤ l ≤ j`). -/
lemma neg_gridParam_true (x : D.GridIndex true i j) :
    (-D.gridParam true 0 i j τ) x =
      (D.gridBlockEquiv x).elim
        (Sum.elim (fun n : Fin (D.r + true.toNat) ↦ -(2 * D.targetParameter τ n.val) - 1)
          fun (l, b) ↦ (-2 * D.liftWeight (l + 1) τ - (D.t + 1) + 1 + 2 * b : ℤ))
        fun (l, b) ↦ (2 * D.liftWeight (l + 1) τ - (D.t - 1) + 1 + 2 * b : ℤ) := by
  rw [Pi.neg_apply, gridParam_true]
  rcases D.gridBlockEquiv x with (n | ⟨l, b⟩) | ⟨l, b⟩ <;> grind

variable {z o i}

/-! ### Ranks and numbers of negative signs -/

/-- On the diagonal, with offset `0`, the signs of `Ỹ` are, up to a bijection of the index types,
the signs of `Y` together with one more sign `(-1) ^ min j m`. -/
lemma exists_equiv_diagonal_signs (j : ℕ) :
    ∃ e : D.GridIndex true j j ≃ D.GridIndex false j j ⊕ Unit,
      Sum.elim (D.gridSigns false 0 j j) (fun _ : Unit ↦ (-1) ^ min j D.m) ∘ e =
        D.gridSigns true 0 j j := by
  -- It suffices to compare the cardinalities and the numbers of negative signs.
  refine exists_equiv_comp_eq_of_negCount_eq ?_ ?_
  · simp only [card_sum, card_unit, card_gridIndex, Bool.toNat_true, Bool.toNat_false]
    zify [D.t_odd.pos]
    ring
  · rw [negCount_sumElim, negCount_gridSigns, negCount_gridSigns]
    rcases Nat.even_or_odd (min j D.m) with h | h <;>
      simp [negCount, h.neg_one_pow]
    · grind
    · grind

/-- A bijection from the index set of `Y` at `(j, j)` plus one point to that of `Ỹ`. It is the
identity for `j = 0`. Otherwise it is chosen to match the signs (`exists_equiv_diagonal_signs`). -/
def gridDiagEquiv : ∀ j : ℕ, D.GridIndex false j j ⊕ Unit ≃ D.GridIndex true j j
  | 0 => Equiv.refl (D.GridIndex false 0 0 ⊕ Unit)
  | j + 1 => (D.exists_equiv_diagonal_signs (j + 1)).choose.symm

/-- For `j ≤ m` and offset `0`, the signs of `Ỹ` at `(j, j)` are, through `D.gridDiagEquiv j`,
those of `Y` together with the sign `(-1)^j` at the extra point. -/
lemma sumElim_gridSigns_comp_gridDiagEquiv_symm (hj : j ≤ D.m) :
    Sum.elim (D.gridSigns false 0 j j) (fun _ : Unit ↦ (-1) ^ j) ∘ (D.gridDiagEquiv j).symm =
      D.gridSigns true 0 j j := by
  cases j with
  | zero => exact D.gridSigns_true_zero.symm
  | succ j =>
    rw [gridDiagEquiv, Equiv.symm_symm]
    simpa only [min_eq_left hj] using (D.exists_equiv_diagonal_signs (j + 1)).choose_spec

/-! ### Gaps, interlacing and sizes of the parameters -/

local grind_pattern liftWeight_add_gap_le => D.liftWeight a τ, D.liftWeight b τ

section BlockAboveCount

variable (x A : ℤ) (n : ℕ)

/-- The number of entries above `x` of the falling block `A, A - 2, …` of length `n` is
`⌊(A + 1 - x) / 2⌋`, clamped to the interval `[0, n]`. -/
lemma sum_ite_lt_sub_two_mul :
    ∑ b : Fin n, (if x < A - 2 * b then 1 else 0 : ℤ) = max 0 (min (n : ℤ) ((A + 1 - x) / 2)) := by
  induction n with
  | zero => simp
  | succ n ih => grind [Fin.sum_univ_castSucc]

/-- The number of entries above `x` of the rising block `A, A + 2, …` of length `n` is
`⌊(A + 2 n - 1 - x) / 2⌋`, clamped to the interval `[0, n]`. -/
lemma sum_ite_lt_add_two_mul :
    ∑ b : Fin n, (if x < A + 2 * b then 1 else 0 : ℤ) =
      max 0 (min (n : ℤ) ((A + 2 * n - 1 - x) / 2)) := by
  induction n with
  | zero => simp
  | succ n ih => grind [Fin.sum_univ_castSucc]

end BlockAboveCount

/-- Two blocks with step `2` and the same centre `c`, of lengths `n + 1` and `n`, interlace. The
left side is the number of entries above `x` of the longer block, less that of the shorter one. It
is `1` if `x` is below an integer `low ≤ c - n`, it is `0` if `x` is not below an integer
`high ≥ c + n`, and it is always `0` or `1`. -/
lemma max_min_succ_sub_max_min_mem_Icc (x : ℤ) {n c low high : ℤ} (hn : 0 ≤ n)
    (h_low : low ≤ c - n) (h_high : c + n ≤ high) :
    max 0 (min (n + 1) ((c + n + 1 - x) / 2)) - max 0 (min n ((c + n - x) / 2)) ∈
      Icc (if x < low then 1 else 0 : ℤ) (if x < high then 1 else 0) := by
  -- Merge the alternating blocks from `c + n` down to `c - n`, with the longer block first.
  -- The entries strictly above `x` form a prefix. Complete pairs cancel, so the excess is
  -- the parity of its length.
  grind

/-- The base case of `gridParam_interlace`. Let `λ_n = D.targetParameter τ n` be the entries of the
target parameter and `s = 2 λ_(k-1)`. The number of `n < k` with `x < -2 λ_n - 1`, less the number
of `n < k - 1` with `x < 2 λ_n`, is `1` if `x < s`, is `0` if `-s - 1 ≤ x`, and is always `0` or
`1`. -/
lemma sum_ite_targetParameter_sub_sum_ite_mem_Icc (x : ℤ) :
    ∑ n ∈ range (D.k - 1 + 1), (if x < -(2 * D.targetParameter τ n) - 1 then 1 else 0 : ℤ) -
        ∑ n ∈ range (D.k - 1), (if x < 2 * D.targetParameter τ n then 1 else 0 : ℤ) ∈
      Icc (if x < 2 * D.targetParameter τ (D.k - 1) then 1 else 0 : ℤ)
        (if x < -(2 * D.targetParameter τ (D.k - 1)) - 1 then 1 else 0) := by
  -- The first `k - 1` entries of twice the target parameter form the block `k - 2, k - 4, …`.
  have h_k : D.k % 2 = 0 := Nat.even_iff.1 D.k_even
  have h_falling (n : Fin (D.k - 1)) : 2 * D.targetParameter τ n = D.k - 2 - 2 * n := by
    rw [targetParameter_eq, ite_eq_left (by omega)]
    omega
  have h_rising (n : Fin (D.k - 1)) : -(D.k - 2 - 2 * n : ℤ) - 1 = 1 - D.k + 2 * n := by ring
  -- The next entry lies far below this block.
  have h_next : D.targetParameter τ (D.k - 1) = D.halfGap - D.liftWeight 1 τ :=
    D.targetParameter_sub_one_add τ 0
  have h_centre : D.gap ≤ D.liftWeight 1 τ := D.nat_le_of_hasLogBound
  have h_sizes : D.k + D.t + 1 ≤ D.halfGap := D.k_add_t_add_one_le_halfGap
  have h_gap := D.gap_eq_two_mul_halfGap
  rw [sum_range_succ, sum_range, sum_range, mem_Icc]
  simp only [h_falling, h_rising, sum_ite_lt_sub_two_mul, sum_ite_lt_add_two_mul, h_next]
  omega

/-- At the infinite place `τ` and with offset `0`, the entries of the parameters of the node
`(m, m)` of grid `Ỹ` (doubled, these are `-gridParam true`) and of grid `Y` (flag `false`)
alternate in decreasing order, the
first coming from `Ỹ`: for every integer `x`, the number of doubled entries above `x` on `Ỹ^m_m`,
less that on `Y^m_m`, is `0` or `1`. -/
lemma gridParam_interlace (x : ℤ) :
    (#{y' : D.GridIndex true D.m D.m | x < -D.gridParam true 0 D.m D.m τ y'} -
      #{y : D.GridIndex false D.m D.m | x < D.gridParam false 0 D.m D.m τ y} : ℤ) ∈ Icc 0 1 := by
  -- Count with the indicator `φ` of `x < y`, block by block. The difference lies between `φ s` and
  -- `φ (-s - 1)` for `s` twice the entry `r` of the target parameter; this sharper bound allows
  -- induction on `m`.
  have h_rank : D.r = D.k - 1 + D.m := by grind [D.r_add_one, D.k_pos]
  let φ (y : ℤ) : ℤ := if x < y then 1 else 0
  -- `g n y` is `⌊(y - x) / 2⌋` clamped to the interval `[0, n]`
  let g (n y : ℤ) : ℤ := max 0 (min n ((y - x) / 2))
  -- the counts over the blocks `A, A - 2, …` and `A, A + 2, …` of length `n`
  have h_falling (A : ℤ) (n : ℕ) : ∑ b : Fin n, φ (A - 2 * b) = g n (A + 1) :=
    sum_ite_lt_sub_two_mul x A n
  have h_rising (A : ℤ) (n : ℕ) : ∑ b : Fin n, φ (A + 2 * b) = g n (A + 2 * n - 1) :=
    sum_ite_lt_add_two_mul x A n
  have h_sizes : D.k + D.t + 1 ≤ D.halfGap := D.k_add_t_add_one_le_halfGap
  have h_gap := D.gap_eq_two_mul_halfGap
  -- the counts on `Y^m_m` and on `Ỹ^m_m`, for a base of `Y` with `r` entries
  let countY (r m : ℕ) : ℤ := ∑ n ∈ range r, φ (2 * D.targetParameter τ n) +
    ∑ l ∈ range m, g D.t (2 * D.liftWeight (l + 1) τ + D.t) + ∑ l ∈ range m,
      g D.t (-2 * D.liftWeight (l + 1) τ + D.t)
  let countYTilde (r m : ℕ) : ℤ := ∑ n ∈ range (r + 1), φ (-(2 * D.targetParameter τ n) - 1) +
    ∑ l ∈ range m, g (D.t + 1) (-2 * D.liftWeight (l + 1) τ + D.t + 1) +
    ∑ l ∈ range m, g (D.t - 1) (2 * D.liftWeight (l + 1) τ + D.t - 1)
  have h_bound (m : ℕ) : countYTilde (D.k - 1 + m) m - countY (D.k - 1 + m) m ∈
      Icc (φ (2 * D.targetParameter τ (D.k - 1 + m)))
        (φ (-(2 * D.targetParameter τ (D.k - 1 + m)) - 1)) := by
    induction m with
    | zero => simpa [countY, countYTilde, φ] using D.sum_ite_targetParameter_sub_sum_ite_mem_Icc τ x
    | succ m ih =>
      -- The down blocks at `-w_(m+1)` lie between the entries `k - 1 + m` and `k + m` of the target
      -- parameter, and the up blocks at `w_(m+1)` between their negatives.
      have h_succ : D.liftWeight (m + 1 + 1) τ = D.liftWeight (m + 1) τ + D.gap := by grind
      have h_down :
          g (D.t + 1) (-2 * D.liftWeight (m + 1) τ + D.t + 1) - g D.t
            (-2 * D.liftWeight (m + 1) τ + D.t) ∈
            Icc (φ (2 * D.targetParameter τ (D.k - 1 + (m + 1))))
              (φ (2 * D.targetParameter τ (D.k - 1 + m))) := by
        rw [targetParameter_sub_one_add, targetParameter_sub_one_add]
        exact max_min_succ_sub_max_min_mem_Icc x (by omega) (by omega) (by omega)
      have h_up : g D.t (2 * D.liftWeight (m + 1) τ + D.t) - g (D.t - 1)
        (2 * D.liftWeight (m + 1) τ + D.t - 1) ∈
          Icc (φ (-(2 * D.targetParameter τ (D.k - 1 + m)) - 1))
            (φ (-(2 * D.targetParameter τ (D.k - 1 + (m + 1))) - 1)) := by
        rw [targetParameter_sub_one_add, targetParameter_sub_one_add]
        simpa only [sub_add_cancel, ← add_sub_assoc] using
          max_min_succ_sub_max_min_mem_Icc x (n := D.t - 1) (c := 2 * D.liftWeight (m + 1) τ)
            (by grind [D.t_odd.pos]) (by omega) (by omega)
      simp only [countY, countYTilde, ← add_assoc, sum_range_succ, mem_Icc] at ih h_down h_up ⊢
      omega
  have h_false : ∑ y, φ (D.gridParam false 0 D.m D.m τ y) = countY D.r D.m := by
    rw [← D.gridBlockEquiv.symm.sum_comp]
    simp [countY, gridParam_false, ← two_mul D.m, sum_prod_type, sum_range, h_falling]
  have h_true : ∑ y', φ ((-D.gridParam true 0 D.m D.m τ) y') = countYTilde D.r D.m := by
    rw [← D.gridBlockEquiv.symm.sum_comp]
    simp only [countYTilde, neg_gridParam_true, Equiv.apply_symm_apply, sum_sum_type, sum_prod_type,
      Sum.elim_inl, Sum.elim_inr, h_rising, sum_range, Bool.toNat_true,
      Nat.cast_pred D.t_odd.pos, Nat.cast_succ]
    ring_nf
  push_cast [card_filter]
  change ∑ y', φ ((-D.gridParam true 0 D.m D.m τ) y') -
    ∑ y, φ (D.gridParam false 0 D.m D.m τ y) ∈ Icc 0 1
  rw [h_true, h_false, h_rank]
  exact Icc_subset_Icc (ite_nonneg zero_le_one le_rfl) (ite_le_one le_rfl zero_le_one) (h_bound D.m)

/-! ### The centres of a grid and the blocks of its nodes -/

/-- The step from `(i, j)` to `(i + 1, j)` adds the up centre `i`. -/
lemma gridBlocks_succ_left (o i j : ℕ) :
    gridBlocks o (i + 1) j = insert (.inl i) (gridBlocks o i j) := by
  ext (l | l) <;> grind [gridBlocks, inl_mem_disjSum, inr_mem_disjSum]

end Nodes

section Steps

variable {j : ℕ} {P : Parameters} (D : Data P) {z : Bool} {o i : ℕ} (τ : D.Φ)

/-! ### The parameters at the two ends of a step correspond -/

/-- For `i + 1 ≤ D.m`, `j ≤ D.m` and offset `0`, the negated parameters of the nodes `(i, j)` and
`(i + 1, j)` correspond (`ParamsCorrespond`). The weight of a node with `N` indices is
`D.gridWeight z i`. The step inserts the block of the up centre `D.liftWeight (i + 1) τ`. -/
lemma paramsCorrespond_grid_succ_left (z : Bool) (i j : ℕ) (hi : i + 1 ≤ D.m) (hj : j ≤ D.m) :
    ParamsCorrespond (D.gridWeight z i (D.GridIndex z i j))
      (D.gridWeight z i (D.GridIndex z (i + 1) j))
      (-D.gridParam z 0 i j) (-D.gridParam z 0 (i + 1) j)
      (D.gridSigns z 0 i j) (D.gridSigns z 0 (i + 1) j) := by
  intro τ
  -- In grid `Ỹ` (`z = true`) the ranks are even, so the two roundings of half the rank agree.
  have h_weight (a : ℕ) : D.gridWeight z i (D.GridIndex z a j) τ =
      -(D.gridCentres τ z).center (.inl i) + ((card (D.GridIndex z a j) : ℤ) + 1) / 2 := by
    simp only [gridWeight, gridCentres, Sum.elim_inl]
    grind [D.card_gridIndex_mod_two z a j]
  have h_param (a : ℕ) :
      (D.gridCentres τ z).IsParam (gridBlocks 0 a j) ((-1) ^ 0) (D.gridParam z 0 a j τ) :=
    D.isParam_gridParam τ z (by omega) (.inl rfl)
  rw [h_weight, h_weight]
  exact (h_param i).isBlockRule_neg_insert_of_up (h_param (i + 1)) (gridBlocks_succ_left 0 i j)
    (D.isSeparated_gridCentres τ z) (D.gridBlocks_subset τ z (by omega) (by omega))
    (inl_mem_disjSum.2 (mem_range.2 hi)) (by simp [gridBlocks])
    (D.mul_card_gridIndex_add_pow_three_le (by omega) hj hi hj) rfl

end Steps

end New.Data

end
