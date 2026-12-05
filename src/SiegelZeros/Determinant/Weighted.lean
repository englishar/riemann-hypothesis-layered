import SiegelZeros.Biquadratic
import SiegelZeros.Interpolation.Lemma
import SiegelZeros.Determinant.Greedy
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Order.PiLex

/-!
# A weighted determinant of conjugates (§4 and Lemma 6)

The columns are the points `n ∈ E_N = {0, …, N - 1}⁴`; the row of exponent `α ∈ ℕ³` is
`(θ_n^{α₀} σ(θ_n)^{α₁} στ(θ_n)^{α₂})_n`. Order the exponents by the weight
`w(α) = α₀ + H (α₁ + α₂)` (ties broken lexicographically) and keep a row exactly when it is not in
the span of the earlier ones (`SiegelZeros.greedy`). Corollary 4 says the rows of weight at most
`W = 96 h² u⁴` already span `ℂ^{E_N}`, so exactly `M = N⁴` rows are kept, all of weight at most `W`.
Their determinant `Δ` is nonzero, and since the weight favours the first exponent, most of the
total degree is in it (Lemma 6): `S₂ / S₁ = O(1 / H)`.

We use the integer parameters of §6 throughout: `N = u³`, `U = N^{4/3} = u⁴`, `M = N⁴ = u¹²` and
`H = h³`, with `1 ≤ h ≤ u`.

## Main definitions

* `SiegelZeros.weight`, `SiegelZeros.key`: the weight and the order of the rows.
* `SiegelZeros.Radicands.kept`: the kept rows, as keys.
* `SiegelZeros.Radicands.Δ`: their determinant.
* `SiegelZeros.Radicands.S₁`, `SiegelZeros.Radicands.S₂`: the total first and last exponents.

## Main results

* `SiegelZeros.Radicands.card_kept`: `M` rows are kept.
* `SiegelZeros.Radicands.Δ_ne_zero`: `Δ ≠ 0`.
* `SiegelZeros.Radicands.S₁_ge`, `SiegelZeros.Radicands.S₂_le`: Lemma 6.
-/

namespace SiegelZeros

open Finset

/-- The weight `w(α) = α₀ + H (α₁ + α₂)`, `H = h³`. -/
def weight (h : ℕ) (α : Fin 3 → ℕ) : ℕ := α 0 + h ^ 3 * (α 1 + α 2)

/-- The keys that order the rows: by weight, then lexicographically. -/
abbrev Key := Lex (ℕ × Lex (Fin 3 → ℕ))

/-- The key of the row of exponent `α`. -/
def key (h : ℕ) (α : Fin 3 → ℕ) : Key := toLex (weight h α, toLex α)

/-- The exponent of a key. -/
def exponent (k : Key) : Fin 3 → ℕ := ofLex (ofLex k).2

@[simp] theorem exponent_key (h : ℕ) (α : Fin 3 → ℕ) : exponent (key h α) = α := rfl

/-- The weight cap `W = 96 h² u⁴`: every row of Corollary 4 has weight at most `W`. -/
def cap (u h : ℕ) : ℕ := 96 * h ^ 2 * u ^ 4

/-- The candidate exponents: weight at most `W`. -/
def candExps (u h : ℕ) : Finset (Fin 3 → ℕ) :=
  (Fintype.piFinset fun _ : Fin 3 ↦ range (cap u h + 1)).filter fun α ↦ weight h α ≤ cap u h

/-- The candidate rows, as keys. -/
def candidates (u h : ℕ) : Finset Key := (candExps u h).image (key h)

theorem key_exponent_of_mem {u h : ℕ} {k : Key} (hk : k ∈ candidates u h) :
    key h (exponent k) = k := by
  obtain ⟨α, -, rfl⟩ := mem_image.1 hk
  rfl

theorem weight_le_of_mem {u h : ℕ} {k : Key} (hk : k ∈ candidates u h) :
    weight h (exponent k) ≤ cap u h := by
  obtain ⟨α, hα, rfl⟩ := mem_image.1 hk
  exact (mem_filter.1 hα).2

/-- A key with smaller weight comes earlier. -/
theorem key_lt_of_weight_lt {h : ℕ} {α β : Fin 3 → ℕ} (hw : weight h α < weight h β) :
    key h α < key h β :=
  Prod.Lex.toLex_lt_toLex.2 (.inl hw)

/-- On a kept row, the last two exponents are at most `96 u⁴ / h`: `h³ (α₁ + α₂) ≤ 96 h² u⁴`. -/
theorem add_le_of_mem {u h : ℕ} (hh : 1 ≤ h) {k : Key} (hk : k ∈ candidates u h) :
    exponent k 1 + exponent k 2 ≤ 96 * u ^ 4 / h := by
  have hw := weight_le_of_mem hk
  unfold weight cap at hw
  rw [Nat.le_div_iff_mul_le (by omega)]
  have : h ^ 2 * ((exponent k 1 + exponent k 2) * h) ≤ h ^ 2 * (96 * u ^ 4) := by
    nlinarith [Nat.zero_le (exponent k 0)]
  exact Nat.le_of_mul_le_mul_left this (by positivity)

namespace Radicands

variable (K : Radicands)

/-- The row of exponent `α` on the box `E_N`, `N = u³`. -/
def rowE (u : ℕ) (α : Fin 3 → ℕ) : (Fin 4 → Fin (u ^ 3)) → ℂ := row K.A (u ^ 3) α

/-- The kept rows, as keys. -/
noncomputable def kept (u h : ℕ) : Finset Key :=
  greedy (k := ℂ) (candidates u h) fun k ↦ K.rowE u (exponent k)

theorem kept_subset (u h : ℕ) : K.kept u h ⊆ candidates u h := greedy_subset _ _

variable {K}

/-- The kept rows span `ℂ^{E_N}` (Corollary 4). -/
theorem span_kept (hK : K.Independent) {u h : ℕ} (hh : 1 ≤ h) (hhu : h ≤ u) :
    Submodule.span ℂ ((fun k ↦ K.rowE u (exponent k)) '' (K.kept u h : Set Key)) = ⊤ := by
  rw [kept, span_greedy]
  obtain ⟨ht, hprod⟩ := degrees_ok hh hhu
  have htop := span_rows_eq_top K.A (surjective_A hK)
    (fun r hr v hv hrv ↦ eq_zero_of_A_eq_zero hK hr hv hrv)
    (Nat.one_le_pow _ _ (hh.trans hhu)) _ ht hprod
  refine eq_top_iff.2 (htop ▸ Submodule.span_mono ?_)
  rintro _ ⟨α, hα, rfl⟩
  have hQ : h * (u ^ 4 / h) ≤ u ^ 4 := Nat.mul_div_le _ _
  have hX : u ^ 4 ≤ h ^ 2 * u ^ 4 := by nlinarith [Nat.one_le_pow 2 h hh, Nat.zero_le (u ^ 4)]
  have ht1 : 32 * (u ^ 4 / h) ≤ 32 * h ^ 2 * u ^ 4 := by
    have := Nat.div_le_self (u ^ 4) h
    nlinarith
  have hα0 : α 0 ≤ 32 * h ^ 2 * u ^ 4 := hα 0
  have hα1 : α 1 ≤ 32 * (u ^ 4 / h) := hα 1
  have hα2 : α 2 ≤ 32 * (u ^ 4 / h) := hα 2
  have hαj (j : Fin 3) : α j ≤ cap u h := by
    unfold cap
    fin_cases j
    · exact hα0.trans (by nlinarith)
    · exact hα1.trans (ht1.trans (by nlinarith))
    · exact hα2.trans (ht1.trans (by nlinarith))
  have hw : weight h α ≤ cap u h := by
    unfold weight cap
    have : h ^ 3 * (α 1 + α 2) ≤ 64 * h ^ 2 * u ^ 4 := by
      calc h ^ 3 * (α 1 + α 2) ≤ h ^ 3 * (32 * (u ^ 4 / h) + 32 * (u ^ 4 / h)) := by gcongr
        _ = 64 * h ^ 2 * (h * (u ^ 4 / h)) := by ring
        _ ≤ 64 * h ^ 2 * u ^ 4 := by gcongr
    linarith
  refine ⟨key h α, mem_image_of_mem _ (mem_filter.2 ⟨Fintype.mem_piFinset.2 fun j ↦
    mem_range.2 (Nat.lt_succ_of_le (hαj j)), hw⟩), rfl⟩

/-- Exactly `M = N⁴ = u¹²` rows are kept. -/
theorem card_kept (hK : K.Independent) {u h : ℕ} (hh : 1 ≤ h) (hhu : h ≤ u) :
    (K.kept u h).card = u ^ 12 := by
  have hind : LinearIndependent ℂ fun i : K.kept u h ↦ K.rowE u (exponent i) :=
    linearIndependent_greedy _ _
  have h1 := finrank_span_eq_card hind
  have hrange : Set.range (fun i : K.kept u h ↦ K.rowE u (exponent i)) =
      (fun k ↦ K.rowE u (exponent k)) '' (K.kept u h : Set Key) :=
    by ext x; simp
  rw [hrange, span_kept hK hh hhu, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe] at h1
  rw [← h1]
  simp only [Fintype.card_pi, Fintype.card_fin, prod_const, card_univ]
  ring

variable (K)

/-- A bijection between the kept rows and the columns. -/
noncomputable def keptEquiv (hK : K.Independent) {u h : ℕ} (hh : 1 ≤ h) (hhu : h ≤ u) :
    K.kept u h ≃ (Fin 4 → Fin (u ^ 3)) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, card_kept hK hh hhu]
    simp only [Fintype.card_pi, Fintype.card_fin, prod_const, card_univ]
    ring)

/-- The kept rows, as a square matrix. -/
noncomputable def matrix (hK : K.Independent) {u h : ℕ} (hh : 1 ≤ h) (hhu : h ≤ u) :
    Matrix (K.kept u h) (K.kept u h) ℂ :=
  Matrix.of fun i j ↦ K.rowE u (exponent i) (K.keptEquiv hK hh hhu j)

/-- The determinant `Δ` of (4.3). -/
noncomputable def Δ (hK : K.Independent) {u h : ℕ} (hh : 1 ≤ h) (hhu : h ≤ u) : ℂ :=
  (K.matrix hK hh hhu).det

/-- `S₁ = ∑ α₀` over the kept rows. -/
noncomputable def S₁ (u h : ℕ) : ℕ := ∑ k ∈ K.kept u h, exponent k 0

/-- `S₂ = ∑ (α₁ + α₂)` over the kept rows. -/
noncomputable def S₂ (u h : ℕ) : ℕ := ∑ k ∈ K.kept u h, (exponent k 1 + exponent k 2)

variable {K}

/-- `Δ ≠ 0`. -/
theorem Δ_ne_zero (hK : K.Independent) {u h : ℕ} (hh : 1 ≤ h) (hhu : h ≤ u) :
    K.Δ hK hh hhu ≠ 0 := by
  have hind : LinearIndependent ℂ fun i : K.kept u h ↦ K.rowE u (exponent i) :=
    linearIndependent_greedy _ _
  let e := K.keptEquiv hK hh hhu
  have hrows : LinearIndependent ℂ fun i : K.kept u h ↦ K.matrix hK hh hhu i := by
    have := hind.map' (LinearEquiv.funCongrLeft ℂ ℂ e).toLinearMap
      (LinearEquiv.ker _)
    convert this using 1
    funext i j
    rfl
  have := Matrix.linearIndependent_row_iff_isUnit.1 hrows
  exact (Matrix.isUnit_iff_isUnit_det _).1 this |>.ne_zero

/-- **Lemma 6, upper bound.** `S₂ ≤ 96 M U / h`. -/
theorem S₂_le (hK : K.Independent) {u h : ℕ} (hh : 1 ≤ h) (hhu : h ≤ u) :
    (K.S₂ u h : ℝ) ≤ 96 * u ^ 12 * u ^ 4 / h := by
  have hsum : K.S₂ u h ≤ ∑ _k ∈ K.kept u h, 96 * u ^ 4 / h := by
    unfold S₂
    exact sum_le_sum fun k hk ↦ add_le_of_mem hh (K.kept_subset u h hk)
  rw [sum_const, card_kept hK hh hhu, smul_eq_mul] at hsum
  have hdiv : ((96 * u ^ 4 / h : ℕ) : ℝ) ≤ 96 * u ^ 4 / h := by
    have := Nat.cast_div_le (α := ℝ) (m := 96 * u ^ 4) (n := h)
    push_cast at this
    exact this
  calc (K.S₂ u h : ℝ) ≤ ((u ^ 12 * (96 * u ^ 4 / h) : ℕ) : ℝ) := by exact_mod_cast hsum
    _ = (u : ℝ) ^ 12 * ((96 * u ^ 4 / h : ℕ) : ℝ) := by push_cast; ring
    _ ≤ (u : ℝ) ^ 12 * (96 * u ^ 4 / h) := by gcongr
    _ = 96 * u ^ 12 * u ^ 4 / h := by ring

/-- At most `T (B + 1)²` kept rows have first exponent below `T`, where every kept row has its
last two exponents at most `B = 96 u⁴ / h`. -/
theorem card_filter_lt_le {u h : ℕ} (hh : 1 ≤ h) (K : Radicands) (T : ℕ) :
    ((K.kept u h).filter fun k ↦ exponent k 0 < T).card ≤
      T * ((96 * u ^ 4 / h + 1) * (96 * u ^ 4 / h + 1)) := by
  set B := 96 * u ^ 4 / h
  calc ((K.kept u h).filter fun k ↦ exponent k 0 < T).card
      ≤ (range T ×ˢ range (B + 1) ×ˢ range (B + 1)).card := by
        refine card_le_card_of_injOn (fun k ↦ (exponent k 0, exponent k 1, exponent k 2))
          (fun k hk ↦ ?_) (fun k hk k' hk' heq ↦ ?_)
        · obtain ⟨hkK, hkT⟩ := mem_filter.1 hk
          have hB := add_le_of_mem hh (K.kept_subset u h hkK)
          simp only [coe_product, Set.mem_prod, mem_coe, mem_range]
          exact ⟨hkT, by omega, by omega⟩
        · have hk1 := K.kept_subset u h (mem_filter.1 hk).1
          have hk2 := K.kept_subset u h (mem_filter.1 hk').1
          rw [← key_exponent_of_mem hk1, ← key_exponent_of_mem hk2]
          simp only [Prod.mk.injEq] at heq
          congr 1
          funext j
          fin_cases j
          exacts [heq.1, heq.2.1, heq.2.2]
    _ = T * ((B + 1) * (B + 1)) := by simp [card_product]

/-- **Lemma 6, lower bound.** For `u ≥ 14`, `S₁ ≥ M h² U / (8 · 97²)`. -/
theorem S₁_ge (hK : K.Independent) {u h : ℕ} (hh : 1 ≤ h) (hhu : h ≤ u) (hu : 14 ≤ u) :
    (u ^ 12 * h ^ 2 * u ^ 4 : ℝ) / (8 * 97 ^ 2) ≤ K.S₁ u h := by
  set B := 96 * u ^ 4 / h
  set Q := (B + 1) * (B + 1)
  set M := u ^ 12
  have hM : (K.kept u h).card = M := card_kept hK hh hhu
  have hQpos : 0 < Q := by positivity
  -- with `T = ⌊M / 2Q⌋`, at least half of the rows have first exponent at least `T`
  set T := M / (2 * Q)
  have hlow := card_filter_lt_le (u := u) hh K T
  have hTQ : T * Q ≤ M / 2 := by
    calc T * Q ≤ M / (2 * Q) * Q := le_rfl
      _ ≤ M / 2 := by
        rw [Nat.le_div_iff_mul_le (by norm_num), mul_assoc, mul_comm Q 2]
        exact Nat.div_mul_le_self M (2 * Q)
  have hS : T * (M - M / 2) ≤ K.S₁ u h := by
    have hsplit : ∑ k ∈ (K.kept u h).filter (fun k ↦ exponent k 0 < T), exponent k 0 +
        ∑ k ∈ (K.kept u h).filter (fun k ↦ ¬exponent k 0 < T), exponent k 0 = K.S₁ u h :=
      sum_filter_add_sum_filter_not _ _ _
    have hge : T * ((K.kept u h).filter fun k ↦ ¬exponent k 0 < T).card ≤
        ∑ k ∈ (K.kept u h).filter (fun k ↦ ¬exponent k 0 < T), exponent k 0 := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun k hk ↦ not_lt.1 (mem_filter.1 hk).2
    have hcard : ((K.kept u h).filter fun k ↦ exponent k 0 < T).card +
        ((K.kept u h).filter fun k ↦ ¬exponent k 0 < T).card = (K.kept u h).card :=
      card_filter_add_card_filter_not _
    have hlow' : ((K.kept u h).filter fun k ↦ exponent k 0 < T).card ≤ M / 2 := hlow.trans hTQ
    calc T * (M - M / 2) ≤ T * ((K.kept u h).filter fun k ↦ ¬exponent k 0 < T).card := by
          gcongr
          omega
      _ ≤ K.S₁ u h := by omega
  -- real arithmetic: `Q ≤ (97 u⁴ / h)²` and `M ≥ 4 Q`
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hu' : (14 : ℝ) ≤ u := by exact_mod_cast hu
  have hhu' : (h : ℝ) ≤ u := by exact_mod_cast hhu
  have hB : (B : ℝ) + 1 ≤ 97 * u ^ 4 / h := by
    have h1 : (B : ℝ) ≤ 96 * u ^ 4 / h := by
      have := Nat.cast_div_le (α := ℝ) (m := 96 * u ^ 4) (n := h)
      push_cast at this
      exact this
    have h2 : (1 : ℝ) ≤ u ^ 4 / h := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [pow_le_pow_left₀ (by positivity) hhu' 4, pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ u)
        (by norm_num : 1 ≤ 4)]
    have : (97 : ℝ) * u ^ 4 / h = 96 * u ^ 4 / h + u ^ 4 / h := by ring
    linarith
  have hQ' : (Q : ℝ) ≤ (97 * u ^ 4 / h) ^ 2 := by
    have hB0 : (0 : ℝ) ≤ B + 1 := by positivity
    simp only [Q, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    nlinarith
  have hMQ : 4 * (Q : ℝ) ≤ M := by
    have hM' : (M : ℝ) = u ^ 12 := by simp [M]
    have : (97 * (u : ℝ) ^ 4 / h) ^ 2 ≤ 97 ^ 2 * u ^ 8 := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      nlinarith [pow_le_pow_left₀ (by norm_num) hh' 2, pow_nonneg (by positivity : (0:ℝ) ≤ u) 8]
    have hu4 : (4 * 97 ^ 2 : ℝ) ≤ u ^ 4 := by
      calc (4 * 97 ^ 2 : ℝ) ≤ 14 ^ 4 := by norm_num
        _ ≤ u ^ 4 := pow_le_pow_left₀ (by norm_num) hu' 4
    rw [hM']
    nlinarith [pow_nonneg (by positivity : (0:ℝ) ≤ u) 8]
  -- `T ≥ M / (4 Q)`
  have hT : (M : ℝ) / (4 * Q) ≤ T := by
    have h1 : (M : ℝ) / (2 * Q) - 1 ≤ T := by
      have := Nat.lt_div_mul_add (a := M) (show 0 < 2 * Q by positivity)
      have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQpos
      rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
      have : (M : ℝ) < T * (2 * Q) + 2 * Q := by exact_mod_cast this
      nlinarith
    have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQpos
    have : (M : ℝ) / (4 * Q) ≤ M / (2 * Q) - 1 := by
      rw [div_le_iff₀ (by positivity)]
      field_simp
      nlinarith
    linarith
  have hhalf : (M : ℝ) / 2 ≤ ((M - M / 2 : ℕ) : ℝ) := by
    have : M / 2 ≤ M := Nat.div_le_self _ _
    rw [Nat.cast_sub this]
    have := Nat.cast_div_le (α := ℝ) (m := M) (n := 2)
    push_cast at this ⊢
    linarith
  have hS' : (T : ℝ) * ((M - M / 2 : ℕ) : ℝ) ≤ K.S₁ u h := by exact_mod_cast hS
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQpos
  have hM0 : (0 : ℝ) ≤ M := by positivity
  -- combine
  calc (u ^ 12 * h ^ 2 * u ^ 4 : ℝ) / (8 * 97 ^ 2) = (M : ℝ) ^ 2 / (8 * (97 * u ^ 4 / h) ^ 2) := by
        simp only [M, Nat.cast_pow]
        field_simp
    _ ≤ (M : ℝ) ^ 2 / (8 * Q) := by gcongr
    _ = (M : ℝ) / (4 * Q) * (M / 2) := by field_simp; ring
    _ ≤ T * ((M - M / 2 : ℕ) : ℝ) := by gcongr
    _ ≤ K.S₁ u h := hS'

end Radicands

end SiegelZeros
