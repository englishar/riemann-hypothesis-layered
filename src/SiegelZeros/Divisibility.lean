import SiegelZeros.Determinant.Weighted
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Nat.Choose.Sum

/-!
# Divisibility of the determinant at inert primes (Lemma 7)

Let `p > H` be an odd prime at which `d` is not a square. In `R / pR` the `p`-th power map sends
`θ` to a conjugate `g θ`, with `g = σ` or `στ` (`SiegelZeros.Radicands.θ_pow_sub_mem`). Write the
first exponent of a kept row as `α₀ = p k + r` and replace its first factor `θ^{α₀}` by
`θ^r (θ^p - g θ)^k`. By the binomial theorem the new row is the old row plus rows of weight
`w(α) - (p - H)(k - m) < w(α)`, which by the greedy selection are in the span of the earlier kept
rows; so the determinant does not change. But every entry of the new row is in `p^k R`. Hence
`Δ ∈ p^{E_p} R` with `E_p = ∑ ⌊α₀ / p⌋`.

This is "Stepanov without multiplicity": in the proof of RH the same mechanism is the forced
divisibility of CM theta jets at inert primes (`Strip/New/Derivatives/`), there with jets of high
order; here each point carries one value.

## Main results

* `SiegelZeros.exists_det_eq_one_of_sub_mem_span_lt`, `SiegelZeros.det_eq_of_sub_mem_span_lt`:
  adding to each row a combination of earlier rows is multiplying by a matrix of determinant `1`.
* `SiegelZeros.Radicands.exists_rowChange`: Lemma 7 as a change of rows, the twist at `p`.
* `SiegelZeros.Radicands.Δ_mem_pow_mul`: Lemma 7.
-/

namespace SiegelZeros

open Finset

/-- Adding to each row of a square matrix `A` a linear combination of the earlier rows is
multiplying it by a matrix of determinant `1`: the result is `L A` with `det L = 1`. -/
theorem exists_det_eq_one_of_sub_mem_span_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] (A B : Matrix ι ι ℂ)
    (h : ∀ i, B i - A i ∈ Submodule.span ℂ (A '' {j | j < i})) :
    ∃ L : Matrix ι ι ℂ, L.det = 1 ∧ B = L * A := by
  -- coefficients `c i j`, supported on `j < i`
  let v : ι → ι → ℂ := fun j ↦ A j
  have hc (i : ι) : ∃ c : ι → ℂ, (∀ j, ¬j < i → c j = 0) ∧ B i - A i = ∑ j, c j • v j := by
    obtain ⟨l, hl, hlx⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ (v := v)).1 (h i)
    refine ⟨l, fun j hj ↦ ?_, ?_⟩
    · by_contra h0
      exact hj (hl (Finsupp.mem_support_iff.2 h0))
    · rw [← hlx, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
      intro j
      exact zero_smul _ _
  choose c hc0 hcB using hc
  let L : Matrix ι ι ℂ := 1 + Matrix.of c
  have hBL : B = L * A := by
    ext i k
    have := congrFun (hcB i) k
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [L]
    rw [Matrix.add_mul, Matrix.one_mul]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
    linear_combination this
  have hL : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L fun i j hij ↦ ?_]
    · refine prod_eq_one fun i _ ↦ ?_
      simp [L, hc0 i i (lt_irrefl i)]
    · have hij' : i < j := hij
      simp [L, Matrix.one_apply_ne hij'.ne, hc0 i j (not_lt.2 hij'.le)]
  exact ⟨L, hL, hBL⟩

/-- Adding to each row of a square matrix a linear combination of the earlier rows does not change
its determinant. -/
theorem det_eq_of_sub_mem_span_lt {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A B : Matrix ι ι ℂ) (h : ∀ i, B i - A i ∈ Submodule.span ℂ (A '' {j | j < i})) :
    B.det = A.det := by
  obtain ⟨L, hL, rfl⟩ := exists_det_eq_one_of_sub_mem_span_lt A B h
  rw [Matrix.det_mul, hL, one_mul]

namespace Radicands

variable {K : Radicands}

/-- The lattice point of `n ∈ E_N`. -/
def ν {N : ℕ} (n : Fin 4 → Fin N) : Fin 4 → ℤ := fun i ↦ ((n i : ℕ) : ℤ)

theorem ν_bounds {N : ℕ} (n : Fin 4 → Fin N) (i : Fin 4) : 0 ≤ ν n i ∧ ν n i < N := by
  simp only [ν]
  exact ⟨by positivity, by exact_mod_cast (n i).2⟩

variable (K) in
/-- The entries of a row: `θ^{α₀} σ(θ)^{α₁} στ(θ)^{α₂}`. -/
theorem rowE_apply (u : ℕ) (α : Fin 3 → ℕ) (n : Fin 4 → Fin (u ^ 3)) :
    K.rowE u α n = K.θ (ν n) ^ α 0 * K.θσ (ν n) ^ α 1 * K.θστ (ν n) ^ α 2 := by
  have h : (fun i ↦ (((n i : ℕ) : ℂ))) = fun i ↦ ((ν n i : ℤ) : ℂ) := by
    funext i
    simp [ν]
  simp only [rowE, row, mono, h, K.A_intCast, Fin.prod_univ_three]
  simp

/-- A row of smaller weight than a kept row is a combination of the earlier kept rows. -/
theorem row_mem_span_lt (hK : K.Independent) {u h : ℕ} (hh : 1 ≤ h) (hhu : h ≤ u)
    (i : K.kept u h) (β : Fin 3 → ℕ) (hβ : weight h β < weight h (exponent i)) :
    (fun j ↦ K.rowE u β (K.keptEquiv hK hh hhu j)) ∈
      Submodule.span ℂ (K.matrix hK hh hhu '' {j | j < i}) := by
  classical
  have hi := K.kept_subset u h i.2
  have hwi := weight_le_of_mem hi
  have hh3 : 1 ≤ h ^ 3 := Nat.one_le_pow _ _ hh
  -- `β` is a candidate
  have hβw : weight h β ≤ cap u h := hβ.le.trans hwi
  have hβc : key h β ∈ candidates u h := by
    refine mem_image_of_mem _ (mem_filter.2 ⟨Fintype.mem_piFinset.2 fun j ↦ mem_range.2 ?_, hβw⟩)
    have : β j ≤ weight h β := by
      unfold weight
      fin_cases j <;> simp <;> nlinarith
    omega
  have hspan := mem_span_greedy_le (k := ℂ) (candidates u h)
    (fun k ↦ K.rowE u (exponent k)) hβc
  -- transport through `x ↦ x ∘ e`
  let Φ := (LinearEquiv.funCongrLeft ℂ ℂ (K.keptEquiv hK hh hhu)).toLinearMap
  have hmap := Submodule.mem_map_of_mem (f := Φ) hspan
  rw [Submodule.map_span] at hmap
  refine Submodule.span_mono ?_ hmap
  rintro _ ⟨_, ⟨k, ⟨hk, hkβ⟩, rfl⟩, rfl⟩
  refine ⟨⟨k, hk⟩, ?_, rfl⟩
  show k < (i : Key)
  calc k ≤ key h β := hkβ
    _ < key h (exponent i) := key_lt_of_weight_lt hβ
    _ = i := key_exponent_of_mem hi

/-- **Lemma 7, the change of rows.** Let `p > H = h³` be an odd prime with `d^{(p-1)/2} ≡ -1` and
`e^{(p-1)/2} ≡ ±1` modulo `p`. Then a change of rows `L` with `det L = 1` (adding earlier rows to
later ones) makes row `α` of the matrix `M` of `Δ` divisible by `p^{⌊α₀ / p⌋}`:
`L M = diag(p^{⌊α₀/p⌋}) Y` with `Y` over `ℤ[a, b]`. In `SiegelZeros.sum_mul_log_le_of_rowChange`,
`L` and the powers of `p` make the twist at `p`. -/
theorem exists_rowChange (hK : K.Independent) {u h : ℕ} (hh : 1 ≤ h) (hhu : h ≤ u) (p : ℕ)
    [Fact p.Prime] (hp : p ≠ 2) (hpH : h ^ 3 < p) (hd : (K.d : ZMod p) ^ (p / 2) = -1)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (he : (K.e : ZMod p) ^ (p / 2) = ε) :
    ∃ L Y : Matrix (K.kept u h) (K.kept u h) ℂ, L.det = 1 ∧ (∀ i j, Y i j ∈ K.ring) ∧
      L * K.matrix hK hh hhu =
        Matrix.of fun i j : K.kept u h ↦ (p : ℂ) ^ (exponent i 0 / p) * Y i j := by
  -- the Frobenius relation `θ^p - g θ = p ρ` at every point
  let gθ : (Fin 4 → ℤ) → ℂ := fun n ↦ if ε = 1 then K.θσ n else K.θστ n
  choose ρ hρR hρ using fun n ↦ K.θ_pow_sub_mem p hp hd hε he n
  let e := K.keptEquiv hK hh hhu
  let Mat := K.matrix hK hh hhu
  let kk : K.kept u h → ℕ := fun i ↦ exponent i 0 / p
  let rr : K.kept u h → ℕ := fun i ↦ exponent i 0 % p
  -- the replacement rows, divided by `p^k`
  let Y : Matrix (K.kept u h) (K.kept u h) ℂ := Matrix.of fun i j ↦
    K.θ (ν (e j)) ^ rr i * ρ (ν (e j)) ^ kk i * K.θσ (ν (e j)) ^ exponent i 1 *
      K.θστ (ν (e j)) ^ exponent i 2
  let Mt : Matrix (K.kept u h) (K.kept u h) ℂ := Matrix.of fun i j ↦ (p : ℂ) ^ kk i * Y i j
  -- the replacement row is the old row plus rows of smaller weight (5.4)
  let β : K.kept u h → ℕ → Fin 3 → ℕ := fun i m ↦
    ![rr i + p * m, exponent i 1 + (if ε = 1 then kk i - m else 0),
      exponent i 2 + (if ε = 1 then 0 else kk i - m)]
  have hexpand (i : K.kept u h) : Mt i = ∑ m ∈ range (kk i + 1),
      ((-1 : ℂ) ^ (m + kk i) * (kk i).choose m) • fun j ↦ K.rowE u (β i m) (e j) := by
    funext j
    have hρj := hρ (ν (e j))
    have hsub : (p : ℂ) ^ kk i * ρ (ν (e j)) ^ kk i =
        (K.θ (ν (e j)) ^ p - gθ (ν (e j))) ^ kk i := by
      rw [← mul_pow, ← hρj]
    simp only [Mt, Y, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rowE_apply]
    calc _ = K.θ (ν (e j)) ^ rr i * ((p : ℂ) ^ kk i * ρ (ν (e j)) ^ kk i) *
          K.θσ (ν (e j)) ^ exponent i 1 * K.θστ (ν (e j)) ^ exponent i 2 := by ring
      _ = K.θ (ν (e j)) ^ rr i * (K.θ (ν (e j)) ^ p - gθ (ν (e j))) ^ kk i *
          K.θσ (ν (e j)) ^ exponent i 1 * K.θστ (ν (e j)) ^ exponent i 2 := by rw [hsub]
      _ = _ := by
        rw [sub_pow, mul_sum, sum_mul, sum_mul]
        refine sum_congr rfl fun m hm ↦ ?_
        simp only [β, gθ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        split_ifs <;> ring
  -- the term `m = k` is the old row
  have hβk (i : K.kept u h) : β i (kk i) = exponent i := by
    funext c
    fin_cases c <;> simp [β, rr, kk, Nat.mod_add_div]
  have hlower (i : K.kept u h) (m : ℕ) (hm : m < kk i) :
      weight h (β i m) < weight h (exponent i) := by
    have hα : exponent i 0 = rr i + p * kk i := (Nat.mod_add_div _ _).symm
    have hsplit : weight h (exponent i) = rr i + p * kk i + h ^ 3 * (exponent i 1 + exponent i 2) :=
      by unfold weight; rw [hα]
    have hkm : 0 < kk i - m := Nat.sub_pos_of_lt hm
    have hpm : h ^ 3 * (kk i - m) < p * (kk i - m) := Nat.mul_lt_mul_of_pos_right hpH hkm
    have hpk : p * kk i = p * m + p * (kk i - m) := by
      rw [← mul_add, Nat.add_sub_cancel' hm.le]
    rw [hsplit]
    unfold weight
    simp only [β, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    split_ifs <;> nlinarith
  have hlast (i : K.kept u h) : ((-1 : ℂ) ^ (kk i + kk i) * ((kk i).choose (kk i) : ℕ)) •
      (fun j ↦ K.rowE u (β i (kk i)) (e j)) = Mat i := by
    have h1 : ((-1 : ℂ) ^ (kk i + kk i) * ((kk i).choose (kk i) : ℕ)) = 1 := by
      rw [Nat.choose_self, Nat.cast_one, mul_one, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [h1, one_smul, hβk]
    rfl
  obtain ⟨L, hL, hMt⟩ := exists_det_eq_one_of_sub_mem_span_lt Mat Mt fun i ↦ by
    rw [hexpand, sum_range_succ, hlast, add_sub_cancel_right]
    exact sum_mem fun m hm ↦ Submodule.smul_mem _ _
      (row_mem_span_lt hK hh hhu i _ (hlower i m (mem_range.1 hm)))
  have hYR (i j : K.kept u h) : Y i j ∈ K.ring :=
    mul_mem (mul_mem (mul_mem (pow_mem (K.θ_mem_ring _) _) (pow_mem (hρR _) _))
      (pow_mem (K.θσ_mem_ring _) _)) (pow_mem (K.θστ_mem_ring _) _)
  exact ⟨L, Y, hL, hYR, hMt.symm⟩

/-- **Lemma 7.** Under the hypotheses of `exists_rowChange`, `Δ = p^{E_p} r` for some
`r ∈ ℤ[a, b]`, where `E_p = ∑_{α kept} ⌊α₀ / p⌋`. -/
theorem Δ_mem_pow_mul (hK : K.Independent) {u h : ℕ} (hh : 1 ≤ h) (hhu : h ≤ u) (p : ℕ)
    [Fact p.Prime] (hp : p ≠ 2) (hpH : h ^ 3 < p) (hd : (K.d : ZMod p) ^ (p / 2) = -1)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (he : (K.e : ZMod p) ^ (p / 2) = ε) :
    ∃ r ∈ K.ring, K.Δ hK hh hhu = (p : ℂ) ^ (∑ k ∈ K.kept u h, exponent k 0 / p) * r := by
  obtain ⟨L, Y, hL, hYR, hLM⟩ := exists_rowChange hK hh hhu p hp hpH hd hε he
  -- `det (L M) = det M = Δ`, and `det (diag(p^k) Y) = p^{∑ k} det Y`
  have hdet := congrArg Matrix.det hLM
  rw [Matrix.det_mul, hL, one_mul, Matrix.det_mul_column, prod_pow_eq_pow_sum,
    sum_coe_sort (K.kept u h) fun k ↦ exponent k 0 / p] at hdet
  let Y' : Matrix (K.kept u h) (K.kept u h) K.ring := Matrix.of fun i j ↦ ⟨Y i j, hYR i j⟩
  have hY : Y.det = (Y'.det : ℂ) := by
    rw [show (Y'.det : ℂ) = K.ring.subtype Y'.det from rfl, RingHom.map_det]
    rfl
  exact ⟨Y.det, hY ▸ Y'.det.2, hdet⟩

end Radicands

end SiegelZeros
