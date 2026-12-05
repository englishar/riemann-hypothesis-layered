import SiegelZeros.PrimeBias
import SiegelZeros.Squeeze
import TauCeti.NumberTheory.DirichletCharacter.Quadratic.FundamentalDiscriminant
import TauCeti.NumberTheory.DirichletCharacter.LFunction.DerivBound
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Uniform exclusion of Landau–Siegel zeros (Theorem 1)

**Theorem 1** (OpenAI, *Uniform exclusion of Landau–Siegel zeros*, 1 October 2026). There is an
absolute constant `c > 0` such that every real zero `β > 0` of every primitive nonprincipal
quadratic Dirichlet `L`-function of conductor `q` satisfies `(1 - β) log q ≥ c`.

The proof compares two bounds for `∑_p E_p log p`, the `p`-adic smallness of the determinant `Δ`:

* **from below**, by the prime bias (Lemma 2): a real zero with small `δ = (1 - β) log q` leaves
  almost all of the weight `∑_{p ≤ U} log p / p ≈ log U` to the inert primes, so
  `∑_p E_p log p ≳ S₁ log U`;
* **from above**, by the squeeze (§5): `∑_p E_p log p ≤ (S₁ + S₂) log X + O(M log M)`, and
  `log X ≈ log N = (3/4) log U`.

Since `S₂ / S₁ = O(1 / H)`, the two bounds are incompatible once `H` and then `N = q^{3g}` are
large: this is the multiplicity-one form of the squeeze "Theorem A against S1" of the strips. We
fix `H = 450³` and `g = 4 ⌈A⌉ + 12`, with `A` the constant of Lemma 2; then `δ ≥ 1 / (64 A g)` for
`log q ≥ H + 10` (`SiegelZeros.exists_le_mul_log_of_large`). Conductors below that are finitely
many, and there `L(1, χ) ≠ 0` and continuity keep real zeros away from `1`
(`SiegelZeros.exists_le_mul_log_of_small`).

## Main results

* `SiegelZeros.exists_radicands`: the field `ℚ(√d, √e)` attached to `χ`.
* `SiegelZeros.endgame`: the arithmetic of §6.
* `SiegelZeros.exists_le_mul_log_of_large`: Theorem 1 for large conductors, by the determinant.
* `SiegelZeros.exists_le_mul_log_of_small`: Theorem 1 for bounded conductors.
* `SiegelZeros.uniform_exclusion`: Theorem 1.
-/

namespace SiegelZeros

open Finset Real

/-! ### The field of `χ` -/

/-- A squarefree integer other than `1` is not a square in `ℚ`. -/
theorem not_isSquare_of_squarefree {d : ℤ} (hd : Squarefree d) (h1 : d ≠ 1) :
    ¬IsSquare (d : ℚ) := by
  rw [Rat.isSquare_intCast_iff]
  rintro ⟨m, rfl⟩
  rcases Int.isUnit_iff.1 (hd m (dvd_refl _)) with rfl | rfl <;> simp at h1

/-- `2d` is not a square for a squarefree integer `d ≠ 2`. -/
theorem not_isSquare_two_mul {d : ℤ} (hd : Squarefree d) (h2 : d ≠ 2) :
    ¬IsSquare ((d * 2 : ℤ) : ℚ) := by
  rw [Rat.isSquare_intCast_iff]
  rintro ⟨m, hm⟩
  have h2m : (2 : ℤ) ∣ m := by
    have : (2 : ℤ) ∣ m * m := ⟨d, by rw [← hm]; ring⟩
    exact (Int.prime_two.dvd_or_dvd this).elim id id
  obtain ⟨k, rfl⟩ := h2m
  have hdk : d = k * k * 2 := by linarith
  rcases Int.isUnit_iff.1 (hd k ⟨2, hdk⟩) with rfl | rfl <;> simp at hdk <;> exact h2 hdk

/-- At an odd prime, a Legendre-symbol power of a nonzero residue is `±1`. -/
theorem pow_div_two_eq_one_or_neg_one {p : ℕ} [Fact p.Prime] {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    (a : ZMod p) ^ (p / 2) = 1 ∨ (a : ZMod p) ^ (p / 2) = -1 := by
  rw [← legendreSym.eq_pow]
  rcases legendreSym.eq_one_or_neg_one p ha with h | h <;> simp [h]

/-- **The field of `χ`.** For a primitive nonprincipal quadratic character `χ` of conductor `q`
there are integers `d` and `e` with `|d| ≤ q` and `|e| ≤ 2`, and square roots `a = √d`, `b = √e`
with `1, a, b, ab` linearly independent, such that at every odd prime `p` with `χ(p) = -1`,
`d^{(p-1)/2} ≡ -1` and `e^{(p-1)/2} ≡ ±1` modulo `p`. (`d` is the radicand of `χ`; `e = 2`
unless `d = 2`, when `e = -1`.) -/
theorem exists_radicands {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (hq : χ.IsQuadratic) (h1 : χ ≠ 1) :
    ∃ K : Radicands, K.Independent ∧ K.d.natAbs ≤ q ∧ K.e.natAbs ≤ 2 ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → χ (p : ZMod q) = -1 →
        (K.d : ZMod p) ^ (p / 2) = -1 ∧
          ((K.e : ZMod p) ^ (p / 2) = 1 ∨ (K.e : ZMod p) ^ (p / 2) = -1) := by
  obtain ⟨d, hdsq, hd1, hdq, hχd⟩ := hχ.exists_squarefree_apply_natCast_eq_jacobiSym hq h1
  let e : ℤ := if d = 2 then -1 else 2
  let K : Radicands := ⟨d, e, (d : ℂ) ^ (((2 : ℕ) : ℂ)⁻¹), (e : ℂ) ^ (((2 : ℕ) : ℂ)⁻¹),
    Complex.cpow_nat_inv_pow _ two_ne_zero, Complex.cpow_nat_inv_pow _ two_ne_zero⟩
  have hd' : ¬IsSquare (d : ℚ) := not_isSquare_of_squarefree hdsq hd1
  have he' : ¬IsSquare (e : ℚ) := by
    by_cases h : d = 2
    · simp only [e, h, if_true]
      intro hsq
      have := hsq.nonneg
      norm_num at this
    · simp only [e, h, if_false]
      exact not_isSquare_of_squarefree Int.prime_two.squarefree (by norm_num)
  have hde' : ¬IsSquare ((d * e : ℤ) : ℚ) := by
    by_cases h : d = 2
    · simp only [e, h, if_true]
      intro hsq
      have := hsq.nonneg
      norm_num at this
    · simp only [e, h, if_false]
      exact not_isSquare_two_mul hdsq h
  refine ⟨K, K.independent_of_not_isSquare hd' he' hde', hdq, ?_, fun p hp hp2 hχp ↦ ?_⟩
  · by_cases h : d = 2 <;> simp [K, e, h]
  have : Fact p.Prime := ⟨hp⟩
  have hodd : Odd p := hp.eq_two_or_odd'.resolve_left hp2
  constructor
  · -- `χ(p) = (d/p) = -1`, so `d^{(p-1)/2} ≡ -1` (Euler's criterion)
    have hJ : jacobiSym d p = -1 := by
      have := hχd p hodd
      rw [hχp] at this
      exact_mod_cast this.symm
    have hL : legendreSym p d = -1 := by rw [jacobiSym.legendreSym.to_jacobiSym]; exact hJ
    show (d : ZMod p) ^ (p / 2) = -1
    rw [← legendreSym.eq_pow, hL]
    simp
  · -- `e = 2` or `-1` is a unit modulo the odd prime `p`
    apply pow_div_two_eq_one_or_neg_one
    show ((e : ℤ) : ZMod p) ≠ 0
    by_cases h : d = 2
    · simp only [e, h, if_true, Int.cast_neg, Int.cast_one]
      exact neg_ne_zero.2 one_ne_zero
    · simp only [e, h, if_false]
      intro h0
      have : (p : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).1 (by exact_mod_cast h0)
      have := Int.le_of_dvd (by norm_num) this
      have := hp.two_le
      omega

/-- The archimedean size of the points is at most `6 N q`. -/
theorem size_le {K : Radicands} {q : ℕ} (hq : 1 ≤ q) (hd : K.d.natAbs ≤ q) (he : K.e.natAbs ≤ 2)
    (N : ℕ) : K.size N ≤ 6 * N * q := by
  unfold Radicands.size
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hd' : |(K.d : ℝ)| ≤ q := by
    have h1 : |K.d| ≤ q := by rw [Int.abs_eq_natAbs]; exact_mod_cast hd
    rw [← Int.cast_abs]
    exact_mod_cast h1
  have he' : |(K.e : ℝ)| ≤ 4 := by
    have h1 : |K.e| ≤ 2 := by rw [Int.abs_eq_natAbs]; exact_mod_cast he
    rw [← Int.cast_abs]
    have : ((|K.e| : ℤ) : ℝ) ≤ 2 := by exact_mod_cast h1
    linarith
  have h1 : 1 + Real.sqrt |(K.d : ℝ)| ≤ 2 * q := by
    have : Real.sqrt |(K.d : ℝ)| ≤ q :=
      Real.sqrt_le_iff.2 ⟨by positivity, hd'.trans (by nlinarith)⟩
    linarith
  have h2 : 1 + Real.sqrt |(K.e : ℝ)| ≤ 3 := by
    have : Real.sqrt |(K.e : ℝ)| ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    linarith
  have hN : (0 : ℝ) ≤ N := by positivity
  calc (N : ℝ) * (1 + Real.sqrt |(K.d : ℝ)|) * (1 + Real.sqrt |(K.e : ℝ)|)
      ≤ N * (2 * q) * 3 := by gcongr
    _ = 6 * N * q := by ring

/-! ### The arithmetic of §6 -/

/-- **The arithmetic of §6.** If the lower bound `S₁ (log U - A (L + 16 g² δ L) - H) - M U log 4`
(Lemma 2 at `U = q^{4g}`, `log U = 4 g L`) is at most the upper bound
`12 g L M + (S₁ + S₂)(log 6 + (3 g + 1) L)` (the squeeze, with `log N = 3 g L`), where
`S₂ ≤ S₁ / 12`, `M U ≤ S₁`, `U ≥ 96 g`, `g ≥ 4 A + 12` and `δ < 1 / (64 A g)`, then
`L < H + 10`. -/
theorem endgame {A g L H δ S₁ S₂ M U : ℝ} (hA : 0 < A) (hg : 4 * A + 12 ≤ g) (hL : 1 ≤ L)
    (hS₁ : 0 < S₁) (hS₂ : S₂ ≤ S₁ / 12) (hMU : M * U ≤ S₁) (hM : 0 ≤ M) (hU : 96 * g ≤ U)
    (hδ : δ < 1 / (64 * A * g))
    (hmain : S₁ * (4 * g * L - A * (L + 16 * g ^ 2 * δ * L) - H) - M * (log 4 * U) ≤
      M * (12 * g * L) + (S₁ + S₂) * (log 6 + (3 * g + 1) * L)) :
    L < H + 10 := by
  have hg0 : 0 < g := by linarith
  have hU0 : 0 < U := by linarith
  have hlog4 : log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hlog6 : log 6 ≤ 5 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)]
  have hlog6' : 0 ≤ log 6 := Real.log_nonneg (by norm_num)
  have hlog4' : 0 ≤ log 4 := Real.log_nonneg (by norm_num)
  -- the right-hand side, in units of `S₁`
  have hM1 : M * (log 4 * U) ≤ S₁ * log 4 := by nlinarith
  have hM2 : M * (12 * g * L) ≤ S₁ * (L / 8) := by
    have hMS : M ≤ S₁ / U := by rw [le_div_iff₀ hU0]; linarith
    have : M * (12 * g * L) ≤ S₁ / U * (12 * g * L) := by
      apply mul_le_mul_of_nonneg_right hMS; positivity
    calc M * (12 * g * L) ≤ S₁ / U * (12 * g * L) := this
      _ = S₁ * L * (12 * g / U) := by field_simp
      _ ≤ S₁ * L * (1 / 8) := by
          have h8 : 12 * g / U ≤ 1 / 8 := by
            rw [div_le_iff₀ hU0]
            linarith
          exact mul_le_mul_of_nonneg_left h8 (by positivity)
      _ = S₁ * (L / 8) := by ring
  have hM3 : (S₁ + S₂) * (log 6 + (3 * g + 1) * L) ≤
      S₁ * (13 / 12 * (log 6 + (3 * g + 1) * L)) := by
    have : 0 ≤ log 6 + (3 * g + 1) * L := by positivity
    nlinarith
  -- divide by `S₁`
  have hdiv : 4 * g * L - A * (L + 16 * g ^ 2 * δ * L) - H ≤
      log 4 + L / 8 + 13 / 12 * (log 6 + (3 * g + 1) * L) := by
    have := hmain.trans' (le_refl _)
    have h' : S₁ * (4 * g * L - A * (L + 16 * g ^ 2 * δ * L) - H) ≤
        S₁ * (log 4 + L / 8 + 13 / 12 * (log 6 + (3 * g + 1) * L)) := by nlinarith
    exact le_of_mul_le_mul_left h' hS₁
  -- `16 A g² δ < g / 4`
  have hδ' : 16 * A * g ^ 2 * δ ≤ g / 4 := by
    have h64 : δ * (64 * A * g) < 1 := by
      rw [lt_div_iff₀ (by positivity)] at hδ
      linarith
    nlinarith
  have hδL : A * (16 * g ^ 2 * δ * L) ≤ g / 4 * L := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hg) (zero_le_one.trans hL)]

/-! ### Theorem 1 -/

/-- `(a / p) - 1 ≤ ⌊a / p⌋`. -/
theorem div_sub_one_le_natDiv (a p : ℕ) (hp : 0 < p) : (a : ℝ) / p - 1 ≤ ((a / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := a) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [sub_le_iff_le_add, div_le_iff₀ hp']
  have : (a : ℝ) < (a / p : ℕ) * p + p := by exact_mod_cast h
  linarith

/-- **Theorem 1 for large conductors**, by the determinant method. -/
theorem exists_le_mul_log_of_large :
    ∃ c : ℝ, 0 < c ∧ ∃ Q₀ : ℕ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), Q₀ ≤ q →
      χ.IsPrimitive → χ ≠ 1 → χ.IsQuadratic → ∀ β : ℝ, 0 < β → χ.LFunction β = 0 →
        c ≤ (1 - β) * log q := by
  obtain ⟨A, hA, hbias⟩ := exists_log_sub_le_sum_inert
  -- the parameters: `H = h³` with `h = 450`, and `g = 4 ⌈A⌉ + 12`
  set h : ℕ := 450 with h_def
  set g : ℕ := 4 * ⌈A⌉₊ + 12 with g_def
  have hgA : 4 * A + 12 ≤ g := by
    simp only [g_def]
    push_cast
    linarith [Nat.le_ceil A]
  have hg1 : 1 ≤ g := by omega
  set Q₀ : ℕ := max (96 * g + 450) ⌈exp ((h ^ 3 : ℕ) + 10)⌉₊
  refine ⟨1 / (64 * A * g), by positivity, Q₀, fun q _ χ hQ hχ h1 hquad β hβ hzero ↦ ?_⟩
  by_contra hδ
  push Not at hδ
  have hq1 : 96 * g + 450 ≤ q := (le_max_left _ _).trans hQ
  have hqlog : ((h ^ 3 : ℕ) : ℝ) + 10 ≤ log q := by
    have h1' : exp (((h ^ 3 : ℕ) : ℝ) + 10) ≤ q :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hQ)
    rw [← log_exp (((h ^ 3 : ℕ) : ℝ) + 10)]
    exact log_le_log (exp_pos _) h1'
  set L := log q with hL_def
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hL1 : 1 ≤ L := by
    have : (1 : ℝ) ≤ ((h ^ 3 : ℕ) : ℝ) + 10 := by push_cast; norm_num
    linarith
  -- the field and the determinant at `u = q^g`
  obtain ⟨K, hK, hdq, he2, hfrob⟩ := exists_radicands hχ hquad h1
  set u : ℕ := q ^ g
  have hqu : q ≤ u := Nat.le_self_pow (by omega) q
  have hhu : h ≤ u := by omega
  have hh : 1 ≤ h := by norm_num
  have hu14 : 14 ≤ u := by omega
  -- the inert primes `H < p ≤ U`
  set U : ℕ := u ^ 4
  set Ps := (Nat.primesLE ⌊((U : ℕ) : ℝ)⌋₊).filter fun p : ℕ ↦ h ^ 3 < p ∧ χ (p : ZMod q) = -1
  have hPs : ∀ p ∈ Ps, p.Prime ∧ p ≠ 2 ∧ h ^ 3 < p ∧
      (K.d : ZMod p) ^ (p / 2) = -1 ∧ ((K.e : ZMod p) ^ (p / 2) = 1 ∨
        (K.e : ZMod p) ^ (p / 2) = -1) := by
    intro p hp
    obtain ⟨hpL, hpH, hχp⟩ := mem_filter.1 hp
    have hprime := (Nat.mem_primesLE.1 hpL).2
    have hp2 : p ≠ 2 := by
      intro h2
      rw [h2] at hpH
      norm_num [h_def] at hpH
    exact ⟨hprime, hp2, hpH, hfrob p hprime hp2 hχp⟩
  -- the squeeze
  have hsq := Radicands.sum_le_log_factorial_add hK hh hhu Ps hPs
  set S₁ : ℝ := ((K.S₁ u h : ℕ) : ℝ)
  set S₂ : ℝ := ((K.S₂ u h : ℕ) : ℝ)
  set M : ℝ := ((u ^ 12 : ℕ) : ℝ)
  -- Lemma 6 at `h = 450`: `S₁ ≥ M U`, `S₂ ≤ S₁ / 12`
  have hS₁ := Radicands.S₁_ge hK hh hhu hu14
  have hS₂ := Radicands.S₂_le hK hh hhu
  have hu0 : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  have hMU : M * U ≤ S₁ := by
    refine le_trans ?_ hS₁
    simp only [M, U, Nat.cast_pow, h_def]
    have : (0 : ℝ) ≤ (u : ℝ) ^ 12 * (u : ℝ) ^ 4 := by positivity
    nlinarith
  have hS₁pos : 0 < S₁ := lt_of_lt_of_le (by simp only [M, U]; positivity) hMU
  have hS₂' : S₂ ≤ S₁ / 12 := by
    refine hS₂.trans ?_
    have : (96 * (u : ℝ) ^ 12 * u ^ 4 / h) ≤
        (u ^ 12 * h ^ 2 * u ^ 4 : ℝ) / (8 * 97 ^ 2) / 12 := by
      simp only [h_def]
      have : (0 : ℝ) ≤ (u : ℝ) ^ 12 * u ^ 4 := by positivity
      rw [div_le_iff₀ (by norm_num)]
      nlinarith
    linarith
  -- logarithms: `log U = 4 g L`, `log M = 12 g L`, `log X ≤ log 6 + (3 g + 1) L`
  have hlogU : log ((U : ℕ) : ℝ) = 4 * g * L := by
    simp only [U, u, Nat.cast_pow, log_pow]
    push_cast
    ring
  have hlogM : log M = 12 * g * L := by
    simp only [M, u, Nat.cast_pow, log_pow]
    push_cast
    ring
  have hX := size_le (K := K) (by omega) hdq he2 (u ^ 3)
  have hXpos : 0 < K.size (u ^ 3) := lt_of_lt_of_le one_pos
    (K.one_le_size (Nat.one_le_pow _ _ (by omega)))
  have hlogX : log (K.size (u ^ 3)) ≤ log 6 + (3 * g + 1) * L := by
    have h6 : (0 : ℝ) < 6 * ((u ^ 3 : ℕ) : ℝ) * q := by positivity
    calc log (K.size (u ^ 3)) ≤ log (6 * ((u ^ 3 : ℕ) : ℝ) * q) := log_le_log hXpos hX
      _ = log 6 + (3 * g + 1) * L := by
          rw [log_mul (by positivity) hq0.ne', log_mul (by norm_num) (by positivity)]
          simp only [u, Nat.cast_pow, log_pow]
          push_cast
          ring
  have hlogfact : log ((u ^ 12).factorial : ℝ) ≤ M * (12 * g * L) := by
    rw [← hlogM]
    have hfac : ((u ^ 12).factorial : ℝ) ≤ M ^ (u ^ 12) := by
      simp only [M]
      exact_mod_cast Nat.factorial_le_pow _
    calc log ((u ^ 12).factorial : ℝ) ≤ log (M ^ (u ^ 12)) :=
          log_le_log (by positivity) hfac
      _ = M * log M := by rw [log_pow]
  -- the lower bound: `E_p ≥ S₁ / p - M` and Lemma 2
  have hEp (p : ℕ) (hp : p ∈ Ps) :
      S₁ / p - M ≤ ((∑ k ∈ K.kept u h, exponent k 0 / p : ℕ) : ℝ) := by
    have hp0 : 0 < p := (hPs p hp).1.pos
    push_cast
    have hcard : ((K.kept u h).card : ℝ) = M := by
      simp only [M]
      exact_mod_cast Radicands.card_kept hK hh hhu
    calc S₁ / p - M = ∑ k ∈ K.kept u h, ((exponent k 0 : ℝ) / p - 1) := by
          rw [sum_sub_distrib, ← sum_div, sum_const, nsmul_eq_mul, mul_one, hcard]
          simp [S₁, Radicands.S₁]
      _ ≤ _ := sum_le_sum fun k _ ↦ div_sub_one_le_natDiv _ _ hp0
  have hlower : S₁ * ∑ p ∈ Ps, log p / p - M * ∑ p ∈ Ps, log p ≤
      ∑ p ∈ Ps, ((∑ k ∈ K.kept u h, exponent k 0 / p : ℕ) : ℝ) * log p := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun p hp ↦ ?_
    have hlogp : 0 ≤ log p := log_natCast_nonneg p
    have := mul_le_mul_of_nonneg_right (hEp p hp) hlogp
    calc S₁ * (log p / p) - M * log p = (S₁ / p - M) * log p := by ring
      _ ≤ _ := this
  -- Chebyshev: `∑_{p ≤ U} log p ≤ U log 4`
  have hcheb : ∑ p ∈ Ps, log p ≤ log 4 * U := by
    refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x (by positivity))
    unfold Chebyshev.theta
    refine sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun p _ _ ↦ log_natCast_nonneg p
    obtain ⟨hpL, -⟩ := mem_filter.1 hp
    obtain ⟨hpU, hprime⟩ := Nat.mem_primesLE.1 hpL
    exact mem_filter.2 ⟨mem_Ioc.2 ⟨hprime.pos, hpU⟩, hprime⟩
  -- Lemma 2 at `X = U`
  have hUe : exp 1 ≤ ((U : ℕ) : ℝ) := by
    have : (3 : ℝ) ≤ U := by
      simp only [U]
      have : 3 ≤ u ^ 4 := le_trans (by omega) (Nat.le_self_pow (by norm_num) u)
      exact_mod_cast this
    linarith [exp_one_lt_d9]
  have hbias' := hbias q χ hχ h1 hquad β hβ hzero (h ^ 3) U hUe
  rw [hlogU] at hbias'
  -- assemble
  have hmain : S₁ * (4 * g * L - A * (L + 16 * g ^ 2 * ((1 - β) * L) * L) - ((h ^ 3 : ℕ) : ℝ)) -
      M * (log 4 * U) ≤ M * (12 * g * L) + (S₁ + S₂) * (log 6 + (3 * g + 1) * L) := by
    have h1' : S₁ * (4 * g * L - A * (L + (1 - β) * (4 * g * L) ^ 2) - ((h ^ 3 : ℕ) : ℝ)) ≤
        S₁ * ∑ p ∈ Ps, log p / p := mul_le_mul_of_nonneg_left hbias' hS₁pos.le
    have h2' : M * ∑ p ∈ Ps, log p ≤ M * (log 4 * U) :=
      mul_le_mul_of_nonneg_left hcheb (by positivity)
    have h3' : (S₁ + S₂) * log (K.size (u ^ 3)) ≤ (S₁ + S₂) * (log 6 + (3 * g + 1) * L) :=
      mul_le_mul_of_nonneg_left hlogX (by positivity)
    have hring : (1 - β) * (4 * g * L) ^ 2 = 16 * g ^ 2 * ((1 - β) * L) * L := by ring
    rw [hring] at h1'
    calc _ ≤ S₁ * ∑ p ∈ Ps, log p / p - M * ∑ p ∈ Ps, log p := by linarith
      _ ≤ _ := hlower
      _ ≤ _ := hsq
      _ ≤ _ := by linarith
  have := endgame hA hgA hL1 hS₁pos hS₂' hMU (by positivity) (by
      have : (96 * g : ℝ) ≤ U := by
        have : 96 * g ≤ U := le_trans (by omega) (Nat.le_self_pow (by norm_num) u)
        exact_mod_cast this
      exact this) hδ hmain
  linarith

/-- **Theorem 1 for bounded conductors.** For each `Q₀` there is `c > 0` such that every real zero
`β > 0` of every nonprincipal `L(s, χ)` of level `q < Q₀` has `(1 - β) log q ≥ c`. -/
theorem exists_le_mul_log_of_small (Q₀ : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), q < Q₀ → χ ≠ 1 →
      ∀ β : ℝ, 0 < β → χ.LFunction β = 0 → c ≤ (1 - β) * log q := by
  classical
  -- one character: `L(1, χ) ≠ 0` and continuity keep the zeros away from `1`
  have hone (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (h1 : χ ≠ 1) :
      ∃ ε : ℝ, 0 < ε ∧ ∀ β : ℝ, 0 < β → χ.LFunction β = 0 → ε ≤ (1 - β) * log q := by
    have hcont := (DirichletCharacter.differentiable_LFunction h1).continuous.continuousAt
      (x := 1)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
      (hcont.eventually_ne (DirichletCharacter.LFunction_apply_one_ne_zero h1))
    refine ⟨ε, hε, fun β hβ hzero ↦ ?_⟩
    have hβ1 : β < 1 := by
      simpa using χ.re_lt_one_of_LFunction_eq_zero (.inr h1) hzero
    have hlog : 1 < log q := DirichletCharacter.one_lt_log_level_of_ne_one h1
    have hfar : ε ≤ 1 - β := by
      by_contra hclose
      push Not at hclose
      refine hball ?_ hzero
      rw [Complex.dist_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    nlinarith
  -- one level: finitely many characters
  have hlevel (q : ℕ) [NeZero q] : ∃ ε : ℝ, 0 < ε ∧ ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ β : ℝ, 0 < β → χ.LFunction β = 0 → ε ≤ (1 - β) * log q := by
    let := Fintype.ofFinite (DirichletCharacter ℂ q)
    choose ε hε hεχ using fun χ : {χ : DirichletCharacter ℂ q // χ ≠ 1} ↦ hone q χ.1 χ.2
    by_cases hne : Nonempty {χ : DirichletCharacter ℂ q // χ ≠ 1}
    · refine ⟨univ.inf' univ_nonempty ε, (lt_inf'_iff _).2 fun χ _ ↦ hε χ,
        fun χ h1 β hβ hzero ↦ ?_⟩
      exact (inf'_le _ (mem_univ ⟨χ, h1⟩)).trans (hεχ ⟨χ, h1⟩ β hβ hzero)
    · exact ⟨1, one_pos, fun χ h1 ↦ absurd ⟨⟨χ, h1⟩⟩ hne⟩
  -- all levels below `Q₀`
  choose ε hε hεq using fun q : {q : ℕ // q ≠ 0} ↦
    have : NeZero q.1 := ⟨q.2⟩
    hlevel q.1
  let S : Finset {q : ℕ // q ≠ 0} := (range Q₀).subtype (· ≠ 0)
  by_cases hS : S.Nonempty
  · refine ⟨S.inf' hS ε, (lt_inf'_iff _).2 fun q _ ↦ hε q, fun q _ χ hq h1 β hβ hzero ↦ ?_⟩
    have hq0 : q ≠ 0 := NeZero.ne q
    have hmem : (⟨q, hq0⟩ : {q : ℕ // q ≠ 0}) ∈ S := by simp [S, hq, hq0]
    exact (inf'_le _ hmem).trans (hεq ⟨q, hq0⟩ χ h1 β hβ hzero)
  · refine ⟨1, one_pos, fun q _ χ hq h1 β hβ hzero ↦ absurd ⟨⟨q, NeZero.ne q⟩, ?_⟩ hS⟩
    simp [S, hq, NeZero.ne q]

/-- **Theorem 1** (uniform exclusion of Landau–Siegel zeros). There is an absolute constant
`c > 0` such that every real zero `β > 0` of every primitive nonprincipal quadratic Dirichlet
`L`-function of conductor `q` satisfies `c ≤ (1 - β) log q`. -/
theorem uniform_exclusion :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      χ ≠ 1 → χ.IsQuadratic → ∀ β : ℝ, 0 < β → χ.LFunction β = 0 → c ≤ (1 - β) * log q := by
  obtain ⟨c₁, hc₁, Q₀, hlarge⟩ := exists_le_mul_log_of_large
  obtain ⟨c₂, hc₂, hsmall⟩ := exists_le_mul_log_of_small Q₀
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun q _ χ hχ h1 hq β hβ hzero ↦ ?_⟩
  rcases le_or_gt Q₀ q with hQ | hQ
  · exact (min_le_left _ _).trans (hlarge q χ hQ hχ h1 hq β hβ hzero)
  · exact (min_le_right _ _).trans (hsmall q χ hQ h1 β hβ hzero)

end SiegelZeros
