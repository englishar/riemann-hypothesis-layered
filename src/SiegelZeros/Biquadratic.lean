import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.NumberTheory.Height.FamilyOverPairs.Basic
import Comparison.Lib.General.NumberTheory.FrobeniusSquareRoot

/-!
# The biquadratic ring `ℤ[√d, √e]` inside `ℂ`

The algebraic half of the paper (§§4–5) works in `K = ℚ(√d, √2)`, with `σ` changing the sign of
`√d` and `τ` that of `√2`. We do not build `K` as a type. We fix complex square roots `a` of `d`
and `b` of `e`, work in the subring `R = ℤ[a, b]` of `ℂ`, and write the three conjugates of
`θ_n = n₀ + n₁ a + n₂ b + n₃ a b` that the rows use (`θ`, `σ θ` and `σ τ θ`) as explicit
expressions.

Taking `e` as a parameter (the paper has `e = 2`) lets us use `e = -1` when `d = 2`, so we need not
exclude the field `ℚ(√2)`.

## Main definitions

* `SiegelZeros.Radicands`: integers `d, e` with chosen complex square roots `a, b`.
* `SiegelZeros.Radicands.ring`: the ring `ℤ[a, b] ⊆ ℂ`.
* `SiegelZeros.Radicands.θ`, `θσ`, `θστ`: the conjugates `θ_n`, `σ(θ_n)`, `στ(θ_n)`.
* `SiegelZeros.Radicands.A`: the linear map `ℂ⁴ → ℂ³` of (4.1), `A n = (θ_n, σθ_n, στθ_n)`.
* `SiegelZeros.Radicands.Independent`: `1, a, b, ab` are linearly independent over `ℤ`.

## Main results

* `SiegelZeros.Radicands.independent_of_not_isSquare`: if `d`, `e` and `de` are not squares in
  `ℚ`, then `1, a, b, ab` are independent.
* `SiegelZeros.Radicands.surjective_A`, `SiegelZeros.Radicands.eq_zero_of_A_eq_zero`: the
  hypotheses of the interpolation lemma for `A`.
* `SiegelZeros.Radicands.θ_pow_sub_mem`: **Frobenius is conjugation at inert primes**, (5.2):
  if `d` is not a square modulo the odd prime `p`, then `θ^p ≡ σθ` or `θ^p ≡ στθ` modulo `pR`.
* `SiegelZeros.Radicands.norm_map_θ_le` and its companions: every automorphism of `ℂ` moves
  `θ_n` to a number of size at most `N (1 + √|d|) (1 + √|e|)`.
* `SiegelZeros.Radicands.ring_le_integers`: `R` is integral at every prime.
-/

namespace SiegelZeros

open TauCeti

/-- Two integers `d` and `e` with chosen complex square roots `a` and `b`. -/
structure Radicands where
  /-- The radicand of the quadratic field of the character. -/
  d : ℤ
  /-- The auxiliary radicand (`2` in the paper). -/
  e : ℤ
  /-- A square root of `d`. -/
  a : ℂ
  /-- A square root of `e`. -/
  b : ℂ
  sq_a : a ^ 2 = d
  sq_b : b ^ 2 = e

/-- If `c² = D` for an integer `D` that is not a square in `ℚ`, then `1` and `c` are linearly
independent over `ℚ`. -/
theorem eq_zero_of_add_mul_sqrt_eq_zero {c : ℂ} {D : ℤ} (hc : c ^ 2 = D) (hD : ¬IsSquare (D : ℚ))
    {s t : ℚ} (h : (s : ℂ) + t * c = 0) : s = 0 ∧ t = 0 := by
  by_cases ht : t = 0
  · subst ht
    simpa using h
  · exfalso
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    have hc' : c = ((-s / t : ℚ) : ℂ) := by
      push_cast
      field_simp
      linear_combination h
    apply hD
    refine ⟨-s / t, ?_⟩
    have : ((D : ℚ) : ℂ) = ((-s / t * (-s / t) : ℚ) : ℂ) := by
      rw [Rat.cast_mul, ← hc', ← pow_two, hc]
      simp
    exact_mod_cast this

namespace Radicands

variable (K : Radicands)

/-- The ring `ℤ[a, b] ⊆ ℂ`. -/
def ring : Subring ℂ := Subring.closure {K.a, K.b}

theorem a_mem_ring : K.a ∈ K.ring := Subring.subset_closure (by simp)

theorem b_mem_ring : K.b ∈ K.ring := Subring.subset_closure (by simp)

/-- `θ_n = n₀ + n₁ a + n₂ b + n₃ a b`. -/
def θ (n : Fin 4 → ℤ) : ℂ := n 0 + n 1 * K.a + n 2 * K.b + n 3 * (K.a * K.b)

/-- `σ(θ_n) = n₀ - n₁ a + n₂ b - n₃ a b`: the sign of `a` changed. -/
def θσ (n : Fin 4 → ℤ) : ℂ := n 0 - n 1 * K.a + n 2 * K.b - n 3 * (K.a * K.b)

/-- `στ(θ_n) = n₀ - n₁ a - n₂ b + n₃ a b`: the signs of `a` and `b` changed. -/
def θστ (n : Fin 4 → ℤ) : ℂ := n 0 - n 1 * K.a - n 2 * K.b + n 3 * (K.a * K.b)

/-- The matrix of (4.1). -/
def matA : Matrix (Fin 3) (Fin 4) ℂ :=
  !![1, K.a, K.b, K.a * K.b; 1, -K.a, K.b, -(K.a * K.b); 1, -K.a, -K.b, K.a * K.b]

/-- The linear map `A : ℂ⁴ → ℂ³` of (4.1). -/
def A : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) := K.matA.mulVecLin

theorem A_apply (v : Fin 4 → ℂ) :
    K.A v = ![v 0 + K.a * v 1 + K.b * v 2 + K.a * K.b * v 3,
      v 0 - K.a * v 1 + K.b * v 2 - K.a * K.b * v 3,
      v 0 - K.a * v 1 - K.b * v 2 + K.a * K.b * v 3] := by
  ext j
  fin_cases j <;>
    simp [A, matA, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- `A n = (θ_n, σθ_n, στθ_n)`. -/
theorem A_intCast (n : Fin 4 → ℤ) :
    K.A (fun i ↦ (n i : ℂ)) = ![K.θ n, K.θσ n, K.θστ n] := by
  rw [A_apply]
  ext j
  fin_cases j <;> simp [θ, θσ, θστ] <;> ring

/-- `1, a, b, ab` are linearly independent over `ℤ`. -/
def Independent : Prop :=
  ∀ x : Fin 4 → ℤ, (x 0 : ℂ) + x 1 * K.a + x 2 * K.b + x 3 * (K.a * K.b) = 0 → x = 0

/-- If `d`, `e` and `de` are not squares in `ℚ`, then `1, a, b, ab` are linearly independent.

Write the relation as `α + β b = 0` with `α, β ∈ ℤ[a]`. If `β ≠ 0`, then `b = -α / β = r + s a`
for rationals `r, s`, and `e = b² = r² + s² d + 2 r s a` forces `r s = 0`, so `e` or `de` is a
square. So `β = 0`, and then `α = 0`. -/
theorem independent_of_not_isSquare (hd : ¬IsSquare (K.d : ℚ)) (he : ¬IsSquare (K.e : ℚ))
    (hde : ¬IsSquare ((K.d * K.e : ℤ) : ℚ)) : K.Independent := by
  intro x hx
  -- the "norm" of `β = x₂ + x₃ a` from `ℚ(a)`
  set Nβ : ℤ := x 2 ^ 2 - x 3 ^ 2 * K.d with hNβ
  have hβ : x 2 = 0 ∧ x 3 = 0 := by
    by_contra hβ
    have hN : Nβ ≠ 0 := by
      intro h0
      by_cases h3 : x 3 = 0
      · apply hβ
        refine ⟨?_, h3⟩
        simpa [hNβ, h3] using h0
      · apply hd
        refine ⟨(x 2 : ℚ) / x 3, ?_⟩
        have h3' : (x 3 : ℚ) ≠ 0 := by exact_mod_cast h3
        have : ((x 2 ^ 2 - x 3 ^ 2 * K.d : ℤ) : ℚ) = 0 := by exact_mod_cast h0
        push_cast at this
        field_simp
        linear_combination -this
    have hN' : ((Nβ : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hN
    -- `b = -(r + s a)` with `r = (x₀ x₂ - x₁ x₃ d) / Nβ`, `s = (x₁ x₂ - x₀ x₃) / Nβ`
    set r : ℚ := ((x 0 * x 2 - x 1 * x 3 * K.d : ℤ) : ℚ) / Nβ
    set s : ℚ := ((x 1 * x 2 - x 0 * x 3 : ℤ) : ℚ) / Nβ
    -- `Nβ b = -(R₀ + S₀ a)`: multiply the relation by `x₂ - x₃ a`
    have key : ((Nβ : ℤ) : ℂ) * K.b =
        -(((x 0 * x 2 - x 1 * x 3 * K.d : ℤ) : ℂ) + ((x 1 * x 2 - x 0 * x 3 : ℤ) : ℂ) * K.a) := by
      rw [hNβ]
      push_cast
      linear_combination ((x 2 : ℂ) - x 3 * K.a) * hx + ((x 1 : ℂ) * x 3 + x 3 ^ 2 * K.b) * K.sq_a
    have hb : K.b = -((r : ℂ) + s * K.a) := by
      apply mul_left_cancel₀ hN'
      rw [key]
      simp only [r, s]
      push_cast
      field_simp
    -- `e = b² = (r² + s² d) + 2 r s a`
    have hrel : (((r ^ 2 + s ^ 2 * K.d - K.e : ℚ)) : ℂ) + ((2 * r * s : ℚ) : ℂ) * K.a = 0 := by
      push_cast
      linear_combination ((r : ℂ) + s * K.a - K.b) * hb + K.sq_b - (s : ℂ) ^ 2 * K.sq_a
    obtain ⟨h1, h2⟩ := eq_zero_of_add_mul_sqrt_eq_zero K.sq_a hd hrel
    have hrs : r = 0 ∨ s = 0 := mul_eq_zero.1 (by linear_combination h2 / 2)
    rcases hrs with hr | hs
    · apply hde
      refine ⟨s * K.d, ?_⟩
      rw [hr] at h1
      push_cast
      linear_combination (-(K.d : ℚ)) * h1
    · apply he
      refine ⟨r, ?_⟩
      rw [hs] at h1
      linear_combination -h1
  obtain ⟨h2, h3⟩ := hβ
  have hα : ((x 0 : ℚ) : ℂ) + ((x 1 : ℚ) : ℂ) * K.a = 0 := by
    simpa [h2, h3] using hx
  obtain ⟨h0, h1⟩ := eq_zero_of_add_mul_sqrt_eq_zero K.sq_a hd hα
  ext i
  fin_cases i <;> simp_all

variable {K}

theorem a_ne_zero (hK : K.Independent) : K.a ≠ 0 := by
  intro h
  have := hK ![0, 1, 0, 0] (by simp [h])
  simpa using congrFun this 1

theorem b_ne_zero (hK : K.Independent) : K.b ≠ 0 := by
  intro h
  have := hK ![0, 0, 1, 0] (by simp [h])
  simpa using congrFun this 2

/-- `A` is surjective. -/
theorem surjective_A (hK : K.Independent) : Function.Surjective K.A := by
  intro z
  have ha := a_ne_zero hK
  have hb := b_ne_zero hK
  refine ⟨![(z 0 + z 2) / 2, (z 0 - z 1) / (2 * K.a), (z 1 - z 2) / (2 * K.b), 0], ?_⟩
  rw [A_apply]
  ext j
  fin_cases j <;> simp <;> field_simp <;> ring

/-- The kernel of `A` is spanned by `(ab, b, -a, -1)`, whose coordinates are independent over `ℚ`:
so `A v = 0` and `r · v = 0` for a nonzero integer vector `r` force `v = 0`. -/
theorem eq_zero_of_A_eq_zero (hK : K.Independent) {r : Fin 4 → ℤ} (hr : r ≠ 0) {v : Fin 4 → ℂ}
    (hv : K.A v = 0) (hrv : ∑ i, (r i : ℂ) * v i = 0) : v = 0 := by
  have ha := a_ne_zero hK
  have hb := b_ne_zero hK
  rw [A_apply] at hv
  have e0 := congrFun hv 0
  have e1 := congrFun hv 1
  have e2 := congrFun hv 2
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply] at e0 e1 e2
  -- `v = -v₃ (ab, b, -a, -1)`
  have h1 : v 1 = -K.b * v 3 := by
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero ha)
    linear_combination e0 - e1
  have h2 : v 2 = K.a * v 3 := by
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hb)
    linear_combination e1 - e2
  have h0 : v 0 = -(K.a * K.b) * v 3 := by
    linear_combination e0 - K.a * h1 - K.b * h2
  have h3 : v 3 = 0 := by
    by_contra h3
    apply hr
    have hrel : (((r 3 : ℤ) : ℂ) + (r 2 : ℤ) * K.a + ((-r 1 : ℤ) : ℂ) * K.b +
        ((-r 0 : ℤ) : ℂ) * (K.a * K.b)) * v 3 = 0 := by
      rw [Fin.sum_univ_four, h0, h1, h2] at hrv
      push_cast
      linear_combination hrv
    have := hK ![r 3, r 2, -r 1, -r 0] (by simpa using (mul_eq_zero.1 hrel).resolve_right h3)
    ext i
    fin_cases i
    · simpa using congrFun this 3
    · simpa using congrFun this 2
    · simpa using congrFun this 1
    · simpa using congrFun this 0
  ext i
  fin_cases i <;> simp [h0, h1, h2, h3]

variable (K)

theorem intCast_mul_mem {x : ℂ} (hx : x ∈ K.ring) (m : ℤ) : (m : ℂ) * x ∈ K.ring :=
  K.ring.mul_mem (intCast_mem _ m) hx

theorem θ_mem_ring (n : Fin 4 → ℤ) : K.θ n ∈ K.ring :=
  add_mem (add_mem (add_mem (intCast_mem _ _) (K.intCast_mul_mem K.a_mem_ring _))
    (K.intCast_mul_mem K.b_mem_ring _)) (K.intCast_mul_mem (mul_mem K.a_mem_ring K.b_mem_ring) _)

theorem θσ_mem_ring (n : Fin 4 → ℤ) : K.θσ n ∈ K.ring :=
  sub_mem (add_mem (sub_mem (intCast_mem _ _) (K.intCast_mul_mem K.a_mem_ring _))
    (K.intCast_mul_mem K.b_mem_ring _)) (K.intCast_mul_mem (mul_mem K.a_mem_ring K.b_mem_ring) _)

theorem θστ_mem_ring (n : Fin 4 → ℤ) : K.θστ n ∈ K.ring :=
  add_mem (sub_mem (sub_mem (intCast_mem _ _) (K.intCast_mul_mem K.a_mem_ring _))
    (K.intCast_mul_mem K.b_mem_ring _)) (K.intCast_mul_mem (mul_mem K.a_mem_ring K.b_mem_ring) _)

section Frobenius

variable (p : ℕ) [hp : Fact p.Prime]

/-- `R / pR`. -/
abbrev Quot := K.ring ⧸ Ideal.span {(p : K.ring)}

variable {K p}

omit hp in
theorem natCast_eq_zero : (p : K.Quot p) = 0 :=
  (Ideal.Quotient.eq_zero_iff_mem).2 (Ideal.subset_span rfl)

/-- In `R / pR`, the `p`-th power is additive. -/
theorem add_pow_quot (x y : K.Quot p) : (x + y) ^ p = x ^ p + y ^ p := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out x y
  rw [hr, natCast_eq_zero]
  ring

/-- In `R / pR`, integers are fixed by the `p`-th power (Fermat). -/
theorem intCast_pow_quot (m : ℤ) : (m : K.Quot p) ^ p = m := by
  have h : ((m ^ p - m : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [ZMod.pow_card, sub_self]
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h
  have : ((m ^ p - m : ℤ) : K.Quot p) = 0 := by
    rw [hc]
    push_cast
    rw [natCast_eq_zero, zero_mul]
  push_cast at this
  exact sub_eq_zero.1 this

end Frobenius

/-- **Frobenius is conjugation at inert primes**, (5.2). Let `p` be an odd prime with
`d^{(p-1)/2} ≡ -1` and `e^{(p-1)/2} ≡ ε = ±1` modulo `p`. Then `θ^p ≡ σθ` (if `ε = 1`) or
`θ^p ≡ στθ` (if `ε = -1`) modulo `pR`. -/
theorem θ_pow_sub_mem (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hd : (K.d : ZMod p) ^ (p / 2) = -1)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (he : (K.e : ZMod p) ^ (p / 2) = ε) (n : Fin 4 → ℤ) :
    ∃ r ∈ K.ring, K.θ n ^ p - (if ε = 1 then K.θσ n else K.θστ n) = p * r := by
  -- work in `R / pR`
  let aR : K.ring := ⟨K.a, K.a_mem_ring⟩
  let bR : K.ring := ⟨K.b, K.b_mem_ring⟩
  let π := Ideal.Quotient.mk (Ideal.span {(p : K.ring)})
  have hda : (aR ^ 2 : K.ring) = K.d := Subtype.ext (by simpa using K.sq_a)
  have hdb : (bR ^ 2 : K.ring) = K.e := Subtype.ext (by simpa using K.sq_b)
  -- Frobenius multiplies `a` by `-1` and `b` by `ε` (`New.pow_prime_eq_mul_of_sq_eq`)
  have hap : π aR ^ p = -π aR := by
    rw [New.pow_prime_eq_mul_of_sq_eq hp2 natCast_eq_zero (D := K.d) (c := -1)
      (by rw [← map_pow, hda, map_intCast]) (by simpa using hd)]
    push_cast
    ring
  have hbp : π bR ^ p = ε * π bR :=
    New.pow_prime_eq_mul_of_sq_eq hp2 natCast_eq_zero (by rw [← map_pow, hdb, map_intCast]) he
  set θR : K.ring := n 0 + n 1 * aR + n 2 * bR + n 3 * (aR * bR)
  set gR : K.ring := if ε = 1 then n 0 - n 1 * aR + n 2 * bR - n 3 * (aR * bR)
    else n 0 - n 1 * aR - n 2 * bR + n 3 * (aR * bR)
  have hθ : (θR : ℂ) = K.θ n := by simp [θR, θ, aR, bR]
  have hg : (gR : ℂ) = if ε = 1 then K.θσ n else K.θστ n := by
    simp only [gR]
    split_ifs <;> simp [θσ, θστ, aR, bR]
  have hfrob : π θR ^ p = π gR := by
    simp only [θR, gR, map_add, map_mul, map_intCast, add_pow_quot, mul_pow, intCast_pow_quot,
      hap, hbp]
    rcases hε with rfl | rfl
    · simp only [↓reduceIte, map_add, map_sub, map_mul, map_intCast, Int.cast_one]
      ring
    · simp only [show ((-1 : ℤ) = 1) = False by decide, ↓reduceIte, map_add, map_sub, map_mul,
        map_intCast]
      push_cast
      ring
  rw [← map_pow, Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hfrob
  obtain ⟨r, hr⟩ := hfrob
  refine ⟨r, r.2, ?_⟩
  have hr' := congrArg (fun x : K.ring ↦ (x : ℂ)) hr
  push_cast at hr'
  rw [← hθ, ← hg]
  linear_combination -hr'

/-- The common archimedean size `N (1 + √|d|) (1 + √|e|)` of the conjugates of `θ_n` for
`n ∈ {0, …, N - 1}⁴`. -/
noncomputable def size (N : ℕ) : ℝ :=
  N * (1 + Real.sqrt |(K.d : ℝ)|) * (1 + Real.sqrt |(K.e : ℝ)|)

theorem one_le_size {N : ℕ} (hN : 1 ≤ N) : 1 ≤ K.size N := by
  unfold size
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : (1 : ℝ) ≤ 1 + Real.sqrt |(K.d : ℝ)| := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have h3 : (1 : ℝ) ≤ 1 + Real.sqrt |(K.e : ℝ)| := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  calc (1 : ℝ) = 1 * 1 * 1 := by ring
    _ ≤ _ := by gcongr

/-- An automorphism of `ℂ` moves a square root of the integer `D` to a number of size `√|D|`. -/
theorem norm_map_sqrt {c : ℂ} {D : ℤ} (hc : c ^ 2 = D) (σ : ℂ ≃+* ℂ) :
    ‖σ c‖ = Real.sqrt |(D : ℝ)| := by
  have h : ‖σ c‖ ^ 2 = |(D : ℝ)| := by
    rw [← norm_pow, ← map_pow, hc, map_intCast, Complex.norm_intCast]
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

/-- The size of `n₀ ± n₁ σa ± n₂ σb ± n₃ σa σb` for `0 ≤ nᵢ < N`. -/
theorem norm_signed_le {N : ℕ} {n : Fin 4 → ℤ} (hn : ∀ i, 0 ≤ n i ∧ n i < N) {x y : ℂ}
    {X Y : ℝ} (hx : ‖x‖ = X) (hy : ‖y‖ = Y) (s₁ s₂ s₃ : ℂ) (h₁ : ‖s₁‖ = 1) (h₂ : ‖s₂‖ = 1)
    (h₃ : ‖s₃‖ = 1) :
    ‖(n 0 : ℂ) + s₁ * n 1 * x + s₂ * n 2 * y + s₃ * n 3 * (x * y)‖ ≤ N * (1 + X) * (1 + Y) := by
  have hX : 0 ≤ X := hx ▸ norm_nonneg _
  have hY : 0 ≤ Y := hy ▸ norm_nonneg _
  have hni (i : Fin 4) : ‖((n i : ℤ) : ℂ)‖ ≤ N := by
    rw [Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast (hn i).1)]
    exact_mod_cast (hn i).2.le
  calc _ ≤ ‖(n 0 : ℂ)‖ + ‖s₁ * n 1 * x‖ + ‖s₂ * n 2 * y‖ + ‖s₃ * n 3 * (x * y)‖ :=
        norm_add₄_le
    _ = ‖(n 0 : ℂ)‖ + ‖(n 1 : ℂ)‖ * X + ‖(n 2 : ℂ)‖ * Y + ‖(n 3 : ℂ)‖ * (X * Y) := by
        simp [h₁, h₂, h₃, hx, hy]
    _ ≤ N + N * X + N * Y + N * (X * Y) := by
        gcongr <;> exact hni _
    _ = N * (1 + X) * (1 + Y) := by ring

/-- Every automorphism of `ℂ` moves `θ_n` to a number of size at most `K.size N`. -/
theorem norm_map_θ_le (σ : ℂ ≃+* ℂ) {N : ℕ} {n : Fin 4 → ℤ} (hn : ∀ i, 0 ≤ n i ∧ n i < N) :
    ‖σ (K.θ n)‖ ≤ K.size N := by
  rw [size]
  have h := norm_signed_le hn (norm_map_sqrt K.sq_a σ) (norm_map_sqrt K.sq_b σ) 1 1 1
    (by simp) (by simp) (by simp)
  convert h using 2
  simp [θ, map_add, map_mul]

theorem norm_map_θσ_le (σ : ℂ ≃+* ℂ) {N : ℕ} {n : Fin 4 → ℤ} (hn : ∀ i, 0 ≤ n i ∧ n i < N) :
    ‖σ (K.θσ n)‖ ≤ K.size N := by
  rw [size]
  have h := norm_signed_le hn (norm_map_sqrt K.sq_a σ) (norm_map_sqrt K.sq_b σ) (-1) 1 (-1)
    (by simp) (by simp) (by simp)
  convert h using 2
  simp [θσ, map_add, map_sub, map_mul]
  ring

theorem norm_map_θστ_le (σ : ℂ ≃+* ℂ) {N : ℕ} {n : Fin 4 → ℤ} (hn : ∀ i, 0 ≤ n i ∧ n i < N) :
    ‖σ (K.θστ n)‖ ≤ K.size N := by
  rw [size]
  have h := norm_signed_le hn (norm_map_sqrt K.sq_a σ) (norm_map_sqrt K.sq_b σ) (-1) (-1) 1
    (by simp) (by simp) (by simp)
  convert h using 2
  simp [θστ, map_add, map_sub, map_mul]
  ring

/-- `R = ℤ[a, b]` is integral at every prime: its elements have `ℓ`-adic size at most `1`. -/
theorem ring_le_integers (ι : PrimePadicIso) : K.ring ≤ ι.integers := by
  have hsqrt {c : ℂ} {D : ℤ} (hc : c ^ 2 = D) : c ∈ ι.integers := by
    have hD : ((D : ℤ) : ℂ) ∈ ι.integers := intCast_mem _ D
    rw [PrimePadicIso.mem_integers] at hD ⊢
    rw [← hc, map_pow, norm_pow] at hD
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hD
  refine Subring.closure_le.2 ?_
  rintro x (rfl | rfl)
  exacts [hsqrt K.sq_a, hsqrt K.sq_b]

end Radicands

end SiegelZeros
