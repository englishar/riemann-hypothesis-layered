import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import SiegelZeros.Interpolation.NearestPoint

/-!
# Interpolation on a projected integer box (Lemma 3 and Corollary 4)

Let `A : ℂ⁴ → ℂ³` be linear and surjective, with kernel spanned by a vector whose coordinates are
linearly independent over `ℚ`. Then the points `A n`, `n ∈ E_N = {0, …, N-1}⁴`, can be interpolated
by polynomials of separate degrees `t₁, t₂, t₃` as soon as `tⱼ ≥ 3(N - 1)` and
`∏ (tⱼ - 3(N - 1) + 1) > (4N - 3)⁴`. So the degrees need only be about `N^{4/3}`. This is the
reusable algebraic input of the paper (Lemma 3); no arithmetic enters.

We state the kernel hypothesis in the form in which it is used: for every nonzero integer vector
`r`, `A v = 0` and `r · v = 0` force `v = 0`.

The proof is by contradiction. Take a nonzero functional `v` that kills every row, and let `S` be
its support. A dimension count gives a nonzero polynomial `R` of separate degrees
`bⱼ = tⱼ - 3(N - 1)` vanishing at `A m` for the lattice points `m` of `𝒦 = 4 conv(S)`. Some
lattice point `m` has `R(A m) ≠ 0` (combinatorial Nullstellensatz), and the nearest-point argument
(`SiegelZeros.exists_translate_off_face`) chooses `m`, a point `u ∈ S` and an integer hyperplane
through `u` such that `R(A(m + n - u)) = 0` for the `n ∈ S` off the hyperplane. A Lagrange polynomial
`Q` of total degree `3(N - 1)` in affine coordinates of the hyperplane selects `u` among the points
of `S` on it. Then `B(z) = Q(z) R(z + A(m - u))` has separate degrees at most `tⱼ`, but
`∑ₙ vₙ B(A n) = v_u R(A m) ≠ 0`.

We work with polynomial *functions* of bounded separate degrees (`SiegelZeros.PolyLE`), and with
`MvPolynomial` only for the dimension count and the Nullstellensatz.

## Main results

* `SiegelZeros.interpolation`: Lemma 3, in dual form.
* `SiegelZeros.span_rows_eq_top`: Corollary 4, the rows `((A n)^α)_n`, `αⱼ ≤ tⱼ`, span `ℂ^{E_N}`.
* `SiegelZeros.degrees_ok`: the degrees of Corollary 4 at the parameters of §6 satisfy (3.1).
-/

namespace SiegelZeros

open Finset

/-! ### Polynomial functions of bounded separate degrees -/

/-- The monomial function `z ↦ z^α` on `ℂ³`. -/
def mono (α : Fin 3 → ℕ) : (Fin 3 → ℂ) → ℂ := fun z ↦ ∏ j, z j ^ α j

/-- The polynomial functions on `ℂ³` of degree at most `dⱼ` in `zⱼ`. -/
def PolyLE (d : Fin 3 → ℕ) : Submodule ℂ ((Fin 3 → ℂ) → ℂ) :=
  Submodule.span ℂ {f | ∃ α, α ≤ d ∧ f = mono α}

theorem mono_mem {α d : Fin 3 → ℕ} (h : α ≤ d) : mono α ∈ PolyLE d :=
  Submodule.subset_span ⟨α, h, rfl⟩

theorem polyLE_mono {d e : Fin 3 → ℕ} (h : d ≤ e) : PolyLE d ≤ PolyLE e :=
  Submodule.span_mono fun _ ⟨α, hα, hf⟩ ↦ ⟨α, hα.trans h, hf⟩

theorem mono_add (α β : Fin 3 → ℕ) : mono (α + β) = mono α * mono β := by
  funext z
  simp [mono, pow_add, prod_mul_distrib]

theorem mono_single (j : Fin 3) (z : Fin 3 → ℂ) : mono (Pi.single j 1) z = z j := by
  simp [mono, Pi.single_apply, pow_ite]

/-- Degrees add under products. -/
theorem mul_mem_polyLE {d e : Fin 3 → ℕ} {f g : (Fin 3 → ℂ) → ℂ} (hf : f ∈ PolyLE d)
    (hg : g ∈ PolyLE e) : f * g ∈ PolyLE (d + e) := by
  have h : PolyLE d * PolyLE e ≤ PolyLE (d + e) := by
    rw [PolyLE, PolyLE, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨α, hα, rfl⟩, _, ⟨β, hβ, rfl⟩, rfl⟩
    show mono α * mono β ∈ PolyLE (d + e)
    rw [← mono_add]
    exact mono_mem (add_le_add hα hβ)
  exact h (Submodule.mul_mem_mul hf hg)

theorem one_mem_polyLE (d : Fin 3 → ℕ) : (1 : (Fin 3 → ℂ) → ℂ) ∈ PolyLE d := by
  have : mono 0 = 1 := by
    funext z
    simp [mono]
  rw [← this]
  exact mono_mem fun _ ↦ Nat.zero_le _

theorem const_mem_polyLE (d : Fin 3 → ℕ) (c : ℂ) : (fun _ ↦ c) ∈ PolyLE d := by
  have : (fun _ : Fin 3 → ℂ ↦ c) = c • (1 : (Fin 3 → ℂ) → ℂ) := by
    funext
    simp
  rw [this]
  exact Submodule.smul_mem _ c (one_mem_polyLE d)

theorem pow_mem_polyLE {d : Fin 3 → ℕ} {f : (Fin 3 → ℂ) → ℂ} (hf : f ∈ PolyLE d) (n : ℕ) :
    f ^ n ∈ PolyLE (n • d) := by
  induction n with
  | zero => simpa using one_mem_polyLE 0
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact mul_mem_polyLE ih hf

theorem prod_mem_polyLE {ι : Type*} (s : Finset ι) (f : ι → (Fin 3 → ℂ) → ℂ)
    (d : ι → Fin 3 → ℕ) (h : ∀ i ∈ s, f i ∈ PolyLE (d i)) :
    ∏ i ∈ s, f i ∈ PolyLE (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_polyLE 0
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    exact mul_mem_polyLE (h a (mem_insert_self a s)) (ih fun i hi ↦ h i (mem_insert_of_mem hi))

/-- An affine function has degree at most `1` in each variable. -/
theorem affine_mem_polyLE (L : (Fin 3 → ℂ) →ₗ[ℂ] ℂ) (c : ℂ) :
    (fun z ↦ L z + c) ∈ PolyLE 1 := by
  have hL : (fun z ↦ L z) = ∑ j, L (Pi.single j 1) • mono (Pi.single j 1) := by
    funext z
    have hz : z = ∑ j, z j • Pi.single j (1 : ℂ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hz]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_apply, Pi.smul_apply, mono_single]
    exact sum_congr rfl fun j _ ↦ by rw [mul_comm]
  have hsingle (j : Fin 3) : (Pi.single j 1 : Fin 3 → ℕ) ≤ 1 := fun k ↦ by
    by_cases hk : k = j
    · subst hk; simp
    · simp [Pi.single_apply, hk]
  have : (fun z ↦ L z + c) = (fun z ↦ L z) + fun _ ↦ c := rfl
  rw [this, hL]
  exact add_mem (sum_mem fun j _ ↦ Submodule.smul_mem _ _ (mono_mem (hsingle j)))
    (const_mem_polyLE 1 c)

/-- Translating the variable does not raise the degrees. -/
theorem translate_mem_polyLE {d : Fin 3 → ℕ} {f : (Fin 3 → ℂ) → ℂ} (hf : f ∈ PolyLE d)
    (w : Fin 3 → ℂ) : (fun z ↦ f (z + w)) ∈ PolyLE d := by
  let T : ((Fin 3 → ℂ) → ℂ) →ₗ[ℂ] ((Fin 3 → ℂ) → ℂ) := LinearMap.funLeft ℂ ℂ (· + w)
  have hT : PolyLE d ≤ (PolyLE d).comap T := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨α, hα, rfl⟩
    show T (mono α) ∈ PolyLE d
    have h1 (j : Fin 3) : (fun z : Fin 3 → ℂ ↦ z j + w j) ∈ PolyLE (Pi.single j 1) := by
      have : (fun z : Fin 3 → ℂ ↦ z j + w j) = mono (Pi.single j 1) + fun _ ↦ w j := by
        funext z
        simp [mono_single]
      rw [this]
      exact add_mem (mono_mem le_rfl) (const_mem_polyLE _ _)
    have heq : T (mono α) = ∏ j, (fun z : Fin 3 → ℂ ↦ z j + w j) ^ α j := by
      funext z
      simp [T, LinearMap.funLeft, mono, Finset.prod_apply]
    have hsum : ∑ j, α j • (Pi.single j 1 : Fin 3 → ℕ) = α := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [heq]
    exact polyLE_mono (hsum.symm ▸ hα) (prod_mem_polyLE univ _ (fun j ↦ α j • Pi.single j 1)
      fun j _ ↦ pow_mem_polyLE (h1 j) (α j))
  exact hT hf

/-- The polynomial function of an `MvPolynomial` of degree at most `bⱼ` in `zⱼ`. -/
theorem eval_mem_polyLE (R : MvPolynomial (Fin 3) ℂ) {b : Fin 3 → ℕ}
    (hb : ∀ j, R.degreeOf j ≤ b j) : (fun z ↦ MvPolynomial.eval z R) ∈ PolyLE b := by
  have : (fun z ↦ MvPolynomial.eval z R) =
      ∑ s ∈ R.support, R.coeff s • mono fun j ↦ s j := by
    funext z
    conv_lhs => rw [R.as_sum]
    simp only [map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
    simp [mono]
  rw [this]
  exact sum_mem fun s hs ↦ Submodule.smul_mem _ _
    (mono_mem fun j ↦ (MvPolynomial.monomial_le_degreeOf j hs).trans (hb j))

/-! ### Two lemmas on polynomials -/

/-- **The dimension count.** If a finite set `F ⊆ ℂ³` has fewer than `∏ (bⱼ + 1)` points, some
nonzero polynomial of degree at most `bⱼ` in `zⱼ` vanishes on `F`. -/
theorem exists_mvPolynomial_vanishing (b : Fin 3 → ℕ) (F : Finset (Fin 3 → ℂ))
    (hF : #F < ∏ j, (b j + 1)) :
    ∃ R : MvPolynomial (Fin 3) ℂ, R ≠ 0 ∧ (∀ j, R.degreeOf j ≤ b j) ∧
      ∀ z ∈ F, MvPolynomial.eval z R = 0 := by
  classical
  let Ix := (j : Fin 3) → Fin (b j + 1)
  let fs : Ix → (Fin 3 →₀ ℕ) := fun k ↦ Finsupp.equivFunOnFinite.symm fun j ↦ (k j : ℕ)
  have hfs : Function.Injective fs := by
    intro k k' h
    funext j
    apply Fin.ext
    have := congrArg (fun s : Fin 3 →₀ ℕ ↦ s j) h
    simpa [fs] using this
  let P : (Ix → ℂ) →ₗ[ℂ] MvPolynomial (Fin 3) ℂ :=
    { toFun := fun c ↦ ∑ k, MvPolynomial.monomial (fs k) (c k)
      map_add' := fun c c' ↦ by simp [sum_add_distrib]
      map_smul' := fun a c ↦ by simp [smul_sum, MvPolynomial.smul_monomial] }
  let L : (Ix → ℂ) →ₗ[ℂ] (F → ℂ) :=
    (LinearMap.pi fun z : F ↦ (MvPolynomial.aeval z.1).toLinearMap) ∘ₗ P
  have hrank : Module.finrank ℂ (F → ℂ) < Module.finrank ℂ (Ix → ℂ) := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Ix, Fintype.card_pi,
      Fintype.card_fin]
    exact hF
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (L.ker_ne_bot_of_finrank_lt hrank)
  refine ⟨P c, ?_, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 hc0
    intro h0
    apply hk
    have := congrArg (fun p : MvPolynomial (Fin 3) ℂ ↦ p.coeff (fs k)) h0
    simpa [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hfs.eq_iff] using this
  · intro j
    rw [MvPolynomial.degreeOf_le_iff]
    intro s hs
    have hs' := MvPolynomial.support_sum hs
    obtain ⟨k, -, hk⟩ := mem_biUnion.1 hs'
    have := MvPolynomial.support_monomial_subset hk
    rw [mem_singleton] at this
    subst this
    simpa [fs] using Nat.lt_succ_iff.1 (k j).2
  · intro z hz
    have := congrFun (LinearMap.mem_ker.1 hc) ⟨z, hz⟩
    simpa [L, MvPolynomial.coe_aeval_eq_eval] using this

/-- If `A : ℂ⁴ → ℂ³` is surjective and `R ≠ 0`, then `R(A m) ≠ 0` at some lattice point `m`. -/
theorem exists_intCast_eval_ne_zero (A : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ))
    (hA : Function.Surjective A) {R : MvPolynomial (Fin 3) ℂ} (hR : R ≠ 0) :
    ∃ m : Fin 4 → ℤ, MvPolynomial.eval (A fun i ↦ (m i : ℂ)) R ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  -- `R ∘ A` as a polynomial on `ℂ⁴`
  let g : Fin 3 → MvPolynomial (Fin 4) ℂ :=
    fun j ↦ ∑ i, MvPolynomial.C (A (Pi.single i 1) j) * MvPolynomial.X i
  let P4 := MvPolynomial.bind₁ g R
  have hP4' (x : Fin 4 → ℂ) (p : MvPolynomial (Fin 3) ℂ) :
      MvPolynomial.eval x (MvPolynomial.bind₁ g p) = MvPolynomial.eval (A x) p := by
    have hx : x = ∑ i, x i • Pi.single i (1 : ℂ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    have hgj (j : Fin 3) : MvPolynomial.eval x (g j) = A x j := by
      conv_rhs => rw [hx]
      simp [g, map_sum, Finset.sum_apply, mul_comm]
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p j hp => simp [hp, hgj, MvPolynomial.bind₁_X_right]
  have hP4 (x : Fin 4 → ℂ) : MvPolynomial.eval x P4 = MvPolynomial.eval (A x) R := hP4' x R
  have hP0 : P4 = 0 := by
    refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P4
      (fun _ ↦ (range (P4.totalDegree + 1)).image fun k : ℕ ↦ (k : ℂ)) (fun i ↦ ?_)
      fun x hx ↦ ?_
    · rw [card_image_of_injective _ Nat.cast_injective, card_range]
      exact Nat.lt_succ_of_le (MvPolynomial.degreeOf_le_totalDegree P4 i)
    · choose k _ hkx using fun i ↦ mem_image.1 (hx i)
      have : x = fun i ↦ (((k i : ℕ) : ℤ) : ℂ) := by
        funext i
        simp [← hkx i]
      rw [hP4, this]
      exact hall _
  apply hR
  refine MvPolynomial.funext fun z ↦ ?_
  obtain ⟨x, rfl⟩ := hA z
  rw [← hP4, hP0]
  simp

/-! ### Lemma 3 -/

/-- The row `((A n)^α)_{n ∈ E_N}` of exponent `α ∈ ℕ³`. -/
def row (A : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)) (N : ℕ) (α : Fin 3 → ℕ) :
    (Fin 4 → Fin N) → ℂ :=
  fun n ↦ mono α (A fun i ↦ ((n i : ℕ) : ℂ))

/-- A functional that kills the rows `αⱼ ≤ tⱼ` kills every polynomial function of degrees `≤ t`. -/
theorem sum_mul_eq_zero_of_mem_polyLE (A : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)) {N : ℕ}
    {t : Fin 3 → ℕ} (v : (Fin 4 → Fin N) → ℂ)
    (hv : ∀ α : Fin 3 → ℕ, (∀ j, α j ≤ t j) → ∑ n, v n * row A N α n = 0)
    {f : (Fin 3 → ℂ) → ℂ} (hf : f ∈ PolyLE t) :
    ∑ n, v n * f (A fun i ↦ ((n i : ℕ) : ℂ)) = 0 := by
  let φ : ((Fin 3 → ℂ) → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ ∑ n, v n * f (A fun i ↦ ((n i : ℕ) : ℂ))
      map_add' := fun f g ↦ by simp [mul_add, sum_add_distrib]
      map_smul' := fun c f ↦ by simp [mul_sum, mul_left_comm] }
  have h : PolyLE t ≤ LinearMap.ker φ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨α, hα, rfl⟩
    exact hv α hα
  exact h hf

/-- **Lemma 3** (dual form). Let `A : ℂ⁴ → ℂ³` be surjective and such that `A v = 0`,
`r · v = 0` force `v = 0` for each nonzero `r ∈ ℤ⁴`. If `tⱼ ≥ 3(N - 1)` and
`∏ⱼ (tⱼ - 3(N - 1) + 1) > (4N - 3)⁴`, then the only functional on `ℂ^{E_N}` that kills every row
`((A n)^α)_n` with `αⱼ ≤ tⱼ` is zero. -/
theorem interpolation (A : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)) (hA : Function.Surjective A)
    (hker : ∀ r : Fin 4 → ℤ, r ≠ 0 → ∀ v, A v = 0 → ∑ i, (r i : ℂ) * v i = 0 → v = 0)
    {N : ℕ} (hN : 1 ≤ N) (t : Fin 3 → ℕ) (ht : ∀ j, 3 * (N - 1) ≤ t j)
    (hprod : (4 * N - 3) ^ 4 < ∏ j, (t j - 3 * (N - 1) + 1))
    (v : (Fin 4 → Fin N) → ℂ) (hv : ∀ α : Fin 3 → ℕ, (∀ j, α j ≤ t j) →
      ∑ n, v n * row A N α n = 0) : v = 0 := by
  classical
  by_contra hv0
  -- the support `S` of `v`, as lattice points
  let emb : (Fin 4 → Fin N) → (Fin 4 → ℤ) := fun n i ↦ ((n i : ℕ) : ℤ)
  let cast : (Fin 4 → ℤ) → (Fin 4 → ℂ) := fun m i ↦ (m i : ℂ)
  have hcast (n : Fin 4 → Fin N) : cast (emb n) = fun i ↦ ((n i : ℕ) : ℂ) := by
    funext i
    simp [cast, emb]
  let S : Finset (Fin 4 → ℤ) := (univ.filter fun n ↦ v n ≠ 0).image emb
  have hS : S.Nonempty := by
    obtain ⟨n, hn⟩ := Function.ne_iff.1 hv0
    exact ⟨emb n, mem_image_of_mem _ (by simpa using hn)⟩
  -- `𝒦 = 4 conv(S)` lies in the box `[0, 4(N - 1)]⁴`
  have hbig (x : Fin 4 → ℝ) (hx : x ∈ bigHull S) (i : Fin 4) :
      0 ≤ x i ∧ x i ≤ 4 * ((N : ℝ) - 1) := by
    obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.1 hx
    have hsub : convexHull ℝ (toR '' (S : Set (Fin 4 → ℤ))) ⊆
        Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) (N - 1) := by
      refine convexHull_min ?_ (convex_pi fun _ _ ↦ convex_Icc _ _)
      rintro _ ⟨_, hm, rfl⟩ j -
      obtain ⟨n, -, rfl⟩ := mem_image.1 hm
      have hlt : ((n j : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast (n j).2
      simp only [toR_apply, emb, Int.cast_natCast, Set.mem_Icc]
      exact ⟨by positivity, by linarith⟩
    have := hsub hy i (Set.mem_univ i)
    simp only [Pi.smul_apply, smul_eq_mul, Set.mem_Icc] at this ⊢
    constructor <;> nlinarith [this.1, this.2]
  -- the lattice points of `𝒦`, and `R` vanishing at their images
  let box : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ ↦ Icc (0 : ℤ) (4 * (N - 1))
  let F : Finset (Fin 4 → ℤ) := box.filter fun m ↦ toR m ∈ bigHull S
  have hFcard : #(F.image fun m ↦ A (cast m)) < ∏ j, (t j - 3 * (N - 1) + 1) := by
    refine (card_image_le.trans (card_filter_le _ _)).trans_lt (lt_of_le_of_lt ?_ hprod)
    simp only [box, Fintype.card_piFinset, Int.card_Icc, prod_const, card_univ, Fintype.card_fin]
    apply Nat.pow_le_pow_left
    omega
  obtain ⟨R, hR0, hRdeg, hRvan⟩ :=
    exists_mvPolynomial_vanishing (fun j ↦ t j - 3 * (N - 1)) _ hFcard
  -- the lattice points where `R ∘ A` does not vanish lie outside `𝒦`
  let Z : Set (Fin 4 → ℤ) := {m | MvPolynomial.eval (A (cast m)) R ≠ 0}
  have hZ : Z.Nonempty := exists_intCast_eval_ne_zero A hA hR0
  have hK : ∀ m ∈ Z, toR m ∉ bigHull S := by
    intro m hm hmK
    apply hm
    refine hRvan _ (mem_image_of_mem _ (mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i ↦ ?_, hmK⟩))
    have := hbig _ hmK i
    simp only [toR_apply] at this
    have h1 : (0 : ℝ) ≤ m i := this.1
    have h2 : (m i : ℝ) ≤ ((4 * ((N : ℤ) - 1) : ℤ) : ℝ) := by push_cast; exact this.2
    exact mem_Icc.2 ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  -- the nearest-point argument
  obtain ⟨m, hmZ, u, huS, r, hr0, hr⟩ := exists_translate_off_face hS Z hZ hK
  obtain ⟨nu, hnu, rfl⟩ := mem_image.1 huS
  have hvnu : v nu ≠ 0 := by simpa using hnu
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hr0
  -- affine coordinates `λᵢ` on the hyperplane `r · x = r · u`
  let ρ : (Fin 4 → ℂ) →ₗ[ℂ] ℂ := ∑ i, (r i : ℂ) • LinearMap.proj i
  have hρ (x : Fin 4 → ℂ) : ρ x = ∑ i, (r i : ℂ) * x i := by simp [ρ]
  let Φ : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) × ℂ := A.prod ρ
  have hΦinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact hker r hr0 x (congrArg Prod.fst hx) (by rw [← hρ]; exact congrArg Prod.snd hx)
  have hΦsurj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hΦinj
  let Φe := LinearEquiv.ofBijective Φ ⟨hΦinj, hΦsurj⟩
  let k : ℂ := ρ (cast (emb nu))
  let lam : Fin 4 → (Fin 3 → ℂ) → ℂ := fun i z ↦ Φe.symm (z, k) i
  have hlam (x : Fin 4 → ℂ) (hx : ρ x = k) (i : Fin 4) : lam i (A x) = x i := by
    have : (A x, k) = Φe x := by
      show (A x, k) = Φ x
      simp [Φ, hx]
    simp only [lam, this, LinearEquiv.symm_apply_apply]
  have hlam_aff (i : Fin 4) : lam i = fun z ↦
      (LinearMap.proj i ∘ₗ Φe.symm.toLinearMap ∘ₗ LinearMap.inl ℂ (Fin 3 → ℂ) ℂ) z +
        Φe.symm (0, k) i := by
    funext z
    have : (z, k) = LinearMap.inl ℂ (Fin 3 → ℂ) ℂ z + (0, k) := by simp
    simp only [lam, this, map_add, Pi.add_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe, LinearMap.coe_proj, Function.eval]
  -- the Lagrange polynomial `Q` selecting `u` among the box points on the hyperplane
  let Q : (Fin 3 → ℂ) → ℂ := fun z ↦ ∏ i ∈ univ.erase i₀,
    ∏ a ∈ (range N).erase (nu i : ℕ), (lam i z - a) / (((nu i : ℕ) : ℂ) - a)
  have hQdeg : Q ∈ PolyLE fun _ ↦ 3 * (N - 1) := by
    have hQ : Q = ∏ i ∈ univ.erase i₀, ∏ a ∈ (range N).erase (nu i : ℕ),
        fun z ↦ (lam i z - a) / (((nu i : ℕ) : ℂ) - a) := by
      funext z
      simp [Q, Finset.prod_apply]
    have hfactor (i : Fin 4) (a : ℕ) : (fun z ↦ (lam i z - a) / (((nu i : ℕ) : ℂ) - a)) ∈
        PolyLE 1 := by
      have : (fun z ↦ (lam i z - a) / (((nu i : ℕ) : ℂ) - a)) = fun z ↦
          ((((nu i : ℕ) : ℂ) - a)⁻¹ • (LinearMap.proj i ∘ₗ Φe.symm.toLinearMap ∘ₗ
            LinearMap.inl ℂ (Fin 3 → ℂ) ℂ)) z +
            (Φe.symm (0, k) i - a) * (((nu i : ℕ) : ℂ) - a)⁻¹ := by
        funext z
        rw [hlam_aff]
        simp only [LinearMap.smul_apply, smul_eq_mul]
        ring
      rw [this]
      exact affine_mem_polyLE _ _
    rw [hQ]
    refine polyLE_mono ?_ (prod_mem_polyLE _ _ (fun i ↦ ∑ a ∈ (range N).erase (nu i : ℕ), 1)
      fun i _ ↦ prod_mem_polyLE _ _ _ fun a _ ↦ hfactor i a)
    intro j
    simp only [Finset.sum_apply, sum_const, Pi.one_apply, smul_eq_mul, mul_one,
      card_erase_of_mem (mem_range.2 (nu _).2), card_range, card_erase_of_mem (mem_univ i₀),
      card_univ, Fintype.card_fin, Nat.card_eq_fintype_card]
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    omega
  have hQval (n : Fin 4 → Fin N) (hn : ρ (cast (emb n)) = k) :
      Q (A (cast (emb n))) = if n = nu then 1 else 0 := by
    simp only [Q, hlam _ hn]
    split_ifs with h
    · subst h
      refine prod_eq_one fun i _ ↦ prod_eq_one fun a ha ↦ ?_
      have hne : ((n i : ℕ) : ℂ) - a ≠ 0 := sub_ne_zero.2 (by
        exact_mod_cast (Ne.symm (mem_erase.1 ha).1))
      simpa [cast, emb] using div_self hne
    · have hex : ∃ i ∈ univ.erase i₀, n i ≠ nu i := by
        by_contra hall
        push Not at hall
        apply h
        funext i
        by_cases hi : i = i₀
        · subst hi
          -- the `i₀` coordinate is fixed by the others and `r · n = r · u`
          have hsum := hn
          simp only [k, hρ, cast, emb] at hsum
          rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i)] at hsum
          rw [sum_congr rfl fun j hj ↦ by rw [hall j hj]] at hsum
          have hri : (r i : ℂ) ≠ 0 := by exact_mod_cast hi₀
          have := mul_left_cancel₀ hri (add_right_cancel hsum)
          exact Fin.ext (by exact_mod_cast this)
        · exact hall i (mem_erase.2 ⟨hi, mem_univ _⟩)
      obtain ⟨i, hi, hne⟩ := hex
      refine prod_eq_zero hi (prod_eq_zero (i := (n i : ℕ))
        (mem_erase.2 ⟨fun h' ↦ hne (Fin.ext h'), mem_range.2 (n i).2⟩) ?_)
      simp [cast, emb]
  -- `B(z) = Q(z) R(z + A(m - u))` has degrees at most `t`
  let w : Fin 3 → ℂ := A (cast (m - emb nu))
  let B : (Fin 3 → ℂ) → ℂ := Q * fun z ↦ MvPolynomial.eval (z + w) R
  have hB : B ∈ PolyLE t := by
    refine polyLE_mono (fun j ↦ ?_) (mul_mem_polyLE hQdeg
      (translate_mem_polyLE (eval_mem_polyLE R hRdeg) w))
    simp only [Pi.add_apply]
    have := ht j
    omega
  have hvB := sum_mul_eq_zero_of_mem_polyLE A v hv hB
  -- but only the term of `u` survives
  have hshift (n : Fin 4 → Fin N) :
      A (fun i ↦ ((n i : ℕ) : ℂ)) + w = A (cast (m + emb n - emb nu)) := by
    rw [← hcast, ← map_add]
    congr 1
    funext i
    simp [cast]
    ring
  have hterm (n : Fin 4 → Fin N) : v n * B (A fun i ↦ ((n i : ℕ) : ℂ)) =
      if n = nu then v nu * MvPolynomial.eval (A (cast m)) R else 0 := by
    by_cases hvn : v n = 0
    · split_ifs with h
      · exact absurd (h ▸ hvn) hvnu
      · simp [hvn]
    have hnS : emb n ∈ S := mem_image_of_mem _ (by simpa using hvn)
    have hBn : B (A fun i ↦ ((n i : ℕ) : ℂ)) =
        Q (A (cast (emb n))) * MvPolynomial.eval (A (cast (m + emb n - emb nu))) R := by
      simp only [B, Pi.mul_apply, hshift, hcast]
    rcases hr (emb n) hnS with hplane | hoff
    · have hρn : ρ (cast (emb n)) = k := by
        simp only [k, hρ, cast]
        exact_mod_cast hplane
      rw [hBn, hQval n hρn]
      split_ifs with h
      · subst h
        simp
      · simp
    · have h0 : MvPolynomial.eval (A (cast (m + emb n - emb nu))) R = 0 := by
        by_contra h'
        exact hoff h'
      split_ifs with h
      · subst h
        exact absurd (by simpa using hmZ) hoff
      · rw [hBn, h0, mul_zero, mul_zero]
  rw [sum_congr rfl fun n _ ↦ hterm n, sum_ite_eq'] at hvB
  simp only [mem_univ, ite_true, mul_eq_zero] at hvB
  exact hvB.elim hvnu hmZ

/-- **Corollary 4** (in the form of Lemma 3). Under the hypotheses of `SiegelZeros.interpolation`,
the rows `((A n)^α)_{n ∈ E_N}` with `αⱼ ≤ tⱼ` span `ℂ^{E_N}`. -/
theorem span_rows_eq_top (A : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)) (hA : Function.Surjective A)
    (hker : ∀ r : Fin 4 → ℤ, r ≠ 0 → ∀ v, A v = 0 → ∑ i, (r i : ℂ) * v i = 0 → v = 0)
    {N : ℕ} (hN : 1 ≤ N) (t : Fin 3 → ℕ) (ht : ∀ j, 3 * (N - 1) ≤ t j)
    (hprod : (4 * N - 3) ^ 4 < ∏ j, (t j - 3 * (N - 1) + 1)) :
    Submodule.span ℂ {x | ∃ α : Fin 3 → ℕ, (∀ j, α j ≤ t j) ∧ x = row A N α} = ⊤ := by
  classical
  by_contra hne
  obtain ⟨f, hf, hfV⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne) inferInstance
  let v : (Fin 4 → Fin N) → ℂ := fun n ↦ f (Pi.single n 1)
  have hfv (x : (Fin 4 → Fin N) → ℂ) : f x = ∑ n, v n * x n := by
    have hx : x = ∑ n, x n • Pi.single n (1 : ℂ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    simp [v, map_sum, mul_comm]
  have hv : v = 0 := interpolation A hA hker hN t ht hprod v fun α hα ↦ by
    rw [← hfv]
    have hrow : row A N α ∈
        Submodule.span ℂ {x | ∃ α : Fin 3 → ℕ, (∀ j, α j ≤ t j) ∧ x = row A N α} :=
      Submodule.subset_span ⟨α, hα, rfl⟩
    have hmem := Submodule.mem_map_of_mem (f := f) hrow
    rw [hfV] at hmem
    simpa using hmem
  apply hf
  ext x
  simp [hfv, hv]

/-- The degrees of **Corollary 4** at the parameters of §6: with `N = u³` (so `U = N^{4/3} = u⁴`),
`H = h³` and `1 ≤ h ≤ u`, the separate degrees `t = (32 h² u⁴, 32 ⌊u⁴ / h⌋, 32 ⌊u⁴ / h⌋)`
satisfy the hypotheses (3.1) of Lemma 3. -/
theorem degrees_ok {u h : ℕ} (hh : 1 ≤ h) (hhu : h ≤ u) :
    let t : Fin 3 → ℕ := ![32 * h ^ 2 * u ^ 4, 32 * (u ^ 4 / h), 32 * (u ^ 4 / h)]
    (∀ j, 3 * (u ^ 3 - 1) ≤ t j) ∧
      (4 * u ^ 3 - 3) ^ 4 < ∏ j, (t j - 3 * (u ^ 3 - 1) + 1) := by
  intro t
  have hu : 1 ≤ u := hh.trans hhu
  have hN1 : 1 ≤ u ^ 3 := Nat.one_le_pow _ _ hu
  -- `Q = ⌊u⁴ / h⌋` is at least `N = u³`, and `2 h Q > u⁴`
  have hQN : u ^ 3 ≤ u ^ 4 / h := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc u ^ 3 * h ≤ u ^ 3 * u := Nat.mul_le_mul_left _ hhu
      _ = u ^ 4 := by ring
  have hQ2 : u ^ 4 < 2 * h * (u ^ 4 / h) := by
    have h1 := Nat.lt_div_mul_add (a := u ^ 4) (show 0 < h by omega)
    have hQ1 : 1 ≤ u ^ 4 / h := hN1.trans hQN
    nlinarith
  have hX : u ^ 3 ≤ h ^ 2 * u ^ 4 := by
    calc u ^ 3 ≤ u ^ 4 := Nat.pow_le_pow_right hu (by norm_num)
      _ = 1 * u ^ 4 := (one_mul _).symm
      _ ≤ h ^ 2 * u ^ 4 := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ hh)
  generalize hN : u ^ 3 = N at *
  generalize hQ : u ^ 4 / h = Q at *
  generalize hX' : h ^ 2 * u ^ 4 = X at *
  have ht0 : t 0 = 32 * X := by simp [t, ← hX']; ring
  have ht1 : t 1 = 32 * Q := by simp [t, hQ]
  have ht2 : t 2 = 32 * Q := by simp [t, hQ]
  refine ⟨fun j ↦ ?_, ?_⟩
  · fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      [rw [ht0]; rw [ht1]; rw [ht2]] <;> omega
  · rw [Fin.prod_univ_three, ht0, ht1, ht2]
    have f1 : 29 * X ≤ 32 * X - 3 * (N - 1) + 1 := by omega
    have f2 : 29 * Q ≤ 32 * Q - 3 * (N - 1) + 1 := by omega
    -- `4 X Q² = (2 h Q)² u⁴ > u¹² = N⁴`
    have hXQ : N ^ 4 < 4 * X * Q ^ 2 := by
      have hN4 : N ^ 4 = u ^ 4 * u ^ 4 * u ^ 4 := by rw [← hN]; ring
      have h4 : 4 * X * Q ^ 2 = (2 * h * Q) ^ 2 * u ^ 4 := by rw [← hX']; ring
      rw [hN4, h4]
      have hu4 : 0 < u ^ 4 := by positivity
      calc u ^ 4 * u ^ 4 * u ^ 4 < (2 * h * Q) * (2 * h * Q) * u ^ 4 := by
            apply Nat.mul_lt_mul_of_pos_right _ hu4
            exact Nat.mul_self_lt_mul_self hQ2
        _ = (2 * h * Q) ^ 2 * u ^ 4 := by ring
    calc (4 * N - 3) ^ 4 ≤ (4 * N) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ = 256 * N ^ 4 := by ring
      _ < 256 * (4 * X * Q ^ 2) := by omega
      _ ≤ (29 * X) * (29 * Q) * (29 * Q) := by nlinarith [Nat.zero_le (X * Q ^ 2)]
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul f1 f2) f2

end SiegelZeros
