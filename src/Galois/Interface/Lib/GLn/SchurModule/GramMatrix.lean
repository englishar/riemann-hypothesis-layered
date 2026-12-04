module

import Mathlib.Algebra.Order.Star.Int
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Topology.Sheaves.Presheaf
public import Strip.Lib.General.LinearAlgebra.IntegralLattices
public import Strip.Lib.GLn.SchurModule.TensorModel
import Strip.Lib.GLn.SchurModule.SchurMatrix
import Strip.Lib.GLn.SchurModule.WeylKernel
public import Strip.Lib.GLn.SchurModule.GramMatrix

/-! # `Strip.Lib.GLn.SchurModule.GramMatrix`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.GLn.SchurModule.GramMatrix`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.GLn.SchurModule.GramMatrix` for the overview. -/

@[expose] public section

/-!
## The Fock form and the Gram matrix

A vector `ξ` pairs with a polynomial `P = ∑ c_k b_k` in two ways, by `ξ(P) = ∑ ξ_k c_k` and by the
Fock pairing `⟨ξ̂, P⟩` with `ξ̂ = New.toPoly n κ ξ`. By Schur's lemma the two are proportional, and
the factor is the hook number.
-/

section FockForm

namespace New

open MvPolynomial «GL» Fintype Finset Matrix

variable {Φ : Type} {R : Type _} [CommRing R] [Fintype Φ] [DecidableEq Φ]
  {n : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)] {κ : Φ → ℕ → ℕ}
  (ξ η : WeylIndexFamily n κ → R)

/-- The orthogonal projection of an integral tensor `v` to the Weyl module becomes integral after
multiplication by the hook number: some integral vector has the same pairings with the Weyl module
as that multiple of `v`. -/
lemma exists_weylGram_mulVec_eq_hookNumber_smul (v : ColumnFilling n κ → ℤ) :
    ∃ η : WeylIndexFamily n κ → ℤ,
      weylGram n κ *ᵥ η = hookNumber κ (rankAt n) • ((fillingMatrix n κ)ᵀ *ᵥ v) := by
  -- The matrix of Fock pairings is the hook number times the inverse of the Gram matrix.
  refine ⟨(of fun i j ↦ fockPairing ℤ (nablaBasis ℤ n κ i) (nablaBasis ℤ n κ j)) *ᵥ
    (fillingMatrix n κ)ᵀ *ᵥ v, ?_⟩
  rw [mulVec_mulVec, weylGram_mul_fockPairing, smul_mulVec, one_mulVec]

end New

end FockForm

/-!
## Weights with one row at each place

If only columns of height one occur, with `κ τ 1` of them at `τ`, the basis polynomials are
monomials in the first columns `z_τ` of variables.
-/

section OneRow

namespace New

open MvPolynomial Finset Matrix Nat

variable {Φ R : Type} [Fintype Φ] {n : Φ → Type} [∀ τ : Φ, Fintype (n τ)] {κ : Φ → ℕ → ℕ}

/-- The exponent of the monomial `∏ z_τ ^ α_τ`, where `z_τ` is the first column of variables at
`τ`. -/
noncomputable def firstColumnExponent (α : ∀ τ : Φ, n τ → ℕ) : ((τ : Φ) × n τ) × ℕ →₀ ℕ :=
  (Finsupp.equivFunOnFinite.symm fun x : (τ : Φ) × n τ ↦ α x.1 x.2).embDomain
    (Function.Embedding.sectL ((τ : Φ) × n τ) 0)

/-- A product over the exponent `firstColumnExponent α` runs over the variables in the first
columns. -/
lemma prod_firstColumnExponent {M : Type} [CommMonoid M] (α : ∀ τ : Φ, n τ → ℕ)
    (f : ((τ : Φ) × n τ) × ℕ → ℕ → M) (hf : ∀ x : ((τ : Φ) × n τ) × ℕ, f x 0 = 1) :
    (firstColumnExponent α).prod f = ∏ τ : Φ, ∏ b : n τ, f (⟨τ, b⟩, 0) (α τ b) := by
  rw [firstColumnExponent, Finsupp.prod_embDomain, Finsupp.prod_fintype _ _ fun x ↦ hf _,
    Fintype.prod_sigma]
  rfl

variable [∀ τ : Φ, DecidableEq (n τ)]

/-- Suppose only columns of height at most one occur (`κ τ h = 0` for 1 < h < `N τ`). Then the
product over τ of the polynomials `tableauPoly` of the fillings `T τ` (products of minors on the
rows given by the columns' entries) is a monomial in the first column of variables at each τ. Its
exponent at (τ, b) is the number of height-one columns of `T τ` with entry b. -/
lemma prod_tableauPoly_one_row [CommRing R] {N : Φ → ℕ} (hN : ∀ τ : Φ, 1 < N τ)
    (hκ : ∀ (τ : Φ) (h : ℕ), 1 < h → h < N τ → κ τ h = 0)
    (T : ∀ τ : Φ, Tableau (n τ) (N τ) (κ τ)) :
    ∏ τ : Φ, tableauPoly (m := (τ : Φ) × n τ) R (Sigma.mk τ) (T τ) =
      monomial (firstColumnExponent fun τ b ↦ #{j | T τ ⟨1, hN τ⟩ j (0 : Fin 1) = b}) 1 := by
  rw [monomial_eq, C_1, one_mul, prod_firstColumnExponent _ _ fun x ↦ pow_zero _]
  refine prod_congr rfl fun τ _ ↦ ?_
  rw [tableauPoly, Fintype.prod_eq_single ⟨1, hN τ⟩]
  · -- A minor of size one is a variable; sort the columns of height one by their entry.
    simp [minor, ← prod_fiberwise' univ (fun j ↦ T τ ⟨1, hN τ⟩ j (0 : Fin 1))
      fun b ↦ (X (⟨τ, b⟩, 0) : MatrixPoly ((τ : Φ) × n τ) R)]
  · -- Minors of size zero are `1`, and there are no columns of height above one.
    rintro ⟨_ | _ | h, h_lt⟩ h_ne
    · simp [minor]
    · exact (h_ne rfl).elim
    · exact prod_eq_one fun j _ ↦ (Fin.cast (hκ τ (h + 2) (by omega) h_lt) j).elim0

/-- The hook number of a weight with one row at each place is the product of the factorials of the
row lengths. -/
lemma hookNumber_one_row [DecidableEq Φ] {N : Φ → ℕ} (hN : ∀ τ : Φ, 1 < N τ)
    (hκ : ∀ (τ : Φ) (h : ℕ), 1 < h → h < N τ → κ τ h = 0) :
    hookNumber κ N = (∏ τ : Φ, (κ τ 1)! : ℕ) := by
  rw [hookNumber, highestPoly, prod_tableauPoly_one_row hN hκ, fockPairing_monomial,
    prod_firstColumnExponent _ _ fun _ ↦ by simp, coeff_monomial, ite_eq_left rfl]
  simp only [mul_one, cast_prod]
  refine prod_congr rfl fun τ _ ↦ ?_
  rw [Fintype.prod_eq_single (Fin.castLE (hN τ).le 0) fun b hb ↦ by simp [hb.symm]]
  simp

end New

end OneRow

/-!
## The Hermitian norm

* `New.weylNormSq`: the squared norm `re (ξ* G ξ)` of a complex coordinate vector `ξ`.
* `New.GL.weylNormSq_weylEval_permArray`: the evaluation vector `New.weylEval` at the permutation
  array of enumerations of the rows has norm `1`.
* `New.GL.exists_tightFrame`: the hook number times the orthogonal projections of the basis tensors
  to the Weyl module form a tight frame of integral vectors; `New.GL.card_columnFilling_le` bounds
  the number of basis tensors.
-/

namespace New

open MvPolynomial Matrix Complex ComplexOrder

variable {Φ : Type} {R : Type} [CommRing R] [Fintype Φ] [DecidableEq Φ]
  {n : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)]
  {κ : Φ → ℕ → ℕ} (ξ : WeylIndexFamily n κ → ℂ)

namespace «GL»

/-- A tight frame of integral vectors. Let `hk` be the hook number and `⟨ξ, ξ'⟩ = ξ* G ξ'` the form
of the Gram matrix. There are integral vectors `η T`, one for each basis tensor `T`
(`New.ColumnFilling`), with `∑ T, ⟨η T, ξ⟩ η T = hk² ξ` for all `ξ` and of norm at most `hk`. -/
lemma exists_tightFrame : ∃ η : ColumnFilling n κ → WeylIndexFamily n κ → ℤ,
    (∀ ξ : WeylIndexFamily n κ → ℂ,
      ∑ T : ColumnFilling n κ, (star (Int.cast ∘ η T) ⬝ᵥ weylGramOver *ᵥ ξ) • (Int.cast ∘ η T) =
        (hookNumber κ (rankAt n) : ℂ) ^ 2 • ξ) ∧
    ∀ T : ColumnFilling n κ,
      weylNormSq (Int.cast ∘ η T) ≤ (hookNumber κ (rankAt n) : ℝ) ^ 2 := by
  -- Take for `η T` the hook number times the orthogonal projection of `T` to the Weyl module.
  -- With `F` the embedding into tensors and `G = Fᵀ F`, this means `G (η T) = hk Fᵀ T`, so
  -- `⟨η T, ξ⟩` is `hk` times the coordinate `T` of the tensor `F ξ`.
  set hk : ℤ := hookNumber κ (rankAt n)
  let F : Matrix (ColumnFilling n κ) (WeylIndexFamily n κ) ℂ := fillingMatrixOver ℂ n κ
  have h_exists (T : ColumnFilling n κ) :
      ∃ η : WeylIndexFamily n κ → ℤ, weylGram n κ *ᵥ η = hk • fillingMatrix n κ T := by
    simpa [hk, row] using exists_weylGram_mulVec_eq_hookNumber_smul (Pi.single T 1)
  choose η hη using h_exists
  refine ⟨η, fun ξ ↦ ?_, fun T ↦ ?_⟩
  · have h_gram (T : ColumnFilling n κ) : weylGramOver *ᵥ (Int.cast ∘ η T) = (hk : ℂ) • F T := by
      funext i
      simpa [F, mulVec, dotProduct] using congrArg (Int.cast : ℤ → ℂ) (congrFun (hη T) i)
    have h_pair (T : ColumnFilling n κ) :
        star (Int.cast ∘ η T) ⬝ᵥ weylGramOver *ᵥ ξ = hk * F T ⬝ᵥ ξ := by
      have h_real : star (Int.cast ∘ η T : WeylIndexFamily n κ → ℂ) = Int.cast ∘ η T :=
        funext fun i ↦ by simp
      rw [h_real, dotProduct_mulVec, ← mulVec_transpose, (weylGram_isSymm.map _).eq, h_gram,
        smul_dotProduct, smul_eq_mul]
    refine mulVec_injective_iff_isUnit.2 weylGramOver_posDef.isUnit ?_
    calc weylGramOver *ᵥ ∑ T : ColumnFilling n κ,
          (star (Int.cast ∘ η T) ⬝ᵥ weylGramOver *ᵥ ξ) • (Int.cast ∘ η T : WeylIndexFamily n κ → ℂ)
      _ = ∑ T : ColumnFilling n κ, (hk * F T ⬝ᵥ ξ) • (hk : ℂ) • F T := by
        simp only [mulVec_sum, mulVec_smul, h_pair, h_gram]
      _ = (hk : ℂ) ^ 2 • Fᵀ *ᵥ F *ᵥ ξ := by
        rw [mulVec_transpose, vecMul_eq_sum, Finset.smul_sum]
        simp only [smul_smul, mul_right_comm (hk : ℂ), ← sq, mulVec]
      _ = weylGramOver *ᵥ ((hk : ℂ) ^ 2 • ξ) := by
        rw [mulVec_smul, mulVec_mulVec, ← weylGramOver_eq_transpose_mul]
  · -- The squared norm is `hk * w T` and also `w ⬝ᵥ w ≥ w T ^ 2`, for the tensor `w` of `η T`.
    let w : ColumnFilling n κ → ℤ := fillingMatrix n κ *ᵥ η T
    have h_coord : η T ⬝ᵥ weylGram n κ *ᵥ η T = hk * w T := by
      rw [hη, dotProduct_smul, smul_eq_mul, dotProduct_comm]
      rfl
    have h_sum : η T ⬝ᵥ weylGram n κ *ᵥ η T = w ⬝ᵥ w := by
      rw [← fillingMatrix_transpose_mul_self, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have h_single : w T * w T ≤ w ⬝ᵥ w :=
      Finset.single_le_sum (fun S _ ↦ mul_self_nonneg (w S)) (Finset.mem_univ T)
    have h_le : η T ⬝ᵥ weylGram n κ *ᵥ η T ≤ hk ^ 2 := by linarith [sq_nonneg (hk - w T)]
    simpa [weylNormSq, dotProduct, mulVec] using (Int.cast_le (R := ℝ)).2 h_le

omit [DecidableEq Φ] [∀ τ : Φ, DecidableEq (n τ)] in
/-- If all ranks are at most `t ≥ 1` and the diagrams have at most `L` boxes in total, there are at
most `t ^ L` basis tensors (`New.ColumnFilling`). -/
lemma card_columnFilling_le {t L : ℕ} (ht : 1 ≤ t) (h_rank : ∀ τ : Φ, rankAt n τ ≤ t)
    (h_degree : ∑ τ : Φ, ∑ h ∈ Finset.range (rankAt n τ), h * κ τ h ≤ L) :
    Nat.card (ColumnFilling n κ) ≤ t ^ L := by
  have h_column (τ : Φ) (h : ℕ) : Nat.card (IncreasingMap (rankAt n τ) h) ≤ t ^ h := by
    grw [Finite.card_subtype_le, Nat.card_fun, Nat.card_fin, Nat.card_fin, h_rank]
  calc Nat.card (ColumnFilling n κ)
    _ = ∏ τ : Φ, ∏ h : Fin (rankAt n τ), Nat.card (IncreasingMap (rankAt n τ) h) ^ κ τ h := by
      simp only [Nat.card_pi, Finset.prod_const, Finset.card_fin]
    _ ≤ t ^ ∑ τ : Φ, ∑ h ∈ Finset.range (rankAt n τ), h * κ τ h := by
      grw [h_column]
      simp only [← pow_mul, Finset.prod_pow_eq_pow_sum, Finset.sum_range, le_refl]
    _ ≤ t ^ L := Nat.pow_le_pow_right ht h_degree

end «GL»

end New

/-!
## Products of determinants

* `New.pairedDetProd`: the product of the determinants `det (η τ k * Y τ)`, with one matrix `Y τ`
  for each `τ : Φ`.
-/

namespace New

open Matrix

variable {Φ n a S : Type} [Fintype Φ] [Fintype n] [CommRing S] [Algebra ℂ S] [Fintype a]
  [DecidableEq a] {ι : Φ → Type} [∀ τ : Φ, Fintype (ι τ)]
  (Y : Φ → n → a → S) (η : ∀ τ : Φ, ι τ → Matrix a n ℂ)

/-- The element ∏_τ ∏_k det(η_{τk} Y_τ) of the ℂ-algebra S, for n×a matrices Y_τ over S and
complex a×n matrices η_{τk}. -/
noncomputable def pairedDetProd : S :=
  ∏ τ : Φ, ∏ k : ι τ, ((η τ k).map (algebraMap ℂ S) * of (Y τ)).det

end New
