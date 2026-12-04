module

import Mathlib.LinearAlgebra.Matrix.Integer
import TauCeti.LinearAlgebra.Matrix.Determinant.ComplementaryMinor
public import Strip.Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms
public import Strip.Lib.GLn.SchurModule.GramMatrix
public import Strip.Lib.GLn.SchurModule.WeylKernel
import Strip.Lib.Base
import Strip.Lib.GLn.SchurModule.SchurNorm
import Twist.Lib.General.LinearAlgebra.BlockEmbeddings
import Strip.Lib.General.LinearAlgebra.MatrixNormBounds
public import Twist.Lib.GLn.Dual

/-! # `Twist.Lib.GLn.Dual`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Twist.Lib.GLn.Dual`, split out of it in the layered
refactor (stage 3). See `Twist.Lib.GLn.Dual` for the overview. -/

@[expose] public section

namespace New

/-!
## A unimodular isometry between the Weyl lattices of dual weights

Coordinates refer to the basis `New.nablaBasis` of products of minors, indexed by
`New.WeylIndexFamily`, and `New.weylGram` is the Gram matrix. Throughout, `rankAt n τ` is `|n_τ|`,
the number of rows at `τ`, and `e'` is the enumeration `e` reversed. The diagrams `κ` and `κ'` are
complementary if `κ'_τ(h) = κ_τ(|n_τ| - h)` for `1 ≤ h < |n_τ|`. Basis tensors are indexed by
`New.ColumnFilling`, and the Weyl modules lie in the tensors through `New.fillingMatrix`.
-/

section Duality

open ComplexOrder Finset Matrix MvPolynomial «GL» SetLike Equiv

variable {Φ : Type} {n : Φ → Type} [Fintype Φ] [∀ τ, Fintype (n τ)]
  [∀ τ, DecidableEq (n τ)] {κ κ' : Φ → ℕ → ℕ}

variable [DecidableEq Φ]

/-- Let `e'` be the enumeration `e` of the rows reversed, and let `κ'_τ(h) = κ_τ(|n_τ| - h)` for
`1 ≤ h < |n_τ|`. There are integer matrices `J` and `K`, inverse to each other, such that `J` is an
isometry for the Gram matrices `New.weylGram`, and over every field of characteristic zero `J`
sends the evaluation vector at the frame `e` to that at `e'` and satisfies
`S_κ(g⁻¹ᵀ) J = J W(g)`, where `S` is `New.schur` and `W = New.weylRep κ' (-d)` is
`∏_τ det(g_τ)^(-d_τ)` times `S_κ'`, with `d_τ = ∑_{1 ≤ h < |n_τ|} κ_τ(h)`. These are the fields of
`New.GL.IsDualIsometry` written out. -/
lemma exists_dual_isometry (e e' : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ))
    (h_rev : e' = fun τ : Φ ↦ (e τ).trans Fin.revPerm)
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h)) :
    ∃ (J : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ') ℤ)
      (K : Matrix (WeylIndexFamily n κ') (WeylIndexFamily n κ) ℤ),
      J * K = 1 ∧ K * J = 1 ∧
      Jᵀ * weylGram n κ * J = weylGram n κ' ∧
      ∀ (R : Type) [Field R] [CharZero R],
        J.map (Int.cast : ℤ → R) *ᵥ weylEval n κ' (permArray e) = weylEval n κ (permArray e') ∧
        ∀ g : ∀ τ : Φ, GL (n τ) R,
          schur κ (fun τ : Φ ↦ (g τ)⁻¹.valᵀ) * J.map (Int.cast : ℤ → R) =
            J.map (Int.cast : ℤ → R) *
              weylRep κ' (fun τ : Φ ↦ -(∑ h ∈ Ico 1 (rankAt n τ), κ τ h : ℕ)) g := by
  subst h_rev
  obtain ⟨J, hJ⟩ := exists_isDualIsometry e hκ
  obtain ⟨K, hJK, hKJ⟩ := hJ.exists_inv
  exact ⟨J, K, hJK, hKJ, hJ.gram_eq, fun R _ _ ↦ ⟨hJ.mulVec_weylEval R, hJ.equivariant⟩⟩

/-- Let the column counts of `κ'` be those of `κ` reversed. Then the hook number
`hookNumber κ' (rankAt n)` of `κ'`, by which the matrix of Fock pairings inverts the Gram matrix of
`κ'`, times the inverse of the Gram matrix of `κ` is an integer matrix. -/
lemma GL.exists_weylGram_mul_eq_hookNumber_dual_smul
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h)) :
    ∃ B : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ) ℤ,
      weylGram n κ * B = hookNumber κ' (rankAt n) • 1 := by
  -- The duality `J` is unimodular and carries the Gram matrix of `κ` to that of `κ'`, which the
  -- matrix `F` of Fock pairings inverts up to the hook number of `κ'`.
  obtain ⟨J, K, hJK, -, h_gram, -⟩ := exists_dual_isometry (rowEquivFin n) _ rfl hκ
  let F : Matrix (WeylIndexFamily n κ') (WeylIndexFamily n κ') ℤ :=
    of fun i j ↦ fockPairing ℤ (nablaBasis ℤ n κ' i) (nablaBasis ℤ n κ' j)
  have h_fock : weylGram n κ' * F = hookNumber κ' (rankAt n) • 1 := weylGram_mul_fockPairing
  have h_inv : Kᵀ * Jᵀ = 1 := by rw [← transpose_mul, hJK, transpose_one]
  refine ⟨J * F * Jᵀ, ?_⟩
  calc weylGram n κ * (J * F * Jᵀ) = Kᵀ * Jᵀ * weylGram n κ * (J * F * Jᵀ) := by
        rw [h_inv, Matrix.one_mul]
    _ = Kᵀ * (Jᵀ * weylGram n κ * J * F) * Jᵀ := by simp only [Matrix.mul_assoc]
    _ = hookNumber κ' (rankAt n) • 1 := by
        rw [h_gram, h_fock, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h_inv]

end Duality

/-!
## Integral embedding of a mixed weight into a tensor product with an inverse-transpose twist

The embedding is the product of the multiplication table `New.GL.comulMatrix` of the bases of minor
products and the duality matrix of `New.exists_isDualIsometry`. Here `WeylIndex n κ` is
`WeylIndexFamily (fun _ : Φ ↦ n) κ`, with the same rows `n` at every place.
-/

section MixedCartan

open Finset Matrix Kronecker Fintype «GL»

/-- Without columns in `km`, the exponent `mixedDetExp n km` vanishes. -/
@[simp]
lemma mixedDetExp_zero {Φ : Type _} (n : Type _) [Fintype n] :
    mixedDetExp n (0 : Φ → ℕ → ℕ) = 0 := by
  funext τ
  simp [mixedDetExp]

end MixedCartan

end New

/-!
## The Cartan product in the mixed Weyl module

A splitting `ε : N ⊕ m ≃ n` of the letters `n` gives a product of a vector of weight `kp` in the
letters `N` and a vector of weight `km` in the letters `m`, with values in the mixed weight.

* `New.Rows.HasColumnsBelow`: `card N ≤ card n`, and the weight has no column of height h with
  `card N ≤ h < card n`.
* `New.Rows.cartanProduct`: the product, moved by a tuple `g` of invertible matrices.
* `New.Rows.mixedCartan_mulVec_cartanProduct`: `New.mixedCartan` sends the product to the tensor
  product of the two factors.
-/

namespace New.Rows

open Finset Matrix Fintype Kronecker Sum «GL»

variable {Φ n N m R L : Type} [CommRing R] [Fintype Φ] [DecidableEq Φ] [Fintype n]
  [Fintype N] [Fintype m] {kp km : Φ → ℕ → ℕ} [NormedField L] [IsUltrametricDist L]

/-- A chosen left inverse, with integer entries, of the matrix of `mixedCartan n kp km`. -/
noncomputable def mixedCartanLeftInv {Φ : Type} (n : Type) [Fintype Φ] [DecidableEq Φ] [Fintype n]
    [DecidableEq n] (kp km : Φ → ℕ → ℕ) :
    Matrix (WeylIndex n (mixedWeight n kp km)) (WeylIndex n kp × WeylIndex n km) ℤ :=
  (mixedCartan n kp km).hasLeftInv.choose

/-- `mixedCartan n kp km` embeds the lattice of weight `mixedWeight n kp km` into the tensor product
of the lattices of weights `kp` and `km`. The chosen integer matrix `mixedCartanLeftInv n kp km` is
a left inverse of the matrix of this embedding. -/
lemma mixedCartanLeftInv_mul [DecidableEq n] :
    mixedCartanLeftInv n kp km * (mixedCartan n kp km).matrix = 1 :=
  (mixedCartan n kp km).hasLeftInv.choose_spec

/-- The chosen integral left inverse of `New.mixedCartan` undoes it over any ring. -/
lemma mixedCartanLeftInv_mulVec_mixedCartan_mulVec [DecidableEq n]
    {η : WeylIndex n (mixedWeight n kp km) → R} :
    (mixedCartanLeftInv n kp km).map ((↑) : ℤ → R) *ᵥ
      (mixedCartan n kp km).matrix.map (↑) *ᵥ η = η := by
  rw [← map_intCast_mul_mulVec, mixedCartanLeftInv_mul]
  simp

/-- The Kronecker product `P ⊗ₖ Q` sends the tensor of `a` and `b`, written `(vecMulVec a b)ᵀ.vec`,
to the tensor of `P *ᵥ a` and `Q *ᵥ b`. -/
lemma _root_.Matrix.kronecker_mulVec_vec_transpose_vecMulVec {ι ι' κ κ' S : Type} [CommSemiring S]
    [Fintype ι] [Fintype κ] (P : Matrix ι' ι S) (Q : Matrix κ' κ S) (a : ι → S) (b : κ → S) :
    (P ⊗ₖ Q) *ᵥ (vecMulVec a b)ᵀ.vec = (vecMulVec (P *ᵥ a) (Q *ᵥ b))ᵀ.vec := by
  rw [kronecker_mulVec_vec, transpose_vecMulVec, transpose_vecMulVec, mul_vecMulVec, vecMulVec_mul,
    vecMul_transpose]

/-- The Hermitian product of the tensors of `a` and `b` and of `c` and `d`, each written
`(vecMulVec _ _)ᵀ.vec`, is the product of the Hermitian products of `a` with `c` and of `b`
with `d`. -/
lemma _root_.Matrix.star_vec_transpose_vecMulVec_dotProduct {ι κ S : Type} [CommSemiring S]
    [StarRing S] [Fintype ι] [Fintype κ] (a c : ι → S) (b d : κ → S) :
    star (vecMulVec a b)ᵀ.vec ⬝ᵥ (vecMulVec c d)ᵀ.vec = (star a ⬝ᵥ c) * (star b ⬝ᵥ d) := by
  simp only [dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum, Pi.star_apply, vec,
    transpose_apply, vecMulVec_apply, star_mul', mul_mul_mul_comm]

/-- `New.FitsRanks` holds and `New.schurDetExp` vanishes: `card N ≤ card n`, and `kp τ h = 0` for
every column height `h` with `card N ≤ h < card n`. -/
abbrev HasColumnsBelow {Φ : Type} (n N : Type) [Fintype n] [Fintype N] (kp : Φ → ℕ → ℕ) : Prop :=
  FitsRanks (fun _ : Φ ↦ N) (fun _ : Φ ↦ n) kp ∧
    schurDetExp (fun _ : Φ ↦ N) (fun _ : Φ ↦ n) kp = 0

omit [Fintype Φ] [DecidableEq Φ] in
/-- If `HasColumnsBelow n N kp`, then `kp` fits the ranks (`New.FitsRanks`): `card N ≤ card n`,
and `kp` has no column of height strictly between the two. -/
lemma HasColumnsBelow.fitsRanks (hkp : HasColumnsBelow n N kp) :
    FitsRanks (fun _ : Φ ↦ N) (fun _ : Φ ↦ n) kp :=
  hkp.left

omit [Fintype Φ] [DecidableEq Φ] in
/-- If `HasColumnsBelow n N kp`, then the determinant exponent `New.schurDetExp` of `kp` for
`n × N` matrices is zero. -/
lemma HasColumnsBelow.schurDetExp_eq_zero (hkp : HasColumnsBelow n N kp) :
    schurDetExp (fun _ : Φ ↦ N) (fun _ : Φ ↦ n) kp = 0 :=
  hkp.right

variable [DecidableEq n] [DecidableEq N] [DecidableEq m] (ε : N ⊕ m ≃ n)

/-- The product of a vector of weight `kp` in the letters `N` and a vector of weight `km` in the
letters `m`, for the splitting `ε : N ⊕ m ≃ n` of the letters, moved by `g`: apply the Schur
matrix of the `N`-columns of `g` to the first and that of the `m`-columns of the inverse
transpose of `g` to the second, take the tensor product, and apply the left inverse of
`mixedCartan`. -/
noncomputable def cartanProduct (g : Φ → GL n R) :
    (WeylIndex N kp → R) →ₗ[R] (WeylIndex m km → R) →ₗ[R] WeylIndex n (mixedWeight n kp km) → R :=
  ((vecMulVecBilin R R).compl₁₂ (schur kp fun τ : Φ ↦ (g τ).val.submatrix id (ε ∘ inl)).mulVecLin
      (schur km fun τ : Φ ↦ (g τ)⁻¹.valᵀ.submatrix id (ε ∘ inr)).mulVecLin).compr₂
    (((mixedCartanLeftInv n kp km).map (↑)).mulVecLin ∘ₗ
      LinearMap.pi fun p : WeylIndex n kp × WeylIndex n km ↦ entryLinearMap R R p.1 p.2)

omit [DecidableEq N] [DecidableEq m] in
/-- `cartanProduct ε g y η` is the left inverse of `New.mixedCartan` applied to the tensor
product of the Schur images of `y` and `η`. -/
lemma cartanProduct_apply (g : Φ → GL n R) (y : WeylIndex N kp → R) (η : WeylIndex m km → R) :
    cartanProduct ε g y η = (mixedCartanLeftInv n kp km).map (↑) *ᵥ
      (vecMulVec (schur kp (fun τ : Φ ↦ (g τ).val.submatrix id (ε ∘ inl)) *ᵥ y)
        (schur km (fun τ : Φ ↦ (g τ)⁻¹.valᵀ.submatrix id (ε ∘ inr)) *ᵥ η))ᵀ.vec :=
  rfl

omit [DecidableEq n] in
/-- For a weight that is `HasColumnsBelow`, the Schur matrices are multiplicative with no
determinant factor: `S(A) S(B) = S(A B)` for `n × N` matrices `A τ` and square matrices `B τ`. -/
lemma HasColumnsBelow.schur_mul_schur (hkp : HasColumnsBelow n N kp) (A : Φ → Matrix n N R)
    (B : Φ → Matrix N N R) : schur kp A * schur kp B = schur kp fun τ : Φ ↦ A τ * B τ := by
  simp [schur_mul_right hkp.fitsRanks, hkp.schurDetExp_eq_zero]

/-- For weights that are `HasColumnsBelow`, a ring homomorphism `f` from `ℂ` to a field `K`, applied
entrywise, commutes with the product at `g = 1`. -/
lemma map_cartanProduct (hkp : HasColumnsBelow n N kp) (hkm : HasColumnsBelow n m km)
    (ε : N ⊕ m ≃ n) {K : Type} [Field K] (y : WeylIndex N kp → ℂ)
    (η : WeylIndex m km → ℂ) (f : ℂ →+* K) :
    f ∘ cartanProduct ε 1 y η = cartanProduct ε 1 (f ∘ y) (f ∘ η) := by
  ext p
  simp [cartanProduct, ← mul_inclMatrix, ← map_inclMatrix f, schur_map hkp.fitsRanks,
    schur_map hkm.fitsRanks, dotProduct, mulVec, vecMulVec_apply]

/-- Let `Φ` be a finite index type of factors, let `ε : N ⊕ m ≃ n` split the finite letter type
`n` into `N` and `m`, and let weights `kp`, `km : Φ → ℕ → ℕ` satisfy `HasColumnsBelow n N kp` and
`HasColumnsBelow n m km` (`card N ≤ card n` with no column of height `h` satisfying
`card N ≤ h < card n`, and likewise for `m`, `km`). Over a field `K` of characteristic zero, let
`u : Φ → GL N K` and `w : Φ → GL m K`, and let `y` and `η` be the images of the standard evaluation
vectors `weylEval` (at `permArray` of `rowEquivFin`) under `schur kp (fun τ ↦ (u τ).val)` and
`schur km (fun τ ↦ (w τ).val)`. Then the tensor product of
`schur kp (fun _ ↦ inclMatrix K (ε ∘ inl)) *ᵥ y` and
`schur km (fun _ ↦ inclMatrix K (ε ∘ inr)) *ᵥ η` (written `(vecMulVec _ _)ᵀ.vec`) lies in the image
of `(mixedCartan n kp km).matrix.map (↑) *ᵥ ·`: it equals
`(mixedCartan n kp km).matrix.map (↑) *ᵥ v` for some `v : WeylIndex n (mixedWeight n kp km) → K`.
-/
private lemma exists_mixedCartan_mulVec_eq_tensor_weylEval
    (hkp : HasColumnsBelow n N kp) (hkm : HasColumnsBelow n m km)
    {K : Type} [Field K] [CharZero K] (u : Φ → GL N K) (w : Φ → GL m K) :
    ∃ v : WeylIndex n (mixedWeight n kp km) → K,
      (vecMulVec
        (schur kp (fun _ : Φ ↦ inclMatrix K (ε ∘ inl)) *ᵥ
          (schur kp (fun τ : Φ ↦ (u τ).val) *ᵥ weylEval (fun _ : Φ ↦ N) kp
            (permArray fun (τ : Φ) (i : N) ↦ (rowEquivFin (fun _ : Φ ↦ N) τ i : ℕ))))
        (schur km (fun _ : Φ ↦ inclMatrix K (ε ∘ inr)) *ᵥ
          (schur km (fun τ : Φ ↦ (w τ).val) *ᵥ weylEval (fun _ : Φ ↦ m) km
            (permArray fun (τ : Φ) (i : m) ↦ (rowEquivFin (fun _ : Φ ↦ m) τ i : ℕ)))))ᵀ.vec =
        (mixedCartan n kp km).matrix.map (↑) *ᵥ v := by
  -- `δ` puts the letters of `N` first, in order, and those of `m` last, in reverse order;
  -- `g τ` is the block matrix of `u τ` and `(w τ)ᵀ⁻¹`, with rows along `ε` and columns along `δ`.
  have h_card : card N + card m = card n := by simp [← card_congr ε]
  let δ : N ⊕ m ≃ n :=
    (((equivFin N).sumCongr ((equivFin m).trans Fin.revPerm)).trans finSumFinEquiv).trans
      ((finCongr h_card).trans (equivFin n).symm)
  have h_unit (τ : Φ) : IsUnit (reindex ε δ (fromBlocks (u τ).val 0 0 (w τ).valᵀ⁻¹)) := by simp
  let g (τ : Φ) : GL n K := (h_unit τ).unit
  -- The tensor is the image under `mixedCartan` of the translate by `g` of the evaluation vector.
  refine ⟨weylRep (mixedWeight n kp km) (mixedDetExp n km) g *ᵥ
    weylEval (fun _ : Φ ↦ n) (mixedWeight n kp km)
      (permArray fun (_ : Φ) (a : n) ↦ (equivFin n a).val), ?_⟩
  rw [MixedCartanEmbedding.intertwines, MixedCartanEmbedding.top]
  -- Each coordinate is a product of minors; compare the entries of the matrices, block by block.
  -- The columns read lie in the block of `N`, or of `m`, because `kp` and `km` are
  -- `HasColumnsBelow`.
  ext
  simp [hkp, hkm, g, inclMatrix, ← card_congr ε,
    schur_mulVec_weylEval_of_schurDetExp_eq_zero,
    inv_fromBlocks_zero₂₁_of_isUnit_iff, Matrix.one_apply, vecMulVec_apply, kronecker_mulVec_vec,
    mul_vecMulVec, vecMulVec_mul, vecMul_transpose, weylEvalAt]
  unfold weylEval nablaBasis tableauPoly minor
  simp only [Function.comp_apply, map_prod, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map,
    of_apply, MvPolynomial.eval_X]
  -- Each side is the product of the minors of the `N`-block and of the `m`-block, in the two
  -- orders; `congr!` matches them entry by entry, and each entry is closed by the case split on
  -- the block of `ε.symm`.
  refine (mul_comm _ _).trans ?_
  congr!
  all_goals
    simp [← ε.symm_apply_eq, permArray, reindex_equiv δ, δ]
    rcases ε.symm _ with i | i
    · simp
      grind [univ.sum_eq_zero, Fin]
    · simp
      grind [univ.sum_eq_zero, Fin]

/-- Let `ε : N ⊕ m ≃ n` split the letters. Let `kp` satisfy `HasColumnsBelow n N kp`:
`card N ≤ card n` and `kp` has no columns of height `h` with `card N ≤ h < card n`; let `km`
likewise satisfy `HasColumnsBelow n m km`. Let `K` be a field of characteristic zero, `y` a vector
of weight `kp` in the letters `N` and `η` one of weight `km` in `m`, and take the images of `y` and
`η` under the Schur matrices of `inclMatrix K (ε ∘ inl)` and `inclMatrix K (ε ∘ inr)`. Then the
matrix of the embedding `mixedCartan n kp km` sends `cartanProduct ε 1 y η`, which is its left
inverse applied to the tensor product of these images, back to that tensor product (written
`(vecMulVec _ _)ᵀ.vec`), so the left inverse loses nothing. -/
lemma mixedCartan_mulVec_cartanProduct {Φ n N m : Type} [Fintype Φ] [DecidableEq Φ] [Fintype n]
    [DecidableEq n] [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m] {kp km : Φ → ℕ → ℕ}
    (hkp : HasColumnsBelow n N kp) (hkm : HasColumnsBelow n m km)
    (ε : N ⊕ m ≃ n) {K : Type} [Field K] [CharZero K] (y : WeylIndexFamily (fun _ : Φ ↦ N) kp → K)
    (η : WeylIndexFamily (fun _ : Φ ↦ m) km → K) :
    (mixedCartan n kp km).matrix.map (↑) *ᵥ cartanProduct ε 1 y η =
      (vecMulVec (schur kp (fun _ : Φ ↦ inclMatrix K (ε ∘ inl)) *ᵥ y)
        (schur km (fun _ : Φ ↦ inclMatrix K (ε ∘ inr)) *ᵥ η))ᵀ.vec := by
  -- Both sides are bilinear in `(y, η)`; `T` is the right side. By `ext_schur_weylEval` it suffices
  -- to take for `y` and `η` the translates of evaluation vectors by invertible `u` and `w`, where
  -- `exists_mixedCartan_mulVec_eq_tensor_weylEval` puts `T y η` in the image of `mixedCartan`.
  let T : (WeylIndexFamily (fun _ : Φ ↦ N) kp → K) →ₗ[K] (WeylIndexFamily (fun _ : Φ ↦ m) km → K)
    →ₗ[K]
      WeylIndex n kp × WeylIndex n km → K :=
    ((vecMulVecBilin K K).compl₁₂ (schur kp fun _ : Φ ↦ inclMatrix K (ε ∘ inl)).mulVecLin
      (schur km fun _ : Φ ↦ inclMatrix K (ε ∘ inr)).mulVecLin).compr₂
        (.pi fun p : WeylIndex n kp × WeylIndex n km ↦ entryLinearMap K K p.1 p.2)
  have h_T (y' : WeylIndexFamily (fun _ : Φ ↦ N) kp → K)
    (η' : WeylIndexFamily (fun _ : Φ ↦ m) km → K) :
      T y' η' = (vecMulVec (schur kp (fun _ : Φ ↦ inclMatrix K (ε ∘ inl)) *ᵥ y')
        (schur km (fun _ : Φ ↦ inclMatrix K (ε ∘ inr)) *ᵥ η'))ᵀ.vec :=
    rfl
  suffices h_bilin :
      (cartanProduct ε 1).compr₂ ((mixedCartan n kp km).matrix.map (↑)).mulVecLin = T by
    exact (LinearMap.congr_fun₂ h_bilin y η).trans (h_T y η)
  refine ext_schur_weylEval (rowEquivFin fun _ : Φ ↦ N) fun u ↦
    ext_schur_weylEval (rowEquivFin fun _ : Φ ↦ m) fun w ↦ ?_
  set y : WeylIndexFamily (fun _ : Φ ↦ N) kp → K := schur kp (fun τ : Φ ↦ (u τ).val) *ᵥ
    weylEval (fun _ : Φ ↦ N) kp
      (permArray fun (τ : Φ) (i : N) ↦ (rowEquivFin (fun _ : Φ ↦ N) τ i : ℕ)) with hy
  set η : WeylIndexFamily (fun _ : Φ ↦ m) km → K := schur km (fun τ : Φ ↦ (w τ).val) *ᵥ
    weylEval (fun _ : Φ ↦ m) km
      (permArray fun (τ : Φ) (i : m) ↦ (rowEquivFin (fun _ : Φ ↦ m) τ i : ℕ)) with hη
  obtain ⟨v, h_range⟩ : ∃ v : WeylIndex n (mixedWeight n kp km) → K,
      T y η = (mixedCartan n kp km).matrix.map (↑) *ᵥ v :=
    exists_mixedCartan_mulVec_eq_tensor_weylEval ε hkp hkm u w
  -- At `g = 1` the Schur matrices in `cartanProduct` are those of the inclusions of the letters.
  have h_one : cartanProduct ε 1 y η = (mixedCartanLeftInv n kp km).map (↑) *ᵥ T y η := by
    rw [cartanProduct_apply, h_T]
    simp [inclMatrix]
  -- On the image of `mixedCartan` the left inverse undoes `mixedCartan`.
  calc ((cartanProduct ε 1).compr₂ ((mixedCartan n kp km).matrix.map (↑)).mulVecLin) y η
      = (mixedCartan n kp km).matrix.map (↑) *ᵥ cartanProduct ε 1 y η := rfl
    _ = T y η := by rw [h_one, h_range, mixedCartanLeftInv_mulVec_mixedCartan_mulVec]

/-- Let `ε : N ⊕ m ≃ n` split the letters, suppose `kp` and `km` satisfy `HasColumnsBelow`
(`card N ≤ card n` with `kp τ h = 0` for `card N ≤ h < card n`, likewise for `m`, `km`), and let `K`
be a field of characteristic zero. Take `y` of weight `kp`, `η` of weight `km`, and
`g : Φ → GL n K`. Then `weylRep` of `g` for the weight `mixedWeight n kp km` (column multiplicities
`kp τ i + km τ (card n - i)`), twisted by `∏_τ det(g_τ)^(-∑_{1 ≤ i < card n} km τ i)` and applied to
`cartanProduct ε 1 y η`, equals `cartanProduct ε g y η`, where the Schur matrices of the `N`-columns
of `g` and of the `m`-columns of `g⁻ᵀ` first act on `y` and `η`. -/
lemma weylRep_mulVec_cartanProduct (hkp : HasColumnsBelow n N kp) (hkm : HasColumnsBelow n m km)
    (ε : N ⊕ m ≃ n) {K : Type} [Field K] [CharZero K] (y : WeylIndex N kp → K)
    (η : WeylIndex m km → K) (g : Φ → GL n K) :
    weylRep (mixedWeight n kp km) (mixedDetExp n km) g *ᵥ cartanProduct ε 1 y η =
      cartanProduct ε g y η := by
  -- `MixedCartanEmbedding.intertwines` moves `g` across `mixedCartan`, and
  -- `mixedCartan_mulVec_cartanProduct` computes the vector it then acts on.
  have h_image : (mixedCartan n kp km).matrix.map (↑) *ᵥ weylRep (mixedWeight n kp km)
      (mixedDetExp n km) g *ᵥ cartanProduct ε 1 y η =
        (vecMulVec (schur kp (fun τ : Φ ↦ (g τ).val.submatrix id (ε ∘ inl)) *ᵥ y)
          (schur km (fun τ : Φ ↦ (g τ)⁻¹.valᵀ.submatrix id (ε ∘ inr)) *ᵥ η))ᵀ.vec := by
    calc _ = schur kp (fun τ : Φ ↦ (g τ).val) ⊗ₖ schur km (fun τ : Φ ↦ (g τ)⁻¹.valᵀ) *ᵥ
            (mixedCartan n kp km).matrix.map (↑) *ᵥ cartanProduct ε 1 y η := by
          rw [MixedCartanEmbedding.intertwines]
      _ = (vecMulVec
            (schur kp (fun τ : Φ ↦ (g τ).val) *ᵥ schur kp (fun _ : Φ ↦ inclMatrix K (ε ∘ inl)) *ᵥ y)
            (schur km (fun τ : Φ ↦ (g τ)⁻¹.valᵀ) *ᵥ
              schur km (fun _ : Φ ↦ inclMatrix K (ε ∘ inr)) *ᵥ η))ᵀ.vec := by
          rw [mixedCartan_mulVec_cartanProduct hkp hkm, kronecker_mulVec_vec_transpose_vecMulVec]
      _ = _ := by
          -- `S(g) S(ι) = S(g ι)`, and `g ι` is the block of columns of `g` picked by the inclusion.
          simp only [mulVec_mulVec, ← schur_mul_left hkp.fitsRanks, ← schur_mul_left hkm.fitsRanks,
            mul_inclMatrix]
  rw [cartanProduct_apply ε g, ← h_image, mixedCartanLeftInv_mulVec_mixedCartan_mulVec]

/-- Let ε : N ⊕ m ≃ n split the letters, and let `kp`, `km` satisfy `HasColumnsBelow`: card N, card
m ≤ card n, and there are no columns of height from card N (resp. card m) up to below card n. Then
for y, η of weights kp, km, the squared Gram norm `New.weylNormSq` of their product
`cartanProduct ε 1 y η` at g = 1 is `weylNormSq y * weylNormSq η`. -/
lemma weylNormSq_cartanProduct (hkp : HasColumnsBelow n N kp) (hkm : HasColumnsBelow n m km)
    (ε : N ⊕ m ≃ n) (y : WeylIndex N kp → ℂ) (η : WeylIndex m km → ℂ) :
    weylNormSq (cartanProduct ε 1 y η) = weylNormSq y * weylNormSq η := by
  -- `mixedCartan` is an isometry (`gram_eq`) that sends the product to the tensor of the images
  -- `a` of `y` and `b` of `η` (`mixedCartan_mulVec_cartanProduct`). The Gram form of the tensor
  -- product factors, and the inclusions of the letters keep each squared norm.
  let c : WeylIndex n (mixedWeight n kp km) → ℂ := cartanProduct ε 1 y η
  let G : Matrix (WeylIndex n kp × WeylIndex n km) (WeylIndex n kp × WeylIndex n km) ℂ :=
    (weylGram (fun _ : Φ ↦ n) kp).map (↑) ⊗ₖ (weylGram (fun _ : Φ ↦ n) km).map (↑)
  let M : Matrix (WeylIndex n kp × WeylIndex n km) (WeylIndex n (mixedWeight n kp km)) ℂ :=
    (mixedCartan n kp km).matrix.map (↑)
  let a : WeylIndex n kp → ℂ := schur kp (fun _ : Φ ↦ inclMatrix ℂ (ε ∘ inl)) *ᵥ y
  let b : WeylIndex n km → ℂ := schur km (fun _ : Φ ↦ inclMatrix ℂ (ε ∘ inr)) *ᵥ η
  have h_gram : (weylGram (fun _ : Φ ↦ n) (mixedWeight n kp km)).map (↑) = Mᴴ * G * M := by
    rw [← (mixedCartan n kp km).gram_eq]
    ext i j
    simp [M, G, Matrix.mul_apply]
  -- An inclusion `ι` of letters has `ιᴴ ι = 1`, so `S(ι)ᴴ G S(ι) = G S(ιᴴ ι) = G`.
  have h_norm {k : Type} [Fintype k] [DecidableEq k] {κ : Φ → ℕ → ℕ} (hκ : HasColumnsBelow n k κ)
      {f : k → n} (hf : f.Injective) (v : WeylIndex k κ → ℂ) :
      weylNormSq (schur κ (fun _ : Φ ↦ inclMatrix ℂ f) *ᵥ v) = weylNormSq v := by
    have h_incl : (inclMatrix ℂ f)ᴴ * inclMatrix ℂ f = 1 := inclMatrix_gram_eq_one hf
    simp [weylNormSq, star_mulVec_dotProduct, schur_conjTranspose_weylGram_schur hκ.fitsRanks,
      hκ.schurDetExp_eq_zero, h_incl, schur_one]
  calc weylNormSq c
      = (star (M *ᵥ c) ⬝ᵥ G *ᵥ M *ᵥ c).re := by
        rw [weylNormSq, h_gram]
        simp only [star_mulVec_dotProduct, mulVec_mulVec, Matrix.mul_assoc]
    _ = (star (vecMulVec a b)ᵀ.vec ⬝ᵥ G *ᵥ (vecMulVec a b)ᵀ.vec).re := by
        rw [mixedCartan_mulVec_cartanProduct hkp hkm]
    _ = weylNormSq a * weylNormSq b := by
        rw [kronecker_mulVec_vec_transpose_vecMulVec, star_vec_transpose_vecMulVec_dotProduct,
          ← coe_weylNormSq, ← coe_weylNormSq, ← Complex.ofReal_mul, Complex.ofReal_re]
    _ = weylNormSq y * weylNormSq η := by
        rw [h_norm hkp (ε.injective.comp inl_injective),
          h_norm hkm (ε.injective.comp inr_injective)]

end New.Rows
