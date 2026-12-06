module

public import Strip.New.Strip.Cover.FixerCols
public import Strip.New.Strip.Cover.SmoothLoewner

set_option autoImplicit false

/-! # The node point in `C`-form, at a fixer

With `C = Λ⁻¹Z_E` (`Z_E = 𝔉(γ)E`) and `𝔎 = Λ⁻¹𝔉(γ)X`, split `𝔎 = C·A + p` with `A = C⁺𝔎` and
`p = 𝔎 − CC⁺𝔎 ⊥ range C` (`perpPart`, `conjTranspose_mul_perpPart`). Then
* `lam_hatY_split`: `Λ⁻¹Ŷ(y) = C·(𝒴(y) + A) + p` (the recentred `𝒴̃ = 𝒴 + A`);
* **`lam_hatY_fixer_split`**: at `f ∈ besselFixer` with explicit columns `(H, Y, B, C_f)`,
  `Λ⁻¹Ŷ(f⁻¹y)Hᴴ = Λ⁻¹Ŷ(y) + C·W + p(Hᴴ − 1)` with `W = −Y Hᴴ + A(Hᴴ − 1)`, and **`W = Bᴴ + A(Hᴴ − 1)`**
  (`−Y Hᴴ = Bᴴ`, `fixer_Y_eq`). The `A(Hᴴ − 1)` part is the `e₀` term that recentring removes.
-/

@[expose] public section

noncomputable section
open Matrix

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar

variable {m r k : Type*} [Fintype m] [Fintype r] [DecidableEq r]

/-- `C⁺ = (CᴴC)⁻¹Cᴴ`. -/
def cplus (C : Matrix m r ℂ) : Matrix r m ℂ := (Cᴴ * C)⁻¹ * Cᴴ

/-- `p = K − CC⁺K`. -/
def perpPart (C : Matrix m r ℂ) (K : Matrix m k ℂ) : Matrix m k ℂ := K - C * (cplus C * K)

lemma split_perp (C : Matrix m r ℂ) (K : Matrix m k ℂ) : K = C * (cplus C * K) + perpPart C K := by
  rw [perpPart]; abel

lemma conjTranspose_mul_perpPart (C : Matrix m r ℂ) (hC : IsUnit (Cᴴ * C).det)
    (K : Matrix m k ℂ) : Cᴴ * perpPart C K = 0 := by
  rw [perpPart, Matrix.mul_sub, cplus, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc (Cᴴ * C), mul_nonsing_inv _ hC, Matrix.one_mul, sub_self]

variable {𝔰 : Shape}

/-- **`Λ⁻¹Ŷ = C(𝒴 + A) + p`**: `C = L𝔉E`, `𝔎 = L𝔉X`, `A = C⁺𝔎`, `p = perpPart C 𝔎`. -/
theorem lam_hatY_split (L : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) ℂ) (γ y : 𝔰.G₁) :
    L * hatY γ y = (L * (fRows γ * 𝔰.isotropicCols)) *
        (canonY y + cplus (L * (fRows γ * 𝔰.isotropicCols)) * (L * (fRows γ * 𝔰.definiteCols))) +
      perpPart (L * (fRows γ * 𝔰.isotropicCols)) (L * (fRows γ * 𝔰.definiteCols)) := by
  rw [Matrix.mul_add, add_assoc, ← split_perp, hatY, Matrix.mul_add]
  simp only [Matrix.mul_assoc]

/-- `Y = −Bᴴ H` for the explicit fixer columns (`f = u(q)h`): `Y Hᴴ = −Bᴴ`. -/
theorem fixer_Y_eq {f : 𝔰.G₁} (hf : f ∈ besselFixer) : fcY f * (fcH f)ᴴ = -(fcB f)ᴴ := by
  obtain ⟨q, h, hq⟩ := exists_embedH_eq_of_fix_frameCols
    (mul_frameCols_of_mem_besselFixer (inv_mem hf))
  have hinv : (embedH h)⁻¹ = embedH h⁻¹ := (map_inv (toBesselH 𝔰 1) h).symm
  have hf' : f = unipotentOf q * embedH h⁻¹ := by
    rw [← hinv, ← hq]; group
  have hu' : h.val.val * (h⁻¹ : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)).val.val = 1 := by
    rw [← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel]; rfl
  have hun : ((h⁻¹ : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)).val.val)ᴴ * (h⁻¹ : U _).val.val = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroupOf_iff.1 (h⁻¹).property
  set H := (h⁻¹ : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)).val.val
  have hval : f.val.val = (unipotentOf q).val.val * (embedH h⁻¹).val.val := by
    rw [hf']; rfl
  have hX : f.val.val * 𝔰.definiteCols = 𝔰.definiteCols * H + 𝔰.isotropicCols * (q.1 * H) := by
    rw [hval, Matrix.mul_assoc, embedH_mul_definiteCols, ← Matrix.mul_assoc,
      unipotentOf_mul_definiteCols, Matrix.add_mul, Matrix.mul_assoc]
  have hD : f.val.val * 𝔰.dualCols = 𝔰.dualCols + 𝔰.definiteCols * (-q.1ᴴ) +
      𝔰.isotropicCols * (skewOfReal q.2 - (2⁻¹ : ℂ) • (q.1 * q.1ᴴ)) := by
    rw [hval, Matrix.mul_assoc, embedH_mul_dualCols, unipotentOf_mul_dualCols, Matrix.mul_neg]
    abel
  have eH : fcH f = H := by
    rw [fcH, Matrix.mul_assoc, hX, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, XX, XE,
      Matrix.one_mul, Matrix.zero_mul, add_zero]
  have eY : fcY f = q.1 * H := by
    rw [fcY, Matrix.mul_assoc, hX, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, EX, EE,
      Matrix.one_mul, Matrix.zero_mul, zero_add]
  have eB : fcB f = -q.1ᴴ := by
    rw [fcB, Matrix.mul_assoc, hD, Matrix.mul_add, Matrix.mul_add, XD, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, XX, XE, Matrix.one_mul, Matrix.zero_mul, zero_add, add_zero]
  have hHH : H * Hᴴ = 1 := by
    have := (fixerCols_spec hf).1; rwa [eH] at this
  rw [eH, eY, eB, Matrix.mul_assoc, hHH, Matrix.mul_one, conjTranspose_neg,
    conjTranspose_conjTranspose, neg_neg]

/-- **The node offset in `C`-form at a fixer.** -/
theorem lam_hatY_fixer_split (L : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) ℂ) (γ : 𝔰.G₁)
    {f : 𝔰.G₁} (hf : f ∈ besselFixer) (y : 𝔰.G₁) :
    let C := L * (fRows γ * 𝔰.isotropicCols)
    let K := L * (fRows γ * 𝔰.definiteCols)
    L * hatY γ (f⁻¹ * y) * (fcH f)ᴴ = L * hatY γ y +
      (C * (-(fcY f * (fcH f)ᴴ) + cplus C * K * ((fcH f)ᴴ - 1)) +
        perpPart C K * ((fcH f)ᴴ - 1)) := by
  intro C K
  obtain ⟨hHH, hHu, hE, hX, -⟩ := fixerCols_spec hf
  have h := hatY_inv_mul_of_cols (Hi := (fcH f)ᴴ) hHH hE hX γ y
  rw [Matrix.mul_assoc, h, Matrix.mul_add]
  congr 1
  have hK := split_perp C K
  simp only [C, K] at hK ⊢
  have e1 : L * (fRows γ * 𝔰.definiteCols * ((fcH f)ᴴ - 1)) =
      L * (fRows γ * 𝔰.definiteCols) * ((fcH f)ᴴ - 1) := by simp only [Matrix.mul_assoc]
  have e2 : L * (fRows γ * 𝔰.isotropicCols * fcY f * (fcH f)ᴴ) =
      L * (fRows γ * 𝔰.isotropicCols) * (fcY f * (fcH f)ᴴ) := by
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_sub, e1, e2]
  conv_lhs => rw [hK]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_assoc]
  abel

end New.Strip34.Cover
