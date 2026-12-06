module

public import Strip.New.Strip.Cover.ClassSatLevi
public import Strip.New.Strip.Cover.ClassSatSplit

set_option autoImplicit false

/-! # Theorem A.3 transport pieces and `hΩdet` modulo the base decomposition

* `embedH_mul_unipotentOf`: `embedH h · n(a,b) = n(a hᴴ, b) · embedH h`.
* `InLeviBall.conj_embedH`: Levi balls are stable under `embedH`-conjugation (same radius).
* `exists_embedH_mul_unipotentOf_inv`: every fixer element is `embedH h · n(q)⁻¹`; in particular
  `k₀ f k₀⁻¹` for `k₀, f ∈ besselFixer`.
* `inLeviBall_absorb` (the k₀-frame step): `u · embedH h · (embedH h' · v · g) =
  (u · v′) · embedH (h h') · g` with `v′ = embedH h · v · (embedH h)⁻¹`, so the Levi radii add.
* `Rw := 1` and `(Rw + 2R_cap + 2)² ≤ ρ¹⁰` (`Rw_le`: `Rw ≤ ρ⁵ − 2R_cap − 2`).
* `hΩdet_of_decomp`: the `hΩdet` field of `split_of_tubeCap86`, generic in the base set, from a
  per-point decomposition `(t x)⁻¹ z = u_base · u_cap · embedH h · g` (the `hbase` + capture input).
-/

@[expose] public section

noncomputable section

open Matrix Matrix.Norms.L2Operator

namespace New.Strip34.Cover

open New.RealPlace New.BesselSystem Shape New.ShearHaar

section generic

variable {𝔰 : Shape}

lemma definiteCols_mul_embedH (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
    𝔰.definiteColsᴴ * (embedH h).val.val = h.val.val * 𝔰.definiteColsᴴ := by
  rw [coe_embedH, actOnCols]
  simp [Matrix.mul_add, Matrix.mul_sub, ← Matrix.mul_assoc, conjTranspose_definiteCols_mul_self]

lemma dualCols_mul_embedH (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
    𝔰.dualColsᴴ * (embedH h).val.val = 𝔰.dualColsᴴ := by
  rw [coe_embedH, actOnCols]
  simp [Matrix.mul_add, Matrix.mul_sub, ← Matrix.mul_assoc, dualCols_definiteCols]

/-- **embedH-conjugation of `n(q)`**: `embedH h · n(a,b) = n(a hᴴ, b) · embedH h`. -/
lemma embedH_mul_unipotentOf (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (q : 𝔰.UnipotentParams) :
    embedH h * unipotentOf q = unipotentOf (q.1 * (h.val.val)ᴴ, q.2) * embedH h := by
  have hu := mem_unitary_of_U h
  have h1 : (h.val.val)ᴴ * h.val.val = 1 := by
    rw [← star_eq_conjTranspose]; exact Unitary.star_mul_self_of_mem hu
  have h1' : ∀ M : Matrix 𝔰.κ 𝔰.BesselIndex ℂ, (h.val.val)ᴴ * (h.val.val * M) = M := by
    intro M; rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hX : ∀ {k : Type} [Fintype k] (M : Matrix (Fin 𝔰.ϱ) k ℂ),
      (embedH h).val.val * (𝔰.isotropicCols * M) = 𝔰.isotropicCols * M := by
    intro k _ M; rw [← Matrix.mul_assoc, embedH_mul_isotropicCols]
  have hW : ∀ M : Matrix 𝔰.κ 𝔰.BesselIndex ℂ,
      (embedH h).val.val * (𝔰.definiteCols * M) = 𝔰.definiteCols * (h.val.val * M) := by
    intro M; rw [← Matrix.mul_assoc, embedH_mul_definiteCols, Matrix.mul_assoc]
  have hWE := definiteCols_mul_embedH h
  have hDE := dualCols_mul_embedH h
  refine Subtype.ext (Units.ext ?_)
  change (embedH h).val.val * (unipotentOf q).val.val =
    (unipotentOf (q.1 * (h.val.val)ᴴ, q.2)).val.val * (embedH h).val.val
  simp only [val_unipotentOf_coe]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_assoc, hX, hW, hWE, hDE, conjTranspose_mul,
    conjTranspose_conjTranspose, h1', Matrix.mul_smul, Matrix.smul_mul]

lemma embedH_conj_unipotentOf_inv (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (q : 𝔰.UnipotentParams) :
    embedH h * (unipotentOf q)⁻¹ * (embedH h)⁻¹ =
      (unipotentOf (q.1 * (h.val.val)ᴴ, q.2))⁻¹ := by
  have e : embedH h * unipotentOf q * (embedH h)⁻¹ = unipotentOf (q.1 * (h.val.val)ᴴ, q.2) := by
    rw [embedH_mul_unipotentOf, mul_inv_cancel_right]
  rw [← e]; group

/-- Levi balls are stable under `embedH`-conjugation. -/
theorem InLeviBall.conj_embedH {Q : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ} {R : ℝ} {u : 𝔰.G₁}
    (hu : InLeviBall Q R u) (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
    InLeviBall Q R (embedH h * u * (embedH h)⁻¹) := by
  obtain ⟨q, Y, S, rfl, hq1, hq2, hY, hS⟩ := hu
  refine ⟨(q.1 * (h.val.val)ᴴ, q.2), Y * (h.val.val)ᴴ, S, embedH_conj_unipotentOf_inv h q,
    by simp [hq1, Matrix.mul_assoc], hq2, ?_, hS⟩
  have hn : ‖(h.val.val)ᴴ‖ ≤ 1 := by
    rw [l2_opNorm_conjTranspose]; exact norm_le_one_of_mem_unitary (mem_unitary_of_U h)
  calc ‖Y * (h.val.val)ᴴ‖ ≤ ‖Y‖ * ‖(h.val.val)ᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ R * 1 := mul_le_mul hY hn (norm_nonneg _) ((norm_nonneg _).trans hY)
    _ = R := mul_one R

/-- Every fixer element is `embedH h · n(q)⁻¹`. -/
theorem exists_embedH_mul_unipotentOf_inv {f : 𝔰.G₁} (hf : f ∈ besselFixer) :
    ∃ (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (q : 𝔰.UnipotentParams), f = embedH h * (unipotentOf q)⁻¹ := by
  obtain ⟨q, h, hq⟩ := exists_embedH_eq_of_fix_frameCols (mul_frameCols_of_mem_besselFixer hf)
  exact ⟨h, q, by rw [← hq]; group⟩

end generic

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁}

local notation "Mϱ" => Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ

lemma Rcap_nonneg : 0 ≤ Rcap D := Real.sqrt_nonneg _

/-- **`hΩdet` modulo the base decomposition** (Theorem A, generic in the base set `Bs`).
`hdec` is the A.3 output: `(t x)⁻¹ z = u_b · u_c · embedH h · g` with `u_b` in the base Levi ball
(radius `R_w`, the `hbase` input) and `u_c` in the capture Levi ball (radius `2R_cap + 2`). -/
theorem hΩdet_of_decomp (B : SliceBase D γ) {ρ' : ℝ} {b : SliceBase D γ}
    {s : SliceShear D ρ' b} (c : CellInputP s) (hCE : ∀ x, c.CE x = CEk b x) (p : PieceIdx c)
    {X : Type*} (t : X → D.shape.G₁) (Bs : Set X) (Ω : Set D.shape.G₁)
    {Rw : ℝ} (hw0 : 0 ≤ Rw) (hRw : (Rw + 2 * Rcap D + 2) ^ 2 ≤ ρ D ^ 10)
    (hdec : ∀ x ∈ Bs, ∀ z ∈ Ω, ∃ (ub uc g : D.shape.G₁) (h : U (1 : Matrix D.shape.κ D.shape.κ ℂ)),
      (t x)⁻¹ * z = ub * uc * embedH h * g ∧
      InLeviBall ((((c.Qgl p)⁻¹ : GL (Fin D.shape.ϱ) ℂ)) : Mϱ) Rw ub ∧
      InLeviBall ((((c.Qgl p)⁻¹ : GL (Fin D.shape.ϱ) ℂ)) : Mϱ) (2 * Rcap D + 2) uc ∧
      g ∈ frameBox (ρ D + 1) ∧ besselLength (gramSection B.Z * g) ≤ ρ D + 1) :
    ∀ x ∈ Bs, ∀ z ∈ Ω, (dualGram ((t x)⁻¹ * z)).det.re ≤ capExp86 D γ := by
  intro x hx z hz
  obtain ⟨ub, uc, g, h, he, hb, hc, hg, hlen⟩ := hdec x hx z hz
  have hc0 : (0 : ℝ) ≤ 2 * Rcap D + 2 := by linarith [Rcap_nonneg (D := D)]
  have hlev := InLeviBall.mul hw0 hc0 hb hc
  have hU : ub * uc ∈ besselU0 := by
    obtain ⟨q, -, -, hq, -⟩ := hlev
    rw [hq]; exact inv_mem (unipotentOf_mem_besselU0 q)
  have hR : (Rw + (2 * Rcap D + 2)) ^ 2 ≤ ρ D ^ 10 := by
    convert hRw using 2; ring
  rw [he, capExp86_eq]
  exact det_dualGram_le_of_base_slice_num1 B c hCE p (by linarith) hR hU h hlev hg hlen

end New.Strip34.Cover
