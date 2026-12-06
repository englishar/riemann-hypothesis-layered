module

public import Strip.New.Strip.Cover.SliceDet
public import Strip.New.Strip.Lift

set_option autoImplicit false

/-! # Cover (part 9): canonical coordinates on the group, the region shape

Theorem 1.1 (2)–(3)

* `phiE/nX/gammaStar_unip_inv_mul`: how `u(q)⁻¹` moves `Φ_E`, `N`, `Γ*`.
* **`canonY_unip_mul`**, **`canonS_unip_mul`** (Thm 1.1 (2)): `𝒴(u(q) z) = 𝒴(z) + Y`,
  `𝒮(u(q) z) = 𝒮(z) − skew(𝒴(z) Yᴴ) − sk(S)` for `q = (Y, S)` (and the `u(q)⁻¹` forms).
* **`canonCentre`** (Thm 1.1 (3)): `z = u(canonParams z) · c_z` with `𝒴(c_z) = 0`, `𝒮(c_z) = 0`
  (`c_z ∈ centreSet`), `canonParams z = (𝒴(z), −skewCoords 𝒮(z))`.
* **`ownLeviBall α R = ℓ(α)⁻¹ u(B_R) ℓ(α)`**, `B_R = {‖Y‖ ≤ R, ‖sk S‖ ≤ R²}` (`α_{D⁻¹}(B_R)`):
  `mem_ownLeviBall_mul_centre_iff`: `z ∈ ownLeviBall α R · centreSet ⟺ ‖α𝒴(z)‖ ≤ R ∧ ‖α𝒮(z)αᴴ‖ ≤ R²`;
  `unip_fibre_subset`: the `u(q)`-fibre of `ownLeviBall α R · centreSet` through `y`, in `q`.
* **`slice_mem_ownLeviBall_mul_centre`** (export): every slice point `z` of `γ_Z` lies in
  `ownLeviBall α (3ρ²) · centreSet` with `α = D = βΦ_E` invertible and the Thm 2.5 (3) type bounds.
-/

@[expose] public section

noncomputable section
open Matrix Fin Matrix.Norms.L2Operator
open scoped ComplexOrder

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar

variable {𝔰 : Shape}

/-! ### `u(q)` on the columns -/

lemma val_inv_mul_inv (u z : 𝔰.G₁) : ((u⁻¹ * z)⁻¹).val.val = (z⁻¹).val.val * u.val.val := by
  rw [_root_.mul_inv_rev, inv_inv]; rfl

lemma unipotentOf_mul_isotropicCols (q : 𝔰.UnipotentParams) :
    (unipotentOf q).val.val * 𝔰.isotropicCols = 𝔰.isotropicCols := by
  simp [val_unipotentOf_coe, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
    inclMatrix_gram_eq_zero]

lemma unipotentOf_mul_definiteCols (q : 𝔰.UnipotentParams) :
    (unipotentOf q).val.val * 𝔰.definiteCols = 𝔰.definiteCols + 𝔰.isotropicCols * q.1 := by
  simp [val_unipotentOf_coe, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
    inclMatrix_gram_eq_one, inclMatrix_gram_eq_zero]

lemma unipotentOf_mul_dualCols (q : 𝔰.UnipotentParams) :
    (unipotentOf q).val.val * 𝔰.dualCols = 𝔰.dualCols - 𝔰.definiteCols * q.1ᴴ +
      𝔰.isotropicCols * (skewOfReal q.2 - (2⁻¹ : ℂ) • (q.1 * q.1ᴴ)) := by
  simp [val_unipotentOf_coe, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
    inclMatrix_gram_eq_one, inclMatrix_gram_eq_zero]

lemma phiE_unip_inv_mul (q : 𝔰.UnipotentParams) (z : 𝔰.G₁) :
    phiE ((unipotentOf q)⁻¹ * z) = phiE z := by
  rw [phiE, val_inv_mul_inv, Matrix.mul_assoc, unipotentOf_mul_isotropicCols]; rfl

lemma nX_unip_inv_mul (q : 𝔰.UnipotentParams) (z : 𝔰.G₁) :
    nX ((unipotentOf q)⁻¹ * z) = nX z + phiE z * q.1 := by
  rw [nX, val_inv_mul_inv, Matrix.mul_assoc, unipotentOf_mul_definiteCols, Matrix.mul_add,
    ← Matrix.mul_assoc]; rfl

lemma gammaStar_unip_inv_mul (q : 𝔰.UnipotentParams) (z : 𝔰.G₁) :
    gammaStar ((unipotentOf q)⁻¹ * z) = gammaStar z - nX z * q.1ᴴ +
      phiE z * (skewOfReal q.2 - (2⁻¹ : ℂ) • (q.1 * q.1ᴴ)) := by
  rw [gammaStar, val_inv_mul_inv, Matrix.mul_assoc, unipotentOf_mul_dualCols, Matrix.mul_add,
    Matrix.mul_sub]
  simp only [← Matrix.mul_assoc]; rfl

/-! ### Theorem 1.1 (2) -/

lemma skewM_add {m : Type*} (A B : Matrix m m ℂ) : skewM (A + B) = skewM A + skewM B := by
  simp only [skewM, conjTranspose_add, ← smul_add]; congr 1; abel

lemma skewM_conjTranspose {m : Type*} (A : Matrix m m ℂ) : (skewM A)ᴴ = -skewM A := by
  simp only [skewM, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
  have h2 : star (2⁻¹ : ℂ) = 2⁻¹ := by simp
  rw [h2, ← smul_neg, neg_sub]

lemma skewM_of_skew {m : Type*} {A : Matrix m m ℂ} (hA : Aᴴ = -A) : skewM A = A := by
  rw [skewM, hA, sub_neg_eq_add, ← two_smul ℂ A, smul_smul]; norm_num

lemma skewM_of_herm {m : Type*} {A : Matrix m m ℂ} (hA : Aᴴ = A) : skewM A = 0 := by
  rw [skewM, hA, sub_self, smul_zero]

lemma skewM_mul_conjTranspose_self {m l : Type*} [Fintype l] (Y : Matrix m l ℂ) :
    skewM (Y * Yᴴ) = 0 :=
  skewM_of_herm (by rw [conjTranspose_mul, conjTranspose_conjTranspose])

lemma canonS_conjTranspose (z : 𝔰.G₁) : (canonS z)ᴴ = -canonS z := skewM_conjTranspose _

lemma phiGramInv_unip_inv_mul (q : 𝔰.UnipotentParams) (z : 𝔰.G₁) :
    phiGramInv ((unipotentOf q)⁻¹ * z) = phiGramInv z := by
  rw [phiGramInv, phiGramInv, phiE_unip_inv_mul]

lemma phiGramInv_mul_phiE_mul {m : Type*} (z : 𝔰.G₁) (X : Matrix (Fin 𝔰.ϱ) m ℂ) :
    phiGramInv z * (phiE z)ᴴ * (phiE z * X) = X := by
  rw [← Matrix.mul_assoc, Matrix.mul_assoc (phiGramInv z), phiGramInv_mul, Matrix.one_mul]

/-- **Theorem 1.1 (2)**, inverse form: `𝒴(u(q)⁻¹ z) = 𝒴(z) − Y`. -/
theorem canonY_unip_inv_mul (q : 𝔰.UnipotentParams) (z : 𝔰.G₁) :
    canonY ((unipotentOf q)⁻¹ * z) = canonY z - q.1 := by
  rw [canonY_eq, canonY_eq, phiGramInv_unip_inv_mul, phiE_unip_inv_mul, nX_unip_inv_mul,
    Matrix.mul_add, phiGramInv_mul_phiE_mul]
  abel

/-- **Theorem 1.1 (2)**, inverse form: `𝒮(u(q)⁻¹ z) = 𝒮(z) + skew(𝒴(z) Yᴴ) + sk(S)`. -/
theorem canonS_unip_inv_mul (q : 𝔰.UnipotentParams) (z : 𝔰.G₁) :
    canonS ((unipotentOf q)⁻¹ * z) = canonS z + skewM (canonY z * q.1ᴴ) + skewOfReal q.2 := by
  have e : phiGramInv z * (phiE z)ᴴ * gammaStar ((unipotentOf q)⁻¹ * z) =
      phiGramInv z * (phiE z)ᴴ * gammaStar z + canonY z * q.1ᴴ +
        (skewOfReal q.2 - (2⁻¹ : ℂ) • (q.1 * q.1ᴴ)) := by
    rw [gammaStar_unip_inv_mul, Matrix.mul_add, Matrix.mul_sub, phiGramInv_mul_phiE_mul,
      canonY_eq, ← Matrix.mul_assoc, Matrix.neg_mul]
    abel
  have h0 : skewM ((2⁻¹ : ℂ) • (q.1 * q.1ᴴ)) = 0 :=
    skewM_of_herm (by rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose]; simp)
  rw [canonS, canonS, phiGramInv_unip_inv_mul, phiE_unip_inv_mul, e, skewM_add, skewM_add,
    skewM_sub, skewM_of_skew (conjTranspose_skewOfReal _), h0, sub_zero]

/-- **Theorem 1.1 (2)**: `𝒴(u(q) z) = 𝒴(z) + Y`. -/
theorem canonY_unip_mul (q : 𝔰.UnipotentParams) (z : 𝔰.G₁) :
    canonY (unipotentOf q * z) = canonY z + q.1 := by
  have h := canonY_unip_inv_mul q (unipotentOf q * z)
  rw [inv_mul_cancel_left] at h
  rw [h, sub_add_cancel]

/-- **Theorem 1.1 (2)**: `𝒮(u(q) z) = 𝒮(z) − skew(𝒴(z) Yᴴ) − sk(S)`. -/
theorem canonS_unip_mul (q : 𝔰.UnipotentParams) (z : 𝔰.G₁) :
    canonS (unipotentOf q * z) = canonS z - skewM (canonY z * q.1ᴴ) - skewOfReal q.2 := by
  have h := canonS_unip_inv_mul q (unipotentOf q * z)
  rw [inv_mul_cancel_left, canonY_unip_mul, Matrix.add_mul, skewM_add,
    skewM_mul_conjTranspose_self, add_zero] at h
  rw [h]; abel

/-! ### Theorem 1.1 (3): the canonical decomposition -/

/-- `q_z = (𝒴(z), −skewCoords 𝒮(z))`, so `u_z := u(q_z)`. -/
def canonParams (z : 𝔰.G₁) : 𝔰.UnipotentParams := (canonY z, -skewCoords (canonS z))

/-- The centre `c_z = u_z⁻¹ z`. -/
def canonCentre (z : 𝔰.G₁) : 𝔰.G₁ := (unipotentOf (canonParams z))⁻¹ * z

/-- Points with zero canonical coordinates. -/
def centreSet (𝔰 : Shape) : Set 𝔰.G₁ := {c | canonY c = 0 ∧ canonS c = 0}

lemma skewOfReal_canonParams (z : 𝔰.G₁) : skewOfReal (canonParams z).2 = -canonS z := by
  rw [canonParams, map_neg, skewOfReal_skewCoords (canonS_conjTranspose z)]

theorem mul_canonCentre (z : 𝔰.G₁) : unipotentOf (canonParams z) * canonCentre z = z :=
  mul_inv_cancel_left _ _

/-- **Theorem 1.1 (3)**: `c_z ∈ centreSet`. -/
theorem canonCentre_mem (z : 𝔰.G₁) : canonCentre z ∈ centreSet 𝔰 := by
  refine ⟨?_, ?_⟩
  · rw [canonCentre, canonY_unip_inv_mul]; exact sub_self _
  · rw [canonCentre, canonS_unip_inv_mul, skewOfReal_canonParams, canonParams,
      skewM_mul_conjTranspose_self, add_zero, add_neg_cancel]

/-! ### The own Levi ball -/

/-- `B_R = {(Y, S) : ‖Y‖ ≤ R, ‖sk S‖ ≤ R²}`. -/
def unipBall (𝔰 : Shape) (R : ℝ) : Set 𝔰.UnipotentParams :=
  {q | ‖q.1‖ ≤ R ∧ ‖skewOfReal q.2‖ ≤ R ^ 2}

/-- `α_{α⁻¹}(B_R) = ℓ(α)⁻¹ u(B_R) ℓ(α)`. -/
def ownLeviBall (α : GL (Fin 𝔰.ϱ) ℂ) (R : ℝ) : Set 𝔰.G₁ :=
  (fun q => (leviElement α)⁻¹ * unipotentOf q * leviElement α) '' unipBall 𝔰 R

lemma leviConj_eq (α : GL (Fin 𝔰.ϱ) ℂ) (q : 𝔰.UnipotentParams) :
    (leviElement α)⁻¹ * unipotentOf q * leviElement α = unipotentOf (leviParams α q) := by
  rw [mul_assoc, ← leviElement_mul_unipotentOf, inv_mul_cancel_left]

/-- The canonical coordinates of `u(leviParams α q) c`, `c ∈ centreSet`. -/
lemma canon_leviConj_mul (α : GL (Fin 𝔰.ϱ) ℂ) (q : 𝔰.UnipotentParams) {c : 𝔰.G₁}
    (hc : c ∈ centreSet 𝔰) :
    (α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) * canonY (unipotentOf (leviParams α q) * c) = q.1 ∧
      (α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) * canonS (unipotentOf (leviParams α q) * c) *
        (α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)ᴴ = -skewOfReal q.2 := by
  have h1 := GL_mul_inv α
  have h2 : ((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)ᴴ *
      (α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)ᴴ = 1 := by
    rw [← conjTranspose_mul, h1, conjTranspose_one]
  refine ⟨?_, ?_⟩
  · rw [canonY_unip_mul, hc.1, zero_add, leviParams, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  · rw [canonS_unip_mul, hc.1, hc.2]
    simp only [Matrix.zero_mul, conjTranspose_zero, skewM, sub_self, smul_zero, zero_sub]
    rw [skewOfReal_leviParams]
    simp only [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, h1, Matrix.one_mul]
    rw [Matrix.mul_assoc, h2, Matrix.mul_one]

/-- **The region shape, both directions**: `z ∈ α_{α⁻¹}(B_R) · centreSet` iff
`‖α 𝒴(z)‖ ≤ R` and `‖α 𝒮(z) αᴴ‖ ≤ R²`. -/
theorem mem_ownLeviBall_mul_centre_iff (α : GL (Fin 𝔰.ϱ) ℂ) (R : ℝ) (z : 𝔰.G₁) :
    z ∈ Set.image2 (· * ·) (ownLeviBall α R) (centreSet 𝔰) ↔
      ‖(α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) * canonY z‖ ≤ R ∧
        ‖(α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) * canonS z * (α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)ᴴ‖ ≤
          R ^ 2 := by
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, c, hc, rfl⟩
    dsimp only
    rw [leviConj_eq]
    obtain ⟨e1, e2⟩ := canon_leviConj_mul α q hc
    rw [e1, e2, norm_neg]; exact hq
  · rintro ⟨hY, hS⟩
    set A := (α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)
    have hskew : (A * canonS z * Aᴴ)ᴴ = -(A * canonS z * Aᴴ) := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, canonS_conjTranspose,
        Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    set q : 𝔰.UnipotentParams := (A * canonY z, -skewCoords (A * canonS z * Aᴴ))
    have hq2 : skewOfReal q.2 = -(A * canonS z * Aᴴ) := by
      simp only [q, map_neg, skewOfReal_skewCoords hskew]
    refine ⟨_, ⟨q, ⟨hY, ?_⟩, rfl⟩, canonCentre z, canonCentre_mem z, ?_⟩
    · rw [hq2, norm_neg]; exact hS
    · dsimp only
      rw [leviConj_eq]
      have hp : leviParams α q = canonParams z := by
        have h1 : ((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) * A = 1 := GL_inv_mul α
        have h2 : (A)ᴴ * ((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)ᴴ = 1 := by
          rw [← conjTranspose_mul, h1, conjTranspose_one]
        refine Prod.ext ?_ ?_
        · simp only [leviParams, q, canonParams, ← Matrix.mul_assoc]
          rw [h1, Matrix.one_mul]
        · simp only [leviParams, canonParams]
          rw [hq2]
          simp only [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, h1, Matrix.one_mul,
            map_neg, neg_inj]
          rw [Matrix.mul_assoc, h2, Matrix.mul_one]
      rw [hp, mul_canonCentre]

/-! ### Polar form: a tall `D` acts like `α = (DᴴD)^{1/2}` -/

/-- `αᴴα = DᴴD ⟹ ‖αX‖ = ‖DX‖`. -/
lemma norm_mul_eq_of_gram {m p l : Type*} [Fintype m] [Fintype p] [Fintype l] [DecidableEq m]
    [DecidableEq p] [DecidableEq l] {D : Matrix m p ℂ} {α : Matrix p p ℂ} (h : αᴴ * α = Dᴴ * D)
    (X : Matrix p l ℂ) : ‖α * X‖ = ‖D * X‖ := by
  have e : (α * X)ᴴ * (α * X) = (D * X)ᴴ * (D * X) := by
    rw [conjTranspose_mul, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc αᴴ, h]
    simp only [Matrix.mul_assoc]
  have h1 := l2_opNorm_conjTranspose_mul_self (α * X)
  have h2 := l2_opNorm_conjTranspose_mul_self (D * X)
  rw [e, h2] at h1
  exact (mul_self_inj (norm_nonneg _) (norm_nonneg _)).1 h1.symm

/-- `αᴴα = DᴴD ⟹ ‖αSαᴴ‖ = ‖DSDᴴ‖`. -/
lemma norm_conj_eq_of_gram {m p : Type*} [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]
    {D : Matrix m p ℂ} {α : Matrix p p ℂ} (h : αᴴ * α = Dᴴ * D) (S : Matrix p p ℂ) :
    ‖α * S * αᴴ‖ = ‖D * S * Dᴴ‖ := by
  calc ‖α * S * αᴴ‖ = ‖(α * S * αᴴ)ᴴ‖ := (l2_opNorm_conjTranspose _).symm
    _ = ‖α * (Sᴴ * αᴴ)‖ := by
        rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    _ = ‖D * (Sᴴ * αᴴ)‖ := norm_mul_eq_of_gram h _
    _ = ‖(α * (S * Dᴴ))ᴴ‖ := by
        rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
    _ = ‖α * (S * Dᴴ)‖ := l2_opNorm_conjTranspose _
    _ = ‖D * (S * Dᴴ)‖ := norm_mul_eq_of_gram h _
    _ = _ := by rw [Matrix.mul_assoc]

section Sqrt
open scoped MatrixOrder

/-- `(DᴴD)^{1/2}` is invertible with `αᴴα = DᴴD` when `det(DᴴD) ≠ 0`. -/
lemma exists_gram_sqrt {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    (D : Matrix m p ℂ) (hD : (Dᴴ * D).det ≠ 0) :
    ∃ α : GL p ℂ, (α : Matrix p p ℂ)ᴴ * (α : Matrix p p ℂ) = Dᴴ * D ∧ (α : Matrix p p ℂ)ᴴ = α := by
  have hP : (Dᴴ * D).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self D
  set A := CFC.sqrt (Dᴴ * D)
  have hA : Aᴴ = A := (CFC.sqrt_nonneg (Dᴴ * D)).isSelfAdjoint
  have hdet : A.det ≠ 0 := by
    rw [Matrix.PosSemidef.det_sqrt hP]
    intro h0
    have := RCLike.sqrt_of_nonneg hP.det_nonneg
    have h2 : (RCLike.sqrt (Dᴴ * D).det) * RCLike.sqrt (Dᴴ * D).det = (Dᴴ * D).det := by
      have hsq := CFC.sqrt_mul_sqrt_self (Dᴴ * D) hP.nonneg
      have := congrArg Matrix.det hsq
      rw [Matrix.det_mul, Matrix.PosSemidef.det_sqrt hP] at this
      exact this
    rw [h0, mul_zero] at h2; exact hD h2.symm
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A hdet, ?_, hA⟩
  show Aᴴ * A = _
  rw [hA]; exact CFC.sqrt_mul_sqrt_self _ hP.nonneg

end Sqrt

/-! ### Export: the slice in the own Levi ball -/

/-- **Region shape (Cor 2.3 with Thm 2.5)**: every slice point `z` of `γ_Z` lies in
`α_{α⁻¹}(B_{3ρ²}) · centreSet` with `α = (DᴴD)^{1/2}` hermitian, invertible, `D = βΦ_E`
(`ϱ+1 × ϱ`), `Q = α⁻¹`, and `P = αᴴα = DᴴD` has `det P ≥ |det Z|²/ρ⁴`, `det(1 + P) ≤ (1 + ρ⁴)^ϱ`,
`det(1 + P⁻¹) = det(1 + Q²) ≤ (1 + ρ⁴)^ϱ ρ⁴/|det Z|²`. -/
theorem slice_mem_ownLeviBall_mul_centre {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) {z : 𝔰.G₁}
    {ρ' : ℝ} (hρ : 1 ≤ ρ') (hz : z ∈ frameBox ρ') (hlen : besselLength (gramSection Z * z) ≤ ρ') :
    ∃ u : 𝔰.G₁, u ∈ besselU ∧ ∃ k : 𝔰.G₁, k ∈ besselH ∧
      ‖fRows (u * k * (gramSection Z * z))‖ < ρ' ∧ ∃ α : GL (Fin 𝔰.ϱ) ℂ,
      (α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)ᴴ = α ∧
      (α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)ᴴ * (α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) =
        (fRows (u * k * (gramSection Z * z)) * phiE z)ᴴ * (fRows (u * k * (gramSection Z * z)) * phiE z) ∧
      z ∈ Set.image2 (· * ·) (ownLeviBall α (3 * ρ' ^ 2)) (centreSet 𝔰) ∧
      ‖Z.det‖ ^ 2 / ρ' ^ 4 ≤ ((α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)ᴴ * (α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)).det.re ∧
      (1 + (α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)ᴴ * (α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)).det.re ≤ (1 + ρ' ^ 4) ^ 𝔰.ϱ ∧
      (1 + ((α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)ᴴ * (α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ))⁻¹).det.re ≤
        (1 + ρ' ^ 4) ^ 𝔰.ϱ * ρ' ^ 4 / ‖Z.det‖ ^ 2 := by
  obtain ⟨u, hu, k, hk, hβ, hY, hS, h1, h2, h3⟩ := exists_levi_det hZ hρ hz hlen
  set D := fRows (u * k * (gramSection Z * z)) * phiE z
  have hρ0 : 0 < ρ' := by linarith
  have hZd : Z.det ≠ 0 := det_ne_zero_of_mem_openCell hZ
  have hpos : 0 < (Dᴴ * D).det.re := lt_of_lt_of_le (by positivity) h1
  have hD : (Dᴴ * D).det ≠ 0 := fun h0 => by rw [h0] at hpos; simp at hpos
  obtain ⟨α, hαg, hαh⟩ := exists_gram_sqrt D hD
  refine ⟨u, hu, k, hk, hβ, α, hαh, hαg, ?_, by rw [hαg]; exact h1, by rw [hαg]; exact h2,
    by rw [hαg]; exact h3⟩
  rw [mem_ownLeviBall_mul_centre_iff, norm_mul_eq_of_gram hαg, norm_conj_eq_of_gram hαg]
  exact ⟨by simpa [D, Matrix.mul_assoc] using hY,
    (by simpa [D, Matrix.mul_assoc] using hS : ‖D * canonS z * Dᴴ‖ ≤ 9 * ρ' ^ 4).trans
      (le_of_eq (by ring))⟩

end New.Strip34.Cover
