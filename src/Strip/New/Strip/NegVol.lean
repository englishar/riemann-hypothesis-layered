module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Matrix.Order
public import Strip.New.Spanning.Bessel.Basic
public import Strip.New.Strip.LiftDer
public import TauCeti.Analysis.Matrix.PosSemidef.Determinant

set_option autoImplicit false

/-!
# negVol and the tube transfer (stage 1 of the 3/4 port)

for a hermitian form `J = V₊V₊ᴴ − V₋V₋ᴴ` with orthonormal
`V₊ ⊕ V₋` and a `J`-unitary `g`, the negative block `d = V₋ᴴ g V₋` satisfies `dᴴd = 1 + bᴴb`
(`b = V₊ᴴ g V₋`), so `negVol g := 2^q |det d|² = det(1 + (gV₋)ᴴ(gV₋))` (N0), and
`|det d(g₂g₁)| ≤ 2^q |det d(g₂)| |det d(g₁)|` (N1).
-/

@[expose] public section

noncomputable section

open Matrix Norms.L2Operator Fintype

namespace New.RealPlace

section Abstract

variable {m p q : Type} [Fintype m] [Fintype p] [Fintype q] [DecidableEq m] [DecidableEq p]
  [DecidableEq q]

open scoped ComplexOrder MatrixOrder

/-- `‖det(1 + X)‖ ≤ 2^q` for `‖X‖ ≤ 1`. -/
lemma norm_det_one_add_le {X : Matrix q q ℂ} (hX : ‖X‖ ≤ 1) : ‖(1 + X).det‖ ≤ 2 ^ card q := by
  refine (New.norm_det_le_norm_pow).trans ?_
  have h1 : ‖(1 : Matrix q q ℂ)‖ ≤ 1 := by
    have h := l2_opNorm_conjTranspose_mul_self (1 : Matrix q q ℂ)
    rw [conjTranspose_one, Matrix.one_mul] at h
    nlinarith [norm_nonneg (1 : Matrix q q ℂ)]
  gcongr
  calc ‖1 + X‖ ≤ ‖(1 : Matrix q q ℂ)‖ + ‖X‖ := norm_add_le _ _
    _ ≤ 2 := by linarith

/-- If `dᴴd = 1 + bᴴb` then `d` is invertible and `‖b d⁻¹‖ ≤ 1`. -/
lemma det_ne_zero_and_norm_mul_inv_le {d : Matrix q q ℂ} {b : Matrix p q ℂ}
    (h : dᴴ * d = 1 + bᴴ * b) : d.det ≠ 0 ∧ ‖b * d⁻¹‖ ≤ 1 := by
  have hpd : (1 + bᴴ * b).PosDef := PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self b)
  have hdet : d.det ≠ 0 := by
    intro h0
    have := hpd.det_pos.ne'
    rw [← h, det_mul, h0, mul_zero] at this
    exact this rfl
  refine ⟨hdet, ?_⟩
  have hu : IsUnit d.det := isUnit_iff_ne_zero.2 hdet
  set M := (b * d⁻¹)ᴴ * (b * d⁻¹)
  have hM : M = 1 - (d⁻¹)ᴴ * d⁻¹ := by
    have e : bᴴ * b = dᴴ * d - 1 := by rw [h]; abel
    have hdd : d * d⁻¹ = 1 := mul_nonsing_inv _ hu
    have hdd' : (d⁻¹)ᴴ * dᴴ = 1 := by rw [← conjTranspose_mul, hdd, conjTranspose_one]
    calc M = (d⁻¹)ᴴ * (bᴴ * b) * d⁻¹ := by simp only [M, conjTranspose_mul, Matrix.mul_assoc]
      _ = (d⁻¹)ᴴ * (dᴴ * d - 1) * d⁻¹ := by rw [e]
      _ = ((d⁻¹)ᴴ * dᴴ) * (d * d⁻¹) - (d⁻¹)ᴴ * d⁻¹ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by rw [hdd, hdd', Matrix.one_mul]
  have h0 : 0 ≤ M := (posSemidef_conjTranspose_mul_self _).nonneg
  have hle : M ≤ 1 := by
    rw [hM, sub_le_self_iff]
    exact (posSemidef_conjTranspose_mul_self _).nonneg
  have hnM : ‖M‖ ≤ 1 := by
    have h1 : ‖(1 : Matrix q q ℂ)‖ ≤ 1 := by
      have h := l2_opNorm_conjTranspose_mul_self (1 : Matrix q q ℂ)
      rw [conjTranspose_one, Matrix.one_mul] at h
      nlinarith [norm_nonneg (1 : Matrix q q ℂ)]
    exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg hle h0).trans h1
  have : ‖b * d⁻¹‖ ^ 2 ≤ 1 := by
    rw [sq, ← l2_opNorm_conjTranspose_mul_self]; exact hnM
  nlinarith [norm_nonneg (b * d⁻¹)]

/-- A signature frame: orthonormal `V₊`, `V₋` spanning, with `J = V₊V₊ᴴ − V₋V₋ᴴ`. -/
structure SignatureFrame (J : Matrix m m ℂ) (Vp : Matrix m p ℂ) (Vn : Matrix m q ℂ) : Prop where
  pp : Vpᴴ * Vp = 1
  nn : Vnᴴ * Vn = 1
  pn : Vpᴴ * Vn = 0
  sum : Vp * Vpᴴ + Vn * Vnᴴ = 1
  J_eq : J = Vp * Vpᴴ - Vn * Vnᴴ

variable {J : Matrix m m ℂ} {Vp : Matrix m p ℂ} {Vn : Matrix m q ℂ}

lemma SignatureFrame.np (hV : SignatureFrame J Vp Vn) : Vnᴴ * Vp = 0 := by
  rw [← conjTranspose_conjTranspose (Vnᴴ * Vp), conjTranspose_mul, conjTranspose_conjTranspose,
    hV.pn, conjTranspose_zero]

lemma SignatureFrame.Vn_J_Vn (hV : SignatureFrame J Vp Vn) : Vnᴴ * J * Vn = -1 := by
  rw [hV.J_eq]
  simp only [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, hV.np, hV.nn, Matrix.zero_mul,
    Matrix.one_mul, zero_sub]
  rw [Matrix.neg_mul, hV.nn]

/-- **(N0) core**: for `gᴴ J g = J`, `dᴴd = 1 + bᴴb`. -/
lemma SignatureFrame.negBlock_gram (hV : SignatureFrame J Vp Vn) {g : Matrix m m ℂ}
    (hg : gᴴ * J * g = J) :
    (Vnᴴ * g * Vn)ᴴ * (Vnᴴ * g * Vn) = 1 + (Vpᴴ * g * Vn)ᴴ * (Vpᴴ * g * Vn) := by
  have h1 : Vnᴴ * gᴴ * J * g * Vn = -1 := by
    have : Vnᴴ * gᴴ * J * g * Vn = Vnᴴ * (gᴴ * J * g) * Vn := by simp only [Matrix.mul_assoc]
    rw [this, hg, hV.Vn_J_Vn]
  have h2 : Vnᴴ * gᴴ * J * g * Vn =
      (Vpᴴ * g * Vn)ᴴ * (Vpᴴ * g * Vn) - (Vnᴴ * g * Vn)ᴴ * (Vnᴴ * g * Vn) := by
    rw [hV.J_eq]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc]
  rw [h2] at h1
  calc (Vnᴴ * g * Vn)ᴴ * (Vnᴴ * g * Vn)
      = (Vpᴴ * g * Vn)ᴴ * (Vpᴴ * g * Vn) -
          ((Vpᴴ * g * Vn)ᴴ * (Vpᴴ * g * Vn) - (Vnᴴ * g * Vn)ᴴ * (Vnᴴ * g * Vn)) := by abel
    _ = (Vpᴴ * g * Vn)ᴴ * (Vpᴴ * g * Vn) - -1 := by rw [h1]
    _ = _ := by abel

/-- For `gᴴ J g = J` with `J² = 1`, also `g J gᴴ = J`. -/
lemma mul_J_conjTranspose_of {g : Matrix m m ℂ} (hJ : J * J = 1) (hg : gᴴ * J * g = J) :
    g * J * gᴴ = J := by
  have hinv : (J * gᴴ * J) * g = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc gᴴ, hg, hJ]
  have hinv' : g * (J * gᴴ * J) = 1 := mul_eq_one_comm.1 hinv
  calc g * J * gᴴ = g * (J * gᴴ * J) * J := by
        simp only [Matrix.mul_assoc, hJ, Matrix.mul_one]
    _ = J := by rw [hinv', Matrix.one_mul]

/-- `negVol g := 2^q |det (V₋ᴴ g V₋)|²` (Def. 3.4 with (N0)). -/
def negVolAbs (Vn : Matrix m q ℂ) (g : Matrix m m ℂ) : ℝ :=
  2 ^ card q * ‖(Vnᴴ * g * Vn).det‖ ^ 2

/-- **(N0)**: `det(1 + (gV₋)ᴴ(gV₋)) = negVol g`. -/
lemma SignatureFrame.det_one_add_gram (hV : SignatureFrame J Vp Vn) {g : Matrix m m ℂ}
    (hg : gᴴ * J * g = J) :
    (1 + (g * Vn)ᴴ * (g * Vn)).det = (negVolAbs Vn g : ℂ) := by
  have e : 1 + (g * Vn)ᴴ * (g * Vn) = (2 : ℂ) • ((Vnᴴ * g * Vn)ᴴ * (Vnᴴ * g * Vn)) := by
    have hs : (g * Vn)ᴴ * (g * Vn) =
        (Vpᴴ * g * Vn)ᴴ * (Vpᴴ * g * Vn) + (Vnᴴ * g * Vn)ᴴ * (Vnᴴ * g * Vn) := by
      have : (g * Vn)ᴴ * (g * Vn) = (g * Vn)ᴴ * (Vp * Vpᴴ + Vn * Vnᴴ) * (g * Vn) := by
        rw [hV.sum, Matrix.mul_one]
      rw [this]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_assoc]
    rw [hs, hV.negBlock_gram hg, two_smul]; abel
  rw [e, det_smul, det_mul, det_conjTranspose, negVolAbs]
  push_cast
  rw [← Complex.mul_conj']
  simp [Complex.star_def, mul_comm]

/-- The determinant estimate behind (N1): `d₂d₁ + c₂b₁ = d₂(1 + (d₂⁻¹c₂)(b₁d₁⁻¹))d₁`. -/
lemma norm_det_mul_add_le {d₁ d₂ : Matrix q q ℂ} {b₁ : Matrix p q ℂ} {c₂ : Matrix q p ℂ}
    (h₁ : d₁ᴴ * d₁ = 1 + b₁ᴴ * b₁) (h₂ : d₂ * d₂ᴴ = 1 + c₂ * c₂ᴴ) :
    ‖(d₂ * d₁ + c₂ * b₁).det‖ ≤ 2 ^ card q * ‖d₂.det‖ * ‖d₁.det‖ := by
  obtain ⟨hd₁, hb₁⟩ := det_ne_zero_and_norm_mul_inv_le h₁
  have h₂' : d₂ᴴᴴ * d₂ᴴ = 1 + c₂ᴴᴴ * c₂ᴴ := by simpa using h₂
  obtain ⟨hd₂', hc₂⟩ := det_ne_zero_and_norm_mul_inv_le h₂'
  have hd₂ : d₂.det ≠ 0 := by rwa [det_conjTranspose, star_ne_zero] at hd₂'
  have hc₂' : ‖d₂⁻¹ * c₂‖ ≤ 1 := by
    rw [← l2_opNorm_conjTranspose, conjTranspose_mul, conjTranspose_nonsing_inv]; exact hc₂
  have hu₁ : IsUnit d₁.det := isUnit_iff_ne_zero.2 hd₁
  have hu₂ : IsUnit d₂.det := isUnit_iff_ne_zero.2 hd₂
  have e : d₂ * d₁ + c₂ * b₁ = d₂ * (1 + (d₂⁻¹ * c₂) * (b₁ * d₁⁻¹)) * d₁ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
    congr 1
    rw [← Matrix.mul_assoc d₂, ← Matrix.mul_assoc d₂, mul_nonsing_inv _ hu₂, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hu₁, Matrix.mul_one]
  rw [e, det_mul, det_mul, norm_mul, norm_mul]
  have hX : ‖(d₂⁻¹ * c₂) * (b₁ * d₁⁻¹)‖ ≤ 1 :=
    (l2_opNorm_mul _ _).trans (mul_le_one₀ hc₂' (norm_nonneg _) hb₁)
  have := norm_det_one_add_le hX
  calc ‖d₂.det‖ * ‖(1 + d₂⁻¹ * c₂ * (b₁ * d₁⁻¹)).det‖ * ‖d₁.det‖
      ≤ ‖d₂.det‖ * 2 ^ card q * ‖d₁.det‖ := by gcongr
    _ = _ := by ring

/-- **(N1)**: `|det d(g₂ g₁)| ≤ 2^q |det d(g₂)| |det d(g₁)|`. -/
lemma SignatureFrame.norm_det_negBlock_mul_le (hV : SignatureFrame J Vp Vn) (hJ : J * J = 1)
    {g₁ g₂ : Matrix m m ℂ} (hg₁ : g₁ᴴ * J * g₁ = J) (hg₂ : g₂ᴴ * J * g₂ = J) :
    ‖(Vnᴴ * (g₂ * g₁) * Vn).det‖ ≤
      2 ^ card q * ‖(Vnᴴ * g₂ * Vn).det‖ * ‖(Vnᴴ * g₁ * Vn).det‖ := by
  have hg₂' : g₂ᴴᴴ * J * g₂ᴴ = J := by
    rw [conjTranspose_conjTranspose]; exact mul_J_conjTranspose_of hJ hg₂
  have hrow := hV.negBlock_gram hg₂'
  have e1 : Vnᴴ * g₂ᴴ * Vn = (Vnᴴ * g₂ * Vn)ᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have e2 : Vpᴴ * g₂ᴴ * Vn = (Vnᴴ * g₂ * Vp)ᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [e1, e2, conjTranspose_conjTranspose, conjTranspose_conjTranspose] at hrow
  have e : Vnᴴ * (g₂ * g₁) * Vn =
      (Vnᴴ * g₂ * Vn) * (Vnᴴ * g₁ * Vn) + (Vnᴴ * g₂ * Vp) * (Vpᴴ * g₁ * Vn) := by
    have : Vnᴴ * (g₂ * g₁) * Vn = Vnᴴ * g₂ * (Vp * Vpᴴ + Vn * Vnᴴ) * g₁ * Vn := by
      rw [hV.sum, Matrix.mul_one, Matrix.mul_assoc Vnᴴ g₂]
    rw [this]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  rw [e]
  exact norm_det_mul_add_le (hV.negBlock_gram hg₁) hrow

end Abstract

/-! ## The Bessel signature frame -/

section Bessel

variable {𝔰 : Shape}

local notation "𝕄" => Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ

/-- `1/√2`. -/
def invSqrtTwo : ℂ := ((√2 : ℝ) : ℂ)⁻¹

lemma invSqrtTwo_mul_self : invSqrtTwo * invSqrtTwo = 2⁻¹ := by
  rw [invSqrtTwo, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

lemma star_invSqrtTwo : star invSqrtTwo = invSqrtTwo := by
  simp [invSqrtTwo, Complex.conj_ofReal]

/-- `V₋ = ((e_a − e*_a)/√2, z)`. -/
def negFrame (𝔰 : Shape) : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ ⊕ Unit) ℂ :=
  fromCols (invSqrtTwo • (𝔰.isotropicCols - 𝔰.dualCols)) 𝔰.zCol

/-- `V₊ = ((e_a + e*_a)/√2, x_j)`. -/
def posFrame (𝔰 : Shape) : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ ⊕ 𝔰.κ) ℂ :=
  fromCols (invSqrtTwo • (𝔰.isotropicCols + 𝔰.dualCols)) 𝔰.definiteCols

lemma definiteCols_gram : 𝔰.definiteColsᴴ * 𝔰.definiteCols = 1 :=
  conjTranspose_definiteCols_mul_self

lemma definiteCols_isotropicCols : 𝔰.definiteColsᴴ * 𝔰.isotropicCols = 0 :=
  inclMatrix_gram_eq_zero fun _ _ h ↦ by simp [Shape.indexX₀] at h
lemma definiteCols_dualCols : 𝔰.definiteColsᴴ * 𝔰.dualCols = 0 :=
  inclMatrix_gram_eq_zero fun _ _ h ↦ by simp [Shape.indexX₀, eStar] at h
lemma definiteCols_zCol : 𝔰.definiteColsᴴ * 𝔰.zCol = 0 :=
  inclMatrix_gram_eq_zero fun _ _ h ↦ by simp [Shape.indexX₀, Shape.z] at h
lemma isotropicCols_zCol : 𝔰.isotropicColsᴴ * 𝔰.zCol = 0 :=
  inclMatrix_gram_eq_zero fun _ _ h ↦ by simp [Shape.z] at h
lemma dualCols_zCol' : 𝔰.dualColsᴴ * 𝔰.zCol = 0 := dualCols_zCol
lemma zCol_dualCols : 𝔰.zColᴴ * 𝔰.dualCols = 0 :=
  inclMatrix_gram_eq_zero fun _ _ h ↦ by simp [Shape.z, eStar] at h
lemma isotropicCols_definiteCols : 𝔰.isotropicColsᴴ * 𝔰.definiteCols = 0 :=
  inclMatrix_gram_eq_zero fun _ _ h ↦ by simp [Shape.indexX₀] at h
lemma dualCols_definiteCols : 𝔰.dualColsᴴ * 𝔰.definiteCols = 0 :=
  inclMatrix_gram_eq_zero fun _ _ h ↦ by simp [Shape.indexX₀, eStar] at h

section PM

variable {m r : Type} [Fintype m] [Fintype r] [DecidableEq m] [DecidableEq r]

local notation "s" => invSqrtTwo

lemma pm_sum (A B : Matrix m r ℂ) :
    (s • (A + B)) * (s • (A + B))ᴴ + (s • (A - B)) * (s • (A - B))ᴴ = A * Aᴴ + B * Bᴴ := by
  simp only [conjTranspose_smul, star_invSqrtTwo, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    invSqrtTwo_mul_self, conjTranspose_add, conjTranspose_sub, Matrix.add_mul, Matrix.mul_add,
    Matrix.sub_mul, Matrix.mul_sub]
  match_scalars <;> first | ring1 | linear_combination (2 : ℂ) * invSqrtTwo_mul_self

lemma pm_diff (A B : Matrix m r ℂ) :
    (s • (A + B)) * (s • (A + B))ᴴ - (s • (A - B)) * (s • (A - B))ᴴ = A * Bᴴ + B * Aᴴ := by
  simp only [conjTranspose_smul, star_invSqrtTwo, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    invSqrtTwo_mul_self, conjTranspose_add, conjTranspose_sub, Matrix.add_mul, Matrix.mul_add,
    Matrix.sub_mul, Matrix.mul_sub]
  match_scalars <;> first | ring1 | linear_combination (2 : ℂ) * invSqrtTwo_mul_self

variable {A B : Matrix m r ℂ} (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) (hAB : Aᴴ * B = 0)
  (hBA : Bᴴ * A = 0)
include hA hB hAB hBA

lemma pm_gram_plus : (s • (A + B))ᴴ * (s • (A + B)) = 1 := by
  simp only [conjTranspose_smul, star_invSqrtTwo, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    invSqrtTwo_mul_self, conjTranspose_add, Matrix.add_mul, Matrix.mul_add, hA, hB, hAB, hBA,
    add_zero, zero_add]
  rw [← smul_add, smul_smul, invSqrtTwo_mul_self, ← two_smul ℂ (1 : Matrix r r ℂ), smul_smul]
  norm_num

lemma pm_gram_minus : (s • (A - B))ᴴ * (s • (A - B)) = 1 := by
  simp only [conjTranspose_smul, star_invSqrtTwo, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    invSqrtTwo_mul_self, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, hA, hB, hAB, hBA,
    sub_zero, zero_sub, sub_neg_eq_add]
  rw [smul_neg, sub_neg_eq_add, ← smul_add, smul_smul, invSqrtTwo_mul_self, ← two_smul ℂ (1 : Matrix r r ℂ), smul_smul]
  norm_num

lemma pm_gram_cross : (s • (A + B))ᴴ * (s • (A - B)) = 0 := by
  simp only [conjTranspose_smul, star_invSqrtTwo, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    invSqrtTwo_mul_self, conjTranspose_add, Matrix.add_mul, Matrix.mul_sub, hA, hB, hAB, hBA]
  simp

end PM

lemma signatureFrame_bessel : SignatureFrame 𝔰.J₁ (posFrame 𝔰) (negFrame 𝔰) := by
  have g1 := isotropicCols_gram (𝔰 := 𝔰); have g2 := dualCols_gram (𝔰 := 𝔰)
  have g3 := zCol_gram (𝔰 := 𝔰); have g4 := definiteCols_gram (𝔰 := 𝔰)
  have o1 := isotropicCols_dualCols (𝔰 := 𝔰); have o2 := dualCols_isotropicCols (𝔰 := 𝔰)
  have o3 := definiteCols_isotropicCols (𝔰 := 𝔰); have o4 := definiteCols_dualCols (𝔰 := 𝔰)
  have o5 := definiteCols_zCol (𝔰 := 𝔰); have o6 := isotropicCols_zCol (𝔰 := 𝔰)
  have o7 := dualCols_zCol' (𝔰 := 𝔰); have o9 := zCol_dualCols (𝔰 := 𝔰)
  have o10 := isotropicCols_definiteCols (𝔰 := 𝔰)
  have o11 := dualCols_definiteCols (𝔰 := 𝔰); have o12 := zCol_isotropicCols (𝔰 := 𝔰)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [posFrame, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols,
      ← fromBlocks_one, pm_gram_plus g1 g2 o1 o2]
    congr 1
    · simp [conjTranspose_smul, Matrix.smul_mul, Matrix.add_mul, o10, o11]
    · simp [Matrix.mul_smul, Matrix.mul_add, o3, o4]
  · rw [negFrame, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols,
      ← fromBlocks_one, pm_gram_minus g1 g2 o1 o2]
    congr 1
    · simp [conjTranspose_smul, Matrix.smul_mul, Matrix.sub_mul, o6, o7]
    · simp [Matrix.mul_smul, Matrix.mul_sub, o12, o9]
  · rw [posFrame, negFrame, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromRows_mul_fromCols, ← fromBlocks_zero, pm_gram_cross g1 g2 o1 o2]
    congr 1
    · simp [conjTranspose_smul, Matrix.smul_mul, Matrix.add_mul, o6, o7]
    · simp [Matrix.mul_smul, Matrix.mul_sub, o3, o4]
  · rw [posFrame, negFrame, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows,
      fromCols_mul_fromRows, ← cols_resolution]
    have := pm_sum 𝔰.isotropicCols 𝔰.dualCols
    rw [add_add_add_comm, this]
    abel
  · rw [posFrame, negFrame, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows,
      fromCols_mul_fromRows, J₁_eq]
    have := pm_diff 𝔰.isotropicCols 𝔰.dualCols
    rw [add_sub_add_comm, this]
    abel

/-- **negVol** of `y ∈ G₁` (Def. 3.4): `det(1 + (y⁻¹V₋)ᴴ(y⁻¹V₋))`,
in the form (N0) `2ⁿ |det(V₋ᴴ y⁻¹ V₋)|²`. -/
def negVol (y : 𝔰.G₁) : ℝ := negVolAbs (negFrame 𝔰) ((y⁻¹ : 𝔰.G₁) : 𝕄)

lemma isUnitary_val (g : 𝔰.G₁) : ((g : 𝔰.G₁) : 𝕄)ᴴ * 𝔰.J₁ * (g : 𝕄) = 𝔰.J₁ :=
  mem_unitaryGroupOf_iff.1 g.prop

lemma negVol_nonneg (y : 𝔰.G₁) : 0 ≤ negVol y := by unfold negVol negVolAbs; positivity

/-- **(N0)**: `negVol y = det(1 + (y⁻¹V₋)ᴴ(y⁻¹V₋))`. -/
lemma det_one_add_negFrame_gram (y : 𝔰.G₁) :
    (1 + (((y⁻¹ : 𝔰.G₁) : 𝕄) * negFrame 𝔰)ᴴ * (((y⁻¹ : 𝔰.G₁) : 𝕄) * negFrame 𝔰)).det =
      (negVol y : ℂ) :=
  signatureFrame_bessel.det_one_add_gram (isUnitary_val _)

/-- **(N1)**: `negVol(y₁ y₂) ≤ 2ⁿ negVol(y₁) negVol(y₂)`. -/
theorem negVol_mul_le (y₁ y₂ : 𝔰.G₁) :
    negVol (y₁ * y₂) ≤ 2 ^ card (Fin 𝔰.ϱ ⊕ Unit) * negVol y₁ * negVol y₂ := by
  have h := signatureFrame_bessel.norm_det_negBlock_mul_le IsHermitianInvolution.mul_self
    (isUnitary_val y₁⁻¹) (isUnitary_val y₂⁻¹)
  have e : ((y₁ * y₂)⁻¹ : 𝔰.G₁) = y₂⁻¹ * y₁⁻¹ := _root_.mul_inv_rev _ _
  unfold negVol negVolAbs
  rw [e, Subgroup.coe_mul, Units.val_mul]
  set N := (2 : ℝ) ^ card (Fin 𝔰.ϱ ⊕ Unit)
  have hN : 0 ≤ N := by positivity
  calc N * ‖((negFrame 𝔰)ᴴ * (((y₂⁻¹ : 𝔰.G₁) : 𝕄) * ((y₁⁻¹ : 𝔰.G₁) : 𝕄)) *
        negFrame 𝔰).det‖ ^ 2
      ≤ N * (N * ‖((negFrame 𝔰)ᴴ * ((y₂⁻¹ : 𝔰.G₁) : 𝕄) * negFrame 𝔰).det‖ *
          ‖((negFrame 𝔰)ᴴ * ((y₁⁻¹ : 𝔰.G₁) : 𝕄) * negFrame 𝔰).det‖) ^ 2 := by
        gcongr
    _ = N * (N * ‖((negFrame 𝔰)ᴴ * ((y₁⁻¹ : 𝔰.G₁) : 𝕄) * negFrame 𝔰).det‖ ^ 2) *
          (N * ‖((negFrame 𝔰)ᴴ * ((y₂⁻¹ : 𝔰.G₁) : 𝕄) * negFrame 𝔰).det‖ ^ 2) := by ring

/-- `embedH h` does not change negVol: it fixes `V₋`. -/
lemma negVol_embedH_mul (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (y : 𝔰.G₁) :
    negVol (embedH h * y) = negVol y := by
  have hdef : 𝔰.definiteColsᴴ * negFrame 𝔰 = 0 := by
    rw [negFrame, Matrix.mul_fromCols, Matrix.mul_smul, Matrix.mul_sub, definiteCols_isotropicCols,
      definiteCols_dualCols, definiteCols_zCol, sub_zero, smul_zero, fromCols_zero]
  have hfix : (((embedH h)⁻¹ : 𝔰.G₁) : 𝕄) * negFrame 𝔰 = negFrame 𝔰 := by
    rw [← map_inv, show ((embedH h⁻¹ : 𝔰.G₁) : 𝕄) = (embedH h⁻¹).val.val from rfl, coe_embedH,
      actOnCols]
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, hdef,
      Matrix.mul_zero, sub_zero, add_zero]
  unfold negVol negVolAbs
  rw [_root_.mul_inv_rev, Subgroup.coe_mul, Units.val_mul]
  simp only [Matrix.mul_assoc, hfix]

end Bessel

/-! ## (N2), (N3) and the tube transfer -/

section DualGram

open scoped ComplexOrder MatrixOrder

variable {𝔰 : Shape}

local notation "𝕄" => Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ

/-- The operator norm is at most the sum of the column norms. -/
lemma l2_opNorm_le_sum_col {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (M : Matrix m n ℂ) :
    ‖M‖ ≤ ∑ j, ‖(WithLp.toLp 2 (fun i ↦ M i j) : EuclideanSpace ℂ m)‖ := by
  set c : n → ℝ := fun j ↦ ‖(WithLp.toLp 2 (fun i ↦ M i j) : EuclideanSpace ℂ m)‖
  have hsq : ‖M‖ ^ 2 ≤ (∑ j, c j) ^ 2 := by
    rw [sq, ← l2_opNorm_conjTranspose_mul_self]
    grw [l2_opNorm_le_sum_norm]
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
    have e : (Mᴴ * M) a b = star (fun i ↦ M i a) ⬝ᵥ (fun i ↦ M i b) := by
      simp [Matrix.mul_apply, dotProduct]
    rw [e]
    exact norm_star_dotProduct_le _ _
  have h0 : 0 ≤ ∑ j, c j := Finset.sum_nonneg fun j _ ↦ norm_nonneg _
  exact abs_le_of_sq_le_sq' hsq h0 |>.2

/-- `Mᴴ M ≤ ‖M‖² • 1`. -/
lemma conjTranspose_mul_self_le {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (M : Matrix m n ℂ) : Mᴴ * M ≤ ((‖M‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
  have h := IsSelfAdjoint.le_algebraMap_norm_self (Mᴴ * M)
    (by simp [IsSelfAdjoint, Matrix.star_eq_conjTranspose])
  rw [l2_opNorm_conjTranspose_mul_self, Algebra.algebraMap_eq_smul_one] at h
  convert h using 1
  rw [sq]; exact Complex.coe_smul _ _

/-- The moved isotropic frame `Φ_E(y) = y⁻¹ (e_a)`. -/
def movedE (y : 𝔰.G₁) : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ) ℂ := ((y⁻¹ : 𝔰.G₁) : 𝕄) * 𝔰.isotropicCols

/-- The dual moved frame `Γ*(y) = y⁻¹ (e*_a)`. -/
def dualFrame (y : 𝔰.G₁) : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ) ℂ := ((y⁻¹ : 𝔰.G₁) : 𝕄) * 𝔰.dualCols

/-- `P(y) = 1 + Γ*(y)ᴴ Γ*(y)`. -/
def dualGram (y : 𝔰.G₁) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ := 1 + (dualFrame y)ᴴ * dualFrame y

lemma posSemidef_dualGram (y : 𝔰.G₁) : (dualGram y).PosSemidef :=
  PosSemidef.one.add (posSemidef_conjTranspose_mul_self _)

lemma norm_movedE_le {ρ : ℝ} {y : 𝔰.G₁} (hy : y ∈ frameBox ρ) : ‖movedE y‖ ≤ 𝔰.ϱ * ρ := by
  refine (l2_opNorm_le_sum_col _).trans ?_
  calc ∑ a : Fin 𝔰.ϱ, ‖(WithLp.toLp 2 (fun i ↦ movedE y i a) : EuclideanSpace ℂ _)‖
      = ∑ a : Fin 𝔰.ϱ, ‖frameVector y (Fin.castSucc a)‖ := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        congr 2
        ext i
        simp [movedE, inclMatrix, Matrix.mul_apply, Shape.besselFrame,
          Matrix.one_apply]
    _ ≤ ∑ _a : Fin 𝔰.ϱ, ρ := Finset.sum_le_sum fun a _ ↦ hy _
    _ = 𝔰.ϱ * ρ := by simp

lemma inv_mul_negFrame (y : 𝔰.G₁) :
    ((y⁻¹ : 𝔰.G₁) : 𝕄) * negFrame 𝔰 =
      fromCols (invSqrtTwo • (movedE y - dualFrame y)) (((y⁻¹ : 𝔰.G₁) : 𝕄) * 𝔰.zCol) := by
  rw [negFrame, Matrix.mul_fromCols, Matrix.mul_smul, Matrix.mul_sub]; rfl

lemma invSqrtTwo_gram {m n : Type} [Fintype m] [Fintype n] (M : Matrix m n ℂ) :
    (invSqrtTwo • M)ᴴ * (invSqrtTwo • M) = (2⁻¹ : ℂ) • (Mᴴ * M) := by
  rw [conjTranspose_smul, star_invSqrtTwo, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    invSqrtTwo_mul_self]

/-- Restriction of `det(1 + WᴴW)` to the first block of columns. -/
lemma det_one_add_fromCols_gram_le {m k l : Type} [Fintype m] [Fintype k] [Fintype l]
    [DecidableEq m] [DecidableEq k] [DecidableEq l] (A : Matrix m k ℂ) (B : Matrix m l ℂ) :
    (1 + Aᴴ * A).det ≤ (1 + (fromCols A B)ᴴ * fromCols A B).det := by
  set Pr : Matrix (k ⊕ l) k ℂ := fromRows 1 0
  set W := fromCols A B
  have hA : A = W * Pr := by
    simp only [W, Pr, fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero]
  have e1 : (1 + Aᴴ * A).det = (1 + (W * Pr) * (W * Pr)ᴴ).det := by
    rw [hA, det_one_add_mul_comm]
  have e2 : (1 + Wᴴ * W).det = (1 + W * Wᴴ).det := det_one_add_mul_comm _ _
  rw [e1, e2]
  refine PosSemidef.det_le_det (PosSemidef.one.add (posSemidef_self_mul_conjTranspose _)) ?_
  rw [le_iff]
  have : (1 + W * Wᴴ) - (1 + W * Pr * (W * Pr)ᴴ) =
      (W * fromRows (0 : Matrix k l ℂ) (1 : Matrix l l ℂ)) * (W * fromRows (0 : Matrix k l ℂ) (1 : Matrix l l ℂ))ᴴ := by
    have hP : (1 : Matrix (k ⊕ l) (k ⊕ l) ℂ) - Pr * Prᴴ =
        fromRows (0 : Matrix k l ℂ) (1 : Matrix l l ℂ) *
          (fromRows (0 : Matrix k l ℂ) (1 : Matrix l l ℂ))ᴴ := by
      simp only [Pr, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul_fromCols]
      ext (i | i) (j | j) <;> simp [Matrix.one_apply]
    simp only [conjTranspose_mul, add_sub_add_left_eq_sub]
    rw [Matrix.mul_assoc W Pr, ← Matrix.mul_sub]
    have h2 : Wᴴ - Pr * (Prᴴ * Wᴴ) = (1 - Pr * Prᴴ) * Wᴴ := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    rw [h2, hP]
    simp only [Matrix.mul_assoc]
  rw [this]
  exact posSemidef_self_mul_conjTranspose _

/-- **(N2)**: on `frameBox ρ`, `det P(y) ≤ (4 + 2 (ϱρ)²)^ϱ negVol(y)`. -/
theorem det_dualGram_le_negVol {ρ : ℝ} {y : 𝔰.G₁} (hy : y ∈ frameBox ρ) :
    (dualGram y).det.re ≤ (4 + 2 * ((𝔰.ϱ : ℝ) * ρ) ^ 2) ^ 𝔰.ϱ * negVol y := by
  set E := movedE y
  set G := dualFrame y
  set c : ℝ := ‖E‖ ^ 2
  have hc : c ≤ ((𝔰.ϱ : ℝ) * ρ) ^ 2 := by
    have := norm_movedE_le hy
    have h0 : 0 ≤ ‖E‖ := norm_nonneg _
    exact pow_le_pow_left₀ h0 this 2
  set X : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ := (2⁻¹ : ℂ) • ((E - G)ᴴ * (E - G))
  have hX : X.PosSemidef :=
    (posSemidef_conjTranspose_mul_self _).smul (by rw [Complex.le_def]; norm_num)
  -- `(4+2c)(1+X) - P = 3 + 2(c - EᴴE) + 2cX + (G - 2E)ᴴ(G - 2E)`
  have hle : dualGram y ≤ ((4 + 2 * c : ℝ) : ℂ) • (1 + X) := by
    rw [le_iff]
    have e : ((4 + 2 * c : ℝ) : ℂ) • (1 + X) - dualGram y =
        (3 : ℂ) • (1 : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) +
          (2 : ℂ) • ((c : ℂ) • (1 : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) - Eᴴ * E) +
          ((2 * c : ℝ) : ℂ) • X + (G - (2 : ℂ) • E)ᴴ * (G - (2 : ℂ) • E) := by
      simp only [dualGram, X, conjTranspose_sub, conjTranspose_smul, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, star_ofNat]
      push_cast
      module
    rw [e]
    have hcE : ((c : ℂ) • (1 : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) - Eᴴ * E).PosSemidef :=
      le_iff.1 (conjTranspose_mul_self_le E)
    refine ((PosSemidef.one.smul (by rw [Complex.le_def]; norm_num)).add
      (hcE.smul (by rw [Complex.le_def]; norm_num))).add
      (hX.smul ?_) |>.add (posSemidef_conjTranspose_mul_self _)
    exact_mod_cast (by positivity : (0 : ℝ) ≤ 2 * c)
  have h1 := PosSemidef.det_le_det (posSemidef_dualGram y) hle
  rw [det_smul, Fintype.card_fin] at h1
  have h2 : (1 + X).det ≤ (negVol y : ℂ) := by
    rw [← det_one_add_negFrame_gram, inv_mul_negFrame]
    have := det_one_add_fromCols_gram_le (invSqrtTwo • (E - G)) (((y⁻¹ : 𝔰.G₁) : 𝕄) * 𝔰.zCol)
    rwa [invSqrtTwo_gram] at this
  have h3 : ((4 + 2 * c : ℝ) : ℂ) ^ 𝔰.ϱ * (1 + X).det ≤
      ((4 + 2 * c : ℝ) : ℂ) ^ 𝔰.ϱ * (negVol y : ℂ) := by
    refine mul_le_mul_of_nonneg_left h2 ?_
    exact_mod_cast (by positivity : (0 : ℝ) ≤ (4 + 2 * c) ^ 𝔰.ϱ)
  have h4 := (Complex.le_def.1 (h1.trans h3)).1
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at h4
  refine h4.trans ?_
  gcongr
  · exact negVol_nonneg y

lemma norm_invSqrtTwo_le : ‖invSqrtTwo‖ ≤ 1 := by
  rw [invSqrtTwo, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by norm_num))

set_option maxHeartbeats 1000000 in
/-- **(N3)**: on `frameBox ρ`, `negVol(y) ≤ (1 + 2((ϱ+1)ρ)²)^(ϱ+1) det P(y)`. -/
theorem negVol_le_det_dualGram {ρ : ℝ} (hρ : 0 ≤ ρ) {y : 𝔰.G₁} (hy : y ∈ frameBox ρ) :
    negVol y ≤ (1 + 2 * (((𝔰.ϱ : ℝ) + 1) * ρ) ^ 2) ^ (𝔰.ϱ + 1) * (dualGram y).det.re := by
  set E := movedE y
  set G := dualFrame y
  set ζ := ((y⁻¹ : 𝔰.G₁) : 𝕄) * 𝔰.zCol
  set A' := fromCols (invSqrtTwo • E) ζ
  set B' := fromCols (invSqrtTwo • G) (0 : Matrix 𝔰.BesselIndex Unit ℂ)
  set F : Matrix (Fin 𝔰.ϱ ⊕ Unit) (Fin 𝔰.ϱ ⊕ Unit) ℂ := fromBlocks (Gᴴ * G) 0 0 0
  set a : ℝ := ‖A'‖ ^ 2
  have hW : ((y⁻¹ : 𝔰.G₁) : 𝕄) * negFrame 𝔰 = A' - B' := by
    rw [inv_mul_negFrame]
    ext i (j | j) <;> simp [A', B', E, G, ζ, mul_sub]
  have hB : B'ᴴ * B' = (2⁻¹ : ℂ) • F := by
    simp only [B', F, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols,
      invSqrtTwo_gram]
    ext (i | i) (j | j) <;> simp
  have ha : a ≤ (((𝔰.ϱ : ℝ) + 1) * ρ) ^ 2 := by
    have hA : ‖A'‖ ≤ ((𝔰.ϱ : ℝ) + 1) * ρ := by
      refine (l2_opNorm_le_sum_col _).trans ?_
      simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
      have h1 : ∀ c : Fin 𝔰.ϱ, ‖(WithLp.toLp 2 (fun i ↦ A' i (Sum.inl c)) :
          EuclideanSpace ℂ 𝔰.BesselIndex)‖ ≤ ρ := by
        intro c
        have e : (WithLp.toLp 2 (fun i ↦ A' i (Sum.inl c)) : EuclideanSpace ℂ 𝔰.BesselIndex) =
            invSqrtTwo • frameVector y (Fin.castSucc c) := by
          ext i
          simp [A', E, movedE, frameVector, inclMatrix, Matrix.mul_apply, Shape.besselFrame,
            Matrix.one_apply]
        rw [e, norm_smul]
        calc ‖invSqrtTwo‖ * ‖frameVector y (Fin.castSucc c)‖ ≤ 1 * ρ :=
              mul_le_mul norm_invSqrtTwo_le (hy _) (norm_nonneg _) zero_le_one
          _ = ρ := one_mul ρ
      have h2 : ‖(WithLp.toLp 2 (fun i ↦ A' i (Sum.inr ())) :
          EuclideanSpace ℂ 𝔰.BesselIndex)‖ ≤ ρ := by
        have e : (WithLp.toLp 2 (fun i ↦ A' i (Sum.inr ())) : EuclideanSpace ℂ 𝔰.BesselIndex) =
            frameVector y (Fin.last 𝔰.ϱ) := by
          ext i
          simp [A', ζ, frameVector, inclMatrix, Matrix.mul_apply, Shape.besselFrame, Shape.z,
            Matrix.one_apply]
        rw [e]; exact hy _
      calc _ ≤ (∑ _c : Fin 𝔰.ϱ, ρ) + ρ := add_le_add (Finset.sum_le_sum fun c _ ↦ h1 c) h2
        _ = ((𝔰.ϱ : ℝ) + 1) * ρ := by simp; ring
    exact pow_le_pow_left₀ (norm_nonneg _) hA 2
  have hF : F.PosSemidef := by
    have : F = (fromCols G (0 : Matrix 𝔰.BesselIndex Unit ℂ))ᴴ *
        fromCols G (0 : Matrix 𝔰.BesselIndex Unit ℂ) := by
      simp only [F, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols]
      ext (i | i) (j | j) <;> simp
    rw [this]; exact posSemidef_conjTranspose_mul_self _
  have hle : 1 + (A' - B')ᴴ * (A' - B') ≤ ((1 + 2 * a : ℝ) : ℂ) • (1 + F) := by
    rw [le_iff]
    have e : ((1 + 2 * a : ℝ) : ℂ) • (1 + F) - (1 + (A' - B')ᴴ * (A' - B')) =
        (2 : ℂ) • ((a : ℂ) • (1 : Matrix (Fin 𝔰.ϱ ⊕ Unit) (Fin 𝔰.ϱ ⊕ Unit) ℂ) - A'ᴴ * A') +
          ((2 * a : ℝ) : ℂ) • F + (A' + B')ᴴ * (A' + B') := by
      have e2 : (A' - B')ᴴ * (A' - B') =
          (2 : ℂ) • (A'ᴴ * A') + (2 : ℂ) • (B'ᴴ * B') - (A' + B')ᴴ * (A' + B') := by
        simp only [conjTranspose_sub, conjTranspose_add, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.add_mul, Matrix.mul_add]
        module
      rw [e2, hB]
      push_cast
      module
    rw [e]
    have hcA : ((a : ℂ) • (1 : Matrix (Fin 𝔰.ϱ ⊕ Unit) (Fin 𝔰.ϱ ⊕ Unit) ℂ) - A'ᴴ * A').PosSemidef :=
      le_iff.1 (conjTranspose_mul_self_le A')
    refine ((hcA.smul (by rw [Complex.le_def]; norm_num)).add (hF.smul ?_)).add
      (posSemidef_conjTranspose_mul_self _)
    exact_mod_cast (by positivity : (0 : ℝ) ≤ 2 * a)
  have hpsd : (1 + (A' - B')ᴴ * (A' - B')).PosSemidef :=
    PosSemidef.one.add (posSemidef_conjTranspose_mul_self _)
  have h1 := PosSemidef.det_le_det hpsd hle
  rw [← hW, det_one_add_negFrame_gram, det_smul] at h1
  have hdetF : (1 + F).det = (dualGram y).det := by
    have : (1 : Matrix (Fin 𝔰.ϱ ⊕ Unit) (Fin 𝔰.ϱ ⊕ Unit) ℂ) + F =
        fromBlocks (1 + Gᴴ * G) 0 0 1 := by
      rw [← fromBlocks_one, fromBlocks_add]; simp
    rw [this, det_fromBlocks_zero₂₁, det_one, mul_one]; rfl
  rw [hdetF, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at h1
  have h4 := (Complex.le_def.1 h1).1
  have hre : ((((1 + 2 * a : ℝ) : ℂ) ^ (𝔰.ϱ + 1)) * (dualGram y).det).re =
      (1 + 2 * a) ^ (𝔰.ϱ + 1) * (dualGram y).det.re := by
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rw [Complex.ofReal_re, hre] at h4
  refine h4.trans ?_
  have hdet0 : 0 ≤ (dualGram y).det.re := (Complex.le_def.1 (posSemidef_dualGram y).det_nonneg).1
  gcongr

/-- **Theorem 4.2 (tube transfer)**: for `u ∈ 𝖴⁰`, `h ∈ U(κ)`, `g ∈ frameBox ρ`,
`det P(u h g) ≤ C_ρ · negVol(u) · det P(g)` with
`C_ρ = (4 + 2(ϱρ)²)^ϱ · 2^(ϱ+1) · (1 + 2((ϱ+1)ρ)²)^(ϱ+1)` (`ρ^{O(n)}`). -/
theorem det_dualGram_mul_le {ρ : ℝ} (hρ : 0 ≤ ρ) {u g : 𝔰.G₁} (hu : u ∈ besselU0)
    (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (hg : g ∈ frameBox ρ) :
    (dualGram (u * embedH h * g)).det.re ≤
      (4 + 2 * ((𝔰.ϱ : ℝ) * ρ) ^ 2) ^ 𝔰.ϱ * 2 ^ (𝔰.ϱ + 1) *
        (1 + 2 * (((𝔰.ϱ : ℝ) + 1) * ρ) ^ 2) ^ (𝔰.ϱ + 1) * negVol u * (dualGram g).det.re := by
  have hfix : u * embedH h ∈ besselFixer := mul_embedH_mem_besselFixer hu h
  have hbox : u * (embedH h * g) ∈ frameBox ρ := by
    have e : u * (embedH h * g) = (u * embedH h) * g := (mul_assoc _ _ _).symm
    simp only [frameBox, Set.mem_setOf_eq, e, frameVector_mul_of_mem_besselFixer hfix]
    exact hg
  have h1 := det_dualGram_le_negVol hbox
  have h2 := negVol_mul_le u (embedH h * g)
  rw [negVol_embedH_mul, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at h2
  have h3 := negVol_le_det_dualGram hρ hg
  rw [mul_assoc u]
  set C₂ := (4 + 2 * ((𝔰.ϱ : ℝ) * ρ) ^ 2) ^ 𝔰.ϱ
  set C₃ := (1 + 2 * (((𝔰.ϱ : ℝ) + 1) * ρ) ^ 2) ^ (𝔰.ϱ + 1)
  set N := (2 : ℝ) ^ (𝔰.ϱ + 1)
  have hc : 0 ≤ C₂ := by positivity
  have hN : 0 ≤ N := by positivity
  have hu0 := negVol_nonneg u
  have h4 : N * negVol u * negVol g ≤ N * negVol u * (C₃ * (dualGram g).det.re) :=
    mul_le_mul_of_nonneg_left h3 (mul_nonneg hN hu0)
  have h5 := mul_le_mul_of_nonneg_left (h2.trans h4) hc
  calc (dualGram (u * (embedH h * g))).det.re ≤ C₂ * negVol (u * (embedH h * g)) := h1
    _ ≤ C₂ * (N * negVol u * (C₃ * (dualGram g).det.re)) := h5
    _ = C₂ * N * C₃ * negVol u * (dualGram g).det.re := by ring

end DualGram

end New.RealPlace
