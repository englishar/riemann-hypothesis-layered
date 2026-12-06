module

public import Strip.New.Strip.Cover.TubeSplitK
public import Strip.New.Strip.Cover.SepBlockAhat

set_option autoImplicit false

/-! # The node change of variables on the `E_V` block only

`Π = C C⁺` (the orthogonal projector onto `range C`, `C = C_E(Λ)`), and
`vrotM C H M = (1 − Π)M + Π M diag(H, 1)`: on `𝔸 = ρ̂(ℂ^{n×(κ+n)})` this rotates the block
`E_V = ρ̂(C·ℂ^{ϱ×κ} | 0)` by `R_H` and fixes `E_Vᗮ` (`E_P ⊕ E_W`).
* **`vrot`**: `vrotM` as `AhatE D ≃ₗᵢ[ℝ] AhatE D`;
* **`omegaKN_vrot`**: `ω_G(T a, T r) = ω_G(a, r)` for `G = pieceWeight Q C 1`;
* **`node_fixer_eqT`**: `node_fixer_eq` for any isometry `T` preserving `ω_G`;
* **`frob_splitV`**: `X_j(tz) = T_H(X_j(z) + v_j)` with **`v_j = x_j^{-1/2}ρ̂(C·B̃ᴴ | 0) ∈ E_V`**
  (the `⊥` part of the node point is fixed by the fixer);
* **`nodeIntP_frob_fixer_eqV`**: the node at `t z` in kernel form with the `E_V` offset.
-/

@[expose] public section

noncomputable section
open MeasureTheory Matrix Metric
open scoped Matrix.Norms.Frobenius

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar New.ShearPartition

variable {P : Parameters} {D : Data P}

/-! ### The projector `Π = C C⁺` -/

section Proj
variable {m r : Type*} [Fintype m] [Fintype r] [DecidableEq m] [DecidableEq r]

/-- `Π = C C⁺`. -/
def projC (C : Matrix m r ℂ) : Matrix m m ℂ := C * cplus C

lemma cplus_mul_self {C : Matrix m r ℂ} (hC : IsUnit (Cᴴ * C).det) : cplus C * C = 1 := by
  rw [cplus, Matrix.mul_assoc, nonsing_inv_mul _ hC]

lemma projC_mul_self {C : Matrix m r ℂ} (hC : IsUnit (Cᴴ * C).det) :
    projC C * projC C = projC C := by
  rw [projC, Matrix.mul_assoc, ← Matrix.mul_assoc (cplus C), cplus_mul_self hC, Matrix.one_mul]

lemma projC_mul_C {C : Matrix m r ℂ} (hC : IsUnit (Cᴴ * C).det) : projC C * C = C := by
  rw [projC, Matrix.mul_assoc, cplus_mul_self hC, Matrix.mul_one]

lemma projC_mul_perp {C : Matrix m r ℂ} {k : Type*} [Fintype k] {p : Matrix m k ℂ}
    (hp : Cᴴ * p = 0) : projC C * p = 0 := by
  rw [projC, cplus, Matrix.mul_assoc, Matrix.mul_assoc, hp, Matrix.mul_zero, Matrix.mul_zero]

lemma projC_conjTranspose (C : Matrix m r ℂ) : (projC C)ᴴ = projC C := by
  rw [projC, cplus, conjTranspose_mul, conjTranspose_mul, conjTranspose_nonsing_inv,
    conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

lemma one_sub_projC_sq {C : Matrix m r ℂ} (hC : IsUnit (Cᴴ * C).det) :
    (1 - projC C) * (1 - projC C) = 1 - projC C := by
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, projC_mul_self hC, Matrix.one_mul,
    Matrix.mul_one, Matrix.one_mul]; abel

lemma one_sub_projC_mul {C : Matrix m r ℂ} (hC : IsUnit (Cᴴ * C).det) :
    (1 - projC C) * projC C = 0 := by
  rw [Matrix.sub_mul, projC_mul_self hC, Matrix.one_mul, sub_self]

lemma projC_mul_one_sub {C : Matrix m r ℂ} (hC : IsUnit (Cᴴ * C).det) :
    projC C * (1 - projC C) = 0 := by
  rw [Matrix.mul_sub, projC_mul_self hC, Matrix.mul_one, sub_self]

end Proj

/-! ### The `E_V`-block rotation -/

/-- `M ↦ (1 − Π)M + Π M diag(H, 1)`. -/
def vrotM (C : Matrix (Fin (n D)) (Fin D.shape.ϱ) ℂ) (H : Matrix D.shape.κ D.shape.κ ℂ)
    (M : Matrix (Fin (n D)) (Fin (sliceCols D.shape)) ℂ) :
    Matrix (Fin (n D)) (Fin (sliceCols D.shape)) ℂ :=
  (1 - projC C) * M + projC C * M * diagK H

lemma vrotM_add (C : Matrix (Fin (n D)) (Fin D.shape.ϱ) ℂ) (H : Matrix D.shape.κ D.shape.κ ℂ)
    (M N : Matrix (Fin (n D)) (Fin (sliceCols D.shape)) ℂ) :
    vrotM C H (M + N) = vrotM C H M + vrotM C H N := by
  simp only [vrotM, Matrix.mul_add, Matrix.add_mul]; abel

lemma vrotM_smul (C : Matrix (Fin (n D)) (Fin D.shape.ϱ) ℂ) (H : Matrix D.shape.κ D.shape.κ ℂ)
    (a : ℂ) (M : Matrix (Fin (n D)) (Fin (sliceCols D.shape)) ℂ) :
    vrotM C H (a • M) = a • vrotM C H M := by
  simp only [vrotM, Matrix.mul_smul, Matrix.smul_mul, smul_add]

lemma vrotM_vrotM {C : Matrix (Fin (n D)) (Fin D.shape.ϱ) ℂ} (hC : IsUnit (Cᴴ * C).det)
    {H H' : Matrix D.shape.κ D.shape.κ ℂ} (hH : diagK (D := D) H * diagK H' = 1)
    (M : Matrix (Fin (n D)) (Fin (sliceCols D.shape)) ℂ) :
    vrotM C H' (vrotM C H M) = M := by
  simp only [vrotM, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, one_sub_projC_sq hC,
    one_sub_projC_mul hC, projC_mul_one_sub hC, projC_mul_self hC, Matrix.zero_mul, add_zero,
    zero_add]
  rw [Matrix.mul_assoc (projC C * M), hH, Matrix.mul_one, ← Matrix.add_mul, sub_add_cancel,
    Matrix.one_mul]

lemma trace_mul_cycle {m : Type*} [Fintype m] (A B : Matrix m m ℂ) :
    (A * B).trace = (B * A).trace := Matrix.trace_mul_comm A B

set_option maxHeartbeats 1000000 in
lemma frobSq_vrotM {C : Matrix (Fin (n D)) (Fin D.shape.ϱ) ℂ} (hC : IsUnit (Cᴴ * C).det)
    {H : Matrix D.shape.κ D.shape.κ ℂ} (hH : H * Hᴴ = 1)
    (M : Matrix (Fin (n D)) (Fin (sliceCols D.shape)) ℂ) :
    frobSq (vrotM C H M) = frobSq M := by
  suffices key : (vrotM C H M * (vrotM C H M)ᴴ).trace = (M * Mᴴ).trace by
    rw [frobSq_eq_trace, frobSq_eq_trace, key]
  set Pm := projC C
  have hPh : Pmᴴ = Pm := projC_conjTranspose C
  have hU : diagK (D := D) H * (diagK H)ᴴ = 1 := diagK_mul_conjTranspose hH
  have hQh : (1 - Pm)ᴴ = 1 - Pm := by rw [conjTranspose_sub, conjTranspose_one, hPh]
  have hQQ := one_sub_projC_sq hC
  have hQP := one_sub_projC_mul hC
  have hPQ := projC_mul_one_sub hC
  have hPP := projC_mul_self hC
  have h1 : ((1 - Pm) * M * ((1 - Pm) * M)ᴴ).trace = (M * (Mᴴ * (1 - Pm))).trace := by
    simp only [conjTranspose_mul, hQh, Matrix.mul_assoc]
    rw [trace_mul_cycle (1 - Pm), Matrix.mul_assoc, Matrix.mul_assoc, hQQ]
  have h4 : (Pm * M * diagK H * (Pm * M * diagK H)ᴴ).trace = (M * (Mᴴ * Pm)).trace := by
    simp only [conjTranspose_mul, hPh, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (diagK H) (diagK H)ᴴ, hU, Matrix.one_mul, trace_mul_cycle Pm,
      Matrix.mul_assoc, Matrix.mul_assoc, hPP]
  have h2 : ((1 - Pm) * M * (Pm * M * diagK H)ᴴ).trace = 0 := by
    simp only [conjTranspose_mul, hPh, Matrix.mul_assoc]
    rw [trace_mul_cycle (1 - Pm), Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hPQ,
      Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero, trace_zero]
  have h3 : (Pm * M * diagK H * ((1 - Pm) * M)ᴴ).trace = 0 := by
    simp only [conjTranspose_mul, hQh, Matrix.mul_assoc]
    rw [trace_mul_cycle Pm, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hQP,
      Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero, trace_zero]
  rw [vrotM, conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, trace_add,
    trace_add, trace_add, h1, h2, h3, h4, add_zero, zero_add, ← trace_add, ← Matrix.mul_add,
    ← Matrix.mul_add, sub_add_cancel, Matrix.mul_one]

/-- **The `E_V`-block rotation** `T_H` as a linear isometry equivalence. -/
def vrot {C : Matrix (Fin (n D)) (Fin D.shape.ϱ) ℂ} (hC : IsUnit (Cᴴ * C).det)
    {H : Matrix D.shape.κ D.shape.κ ℂ} (hH : H * Hᴴ = 1) (hH' : Hᴴ * H = 1) :
    AhatE D ≃ₗᵢ[ℝ] AhatE D where
  toFun r := frobL D (vrotM C H (frobMat D r))
  invFun r := frobL D (vrotM C Hᴴ (frobMat D r))
  map_add' r s := by rw [frobMat_add, vrotM_add, map_add]
  map_smul' a r := by
    rw [frobMat_smul, vrotM_smul, RingHom.id_apply,
      show ((a : ℂ) • vrotM C H (frobMat D r)) = a • vrotM C H (frobMat D r) by
        ext i j; simp [Complex.real_smul], map_smul]
  left_inv r := by
    simp only [frobMat_frobL]
    rw [vrotM_vrotM hC (diagK_mul_conjTranspose (D := D) hH ▸ (diagK_conjTranspose H ▸ rfl)),
      frobL_frobMat]
  right_inv r := by
    simp only [frobMat_frobL]
    have h : diagK (D := D) Hᴴ * diagK H = 1 := diagK_inv_mul hH
    rw [vrotM_vrotM hC h, frobL_frobMat]
  norm_map' r := by
    have h1 := norm_frobL_sq (vrotM C H (frobMat D r))
    rw [frobSq_vrotM hC hH, frobSq_frobMat] at h1
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

lemma vrot_apply {C : Matrix (Fin (n D)) (Fin D.shape.ϱ) ℂ} (hC : IsUnit (Cᴴ * C).det)
    {H : Matrix D.shape.κ D.shape.κ ℂ} (hH : H * Hᴴ = 1) (hH' : Hᴴ * H = 1) (r : AhatE D) :
    vrot hC hH hH' r = frobL D (vrotM C H (frobMat D r)) := rfl

/-! ### `ω_G` sees `T_H` as `R_H` -/

lemma omegaKN_eq_GK (G : Matrix (Fin D.shape.ϱ) (Fin (n D)) ℂ) (X R : AhatE D) :
    omegaKN D G X R = skewCoords ((1 / 2 : ℂ) •
      ((G * kCols D (frobMat D X)) * (G * kCols D (frobMat D R))ᴴ -
        (G * kCols D (frobMat D R)) * (G * kCols D (frobMat D X))ᴴ)) := by
  rw [omegaKN]
  congr 1
  simp only [omegaMatFull, conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

lemma pieceWeight_mul_projC (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)
    {C : Matrix (Fin (n D)) (Fin D.shape.ϱ) ℂ} (hC : IsUnit (Cᴴ * C).det) :
    pieceWeight Q C 1 * projC C = pieceWeight Q C 1 := by
  rw [projC, ← Matrix.mul_assoc, pieceWeight_mul Q hC, Real.sqrt_one, Complex.ofReal_one,
    one_smul, pieceWeight, Real.sqrt_one, Complex.ofReal_one, one_smul, cplus, Matrix.mul_assoc]

lemma kCols_vrotM (C : Matrix (Fin (n D)) (Fin D.shape.ϱ) ℂ) (H : Matrix D.shape.κ D.shape.κ ℂ)
    (M : Matrix (Fin (n D)) (Fin (sliceCols D.shape)) ℂ) :
    kCols D (vrotM C H M) = (1 - projC C) * kCols D M + projC C * kCols D M * H := by
  rw [vrotM, show kCols D ((1 - projC C) * M + projC C * M * diagK H) =
    kCols D ((1 - projC C) * M) + kCols D (projC C * M * diagK H) from rfl, kCols_mul_diagK,
    kCols_lam_mul, kCols_lam_mul]

lemma G_kCols_vrot (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)
    {C : Matrix (Fin (n D)) (Fin D.shape.ϱ) ℂ} (hC : IsUnit (Cᴴ * C).det)
    {H : Matrix D.shape.κ D.shape.κ ℂ} (hH : H * Hᴴ = 1) (hH' : Hᴴ * H = 1) (a : AhatE D) :
    pieceWeight Q C 1 * kCols D (frobMat D (vrot hC hH hH' a)) =
      pieceWeight Q C 1 * kCols D (frobMat D a) * H := by
  rw [vrot_apply, frobMat_frobL, kCols_vrotM, Matrix.mul_add, ← Matrix.mul_assoc,
    Matrix.mul_sub, Matrix.mul_one, pieceWeight_mul_projC Q hC, sub_self, Matrix.zero_mul,
    zero_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pieceWeight_mul_projC Q hC]

/-- **`ω_G` is `T_H`-invariant** (it sees only the `C`-part, which `T_H` rotates by `H`). -/
theorem omegaKN_vrot (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)
    {C : Matrix (Fin (n D)) (Fin D.shape.ϱ) ℂ} (hC : IsUnit (Cᴴ * C).det)
    {H : Matrix D.shape.κ D.shape.κ ℂ} (hH : H * Hᴴ = 1) (hH' : Hᴴ * H = 1) (a r : AhatE D) :
    omegaKN D (pieceWeight Q C 1) (vrot hC hH hH' a) (vrot hC hH hH' r) =
      omegaKN D (pieceWeight Q C 1) a r := by
  rw [omegaKN_eq_GK, omegaKN_eq_GK, G_kCols_vrot Q hC hH hH', G_kCols_vrot Q hC hH hH']
  simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc H Hᴴ, hH, Matrix.one_mul, ← Matrix.mul_assoc H Hᴴ, hH, Matrix.one_mul]

/-! ### The node with a general `ω`-preserving isometry -/

/-- **`node_fixer_eq` with any `ω_G`-preserving isometry `T`** (here `T = T_H`). -/
theorem node_fixer_eqT {Xs Ys : Type} (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)
    {C : Matrix (Fin (n D)) (Fin D.shape.ϱ) ℂ} (hC : IsUnit (Cᴴ * C).det) {xj : ℝ} (hxj : 0 ≤ xj)
    (T : AhatE D ≃ₗᵢ[ℝ] AhatE D)
    (hT : ∀ a r, omegaKN D (pieceWeight Q C 1) (T a) (T r) = omegaKN D (pieceWeight Q C 1) a r)
    (bb aa : ℝ) (u : Ys → AhatE D) (v : Xs → AhatE D) (x : Xs) (y : Ys) (Xtz : AhatE D)
    (hsplit : Xtz = T (u y + v x))
    (Yt : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ) (Bt : Matrix D.shape.κ (Fin D.shape.ϱ) ℂ)
    (p p' : Matrix (Fin (n D)) D.shape.κ ℂ) (hp : Cᴴ * p = 0) (hp' : Cᴴ * p' = 0)
    (hX : kCols D (frobMat D (√xj • u y)) = C * Yt + p)
    (hV : kCols D (frobMat D (√xj • v x)) = C * Btᴴ + p')
    (Sy : Ys → CellIdx D → ℝ) (ct : Xs → CellIdx D → ℝ) (Stz σ : CellIdx D → ℝ)
    (hS : Stz = Sy y + ct x - chartBilin D Q Yt Bt) :
    ((∫ r, (closedBall (0 : AhatE D) bb).indicator 1 r * (closedBall Xtz aa).indicator 1 r *
        theta (Stz + xj • omegaKN D (pieceWeight Q C 1) Xtz r - σ) : ℝ) : ℂ) =
      smoothKernel bb aa u v Sy
        (fun x' r ↦ ct x' - σ + xj • omegaKN D (pieceWeight Q C 1) (v x') r)
        (fun y' r ↦ -(xj • omegaKN D (pieceWeight Q C 1) (u y') r)) x y := by
  set G := pieceWeight Q C 1
  rw [← T.measurePreserving.integral_comp T.toHomeomorph.isClosedEmbedding.measurableEmbedding]
  have hpt : ∀ r : AhatE D,
      (closedBall (0 : AhatE D) bb).indicator (1 : AhatE D → ℝ) (T r) *
        (closedBall Xtz aa).indicator 1 (T r) *
        theta (Stz + xj • omegaKN D G Xtz (T r) - σ) =
      (closedBall (0 : AhatE D) bb).indicator 1 r * (closedBall (u y + v x) aa).indicator 1 r *
        theta (Stz + xj • omegaKN D G (u y + v x) r - σ) := by
    intro r
    have h1 : T r ∈ closedBall (0 : AhatE D) bb ↔ r ∈ closedBall 0 bb := by
      simp only [mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map]
    have h2 : T r ∈ closedBall Xtz aa ↔ r ∈ closedBall (u y + v x) aa := by
      simp only [mem_closedBall, dist_eq_norm, hsplit, ← map_sub, LinearIsometryEquiv.norm_map]
    have h3 : omegaKN D G Xtz (T r) = omegaKN D G (u y + v x) r := by rw [hsplit, hT]
    rw [h3]
    by_cases hb : r ∈ closedBall (0 : AhatE D) bb
    · rw [Set.indicator_of_mem (h1.2 hb), Set.indicator_of_mem hb]
      by_cases ha : r ∈ closedBall (u y + v x) aa
      · rw [Set.indicator_of_mem (h2.2 ha), Set.indicator_of_mem ha]; simp
      · rw [Set.indicator_of_notMem (fun h ↦ ha (h2.1 h)), Set.indicator_of_notMem ha]; simp
    · rw [Set.indicator_of_notMem (fun h ↦ hb (h1.1 h)), Set.indicator_of_notMem hb]; simp
  simp_rw [hpt]
  refine integral_node_eq_smoothKernel bb aa u v Sy _ _ (fun x' ↦ ?_) (fun y' ↦ ?_) x y _ ?_
  · exact measurable_const.sub measurable_const |>.add
      ((continuous_omegaKN_right (D := D) G (v x')).measurable.const_smul xj)
  · exact ((continuous_omegaKN_right (D := D) G (u y')).measurable.const_smul xj).neg
  · intro r
    have hc : xj • omegaKN D G (u y) (v x) = chartBilin D Q Yt Bt := by
      rw [smul_omegaKN_eq G hxj]
      exact omegaKN_pieceWeight_eq Q hC _ _ Yt Bt p p' hp hp' hX hV
    rw [omegaKN_add_add, smul_add, smul_add, hc, hS]
    abel

/-! ### The concrete split with the `E_V` offset -/

section Concrete
variable {γ : D.shape.G₁}

variable (D) in
/-- The `Z`-columns of a slice-shaped matrix. -/
def zCols (M : Matrix (Fin (n D)) (Fin (sliceCols D.shape)) ℂ) : Matrix (Fin (n D)) (Fin (n D)) ℂ :=
  fun i a ↦ M i (Fintype.equivFin _ (Sum.inr a))

lemma ext_kz {M M' : Matrix (Fin (n D)) (Fin (sliceCols D.shape)) ℂ}
    (hk : kCols D M = kCols D M') (hz : zCols D M = zCols D M') : M = M' := by
  ext i j
  obtain ⟨j', rfl⟩ := (Fintype.equivFin (D.shape.κ ⊕ Fin (n D))).surjective j
  rcases j' with k | a
  · exact congrFun (congrFun hk i) k
  · exact congrFun (congrFun hz i) a

lemma zCols_add (M N : Matrix (Fin (n D)) (Fin (sliceCols D.shape)) ℂ) :
    zCols D (M + N) = zCols D M + zCols D N := rfl

lemma zCols_lam_mul (L : Matrix (Fin (n D)) (Fin (n D)) ℂ)
    (M : Matrix (Fin (n D)) (Fin (sliceCols D.shape)) ℂ) : zCols D (L * M) = L * zCols D M := by
  ext i k; simp [zCols, Matrix.mul_apply]

lemma zCols_mul_diagK (M : Matrix (Fin (n D)) (Fin (sliceCols D.shape)) ℂ)
    (H : Matrix D.shape.κ D.shape.κ ℂ) : zCols D (M * diagK H) = zCols D M := by
  ext i a
  simp only [zCols, diagK, Matrix.mul_apply, submatrix_apply]
  rw [← (Fintype.equivFin (D.shape.κ ⊕ Fin (D.shape.ϱ + 1))).sum_comp]
  simp [Fintype.sum_sum_type, fromBlocks_apply₁₂, fromBlocks_apply₂₂, Matrix.one_apply]

lemma kCols_colK (M : Matrix (Fin (n D)) D.shape.κ ℂ) : kCols D (colK D M) = M := by
  ext i k; simp [kCols, colK]

lemma zCols_colK (M : Matrix (Fin (n D)) D.shape.κ ℂ) : zCols D (colK D M) = 0 := by
  ext i a; simp [zCols, colK]

lemma zCols_AK (b : SliceBase D γ) (z z' : D.shape.G₁) : zCols D (AK b z) = zCols D (AK b z') := by
  ext i a; simp [zCols, AK, sliceMatP, sliceMatN]

lemma split_alg {m r k : Type*} [Fintype m] [Fintype r] [Fintype k] [DecidableEq m]
    [DecidableEq k] (Pm : Matrix m m ℂ) (C : Matrix m r ℂ) (Yv Bh : Matrix r k ℂ)
    (p : Matrix m k ℂ) (H : Matrix k k ℂ) (hPC : Pm * C = C) (hQC : (1 - Pm) * C = 0)
    (hPp : Pm * p = 0) (hH' : Hᴴ * H = 1) :
    (C * Yv + p + C * Bh + p * (Hᴴ - 1)) * H =
      (1 - Pm) * (C * Yv + p + C * Bh) + Pm * (C * Yv + p + C * Bh) * H := by
  have hQp : (1 - Pm) * p = p := by rw [Matrix.sub_mul, hPp, Matrix.one_mul, sub_zero]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, ← Matrix.mul_assoc, hPC, hQC, hPp, hQp,
    Matrix.zero_mul, Matrix.one_mul]
  rw [Matrix.mul_assoc p, Matrix.sub_mul, hH', Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
  abel

/-- The recentred fixer's `B̃ = B_f + (H_f − 1)A_Λᴴ`. -/
def btK (b : SliceBase D γ) (f : D.shape.G₁) (x : Coord (n D)) : Matrix D.shape.κ (Fin D.shape.ϱ) ℂ :=
  fcB f + (fcH f - 1) * (Ak b x)ᴴ

/-- **The `E_V` node offset** `v_j(Λ; f) = x_j^{-1/2}ρ̂(C_E B̃ᴴ | 0) ∈ E_V`. -/
def frobVV (b : SliceBase D γ) (j : Fin (mC D + 1)) (f : D.shape.G₁) (x : Coord (n D)) :
    AhatE D :=
  (√(nodes (mC D) j))⁻¹ • frobL D (colK D (CEk b x * (btK b f x)ᴴ))

lemma frobVV_mem_EV (b : SliceBase D γ) (j : Fin (mC D + 1)) (f : D.shape.G₁) (x : Coord (n D)) :
    frobVV b j f x ∈ EV (CEk b x) := by
  refine (EV (CEk b x)).smul_mem _ ⟨(btK b f x)ᴴ, rfl⟩

variable {ρ' : ℝ} {b : SliceBase D γ} {hρ : 1 ≤ ρ'} {hρρ : ρ' ≤ ρ D}

/-- **The `E_V` split** `X_j(tz) = T_H(X_j(z) + v_j)`: the `⊥` part of the node point is fixed. -/
theorem frob_splitV (c : CellInputP (sliceShearK b hρ hρρ)) (j : Fin (mC D + 1))
    {t : D.shape.G₁} (ht : t ∈ besselFixer) (z : D.shape.G₁) (x : Coord (n D))
    (hH : fcH (nodeFix b t) * (fcH (nodeFix b t))ᴴ = 1)
    (hH' : (fcH (nodeFix b t))ᴴ * fcH (nodeFix b t) = 1) :
    (SmoothInputP.frob c).X j (t * z) x =
      vrot (isUnit_CEk b x) hH hH' ((SmoothInputP.frob c).X j z x + frobVV b j (nodeFix b t) x) := by
  obtain ⟨hf, heq⟩ := k₀_mul_fixer b ht z
  set H := fcH (nodeFix b t)
  set C := CEk b x
  set L := (lam x)⁻¹
  set s := ((√(nodes (mC D) j))⁻¹ : ℝ)
  have hC := isUnit_CEk b x
  show s • frobL D (L * AK b (t * z)) =
    frobL D (vrotM C H (frobMat D (s • frobL D (L * AK b z) + frobVV b j (nodeFix b t) x)))
  rw [frobVV, ← smul_add, ← map_add, frobMat_smul, frobMat_frobL, vrotM_smul,
    show ((s : ℂ) • vrotM C H (L * AK b z + colK D (C * (btK b (nodeFix b t) x)ᴴ))) =
      s • vrotM C H (L * AK b z + colK D (C * (btK b (nodeFix b t) x)ᴴ)) by
        ext; simp [Complex.real_smul], map_smul]
  congr 2
  -- the `κ`-columns and the `Z`-columns
  have hsplit := lam_hatY_split (𝔰 := D.shape) L (gramSection b.Z) (b.k₀ * z)
  set p := perpPart (L * (fRows (gramSection b.Z) * D.shape.isotropicCols))
    (L * (fRows (gramSection b.Z) * D.shape.definiteCols))
  have hp : Cᴴ * p = 0 := conjTranspose_mul_perpPart C hC _
  have hY := hatY_fixer b (f := nodeFix b t) hf (b.k₀ * z)
  have hoff : L * offHat b (nodeFix b t) = C * (btK b (nodeFix b t) x)ᴴ + p * (Hᴴ - 1) := by
    have h1 := lam_hatY_fixer_split L (gramSection b.Z) (f := nodeFix b t) hf (b.k₀ * z)
    simp only at h1
    rw [Matrix.mul_assoc, hY, Matrix.mul_add] at h1
    rw [add_left_cancel h1, nodeOffset_W_eq (f := nodeFix b t) hf]; rfl
  have hYtz : hatY (gramSection b.Z) (b.k₀ * (t * z)) =
      (hatY (gramSection b.Z) (b.k₀ * z) + offHat b (nodeFix b t)) * H := by
    rw [heq, show (b.k₀ * t⁻¹ * b.k₀⁻¹) = nodeFix b t from rfl, ← hY, Matrix.mul_assoc, hH',
      Matrix.mul_one]
  have hP1 : (1 - projC C) * C = 0 := by rw [Matrix.sub_mul, projC_mul_C hC, Matrix.one_mul, sub_self]
  have hPp : projC C * p = 0 := projC_mul_perp hp
  have hs' : L * hatY (gramSection b.Z) (b.k₀ * z) = C * (canonY (b.k₀ * z) + Ak b x) + p := hsplit
  refine ext_kz ?_ ?_
  · rw [kCols_vrotM, kCols_lam_mul, kCols_AK, hYtz, show kCols D (L * AK b z + colK D (C *
      (btK b (nodeFix b t) x)ᴴ)) = kCols D (L * AK b z) + kCols D (colK D (C *
      (btK b (nodeFix b t) x)ᴴ)) from rfl, kCols_colK, kCols_lam_mul, kCols_AK,
      ← Matrix.mul_assoc, Matrix.mul_add, hoff, hs', ← add_assoc]
    exact split_alg _ _ _ _ _ _ (projC_mul_C hC) hP1 hPp hH'
  · rw [vrotM, zCols_add, zCols_mul_diagK, zCols_lam_mul, zCols_lam_mul, zCols_lam_mul,
      zCols_add, zCols_colK, add_zero, zCols_lam_mul, zCols_AK b (t * z) z,
      ← Matrix.add_mul, sub_add_cancel, Matrix.one_mul]

/-- **The node at `t z` for the concrete input, with the `E_V` offset**. -/
theorem nodeIntP_frob_fixer_eqV {γ : D.shape.G₁} {ρ' : ℝ} {b : SliceBase D γ} {hρ : 1 ≤ ρ'}
    {hρρ : ρ' ≤ ρ D} (c : CellInputP (sliceShearK b hρ hρρ))
    (hCE : ∀ x, c.CE x = CEk b x) (hA : ∀ x, c.A x = Ak b x) (p : PieceIdx c)
    (j : Fin (mC D + 1)) (σ : CellIdx D → ℤ) {t : D.shape.G₁} (ht : t ∈ besselFixer)
    (z : D.shape.G₁) {x : Coord (n D)} (hx : x ∈ c.pc p) :
    ((∫ r, nodeIntP (SmoothInputP.frob c) p j σ (t * z) x r : ℝ) : ℂ) =
      smoothKernel (bR D) (aR D) (fun z' ↦ (SmoothInputP.frob c).X j z' x)
        (fun t' ↦ frobVV b j (nodeFix b t') x) (fun z' ↦ c.S p z' x)
        (fun t' r ↦ fixerChartShift D (c.Q p.1 p.2)
            (fcC ((recentreU (c.A x))⁻¹ * nodeFix b t' * recentreU (c.A x))) - ofInt σ +
          nodes (mC D) j • omegaKN D (pieceWeight (c.Q p.1 p.2) (c.CE x) 1)
            (frobVV b j (nodeFix b t') x) r)
        (fun z' r ↦ -(nodes (mC D) j •
          omegaKN D (pieceWeight (c.Q p.1 p.2) (c.CE x) 1) ((SmoothInputP.frob c).X j z' x) r))
        t z := by
  obtain ⟨hf, -⟩ := k₀_mul_fixer b ht 1
  obtain ⟨hH, hH', -⟩ := fixerCols_spec hf
  have hC := isUnit_CEk b x
  unfold nodeIntP SmoothInputP.ω
  rw [hCE x]
  refine node_fixer_eqT (c.Q p.1 p.2) hC (nodes_pos (D := D) j).le (vrot hC hH hH')
    (omegaKN_vrot (c.Q p.1 p.2) hC hH hH') (bR D) (aR D)
    (fun z' ↦ (SmoothInputP.frob c).X j z' x) (fun t' ↦ frobVV b j (nodeFix b t') x) t z _
    (frob_splitV c j ht z x hH hH') (canonY (b.k₀ * z) + Ak b x) (btK b (nodeFix b t) x)
    (perpPart (CEk b x) (Kk b x)) 0
    (conjTranspose_mul_perpPart (CEk b x) hC _) (Matrix.mul_zero _) ?_ ?_ _ _ _ _ ?_
  · exact frob_kCols_X c j z x
  · rw [frobVV, sqrt_smul_inv_smul (nodes_pos j), frobMat_frobL, kCols_colK, add_zero, btK]
  · rw [c.S_fixer p ht z x, hA x]; rfl

end Concrete

end New.Strip34.Cover
