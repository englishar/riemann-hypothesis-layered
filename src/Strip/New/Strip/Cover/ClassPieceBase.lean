module

public import Strip.New.Strip.Cover.CellOfPiece
public import Strip.New.Strip.Cover.TubeNum
public import Strip.New.Strip.Cover.LiftShiftK
public import Strip.New.Strip.Cover.DiagUnitaryBound
public import Strip.New.Strip.Cover.GsW

set_option autoImplicit false

/-! # Lift item 1: the base data of a class piece, `RotCellPre.ofClassPiece`

For a slice base `B` with `B.Z = realFrameGram γ`:

* **the rotated base** at the Gram–Schmidt base `Z₀ = gsMat B.Z`: `a = rowGS B.Z`,
  `κm = diag(a)⁻¹ Z₀` (`κm κmᴴ = 1`, `gsRow_orth`), `U₀ = 1`, `Z_eq : diag(a) κm = Z₀ · leviFrame 1`;
* **`gramDiscReal_gsMat`**: `𝗀(gsMat Z) = 𝗀(realFrameGram γ)` (Gram–Schmidt by `besselU`);
* **`isBoundedInCell_gs`**: `IsBoundedInCell (diag a·κm) (Tρ^{4n})` from `|Z₀_ab| ≤ ρ²`;
* the side bounds `4 ≤ P′`, `n ≤ P′`, `k + n ≤ P′` at `P′ = Tρ^{4n}`;
* **`RotCellPre.ofClassPiece`**: `ofPiece` at these, with `W = topW D γ` and the twisted base
  `𝔅 = twistBase B.k₀ S`.
-/

@[expose] public section

noncomputable section

open Matrix Matrix.Norms.L2Operator

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace New.ShearHaar

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁}

/-! ### The rotated base -/

lemma linIndep_rows_of_openCell {Z : D.shape.FrameMatrix} (hZ : Z ∈ D.shape.openCell) :
    LinearIndependent ℂ (rowVec Z) := by
  have hdet : IsUnit Z := (isUnit_iff_isUnit_det Z).2
    (isUnit_iff_ne_zero.2 (det_ne_zero_of_mem_openCell hZ))
  have h := Matrix.linearIndependent_rows_of_isUnit hdet
  have e : rowVec Z = (WithLp.linearEquiv 2 ℂ (Fin (D.shape.ϱ + 1) → ℂ)).symm ∘ fun a ↦ Z a := by
    funext a; rfl
  rw [e]; exact h.map' _ (LinearEquiv.ker _)

/-- The row weights `a = rowGS Z`. -/
def baseA (Z : D.shape.FrameMatrix) : Fin (D.shape.ϱ + 1) → ℝ := fun j ↦ rowGS Z j

lemma baseA_pos {Z : D.shape.FrameMatrix} (hZ : Z ∈ D.shape.openCell) (j) : 0 < baseA Z j :=
  rowGS_pos Z (linIndep_rows_of_openCell hZ) j

/-- The unitary `κm = diag(a)⁻¹ gsMat Z`. -/
def baseκ (Z : D.shape.FrameMatrix) : D.shape.FrameMatrix :=
  diagonal (fun j ↦ ((baseA Z j)⁻¹ : ℂ)) * gsMat Z

lemma gsMat_mul_conjTranspose' (Z : D.shape.FrameMatrix) :
    gsMat Z * (gsMat Z)ᴴ = diagonal fun a ↦ ((baseA Z a ^ 2 : ℝ) : ℂ) := by
  ext a a'
  have hin : (gsMat Z * (gsMat Z)ᴴ) a a' = inner ℂ (gsRow Z a') (gsRow Z a) := by
    simp [gsMat, Matrix.mul_apply, PiLp.inner_apply, mul_comm]
  rw [hin]
  by_cases h : a = a'
  · subst h
    rw [inner_self_eq_norm_sq_to_K, diagonal_apply_eq, baseA, rowGS]; push_cast; rfl
  · rw [gsRow_orth Z (Ne.symm h), diagonal_apply_ne _ h]

lemma baseκ_unitary {Z : D.shape.FrameMatrix} (hZ : Z ∈ D.shape.openCell) :
    baseκ Z * (baseκ Z)ᴴ = 1 := by
  have hpos := baseA_pos hZ
  rw [baseκ, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (gsMat Z),
    gsMat_mul_conjTranspose', diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
  rw [← diagonal_one]; congr 1; funext j
  have hj := (hpos j).ne'
  simp only [Pi.star_apply, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  push_cast
  have hj' : (baseA Z j : ℂ) ≠ 0 := by exact_mod_cast hj
  field_simp

lemma baseZ_eq {Z : D.shape.FrameMatrix} (hZ : Z ∈ D.shape.openCell) :
    diagonal (fun j ↦ (baseA Z j : ℂ)) * baseκ Z = gsMat Z * leviFrame (1 : GL (Fin D.shape.ϱ) ℂ) := by
  have hpos := baseA_pos hZ
  have hL : leviFrame (𝔰 := D.shape) (1 : GL (Fin D.shape.ϱ) ℂ) = 1 := by
    simp [leviFrame]
  rw [hL, Matrix.mul_one, baseκ, ← Matrix.mul_assoc, diagonal_mul_diagonal]
  have : (fun j ↦ (baseA Z j : ℂ) * ((baseA Z j)⁻¹ : ℂ)) = fun _ ↦ 1 := by
    funext j; have hj : (baseA Z j : ℂ) ≠ 0 := by exact_mod_cast (hpos j).ne'
    field_simp
  rw [this, diagonal_one, Matrix.one_mul]

def gsK (B : SliceBase D γ) : D.shape.G₁ := gsK' B.Z

lemma gsK_mem (B : SliceBase D γ) : gsK B ∈ besselFixer := gsK'_mem_besselFixer B.hZ

/-- **The base twist** `k₀″ = gsK⁻¹·k₀ ∈ besselFixer`. -/
def kTw (B : SliceBase D γ) : D.shape.G₁ := (gsK B)⁻¹ * B.k₀

lemma kTw_mem (B : SliceBase D γ) : kTw B ∈ besselFixer := mul_mem (inv_mem (gsK_mem B)) B.hk₀

lemma shift_t_mem (B : SliceBase D γ) (x : D.shape.FixerFactors) :
    (kTw B)⁻¹ * D.shape.fixerShift x ∈ besselFixer :=
  mul_mem (inv_mem (kTw_mem B)) (fixerShift_mem_besselFixer x)

/-- `κm` at the eigenframe: `baseκ · leviFrame U₀` (unitary). -/
lemma baseκU_unitary {Z : D.shape.FrameMatrix} (hZ : Z ∈ D.shape.openCell) (U₀ : GL (Fin D.shape.ϱ) ℂ)
    (hU : ((U₀ : GL (Fin D.shape.ϱ) ℂ) : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)ᴴ * U₀ = 1) :
    (baseκ Z * leviFrame U₀) * (baseκ Z * leviFrame U₀)ᴴ = 1 := by
  rw [conjTranspose_mul, leviFrame_conjTranspose U₀ hU, Matrix.mul_assoc,
    ← Matrix.mul_assoc (leviFrame U₀), leviFrame_mul, mul_inv_cancel, leviFrame_one,
    Matrix.one_mul, baseκ_unitary hZ]

lemma baseZU_eq {Z : D.shape.FrameMatrix} (hZ : Z ∈ D.shape.openCell) (U₀ : GL (Fin D.shape.ϱ) ℂ) :
    diagonal (fun j ↦ (baseA Z j : ℂ)) * (baseκ Z * leviFrame U₀) = gsMat Z * leviFrame U₀ := by
  rw [← Matrix.mul_assoc, baseZ_eq hZ, leviFrame_one, Matrix.mul_one]

/-! ### The cell bound -/

/-- `𝗀(gsMat (realFrameGram γ)) = 𝗀(realFrameGram γ)` (Gram–Schmidt by `besselU`). -/
lemma gramDiscReal_gsMat (hγ : realFrameGram γ ∈ D.shape.openCell) :
    gramDiscReal (gsMat (realFrameGram γ)) = gramDiscReal (realFrameGram γ) := by
  obtain ⟨u, hu, hG, -⟩ := exists_besselU_gs γ hγ
  rw [← hG]
  have hd := Filling.frameDisc_frameGram_inv_mul_mul_of_mem_besselU (γ := u * γ) hu (one_mem _) 1
  rw [inv_mul_cancel_left, mul_one] at hd
  change frameDisc 1 (realFrameGram γ) = frameDisc 1 (realFrameGram (u * γ)) at hd
  unfold gramDiscReal; rw [hd]

/-- `n³ ≤ ρ` (`n + 1 ≤ b`, `ρ = b^{37n}`). -/
lemma n_cube_le_ρ : (n D : ℝ) ^ 3 ≤ ρ D := by
  have h1 := n_add_one_le_b D
  have hb : (1 : ℝ) ≤ D.filling.b := by linarith [D.filling.thousand_le_b]
  have hn0 : (0 : ℝ) ≤ n D := Nat.cast_nonneg _
  calc (n D : ℝ) ^ 3 ≤ D.filling.b ^ 3 := pow_le_pow_left₀ hn0 (by linarith) 3
    _ ≤ D.filling.b ^ (37 * n D) := pow_le_pow_right₀ hb (by have := one_le_n D; omega)
    _ = ρ D := (rho_eq D).symm

/-- **`IsBoundedInCell` at the rotated Gram–Schmidt base** `Z = gsMat B.Z · leviFrame U₀` with
`P′ = Tρ^{4n}`, from the row lengths `d_a = rowGS ≤ √n ρ²` (Cor 2.4 on a nonempty slice,
`rowGS_frameGram_le_of_slice`). `Z = diag(d)·W` with `W` unitary (`isBoundedInCell_diag_unitary`);
`𝗀` is rotation invariant. (replaces the unavailable entry bound `|Z_ab| ≤ ρ²`.) -/
theorem isBoundedInCell_gs (B : SliceBase D γ) (hB : B.Z = realFrameGram γ)
    (U₀ : GL (Fin D.shape.ϱ) ℂ)
    (hU : ((U₀ : GL (Fin D.shape.ϱ) ℂ) : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)ᴴ * U₀ = 1)
    (hent : ∀ a : Fin (D.shape.ϱ + 1), baseA B.Z a ≤ √(n D : ℝ) * ρ D ^ 2) :
    IsBoundedInCell (diagonal (fun j ↦ (baseA B.Z j : ℂ)) * (baseκ B.Z * leviFrame U₀))
      (T D γ * ρ D ^ (4 * n D)) := by
  have hγ : realFrameGram γ ∈ D.shape.openCell := hB ▸ B.hZ
  have hγ0 : 0 < gramDiscReal (realFrameGram γ) := (mem_openCell_iff.1 hγ)
  have hgs : gsMat B.Z ∈ D.shape.openCell := by
    obtain ⟨-, -, -, h⟩ := exists_besselU_gs γ hγ; rwa [← hB] at h
  have hg_eq : gramDiscReal (diagonal (fun j ↦ (baseA B.Z j : ℂ)) * (baseκ B.Z * leviFrame U₀)) =
      gramDiscReal (realFrameGram γ) := by
    rw [baseZU_eq B.hZ, gramDiscReal_mul_leviFrame (det_ne_zero_of_mem_openCell hgs) U₀ hU, hB,
      gramDiscReal_gsMat hγ]
  set g := gramDiscReal (realFrameGram γ) with hg_def
  have hρ1 : 1 ≤ ρ D := one_le_ρ D
  have hρ0 : 0 ≤ ρ D := by linarith
  have hT1 : 1 ≤ T D γ := B.one_le_T
  have hn1 : (1 : ℝ) ≤ n D := by exact_mod_cast one_le_n D
  have hn3 := n_cube_le_ρ (D := D)
  have hnρ : (n D : ℝ) ≤ ρ D := le_trans (le_self_pow₀ hn1 (by norm_num)) hn3
  have hn2ρ : (n D : ℝ) * n D ≤ ρ D := le_trans (by rw [← sq]; exact pow_le_pow_right₀ hn1 (by norm_num)) hn3
  have hsq : √(n D : ℝ) ≤ ρ D :=
    (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩).trans hnρ
  set M := √(n D : ℝ) * ρ D ^ 2 with hM
  have hM0 : 0 ≤ M := by positivity
  have hMρ : M ≤ ρ D ^ 3 := by
    rw [hM, pow_succ' (ρ D) 2]; exact mul_le_mul_of_nonneg_right hsq (by positivity)
  have hTg : T D γ * g = ρ D ^ (12 * n D) := by
    unfold T; rw [← hg_def]; field_simp
  have hsg0 : 0 < √g := Real.sqrt_pos.2 hγ0
  have hP : T D γ ≤ T D γ * ρ D ^ (4 * n D) :=
    le_mul_of_one_le_right (by linarith) (one_le_pow₀ hρ1)
  have key : ∀ X, X ≤ ρ D ^ (6 * n D) → X / √g ≤ T D γ * ρ D ^ (4 * n D) := by
    intro X hX
    refine le_trans ?_ hP
    rw [div_le_iff₀ hsg0]
    have h6 : ρ D ^ (6 * n D) = √(T D γ * g) := by
      rw [hTg, show ρ D ^ (12 * n D) = (ρ D ^ (6 * n D)) ^ 2 by rw [← pow_mul]; ring, Real.sqrt_sq (by positivity)]
    have hsT : √(T D γ) ≤ T D γ := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    calc X ≤ √(T D γ * g) := hX.trans_eq h6
      _ = √(T D γ) * √g := Real.sqrt_mul (by linarith) g
      _ ≤ T D γ * √g := mul_le_mul_of_nonneg_right hsT hsg0.le
  have hcard : ((D.shape.ϱ + 1 : ℕ) : ℝ) = n D := rfl
  refine isBoundedInCell_diag_unitary rfl (baseκU_unitary B.hZ U₀ hU) (baseA_pos B.hZ) hent hγ0
    hg_eq.ge ?_ ?_ ?_
  · rw [hcard]
    calc (n D : ℝ) * n D * M ≤ ρ D * ρ D ^ 3 := mul_le_mul hn2ρ hMρ hM0 hρ0
      _ = ρ D ^ 4 := by ring
      _ ≤ ρ D ^ (4 * n D) := pow_le_pow_right₀ hρ1 (by have := one_le_n D; omega)
      _ ≤ T D γ * ρ D ^ (4 * n D) := le_mul_of_one_le_left (by positivity) hT1
  · rw [hcard, ← mul_div_assoc]
    refine key _ ?_
    calc (n D : ℝ) * n D * M ^ D.shape.ϱ ≤ ρ D * (ρ D ^ 3) ^ D.shape.ϱ :=
          mul_le_mul hn2ρ (pow_le_pow_left₀ hM0 hMρ _) (by positivity) hρ0
      _ = ρ D ^ (3 * D.shape.ϱ + 1) := by ring
      _ ≤ ρ D ^ (6 * n D) := pow_le_pow_right₀ hρ1 (by show _ ≤ 6 * (D.shape.ϱ + 1); omega)
  · refine key _ ?_
    calc M ^ (D.shape.ϱ + 1) ≤ (ρ D ^ 3) ^ (D.shape.ϱ + 1) := pow_le_pow_left₀ hM0 hMρ _
      _ = ρ D ^ (3 * (D.shape.ϱ + 1)) := by ring
      _ ≤ ρ D ^ (6 * n D) := pow_le_pow_right₀ hρ1 (by show _ ≤ 6 * (D.shape.ϱ + 1); omega)

lemma k_add_n_le_P (hT : 1 ≤ T D γ) : (D.shape.k : ℝ) + D.shape.n ≤ T D γ * ρ D ^ (4 * n D) := by
  have hk := kappa_le_b D
  have hn1 : (1 : ℝ) ≤ n D := by exact_mod_cast one_le_n D
  have hρ1 := one_le_ρ D
  have hNk : (D.shape.k : ℝ) + D.shape.n ≤ Nhat D + 1 := by
    rw [Nhat]
    have e1 : (D.shape.n : ℝ) = n D := rfl
    have hk0 : (0 : ℝ) ≤ D.shape.k := Nat.cast_nonneg _
    rw [e1]; nlinarith
  have hM1 : (1 : ℝ) ≤ Nhat D + 1 := by linarith [Nhat_nonneg D]
  have hM6 : Nhat D + 1 ≤ (Nhat D + 1) ^ 6 := le_self_pow₀ hM1 (by norm_num)
  have h2 : (1 : ℝ) ≤ 1000 * (n D : ℝ) ^ 2 := by nlinarith
  have hb : Nhat D + 1 ≤ D.filling.b := by
    have := mul_le_mul h2 hM6 (by linarith) (by positivity)
    nlinarith
  have hbρ : D.filling.b ≤ ρ D := b_le_ρ D
  have hρ4 : ρ D ≤ ρ D ^ (4 * n D) := by
    calc ρ D = ρ D ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hρ1 (by have := one_le_n D; omega)
  have hle : ρ D ^ (4 * n D) ≤ T D γ * ρ D ^ (4 * n D) := le_mul_of_one_le_left (by positivity) hT
  linarith

/-! ### The constructor -/

/-- **The rotated cell of a class piece**: `ofPiece` at the Gram–Schmidt base of `B.Z`
(`a = rowGS`, `Z₀ = gsMat B.Z`; any unitary `U₀`, e.g. `eigenvectorUnitary Q_j`, enters through
`κm = diag(a)⁻¹ gsMat · leviFrame U₀`, so `Z = Z₀ · leviFrame U₀`, and the shift is at `γ_{Z₀}`
(`shift_eq_gs`)), `P′ = Tρ^{4n}`, `W = topW D γ`, and the twisted
base `𝔅 = twistBase (kTw B) S`. The remaining inputs are the entry bound of `gsMat B.Z` and the
measure/size facts of `𝔅`. -/
def RotCellPre.ofClassPiece (B : SliceBase D γ) (hB : B.Z = realFrameGram γ)
    (U₀ : GL (Fin D.shape.ϱ) ℂ)
    (U₀_unitary : ((U₀ : GL (Fin D.shape.ϱ) ℂ) : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)ᴴ * U₀ = 1)
    (hent : ∀ a : Fin (D.shape.ϱ + 1), baseA B.Z a ≤ √(n D : ℝ) * ρ D ^ 2)
    (S : Set D.shape.UnipotentParams) (measurableSet_𝔅 : MeasurableSet (twistBase (kTw B) S))
    (𝔅_ne_zero : D.shape.fixerMeasure
      (gramDiscReal (diagonal (fun j ↦ (baseA B.Z j : ℂ)) * (baseκ B.Z * leviFrame U₀)) / 2) (twistBase (kTw B) S) ≠ 0)
    (𝔅_ne_top : D.shape.fixerMeasure
      (gramDiscReal (diagonal (fun j ↦ (baseA B.Z j : ℂ)) * (baseκ B.Z * leviFrame U₀)) / 2) (twistBase (kTw B) S) ≠ ⊤)
    (K : ℝ) (𝔅_norm : ∀ ω ∈ twistBase (kTw B) S,
      ‖((ω.2 : D.shape.G₁) : Matrix D.shape.BesselIndex D.shape.BesselIndex ℂ)‖ ≤ K) :
    RotCellPre D.shape :=
  have hb := base_P_bounds (D := D) (γ := γ) B.one_le_T
  RotCellPre.ofPiece (baseA B.Z) (baseA_pos B.hZ) (baseκ B.Z * leviFrame U₀)
    (baseκU_unitary B.hZ U₀ U₀_unitary) U₀ U₀_unitary
    (gsMat B.Z) (baseZU_eq B.hZ U₀) (twistBase (kTw B) S) measurableSet_𝔅 𝔅_ne_zero 𝔅_ne_top K 𝔅_norm
    (T D γ * ρ D ^ (4 * n D)) (topW D γ) (isBoundedInCell_gs B hB U₀ U₀_unitary hent) hb.1 hb.2.1
    (k_add_n_le_P B.one_le_T) (one_le_topW D B.one_le_T)

@[simp] lemma RotCellPre.ofClassPiece_ε (B : SliceBase D γ) (hB) (U₀) (hU) (hent) (S) (h1) (h2) (h3) (K) (h4) :
    (RotCellPre.ofClassPiece B hB U₀ hU hent S h1 h2 h3 K h4).ε =
      cellSidesT2 D.shape (T D γ * ρ D ^ (4 * n D)) (topW D γ) := rfl

@[simp] lemma RotCellPre.ofClassPiece_𝔅 (B : SliceBase D γ) (hB) (U₀) (hU) (hent) (S) (h1) (h2) (h3) (K) (h4) :
    (RotCellPre.ofClassPiece B hB U₀ hU hent S h1 h2 h3 K h4).𝔅 = twistBase (kTw B) S := rfl

@[simp] lemma RotCellPre.ofClassPiece_P (B : SliceBase D γ) (hB) (U₀) (hU) (hent) (S) (h1) (h2) (h3) (K) (h4) :
    (RotCellPre.ofClassPiece B hB U₀ hU hent S h1 h2 h3 K h4).P = 2 * (T D γ * ρ D ^ (4 * n D)) := rfl

@[simp] lemma RotCellPre.ofClassPiece_U₀ (B : SliceBase D γ) (hB) (U₀) (hU) (hent) (S) (h1) (h2) (h3) (K)
    (h4) : (RotCellPre.ofClassPiece B hB U₀ hU hent S h1 h2 h3 K h4).U₀ = U₀ := rfl

end New.Strip34.Cover
