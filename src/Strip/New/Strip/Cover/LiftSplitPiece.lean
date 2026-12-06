module

public import Strip.New.Strip.Cover.LiftSplit
public import Strip.New.Strip.Cover.CoverDF6
public import Strip.New.Strip.Cover.SliceCut

set_option autoImplicit false

/-! # Step 4: one Löwner piece of a split class lift

**`CoreInputs`**: the per-piece inputs of a `ClassLiftCore` (no shift, tube or mass row): a
rotated cell `C` (e.g. `ofClassPieceBall` at the eigenframe of `Q_j = 2P′_j`), the piece `A_j`,
its radius, the envelope `Γ*ᴴΓ* ≤ Q_j` on `A_j`, and the cell bookkeeping of `lettersOfCellT2`.
* **`CoreInputs.toCore`**: `ClassLiftCore.ofRotCell` with letters `lettersOfCellT2`, radii
  `REnv`, `A_rad` from `A_rad_of_piece`.
* **`CoreInputs.det_le`**: (LB) for those letters, from `det_pow_le_letterBound_of_slicePiece`
  when the piece lies over `½P′ ≤ dualGram(tubeSlicePt β z)`, `z` on the slice of radius `r₀`,
  `r₀ + 1 ≤ ρ D`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix Matrix.Norms.L2Operator ProbabilityTheory
open scoped ComplexOrder MatrixOrder ENNReal

namespace New.Strip34.Cover

open New.RealPlace New.BesselSystem Shape New.ShearHaar

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁}

local notation "Mϱ" => Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ

/-- **The per-piece inputs of a `ClassLiftCore`.** -/
structure CoreInputs (D : Data P) (γ : D.shape.G₁) (Z : D.shape.FrameMatrix) (c : ℝ)
    (𝔅 : Set D.shape.FixerFactors) where
  C : RotCellPre D.shape
  hZ₀ : C.toRotCell.Z₀ = Z
  h𝔅 : C.toRotCell.𝔅 = 𝔅
  hc : C.toRotCell.c = c
  P' : ℝ
  hε : C.ε = cellSidesT2 D.shape P' (topW D γ)
  hP4 : 4 ≤ P'
  hξ : C.ξ = letterXi
  A : Set D.shape.G₁
  hA : MeasurableSet A
  RA : ℝ
  one_le_RA : 1 ≤ RA
  RA_le : RA ≤ T D γ ^ 9
  A_norm : ∀ y ∈ A, ‖((leviElement C.U₀)⁻¹ * y : D.shape.G₁).val.val‖ ≤ RA
  hAρ : A ⊆ frameBox (ρ D)
  Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ
  hQ : Q.PosSemidef
  /-- **U₀ = eigenframe** of `Q`. -/
  hU₀ : ((C.U₀ : GL (Fin D.shape.ϱ) ℂ) : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) = (hQ.isHermitian.eigenvectorUnitary : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)
  lam_pos : ∀ i, 0 < lamOf hQ i
  /-- **envelope** on the piece. -/
  hgram : ∀ y ∈ A, (dualFrame y)ᴴ * dualFrame y ≤ Q
  hK0 : 0 ≤ C.K
  hK : C.K ≤ T D γ ^ 9 * ρ D ^ (4 * n D)
  hPC : C.P ≤ 4 * (T D γ * ρ D ^ (4 * n D))
  hZ : ‖C.Z‖ ≤ 2 * (T D γ * ρ D ^ (4 * n D))

namespace CoreInputs

variable {Z : D.shape.FrameMatrix} {c : ℝ} {𝔅 : Set D.shape.FixerFactors}

/-- The letters of the piece (`lettersOfCellT2`). -/
def letters (hT : 1 ≤ T D γ) (I : CoreInputs D γ Z c 𝔅) :
    LetterData (ρ D) I.RA (REnv (ρ D) I.RA (lamOf I.hQ)) I.C.env :=
  lettersOfCellT2 hT I.C I.hξ I.hε I.hP4 I.hK0 I.hK I.hPC I.hZ (by linarith [I.one_le_RA])
    I.RA_le I.hQ

/-- **The piece core.** -/
def toCore (hT : 1 ≤ T D γ) (I : CoreInputs D γ Z c 𝔅) : ClassLiftCore D Z c 𝔅 :=
  have hRA0 : 0 ≤ I.RA := by linarith [I.one_le_RA]
  have hU : ((I.C.U₀ : GL (Fin D.shape.ϱ) ℂ) : Mϱ)ᴴ * (I.C.U₀ : Mϱ) = 1 := I.C.U₀_unitary
  have heig : ((I.C.U₀ : GL (Fin D.shape.ϱ) ℂ) : Mϱ)ᴴ * I.Q * (I.C.U₀ : Mϱ) =
      diagonal fun i ↦ (lamOf I.hQ i : ℂ) := by
    rw [I.hU₀]; exact (eigenFrame I.hQ.isHermitian).2.2
  ClassLiftCore.ofRotCell I.C.toRotCell I.hZ₀ I.h𝔅 I.hc I.A I.hA I.RA
    (REnv (ρ D) I.RA (lamOf I.hQ))
    (REnv_pos (one_le_ρ D) (by linarith [I.one_le_RA]) I.lam_pos) I.A_norm
    (A_rad_of_piece hRA0 I.hAρ hU I.A_norm I.hgram heig) (I.letters hT)

@[simp] lemma toCore_A (hT : 1 ≤ T D γ) (I : CoreInputs D γ Z c 𝔅) : (I.toCore hT).A = I.A := by
  rcases I with ⟨C, rfl, rfl, rfl⟩; rfl

@[simp] lemma toCore_R_A (hT : 1 ≤ T D γ) (I : CoreInputs D γ Z c 𝔅) :
    (I.toCore hT).R_A = I.RA := by
  rcases I with ⟨C, rfl, rfl, rfl⟩; rfl

end CoreInputs

/-- **`hgram` from y's own Gram** (the dual-frame split): `dualGram y = 1 + Γ*ᴴΓ*`, so
`dualGram y ≤ Q ⇒ Γ*(y)ᴴΓ*(y) ≤ Q`. -/
lemma gram_le_of_dualGram_le {𝔰 : Shape} {y : 𝔰.G₁} {Q : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ}
    (h : dualGram y ≤ Q) : (dualFrame y)ᴴ * dualFrame y ≤ Q := by
  refine le_trans ?_ h
  unfold dualGram
  rw [Matrix.le_iff, add_sub_cancel_right]
  exact PosSemidef.one

/-- **`dfConst` numerically**: `C_ρ ≤ (12(ϱ+1)²ρ²)^{2ϱ+1}` for `ρ ≥ 1`. -/
lemma dfConst_le {𝔰 : Shape} {ρ : ℝ} (hρ : 1 ≤ ρ) :
    dfConst 𝔰 ρ ≤ (12 * ((𝔰.ϱ : ℝ) + 1) ^ 2 * ρ ^ 2) ^ (2 * 𝔰.ϱ + 1) := by
  unfold dfConst
  set m : ℝ := 12 * ((𝔰.ϱ : ℝ) + 1) ^ 2 * ρ ^ 2
  have hϱ : (0 : ℝ) ≤ 𝔰.ϱ := Nat.cast_nonneg _
  have hρ2 : 1 ≤ ρ ^ 2 := one_le_pow₀ hρ
  have hq : 1 ≤ ((𝔰.ϱ : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
  have hqρ : 1 ≤ ((𝔰.ϱ : ℝ) + 1) ^ 2 * ρ ^ 2 := one_le_mul_of_one_le_of_one_le hq hρ2
  have h1 : 4 + 2 * ((𝔰.ϱ : ℝ) * ρ) ^ 2 ≤ m := by
    have : ((𝔰.ϱ : ℝ) * ρ) ^ 2 ≤ ((𝔰.ϱ : ℝ) + 1) ^ 2 * ρ ^ 2 := by
      rw [mul_pow]; gcongr; linarith
    simp only [m]; nlinarith
  have h3 : 2 * (1 + 2 * (((𝔰.ϱ : ℝ) + 1) * ρ) ^ 2) ≤ m := by
    simp only [m]; rw [mul_pow]; nlinarith
  have h0 : 0 ≤ 4 + 2 * ((𝔰.ϱ : ℝ) * ρ) ^ 2 := by positivity
  calc (4 + 2 * ((𝔰.ϱ : ℝ) * ρ) ^ 2) ^ 𝔰.ϱ * 2 ^ (𝔰.ϱ + 1) *
        (1 + 2 * (((𝔰.ϱ : ℝ) + 1) * ρ) ^ 2) ^ (𝔰.ϱ + 1)
      = (4 + 2 * ((𝔰.ϱ : ℝ) * ρ) ^ 2) ^ 𝔰.ϱ *
        (2 * (1 + 2 * (((𝔰.ϱ : ℝ) + 1) * ρ) ^ 2)) ^ (𝔰.ϱ + 1) := by
          rw [mul_pow (2 : ℝ) (1 + 2 * (((𝔰.ϱ : ℝ) + 1) * ρ) ^ 2)]; ring
    _ ≤ m ^ 𝔰.ϱ * m ^ (𝔰.ϱ + 1) := by gcongr
    _ = m ^ (2 * 𝔰.ϱ + 1) := by rw [← pow_add]; ring_nf

/-- **`leviBallBound` numerically**: with `R² ≤ M`, `1 ≤ M` and `det(1+QᴴQ) ≤ d`,
`B(Q, R) ≤ (3(ϱ+1)²)^{ϱ+1} · (12M³)^ϱ · d³`. -/
lemma leviBallBound_le_num {𝔰 : Shape} (Q : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) {R M d : ℝ}
    (hRM : R ^ 2 ≤ M) (hM : 1 ≤ M) (hd : (1 + Qᴴ * Q).det.re ≤ d) :
    leviBallBound 𝔰 Q R ≤
      (3 * ((𝔰.ϱ : ℝ) + 1) ^ 2) ^ (𝔰.ϱ + 1) * (12 * M ^ 3) ^ 𝔰.ϱ * d ^ 3 := by
  unfold leviBallBound
  have hq : 1 ≤ ((𝔰.ϱ : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [(Nat.cast_nonneg 𝔰.ϱ : (0:ℝ) ≤ _)])
  have hdet0 : 0 ≤ (1 + Qᴴ * Q).det.re := by
    have : (0 : ℂ) ≤ (1 + Qᴴ * Q).det :=
      (PosSemidef.one.add (posSemidef_conjTranspose_mul_self Q)).det_nonneg
    exact (Complex.le_def.1 this).1
  have hR0 : 0 ≤ R ^ 2 := sq_nonneg R
  have h1 : (2 + R ^ 2) * (1 + (3 / 2 * R ^ 2) ^ 2) ≤ 12 * M ^ 3 := by
    have a : 2 + R ^ 2 ≤ 3 * M := by linarith
    have b : 1 + (3 / 2 * R ^ 2) ^ 2 ≤ 4 * M ^ 2 := by nlinarith
    calc _ ≤ (3 * M) * (4 * M ^ 2) := mul_le_mul a b (by positivity) (by positivity)
      _ = 12 * M ^ 3 := by ring
  rw [mul_assoc]
  gcongr
  · linarith

/-- **Item 2 (a): the chart determinant `d`**: for the piece chart `α₀ = Q_{k,i} = P_{Λj}^{1/2}`,
`det(1 + (α₀⁻¹)ᴴα₀⁻¹) = det(1 + P_{Λj}⁻¹) ≤ 2^ϱ Ξ^{ϱ+1} T` (`1 + P⁻¹ ≤ 2𝒫`, `det_Pinv_le`). -/
theorem det_one_add_Qgl_inv_le {ρ' : ℝ} {b : SliceBase D γ} {s : SliceShear D ρ' b}
    (c : CellInputP s) (hCE : ∀ x, c.CE x = CEk b x) (p : PieceIdx c) :
    (1 + ((((c.Qgl p)⁻¹ : GL (Fin D.shape.ϱ) ℂ)) : Mϱ)ᴴ *
        (((c.Qgl p)⁻¹ : GL (Fin D.shape.ϱ) ℂ) : Mϱ)).det.re ≤
      2 ^ D.shape.ϱ * (Xi D ^ (D.shape.ϱ + 1) * T D γ) := by
  set Q := c.Q p.1 p.2 with hQdef
  set x := c.Λj p.1 p.2
  have hx : x ∈ chartBox (ϱ := n D) b.Z 1 p.1.1 := by
    rw [← c.iUnion_piece p.1]; exact Set.mem_iUnion.2 ⟨p.2, c.Λj_mem p.1 p.2⟩
  have hinv : (((c.Qgl p)⁻¹ : GL (Fin D.shape.ϱ) ℂ) : Mϱ) = Q⁻¹ := rfl
  have hQh : Qᴴ = Q := (c.Q_posSemidef p.1 p.2).isHermitian.eq
  have hPk : Q⁻¹ᴴ * Q⁻¹ = (Pk b x)⁻¹ := by
    rw [conjTranspose_nonsing_inv, hQh, ← Matrix.mul_inv_rev, c.Q_mul_self, hCE]
  rw [hinv, hPk]
  set M := (Pk b x)⁻¹
  have hM : M.PosSemidef := (Pk_posDef b x).inv.posSemidef
  set X : ℂ := ((Xi D : ℝ) : ℂ)
  have hX1 : (0 : ℂ) ≤ X - 1 := by
    have := one_le_Xi (D := D)
    simp only [X, sub_nonneg]; exact_mod_cast this
  have h1P : 1 ≤ Pinv b x := one_le_Pinv b p.1 hx
  have hPinv : Pinv b x = X • M := rfl
  have hle : 1 + M ≤ (2 : ℂ) • Pinv b x := by
    have h1P' := h1P
    rw [Matrix.le_iff] at h1P' ⊢
    have e : (2 : ℂ) • Pinv b x - (1 + M) = (Pinv b x - 1) + (X - 1) • M := by
      rw [hPinv]; module
    rw [e]; exact h1P'.add (hM.smul hX1)
  have h0 : (1 + M).PosSemidef := PosSemidef.one.add hM
  have hd := (Complex.le_def.1 (PosSemidef.det_le_det h0 hle)).1
  rw [det_smul, Fintype.card_fin] at hd
  have e2 : ((2 : ℂ) ^ D.shape.ϱ * (Pinv b x).det).re = 2 ^ D.shape.ϱ * (Pinv b x).det.re := by
    rw [show (2 : ℂ) ^ D.shape.ϱ = ((2 ^ D.shape.ϱ : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul]
  rw [e2] at hd
  exact hd.trans (mul_le_mul_of_nonneg_left (det_Pinv_le b p.1 hx) (by positivity))

/-- **σ-free base transfer**: a tube point `y = u·h·g` with `u` in the Levi
ball `B(Q, R)` (σ-free), `h ∈ U(κ)` and `g` a genuine slice point (`g ∈ frameBox ρ`,
`besselLength(γ_Z g) ≤ ρ`) has `det P(y) ≤ C_ρ · B(Q, R) · T³ρ^{18(ϱ+1)+7}`
(the dual-frame determinant bound by `u` only, then at `g`). -/
theorem det_dualGram_le_of_base_slice (B : SliceBase D γ) {Q : Mϱ} {R ρ : ℝ} (hR : 0 ≤ R)
    (hρ : 3 * ((D.shape.ϱ : ℝ) + 1) ^ 2 ≤ ρ) {u g : D.shape.G₁} (hu : u ∈ besselU0)
    (h : U (1 : Matrix D.shape.κ D.shape.κ ℂ)) (hlev : InLeviBall Q R u) (hg : g ∈ frameBox ρ)
    (hlen : besselLength (gramSection B.Z * g) ≤ ρ) :
    (dualGram (u * embedH h * g)).det.re ≤ dfConst D.shape ρ * leviBallBound D.shape Q R *
      (T D γ ^ 3 * ρ ^ (18 * (D.shape.ϱ + 1) + 7)) := by
  have hρ0 : 0 ≤ ρ := le_trans (by positivity) hρ
  have h42 := det_dualGram_mul_le hρ0 hu h hg
  have hP0 : 0 ≤ (dualGram g).det.re := (Complex.le_def.1 (posSemidef_dualGram _).det_nonneg).1
  refine h42.trans ?_
  change dfConst D.shape ρ * negVol u * (dualGram g).det.re ≤ _
  exact mul_le_mul (mul_le_mul_of_nonneg_left (negVol_le_of_inLeviBall hR hlev)
      (dfConst_nonneg _)) (det_dualGram_le_slice B.hZ hρ B.one_le_T B.detZ hg hlen) hP0
    (mul_nonneg (dfConst_nonneg _) (leviBallBound_nonneg _ _))

/-- `R_cap² ≤ ρ⁹`. -/
lemma Rcap_sq_le : Rcap D ^ 2 ≤ ρ D ^ 9 := by
  have hb := thousand_le_b D
  have hbρ := b_le_ρ D
  set r := ρ D
  have hr : (1000 : ℝ) ≤ r := hb.trans hbρ
  have hR1 := R1_nonneg D
  have hX := one_add_R1_add_sq_le D
  have hn0 : (0 : ℝ) ≤ n D := Nat.cast_nonneg _
  have hs2 : 0 ≤ √2 * (n D : ℝ) := by positivity
  have hR1sq : R1 D ^ 2 ≤ r ^ 8 := by nlinarith
  have hϱn : (D.shape.ϱ : ℝ) ≤ r ^ 8 := by
    have h2 : (√2 * (n D : ℝ)) ^ 2 = 2 * (n D : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hn1 : (1 : ℝ) ≤ n D := by exact_mod_cast one_le_n D
    have hϱ : (D.shape.ϱ : ℝ) ≤ n D := by
      have := n_eq D; rw [this]; push_cast; linarith
    nlinarith
  have hbR : bR D ≤ R1 D := by
    have e := R1_sq_eq D
    have ha : 0 ≤ aR D := by unfold aR; linarith [bR_pos D, Rhat_pos D]
    have hab : aR D + bR D ≤ R1 D := by
      have : (aR D + bR D) ^ 2 ≤ R1 D ^ 2 := by nlinarith
      exact (pow_le_pow_iff_left₀ (by linarith [bR_pos D]) hR1 two_ne_zero).1 this
    linarith
  have hs2le : √2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs20 : 0 ≤ √2 := Real.sqrt_nonneg _
  have hbm : bm D ≤ 2 * R1 D := by
    unfold bm; nlinarith [(bR_pos D).le]
  have hRom : Romega D ≤ 6 * R1 D ^ 2 := by
    unfold Romega; nlinarith
  have hRc : Rc D = 8 * R1 D ^ 2 := rfl
  have hin : 0 ≤ Rc D + Romega D + D.shape.ϱ := by
    have : 0 ≤ Romega D := by unfold Romega; have := (bR_pos D).le; unfold bm; positivity
    rw [hRc]; positivity
  have hsum : Rc D + Romega D + D.shape.ϱ ≤ 15 * r ^ 8 := by rw [hRc]; nlinarith
  rw [Rcap, Real.sq_sqrt (by positivity)]
  have h8 : 0 ≤ r ^ 8 := by positivity
  calc 8 * R1 D ^ 2 + √2 * (Rc D + Romega D + D.shape.ϱ) ≤ 8 * r ^ 8 + 2 * (15 * r ^ 8) := by
        gcongr
    _ = 38 * r ^ 8 := by ring
    _ ≤ r * r ^ 8 := by nlinarith
    _ = r ^ 9 := by ring

variable {v : NumberField.InfinitePlace D.E}

/-- **A split class lift from per-piece `CoreInputs`** (one shared shift/base/tube; the mass row
`mass_le` with `Kc = Σ_j K_j` is still an input). -/
def ClassLiftSplit.ofCoreInputs (hT : 1 ≤ T D γ) {Ω : Set D.shape.G₁} (Z : D.shape.FrameMatrix)
    (s : D.shape.G₁) (s_mem : s ∈ besselS) (t : D.shape.FixerFactors → D.shape.G₁)
    (t_meas : Measurable t) (t_mem : ∀ x, t x ∈ besselFixer)
    (shift_eq : ∀ x, γ * t x = s * (gramSection Z * D.shape.fixerShift x)) (c : ℝ)
    (𝔅 : Set D.shape.FixerFactors) (h𝔅 : MeasurableSet 𝔅) (h𝔅0 : D.shape.fixerMeasure c 𝔅 ≠ 0)
    (h𝔅T : D.shape.fixerMeasure c 𝔅 ≠ ⊤) (A : Set D.shape.G₁) (hA : IsCompact A)
    (tube : ∀ᵐ x ∂(D.shape.fixerMeasure c)[|𝔅], ∀ z, t x * z ∈ Ω → z ∈ A)
    {ι : Type} [Fintype ι] (I : ι → CoreInputs D γ Z c 𝔅)
    (hdisj : Pairwise fun i j ↦ Disjoint (I i).A (I j).A) (hsub : ∀ j, (I j).A ⊆ A)
    (hcov : A ⊆ ⋃ j, (I j).A) (R_A : ℝ) (hRA : ∀ j, (I j).RA ≤ R_A) (one_le : 1 ≤ R_A)
    (le_max : R_A ≤ Rmax D γ)
    (mass_le : ∀ (B : D.shape.EntryIndex → ℝ) (Bmax : ℝ), (∀ l, |B l| ≤ Bmax) → ∀ 𝔇 : ℝ≥0∞,
      (D.shape.fixerMeasure c 𝔅)⁻¹ * (∑ j, ((I j).toCore hT).Kc B 𝔇) *
        tubeMeas (D.filling.besselSystem v) A 1 .univ ≤
        ENNReal.ofReal (TubeMassBound D v γ) * ENNReal.ofReal (LiftBound D γ Bmax) * 𝔇) :
    ClassLiftSplit D v γ Ω where
  Z := Z
  s := s
  s_mem := s_mem
  t := t
  t_meas := t_meas
  t_mem := t_mem
  shift_eq := shift_eq
  c := c
  𝔅 := 𝔅
  measurableSet_𝔅 := h𝔅
  𝔅_ne_zero := h𝔅0
  𝔅_ne_top := h𝔅T
  A := A
  isCompact_A := hA
  tube := tube
  ι := ι
  core j := (I j).toCore hT
  piece_disj i j hij := by simpa using hdisj hij
  piece_sub j := by simpa using hsub j
  piece_cover := by simpa using hcov
  R_A := R_A
  core_R_A_le j := by simpa using hRA j
  one_le_R_A := one_le
  R_A_le := le_max
  mass_le := mass_le

end New.Strip34.Cover
