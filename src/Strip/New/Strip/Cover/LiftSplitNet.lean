module

public import Strip.New.Strip.Cover.LiftSplitPiece

set_option autoImplicit false

/-! # Step 4: `split_of_loewnerNet`

A class lift split along a Löwner net of `{dualGram y : y ∈ A}` (the dual-frame split).
* **G₁ pieces** `netPiece A e j = A ∩ {½P′_j ≤ dualGram ≤ 2P′_j, first j}`: measurable,
  pairwise disjoint, covering `A` (`subPieces_of_loewnerNet`).
* **One `CoreInputs` per piece** (`netCore`): `ofClassPieceBall` at `U₀ = eigenframe(Q_j)`,
  `Q_j = 2P′_j`, letters `lettersOfCellT2`, `A_rad` from `A_rad_of_piece`, `hgram` from
  `gram_le_of_dualGram_le`.
* **`const_le_core`**: the letter constant at `T^{6072n} ρ^{808n²}` (sharp 708 under `ρ^{150n²}`, 808 under the `ρ^{200n²}` re-freeze), so
  `#net · const ≤ LiftBound` (`card_mul_const_le_liftBound`).
* **`split_of_loewnerNet`**: the `ClassLiftK`, via `ClassLiftSplit.ofCoreInputs` and
  `toClassLiftK`. Open inputs (named hypotheses): the per-piece determinant `hdet`, the per-piece
  tube mass row, the class `A_norm`, the cell bounds `hent`, `hK`, `hZ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix Matrix.Norms.L2Operator ProbabilityTheory Fintype
open scoped ComplexOrder MatrixOrder ENNReal

namespace New.Strip34.Cover

open New.RealPlace New.BesselSystem Shape New.ShearHaar

/-! ### 1. The G₁ pieces -/

section Pieces

variable {𝔰 : Shape}

/-- The `j`-th piece: `A ∩ {½P′_j ≤ dualGram ≤ 2P′_j}` minus the earlier ones. -/
def netPiece (A : Set 𝔰.G₁) {N : Finset (Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)}
    (e : Fin N.card ≃ N) (j : Fin N.card) : Set 𝔰.G₁ :=
  netCell A (e j) \ ⋃ j' ∈ {j' : Fin N.card | j' < j}, netCell A (e j')

lemma measurableSet_netPiece {A : Set 𝔰.G₁} (hA : MeasurableSet A)
    {N : Finset (Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)} (e : Fin N.card ≃ N) (j : Fin N.card) :
    MeasurableSet (netPiece A e j) :=
  (measurableSet_netCell hA _).diff
    (MeasurableSet.biUnion (Set.to_countable _) fun _ _ ↦ measurableSet_netCell hA _)

lemma netPiece_disjoint (A : Set 𝔰.G₁) {N : Finset (Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)}
    (e : Fin N.card ≃ N) : Pairwise fun i j ↦ Disjoint (netPiece A e i) (netPiece A e j) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact Set.disjoint_left.2 fun y hyi hyj ↦ hyj.2 (Set.mem_biUnion (x := i) h hyi.1)
  · exact Set.disjoint_left.2 fun y hyi hyj ↦ hyi.2 (Set.mem_biUnion (x := j) h hyj.1)

lemma netPiece_subset (A : Set 𝔰.G₁) {N : Finset (Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)}
    (e : Fin N.card ≃ N) (j : Fin N.card) : netPiece A e j ⊆ A := fun _ hy ↦ hy.1.1

lemma dualGram_le_of_mem_netPiece {A : Set 𝔰.G₁} {N : Finset (Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)}
    {e : Fin N.card ≃ N} {j : Fin N.card} {y : 𝔰.G₁} (hy : y ∈ netPiece A e j) :
    dualGram y ≤ (2 : ℂ) • (e j : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) := hy.1.2.2

/-- **The pieces cover `A`** when `det dualGram ≤ e^K` on `A`. -/
lemma subset_iUnion_netPiece {A : Set 𝔰.G₁} (hA : MeasurableSet A) {K : ℝ}
    (hK : ∀ y ∈ A, (dualGram y).det.re ≤ Real.exp K)
    {N : Finset (Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)} (hN : LoewnerNet 𝔰.ϱ K N)
    (e : Fin N.card ≃ N) : A ⊆ ⋃ j, netPiece A e j :=
  (subPieces_of_loewnerNet hA hK hN e).2.2.1.le

/-- `Q_j = 2P′_j`. -/
def netQ {N : Finset (Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)} (e : Fin N.card ≃ N) (j : Fin N.card) :
    Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ :=
  (2 : ℂ) • (e j : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)

lemma netQ_posDef {K : ℝ} {N : Finset (Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)} (hN : LoewnerNet 𝔰.ϱ K N)
    (e : Fin N.card ≃ N) (j : Fin N.card) : (netQ e j).PosDef := by
  have h1 : (1 : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) ≤ e j := hN.one_le _ (e j).2
  have hP : (e j : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ).PosDef := by
    have h := PosDef.one.add_posSemidef (Matrix.le_iff.1 h1)
    rwa [add_sub_cancel] at h
  exact hP.smul (by norm_num)

lemma netQ_posSemidef {K : ℝ} {N : Finset (Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)}
    (hN : LoewnerNet 𝔰.ϱ K N) (e : Fin N.card ≃ N) (j : Fin N.card) : (netQ e j).PosSemidef :=
  (netQ_posDef hN e j).posSemidef

lemma netQ_lam_pos {K : ℝ} {N : Finset (Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)}
    (hN : LoewnerNet 𝔰.ϱ K N) (e : Fin N.card ≃ N) (j : Fin N.card) (i : Fin 𝔰.ϱ) :
    0 < lamOf (netQ_posSemidef hN e j) i :=
  (netQ_posDef hN e j).eigenvalues_pos i

/-- `U₀ = eigenframe(Q_j)`, as an element of `GL`. -/
def netU {K : ℝ} {N : Finset (Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)} (hN : LoewnerNet 𝔰.ϱ K N)
    (e : Fin N.card ≃ N) (j : Fin N.card) : GL (Fin 𝔰.ϱ) ℂ :=
  Unitary.toUnits (netQ_posSemidef hN e j).isHermitian.eigenvectorUnitary

lemma netU_coe {K : ℝ} {N : Finset (Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)} (hN : LoewnerNet 𝔰.ϱ K N)
    (e : Fin N.card ≃ N) (j : Fin N.card) :
    ((netU hN e j : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) =
      ((netQ_posSemidef hN e j).isHermitian.eigenvectorUnitary : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) :=
  rfl

lemma netU_unitary {K : ℝ} {N : Finset (Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)}
    (hN : LoewnerNet 𝔰.ϱ K N) (e : Fin N.card ≃ N) (j : Fin N.card) :
    ((netU hN e j : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)ᴴ * (netU hN e j : _) = 1 := by
  rw [netU_coe]; exact (eigenFrame (netQ_posSemidef hN e j).isHermitian).1

end Pieces

variable {P : Parameters} {D : Data P} {v : NumberField.InfinitePlace D.E} {γ : D.shape.G₁}

local notation "Mϱ" => Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ

/-! ### 2. One `CoreInputs` per piece -/

/-! ### Item 4: an explicit `K` for the twisted ball base -/

/-- `‖v_x‖ ≤ ‖k₀⁻¹‖·M_u·M_h²` on `twistBase k₀ S`, given `‖u(q)‖ ≤ M_u` on `S` and `‖embedH h‖ ≤ M_h`. -/
theorem twistBase_norm_le {𝔰 : Shape} (k₀ : 𝔰.G₁) {S : Set 𝔰.UnipotentParams} {Mu Mh : ℝ}
    (hMu : ∀ q ∈ S, ‖((unipotentOf q : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ Mu)
    (hMh : ∀ h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ),
      ‖((embedH h : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ Mh) :
    ∀ ω ∈ twistBase k₀ S, ‖((ω.2 : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤
      ‖((k₀⁻¹ : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ * Mu * Mh * Mh := by
  rintro ⟨hx, vx⟩ ⟨q, hq, h, he⟩
  have hv : (vx : 𝔰.G₁) = k₀⁻¹ * (unipotentOf q : 𝔰.G₁) * embedH h * embedH hx⁻¹ := by
    have he' : k₀ * ((vx : 𝔰.G₁) * embedH hx) = (unipotentOf q : 𝔰.G₁) * embedH h := he
    have hi : embedH hx⁻¹ = (embedH hx)⁻¹ := by simp only [embedH, map_inv]
    calc (vx : 𝔰.G₁) = k₀⁻¹ * (k₀ * ((vx : 𝔰.G₁) * embedH hx)) * (embedH hx)⁻¹ := by group
      _ = k₀⁻¹ * ((unipotentOf q : 𝔰.G₁) * embedH h) * (embedH hx)⁻¹ := by rw [he']
      _ = _ := by rw [hi]; group
  show ‖((vx : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ _
  rw [hv]
  simp only [Subgroup.coe_mul, Units.val_mul]
  have a0 := norm_nonneg ((k₀⁻¹ : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)
  have a1 := hMu q hq
  have a2 := hMh h
  have a3 := hMh hx⁻¹
  have hM1 : 0 ≤ Mu := (norm_nonneg _).trans a1
  have hM2 : 0 ≤ Mh := (norm_nonneg _).trans a2
  refine (norm_mul_le _ _).trans ?_
  refine mul_le_mul ?_ a3 (norm_nonneg _) (by positivity)
  refine (norm_mul_le _ _).trans ?_
  refine mul_le_mul ?_ a2 (norm_nonneg _) (by positivity)
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left a1 a0)

/-- **`ofClassPieceBall` with an explicit `K`** (replaces the `choose` K of `ofClassPieceS`). -/
def RotCellPre.ofClassPieceBallK (B : SliceBase D γ) (hB : B.Z = realFrameGram γ)
    (U₀ : GL (Fin D.shape.ϱ) ℂ)
    (U₀_unitary : ((U₀ : GL (Fin D.shape.ϱ) ℂ) : Mϱ)ᴴ * U₀ = 1)
    (hent : ∀ a : Fin (D.shape.ϱ + 1), baseA B.Z a ≤ √(n D : ℝ) * ρ D ^ 2)
    {S : Set D.shape.UnipotentParams} (hSc : IsCompact S) (hS0 : volume S ≠ 0) (K : ℝ)
    (hKn : ∀ ω ∈ twistBase (kTw B) (S),
      ‖((ω.2 : D.shape.G₁) : Matrix D.shape.BesselIndex D.shape.BesselIndex ℂ)‖ ≤ K) :
    RotCellPre D.shape :=
  have hS := hSc
  have hc : 0 < gramDiscReal (diagonal (fun j ↦ (baseA B.Z j : ℂ)) * (baseκ B.Z * leviFrame U₀)) / 2 :=
    half_pos (mem_openCell_iff.1 (isBoundedInCell_gs B hB U₀ U₀_unitary hent).mem_openCell)
  RotCellPre.ofClassPiece B hB U₀ U₀_unitary hent (S)
    (measurableSet_twistBase (kTw B) hS)
    (fixerMeasure_twistBase_ne_zero hc (kTw_mem B) hS (hS0))
    (fixerMeasure_twistBase_ne_top _ (kTw_mem B) hS) K hKn

/-- The common Haar density `c = 𝗀(gsMat B.Z)/2`. -/
abbrev netC (B : SliceBase D γ) : ℝ := gramDiscReal (gsMat B.Z) / 2

/-- The rotated cell of piece `j`: `ofClassPieceBall` at `U₀ = eigenframe(Q_j)`. -/
abbrev netCell' (B : SliceBase D γ) (hB : B.Z = realFrameGram γ) {K : ℝ}
    {N : Finset Mϱ} (hN : LoewnerNet D.shape.ϱ K N) (e : Fin N.card ≃ N)
    (hent : ∀ a : Fin (D.shape.ϱ + 1), baseA B.Z a ≤ √(n D : ℝ) * ρ D ^ 2)
    {S : Set D.shape.UnipotentParams} (hSc : IsCompact S) (hS0 : volume S ≠ 0) (KB : ℝ)
    (hKn : ∀ ω ∈ twistBase (kTw B) (S),
      ‖((ω.2 : D.shape.G₁) : Matrix D.shape.BesselIndex D.shape.BesselIndex ℂ)‖ ≤ KB)
    (j : Fin N.card) : RotCellPre D.shape :=
  RotCellPre.ofClassPieceBallK B hB (netU hN e j) (netU_unitary hN e j) hent hSc hS0 KB hKn

lemma netCell'_c (B : SliceBase D γ) (hB : B.Z = realFrameGram γ) {K : ℝ}
    {N : Finset Mϱ} (hN : LoewnerNet D.shape.ϱ K N) (e : Fin N.card ≃ N)
    (hent : ∀ a : Fin (D.shape.ϱ + 1), baseA B.Z a ≤ √(n D : ℝ) * ρ D ^ 2)
    {S : Set D.shape.UnipotentParams} (hSc : IsCompact S) (hS0 : volume S ≠ 0) (KB : ℝ) (hKn) (j : Fin N.card) :
    (netCell' B hB hN e hent hSc hS0 KB hKn j).toRotCell.c = netC B := by
  show gramDiscReal _ / 2 = _
  rw [RotCell.gramDiscReal_Z]; rfl

/-- **The `CoreInputs` of piece `j`.** -/
def netCore (hT : 1 ≤ T D γ) (B : SliceBase D γ) (hB : B.Z = realFrameGram γ)
    {A : Set D.shape.G₁} (hA : MeasurableSet A) {K : ℝ} {N : Finset Mϱ}
    (hN : LoewnerNet D.shape.ϱ K N) (e : Fin N.card ≃ N)
    (hent : ∀ a : Fin (D.shape.ϱ + 1), baseA B.Z a ≤ √(n D : ℝ) * ρ D ^ 2)
    {S : Set D.shape.UnipotentParams} (hSc : IsCompact S) (hS0 : volume S ≠ 0) (RA : ℝ) (one_le_RA : 1 ≤ RA)
    (RA_le : RA ≤ T D γ ^ 9)
    (A_norm : ∀ j, ∀ y ∈ A, ‖((leviElement (netU hN e j))⁻¹ * y : D.shape.G₁).val.val‖ ≤ RA)
    (hAρ : A ⊆ frameBox (ρ D))
    (KB : ℝ) (hKn : ∀ ω ∈ twistBase (kTw B) (S),
      ‖((ω.2 : D.shape.G₁) : Matrix D.shape.BesselIndex D.shape.BesselIndex ℂ)‖ ≤ KB)
    (hK0 : 0 ≤ KB) (hK : KB ≤ T D γ ^ 9 * ρ D ^ (4 * n D))
    (hZ : ∀ j, ‖(netCell' B hB hN e hent hSc hS0 KB hKn j).Z‖ ≤ 2 * (T D γ * ρ D ^ (4 * n D)))
    (j : Fin N.card) :
    CoreInputs D γ (gsMat B.Z) (netC B) (twistBase (kTw B) (S)) where
  C := netCell' B hB hN e hent hSc hS0 KB hKn j
  hZ₀ := rfl
  h𝔅 := rfl
  hc := netCell'_c B hB hN e hent hSc hS0 KB hKn j
  P' := T D γ * ρ D ^ (4 * n D)
  hε := rfl
  hP4 := (base_P_bounds hT).1
  hξ := rfl
  A := netPiece A e j
  hA := measurableSet_netPiece hA e j
  RA := RA
  one_le_RA := one_le_RA
  RA_le := RA_le
  A_norm y hy := A_norm j y (netPiece_subset A e j hy)
  hAρ := (netPiece_subset A e j).trans hAρ
  Q := netQ e j
  hQ := netQ_posSemidef hN e j
  hU₀ := netU_coe hN e j
  lam_pos := netQ_lam_pos hN e j
  hgram y hy := gram_le_of_dualGram_le (dualGram_le_of_mem_netPiece hy)
  hK0 := hK0
  hK := hK
  hPC := by
    show 2 * (T D γ * ρ D ^ (4 * n D)) ≤ _
    have : 0 ≤ T D γ * ρ D ^ (4 * n D) := by
      have := one_le_ρ D; positivity
    linarith
  hZ := hZ j

lemma CoreInputs.toCore_Kc {Z : D.shape.FrameMatrix} {c : ℝ} {𝔅 : Set D.shape.FixerFactors}
    (hT : 1 ≤ T D γ) (I : CoreInputs D γ Z c 𝔅) (B : D.shape.EntryIndex → ℝ) (𝔇 : ℝ≥0∞) :
    (I.toCore hT).Kc B 𝔇 =
      I.C.toRotCell.𝔳 * ENNReal.ofReal ((I.letters hT).const I.C.ε B) * 𝔇 := by
  rcases I with ⟨C, rfl, rfl, rfl⟩; rfl

/-! ### 3. The mass row -/

section LetterNumbers

/-- **(LB) at the sharp exponents** (the body of `const_le_liftBound`, stopped before the slack). -/
theorem const_le_core {γ : D.shape.G₁} (hT : 1 ≤ T D γ) {RA : ℝ}
    {R : D.shape.ConvolutionDerivIndex → ℝ}
    {𝔵 : D.shape.FrameCoord → D.shape.BesselIndex → D.shape.BesselIndex → ℝ}
    (L : LetterData (ρ D) RA R 𝔵) {ε : D.shape.FrameCoord → ℝ} (hε : ∀ d, 0 < ε d)
    (hprod : ∏ d, 2 / ε d ≤ letterBound D γ) (hdet : (1 + L.Q).det.re ^ L.k ≤ letterBound D γ)
    (hXP : |L.XP| ≤ perpBound D γ) (hRA1 : 1 ≤ RA) (hRA : RA ≤ T D γ ^ 9)
    (B : D.shape.EntryIndex → ℝ) {Bmax : ℝ} (hB : ∀ l, |B l| ≤ Bmax) :
    L.const ε B ≤ T D γ ^ (6072 * n D) * ρ D ^ (808 * n D ^ 2) * (1 + Bmax) ^ (4 * n D ^ 2) *
        D.filling.b ^ (6000000 * n D ^ 3 + 22 * n D ^ 2 + 16 * n D) := by
  have hb1 := one_le_b D
  have hρ := one_le_ρ D
  have hM0 : 0 ≤ entryMax B := (abs_nonneg _).trans (abs_le_entryMax B (D.shape.z, D.shape.z))
  have hMB : entryMax B ≤ Bmax := Finset.sup'_le _ _ fun l _ ↦ hB l
  set M := entryMax B
  set X := perpBound D γ with hXdef
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT) (one_le_pow₀ hρ)) (one_le_pow₀ hb1)
  set Y1 : ℝ := (1 + M) ^ 2 * (D.filling.b ^ 11 * ρ D ^ 4) with hY1
  set Y2 : ℝ := D.filling.b ^ 8 * T D γ ^ 36 * X ^ 2 with hY2
  have hY1_0 : 0 ≤ Y1 := by positivity
  have hY2_1 : 1 ≤ Y2 := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb1) (one_le_pow₀ hT)) (one_le_pow₀ hX1)
  have hlc := letterConst_le D hM0
  have hpc : perpConst D.shape RA M L.XP ≤ Y1 * Y2 := by
    refine (perpConst_le D hT hM0 (by linarith) hRA hXP hX1).trans ?_
    rw [hY1]
    have h1 : (1 : ℝ) ≤ D.filling.b ^ 11 * ρ D ^ 4 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb1) (one_le_pow₀ hρ)
    have : (0 : ℝ) ≤ (1 + M) ^ 2 * Y2 := by positivity
    nlinarith
  have hlc0 : 0 ≤ letterConst D.shape (ρ D) M := by unfold letterConst letterBudgetConst; positivity
  have hpc0 : 0 ≤ perpConst D.shape RA M L.XP := by unfold perpConst; positivity
  have hdet0 : 0 ≤ (1 + L.Q).det.re ^ L.k := by
    rw [det_one_add_re_eq_prod_eigen L.unitary L.unitary' L.eigen]
    exact pow_nonneg (Finset.prod_nonneg fun i _ ↦ by linarith [L.lam_nonneg i]) _
  have hcard : card {d : D.shape.FrameCoord // ¬ lastRow D.shape d} + 2 * n D = 2 * n D ^ 2 := by
    rw [← card_frameCoord]; exact LetterData.card_not_lastRow
  have hcl : card {d : D.shape.FrameCoord // lastRow D.shape d} = 2 * n D := card_lastRow
  have hmid : letterConst D.shape (ρ D) M ^ card {d : D.shape.FrameCoord // ¬ lastRow D.shape d} *
      perpConst D.shape RA M L.XP ^ card {d : D.shape.FrameCoord // lastRow D.shape d} ≤
      Y1 ^ (2 * n D ^ 2) * Y2 ^ (2 * n D) := by
    rw [hcl, ← hcard, pow_add, mul_assoc, ← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ hlc0 hlc _) (pow_le_pow_left₀ hpc0 hpc _)
      (by positivity) (by positivity)
  have hstep : L.const ε B ≤
      letterBound D γ * (Y1 ^ (2 * n D ^ 2) * Y2 ^ (2 * n D) * letterBound D γ) := by
    unfold LetterData.const
    refine mul_le_mul hprod (mul_le_mul hmid hdet hdet0 (by positivity)) (by positivity)
      ((le_of_lt (by positivity : (0 : ℝ) < 1)).trans (by
        unfold letterBound
        exact one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT) (one_le_pow₀ hρ)) (one_le_pow₀ hb1)))
  refine hstep.trans ?_
  have hcollect : letterBound D γ * (Y1 ^ (2 * n D ^ 2) * Y2 ^ (2 * n D) * letterBound D γ) =
      T D γ ^ (6072 * n D) * ρ D ^ (808 * n D ^ 2) * (1 + M) ^ (4 * n D ^ 2) *
        D.filling.b ^ (6000000 * n D ^ 3 + 22 * n D ^ 2 + 16 * n D) := by
    rw [hY1, hY2, hXdef]; unfold letterBound perpBound
    simp only [mul_pow, ← pow_mul]
    ring
  rw [hcollect]
  have hM1 : (1 : ℝ) + M ≤ 1 + Bmax := by linarith
  have f2 : ρ D ^ (708 * n D ^ 2) ≤ ρ D ^ (808 * n D ^ 2) :=
    pow_le_pow_right₀ hρ (Nat.mul_le_mul_right _ (by norm_num))
  have f3 : (1 + M) ^ (4 * n D ^ 2) ≤ (1 + Bmax) ^ (4 * n D ^ 2) :=
    pow_le_pow_left₀ (by linarith) hM1 _
  have hT0 : (0 : ℝ) ≤ T D γ := by linarith
  have hρ0 : (0 : ℝ) ≤ ρ D := by linarith
  gcongr

/-- **`#net · const ≤ LiftBound`** for `#net ≤ T^{3928n} ρ^{192n²}` (the slack of `LiftBound` over
the sharp (LB) `T^{6072n} ρ^{708n²}`; with `letterBound` re-frozen to `ρ^{200n²}` the sharp ρ-exponent
becomes `808n²`, still `808 + 192 = 1000`). -/
theorem card_mul_const_le_liftBound {γ : D.shape.G₁} (hT : 1 ≤ T D γ) {RA : ℝ}
    {R : D.shape.ConvolutionDerivIndex → ℝ}
    {𝔵 : D.shape.FrameCoord → D.shape.BesselIndex → D.shape.BesselIndex → ℝ}
    (L : LetterData (ρ D) RA R 𝔵) {ε : D.shape.FrameCoord → ℝ} (hε : ∀ d, 0 < ε d)
    (hprod : ∏ d, 2 / ε d ≤ letterBound D γ) (hdet : (1 + L.Q).det.re ^ L.k ≤ letterBound D γ)
    (hXP : |L.XP| ≤ perpBound D γ) (hRA1 : 1 ≤ RA) (hRA : RA ≤ T D γ ^ 9)
    (B : D.shape.EntryIndex → ℝ) {Bmax : ℝ} (hB : ∀ l, |B l| ≤ Bmax) {Nc : ℝ} (hN0 : 0 ≤ Nc)
    (hNc : Nc ≤ T D γ ^ (3928 * n D) * ρ D ^ (192 * n D ^ 2)) :
    Nc * L.const ε B ≤ LiftBound D γ Bmax := by
  have hc := const_le_core hT L hε hprod hdet hXP hRA1 hRA B hB
  have hb1 := one_le_b D
  have hρ := one_le_ρ D
  have hBm : 0 ≤ Bmax := (abs_nonneg _).trans (hB (D.shape.z, D.shape.z))
  have hc0 : 0 ≤ (T D γ ^ (6072 * n D) * ρ D ^ (808 * n D ^ 2) * (1 + Bmax) ^ (4 * n D ^ 2) *
        D.filling.b ^ (6000000 * n D ^ 3 + 22 * n D ^ 2 + 16 * n D)) := by positivity
  have hLB0 : 0 ≤ LiftBound D γ Bmax := by unfold LiftBound; positivity
  rcases le_or_gt 0 (L.const ε B) with h0 | h0
  swap
  · exact (mul_nonpos_of_nonneg_of_nonpos hN0 h0.le).trans hLB0
  have hcol : T D γ ^ (3928 * n D) * ρ D ^ (192 * n D ^ 2) * (T D γ ^ (6072 * n D) * ρ D ^ (808 * n D ^ 2) * (1 + Bmax) ^ (4 * n D ^ 2) *
        D.filling.b ^ (6000000 * n D ^ 3 + 22 * n D ^ 2 + 16 * n D)) =
      T D γ ^ (10000 * n D) * ρ D ^ (1000 * n D ^ 2) * (1 + Bmax) ^ (4 * n D ^ 2) *
        D.filling.b ^ (6000000 * n D ^ 3 + 22 * n D ^ 2 + 16 * n D) := by
    ring
  refine (mul_le_mul_of_nonneg_left hc hN0).trans ?_
  refine (mul_le_mul_of_nonneg_right hNc hc0).trans ?_
  rw [hcol]
  unfold LiftBound
  have hn1 : 1 ≤ n D := one_le_n D
  have e2 : 1000 * n D ^ 2 ≤ 1000 * n D ^ 2 := le_rfl
  have e3 : 6000000 * n D ^ 3 + 22 * n D ^ 2 + 16 * n D ≤ 10000000 * n D ^ 3 := by
    have h2 : n D ^ 2 ≤ n D ^ 3 := Nat.pow_le_pow_right hn1 (by norm_num)
    have h1 : n D ≤ n D ^ 3 := by
      calc n D = n D ^ 1 := (pow_one _).symm
        _ ≤ n D ^ 3 := Nat.pow_le_pow_right hn1 (by norm_num)
    omega
  have hT0 : (0 : ℝ) ≤ T D γ := by linarith
  have hρ0 : (0 : ℝ) ≤ ρ D := by linarith
  have f2 := pow_le_pow_right₀ hρ e2
  have f4 := pow_le_pow_right₀ hb1 e3
  gcongr

end LetterNumbers

/-! ### 4. Assembly -/

lemma gsMat_mem_openCell (B : SliceBase D γ) (hB : B.Z = realFrameGram γ) :
    gsMat B.Z ∈ D.shape.openCell := by
  have hγ : realFrameGram γ ∈ D.shape.openCell := hB ▸ B.hZ
  obtain ⟨-, -, -, h⟩ := exists_besselU_gs γ hγ; rwa [← hB] at h

/-- **`split_of_loewnerNet`**: a class lift split along a Löwner net of
`{dualGram y : y ∈ A}`, with `U₀_j = eigenframe(2P′_j)` and the twisted ball base. Named inputs:
`hdet` (the per-piece determinant), `tubeMass_le` (the per-piece (MB) row), `A_norm`,
`hent`, `hK`, `hZ` (cell bookkeeping of `ofClassPieceBall`). -/
def split_of_loewnerNet (hT : 1 ≤ T D γ) (B : SliceBase D γ) (hB : B.Z = realFrameGram γ)
    {Ω : Set D.shape.G₁} (s : D.shape.G₁) (s_mem : s ∈ besselS)
    (t : D.shape.FixerFactors → D.shape.G₁) (t_meas : Measurable t)
    (t_mem : ∀ x, t x ∈ besselFixer)
    (shift_eq : ∀ x, γ * t x = s * (gramSection (gsMat B.Z) * D.shape.fixerShift x))
    {S : Set D.shape.UnipotentParams} (hSc : IsCompact S) (hS0 : volume S ≠ 0)
    (A : Set D.shape.G₁) (hA : IsCompact A)
    (tube : ∀ᵐ x ∂(D.shape.fixerMeasure (netC B))[|twistBase (kTw B) (S)],
      ∀ z, t x * z ∈ Ω → z ∈ A)
    {K : ℝ} {N : Finset Mϱ} (hN : LoewnerNet D.shape.ϱ K N) (e : Fin N.card ≃ N)
    (hKA : ∀ y ∈ A, (dualGram y).det.re ≤ Real.exp K)
    (card_le : (N.card : ℝ) ≤ T D γ ^ (3928 * n D) * ρ D ^ (192 * n D ^ 2))
    (RA : ℝ) (one_le_RA : 1 ≤ RA) (RA_le : RA ≤ T D γ ^ 9)
    (A_norm : ∀ j, ∀ y ∈ A, ‖((leviElement (netU hN e j))⁻¹ * y : D.shape.G₁).val.val‖ ≤ RA)
    (hAρ : A ⊆ frameBox (ρ D))
    (hent : ∀ a : Fin (D.shape.ϱ + 1), baseA B.Z a ≤ √(n D : ℝ) * ρ D ^ 2)
    (KB : ℝ) (hKn : ∀ ω ∈ twistBase (kTw B) (S),
      ‖((ω.2 : D.shape.G₁) : Matrix D.shape.BesselIndex D.shape.BesselIndex ℂ)‖ ≤ KB)
    (hK0 : 0 ≤ KB) (hK : KB ≤ T D γ ^ 9 * ρ D ^ (4 * n D))
    (hZ : ∀ j, ‖(netCell' B hB hN e hent hSc hS0 KB hKn j).Z‖ ≤ 2 * (T D γ * ρ D ^ (4 * n D)))
    {eT eρ : ℕ} (heT : 2 * n D * eT ≤ 1000 * n D) (heρ : 2 * n D * eρ ≤ 200 * n D ^ 2)
    (hdet : ∀ j, (1 + netQ e j).det.re ≤ T D γ ^ eT * ρ D ^ eρ)
    (tubeMass_le : ∀ j, (D.shape.fixerMeasure (netC B) (twistBase (kTw B) (S)))⁻¹ *
      (netCell' B hB hN e hent hSc hS0 KB hKn j).toRotCell.𝔳 *
        tubeMeas (D.filling.besselSystem v) A 1 .univ ≤ ENNReal.ofReal (TubeMassBound D v γ)) :
    ClassLiftK D v γ Ω :=
  have hAm : MeasurableSet A := hA.measurableSet
  let I := netCore hT B hB hAm hN e hent hSc hS0 RA one_le_RA RA_le A_norm hAρ KB hKn hK0 hK hZ
  have hS := hSc
  have hc0 : 0 < netC B := half_pos (mem_openCell_iff.1 (gsMat_mem_openCell B hB))
  (ClassLiftSplit.ofCoreInputs (v := v) hT (gsMat B.Z) s s_mem t t_meas t_mem shift_eq (netC B)
    (twistBase (kTw B) (S)) (measurableSet_twistBase (kTw B) hS)
    (fixerMeasure_twistBase_ne_zero hc0 (kTw_mem B) hS (hS0))
    (fixerMeasure_twistBase_ne_top _ (kTw_mem B) hS) A hA tube I
    (netPiece_disjoint A e) (netPiece_subset A e) (subset_iUnion_netPiece hAm hKA hN e) RA
    (fun _ ↦ le_rfl) one_le_RA RA_le (by
      intro Bv Bmax hBv 𝔇
      simp only [CoreInputs.toCore_Kc]
      set μ := D.shape.fixerMeasure (netC B) (twistBase (kTw B) (S))
      set tm := tubeMeas (D.filling.besselSystem v) A 1 .univ
      set Nc : ℝ := (N.card : ℝ)
      have hconst : ∀ j, Nc * ((I j).letters hT).const (I j).C.ε Bv ≤ LiftBound D γ Bmax :=
        fun j ↦ card_mul_const_le_liftBound hT ((I j).letters hT) (I j).C.ε_pos
          (by
            rw [(I j).hε]
            exact prod_cellSidesT2_le D hT (I j).hP4 (base_P_bounds hT).2.2)
          (det_pow_le_letterBound_of_det200 hT _ heT heρ (hdet j))
          (by
            exact lastRowEnv_le_perpBound D hT _ (I j).hK0 (I j).hK (I j).hPC (I j).hZ)
          one_le_RA RA_le Bv hBv (Nat.cast_nonneg _) card_le
      calc μ⁻¹ * (∑ j, (I j).C.toRotCell.𝔳 *
              ENNReal.ofReal (((I j).letters hT).const (I j).C.ε Bv) * 𝔇) * tm
          = ∑ j, (μ⁻¹ * (I j).C.toRotCell.𝔳 * tm) *
              ENNReal.ofReal (((I j).letters hT).const (I j).C.ε Bv) * 𝔇 := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
        _ ≤ ∑ _j : Fin N.card, ENNReal.ofReal (TubeMassBound D v γ) *
              ENNReal.ofReal (LiftBound D γ Bmax / Nc) * 𝔇 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hNpos : 0 < Nc := Nat.cast_pos.2 (Fin.pos j)
            gcongr
            · exact tubeMass_le j
            · rw [le_div_iff₀ hNpos, mul_comm]; exact hconst j
        _ ≤ ENNReal.ofReal (TubeMassBound D v γ) * ENNReal.ofReal (LiftBound D γ Bmax) * 𝔇 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rcases Nat.eq_zero_or_pos N.card with h0 | hpos
            · rw [h0, Nat.cast_zero, zero_mul]; positivity
            · have hNpos : 0 < Nc := Nat.cast_pos.2 hpos
              have e : (N.card : ℝ≥0∞) * ENNReal.ofReal (LiftBound D γ Bmax / Nc) =
                  ENNReal.ofReal (LiftBound D γ Bmax) := by
                have hm : (N.card : ℝ) * (LiftBound D γ Bmax / Nc) = LiftBound D γ Bmax := by
                  rw [mul_div_assoc']; exact mul_div_cancel_left₀ _ hNpos.ne'
                rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hm]
              have hr : (N.card : ℝ≥0∞) * (ENNReal.ofReal (TubeMassBound D v γ) *
                  ENNReal.ofReal (LiftBound D γ Bmax / Nc) * 𝔇) =
                  ENNReal.ofReal (TubeMassBound D v γ) *
                    ((N.card : ℝ≥0∞) * ENNReal.ofReal (LiftBound D γ Bmax / Nc)) * 𝔇 := by ring
              rw [hr, e])).toClassLiftK

end New.Strip34.Cover
