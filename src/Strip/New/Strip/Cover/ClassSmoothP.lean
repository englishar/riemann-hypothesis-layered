module

public import Strip.New.Strip.Cover.ClassSmooth
public import Strip.New.Strip.Cover.ClassCellsP
public import Strip.New.Strip.Cover.SmoothLoewner
public import Strip.New.Strip.Cover.Recentre

set_option autoImplicit false

/-! # The smoothed classes on Λ-side Loewner pieces

Each chart box `B_k` is split on the `Λ` side into Loewner pieces `B_{k,i}`, with centre `Λ_{k,i}` and chart `Q_{k,i} = P_{Λ_{k,i}}^{1/2}`
(`P_Λ = C_E(Λ)ᴴC_E(Λ)`), and `P_{k,i} ≤ 2P_Λ` on the piece. The class index is
`((k, i), σ)`.

* `CellInputP`: the pieces, the chart columns `C_E`, the centres and charts, the widened
  `det_one_add_Q_le : det(1 + QᴴQ) ≤ (1 + (R₁ + √2·n)²)^ϱ` and `card_J_le`.
* `SmoothInputP`: the node point `X_j(z, Λ)` as in `SmoothInput`; the phase is **defined**,
  `ω := omegaKN(pieceWeight(Q_{k,i}, C_E(Λ), 1))(X_j, ρ̂)`, and its bound `|ω| ≤ R_ω` on the
  support is a lemma (`eNorm'_omegaKN_pieceWeight_le`: `|ω| ≤ 2|X||ρ̂|`, the Loewner bound).
* **`sum_cellχsP`**, **`sum_pieces_cellχsP`** (Σ over `(i, σ)` is `χ_k` on the slice),
  **`sum_norm_cellχsP_le`** (`Σ |χ| ≤ (4e)^{m̂}`), **`supp_cellχsP`**, **`card_cellClassIdxP_le`**
  (via `boxBound_mul_NsigBound_mul_le`), and **`classWeightsσs34P`**.
-/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal Metric New.BesselSystem New.RealPlace New.ShearHaar New.ShearPartition
open Matrix
open scoped Matrix.Norms.Frobenius ComplexOrder

namespace New.Strip34.Cover

/-! ### The Loewner bound on the piece phase -/

section Weight

variable {P : Parameters} {D : Data P}

lemma frobSq_eq_norm_sq {m l : Type*} [Fintype m] [Fintype l] (M : Matrix m l ℂ) :
    frobSq M = ‖M‖ ^ 2 := (frob_norm_sq M).symm

lemma frobSq_conjTranspose' {m l : Type*} [Fintype m] [Fintype l] (M : Matrix m l ℂ) :
    frobSq Mᴴ = frobSq M := by
  rw [frobSq_eq_norm_sq, frobSq_eq_norm_sq, Matrix.frobenius_norm_conjTranspose]

lemma norm_omegaMatFull_le (X r : AhatE D) :
    ‖omegaMatFull D (frobMat D X) (frobMat D r)‖ ≤ ‖X‖ * ‖r‖ := by
  rw [← frob_norm_frobMat X, ← frob_norm_frobMat r]
  set A := frobMat D X; set R := frobMat D r
  have h1 : ‖kCols D A * (kCols D R)ᴴ‖ ≤ ‖A‖ * ‖R‖ :=
    (Matrix.frobenius_norm_mul _ _).trans (by
      rw [Matrix.frobenius_norm_conjTranspose]
      exact mul_le_mul (norm_kCols_le A) (norm_kCols_le R) (norm_nonneg _) (norm_nonneg _))
  have h2 : ‖kCols D R * (kCols D A)ᴴ‖ ≤ ‖A‖ * ‖R‖ :=
    (Matrix.frobenius_norm_mul _ _).trans (by
      rw [Matrix.frobenius_norm_conjTranspose, mul_comm ‖A‖]
      exact mul_le_mul (norm_kCols_le R) (norm_kCols_le A) (norm_nonneg _) (norm_nonneg _))
  rw [omegaMatFull, norm_smul]
  have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [this]
  have := norm_sub_le (kCols D A * (kCols D R)ᴴ) (kCols D R * (kCols D A)ᴴ)
  linarith

/-- **The piece phase is `2`-bounded**: on a Loewner piece
(`QᴴQ ≤ 2CᴴC`), `|ω_{G}(X, r)| ≤ 2|X||r|` for `G = pieceWeight Q C 1 = Q(CᴴC)⁻¹Cᴴ`. -/
theorem eNorm'_omegaKN_pieceWeight_le' (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)
    (C : Matrix (Fin (n D)) (Fin D.shape.ϱ) ℂ) (hC : IsUnit (Cᴴ * C).det)
    (hLo : ((2 : ℂ) • (Cᴴ * C) - Qᴴ * Q).PosSemidef) (X r : AhatE D) :
    eNorm' (omegaKN D (pieceWeight Q C 1) X r) ≤ 2 * (‖X‖ * ‖r‖) := by
  have hG : pieceWeight Q C 1 = Q * (Cᴴ * C)⁻¹ * Cᴴ := by
    rw [pieceWeight, Real.sqrt_one, Complex.ofReal_one, one_smul]
  set G := Q * (Cᴴ * C)⁻¹ * Cᴴ
  set O := omegaMatFull D (frobMat D X) (frobMat D r)
  have hO := norm_omegaMatFull_le (D := D) X r
  have h1 : frobSq (G * (O * Gᴴ)) ≤ 2 * frobSq (O * Gᴴ) :=
    frobSq_pieceWeight_mul_le C Q hC hLo _
  have h2 : frobSq (G * Oᴴ) ≤ 2 * frobSq Oᴴ := frobSq_pieceWeight_mul_le C Q hC hLo _
  have e2 : frobSq (O * Gᴴ) = frobSq (G * Oᴴ) := by
    rw [← frobSq_conjTranspose' (O * Gᴴ), Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have h3 : ‖G * O * Gᴴ‖ ^ 2 ≤ (2 * ‖O‖) ^ 2 := by
    rw [← frobSq_eq_norm_sq, Matrix.mul_assoc]
    have : frobSq Oᴴ = ‖O‖ ^ 2 := by rw [frobSq_conjTranspose', frobSq_eq_norm_sq]
    nlinarith
  have h4 : ‖G * O * Gᴴ‖ ≤ 2 * ‖O‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h3
  rw [hG]
  refine (eNorm'_skewCoords_le _).trans ?_
  linarith

/-! #### Measurability of the piece phase -/

variable (D) in
/-- The polynomial part of the piece phase, `ω(t·Q·adj(CᴴC)·Cᴴ)(X, r)` (no inverse). -/
def omegaPoly (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)
    (w : (Fin (n D) → Fin D.shape.ϱ → ℂ) × ℂ × AhatE D × AhatE D) : CellIdx D → ℝ :=
  omegaKN D (w.2.1 • (Q * ((Matrix.of w.1)ᴴ * Matrix.of w.1).adjugate * (Matrix.of w.1)ᴴ))
    w.2.2.1 w.2.2.2

lemma continuous_frobMat : Continuous (frobMat D) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have e : (fun r : AhatE D ↦ frobMat D r i j) = fun r ↦
      ((r ((frobIdx D).symm (i, j, true)) : ℝ) : ℂ) +
        ((r ((frobIdx D).symm (i, j, false)) : ℝ) : ℂ) * Complex.I := by
    funext r; apply Complex.ext <;> simp [frobMat]
  rw [e]
  fun_prop

lemma continuous_omegaPoly (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) :
    Continuous (omegaPoly D Q) := by
  unfold omegaPoly omegaKN omegaMatFull kCols
  have hF := continuous_frobMat (D := D)
  have hO : Continuous fun w : (Fin (n D) → Fin D.shape.ϱ → ℂ) × ℂ × AhatE D × AhatE D ↦
      (Matrix.of w.1 : Matrix (Fin (n D)) (Fin D.shape.ϱ) ℂ) := continuous_fst
  refine continuous_skewCoords.comp ?_
  fun_prop

lemma pieceWeight_one_eq (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)
    (C : Matrix (Fin (n D)) (Fin D.shape.ϱ) ℂ) :
    pieceWeight Q C 1 = ((Cᴴ * C).det)⁻¹ • (Q * (Cᴴ * C).adjugate * Cᴴ) := by
  rw [pieceWeight, Real.sqrt_one, Complex.ofReal_one, one_smul, Matrix.inv_def,
    Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.smul_mul]

/-- **The recentred chart** (`chartS_inv_mul_of_cols` at `g = recentreU A`, `B_g = Aᴴ`):
`S_Q(g⁻¹y) = S_Q(y) + S′_g − β_Q(𝒴(y), Aᴴ)`. -/
theorem chartS_recentre (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)
    (A : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ) (y : D.shape.G₁) :
    chartS D Q ((recentreU A)⁻¹ * y) =
      chartS D Q y + fixerChartShift D Q (fcC (recentreU A)) - chartBilin D Q (canonY y) Aᴴ := by
  obtain ⟨-, -, hE, -, hD⟩ := fixerCols_spec (recentreU_mem (𝔰 := D.shape) A)
  rw [chartS_inv_mul_of_cols D Q hE hD y, fcB_recentreU]

lemma measurable_recentre_mul (k₀ : D.shape.G₁)
    {A : Coord (n D) → Matrix (Fin D.shape.ϱ) D.shape.κ ℂ}
    (hA : ∀ a q, Measurable fun x ↦ A x a q) :
    Measurable fun w : D.shape.G₁ × Coord (n D) ↦ (recentreU (A w.2))⁻¹ * (k₀ * w.1) := by
  have hA' : Measurable fun x : Coord (n D) ↦ (A x : Fin D.shape.ϱ → D.shape.κ → ℂ) :=
    measurable_pi_iff.2 fun a ↦ measurable_pi_iff.2 fun q ↦ hA a q
  have hO : Continuous fun a : Fin D.shape.ϱ → D.shape.κ → ℂ ↦
      (Matrix.of a : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ) := continuous_id
  have hr : Continuous fun a : Fin D.shape.ϱ → D.shape.κ → ℂ ↦
      recentreU (𝔰 := D.shape) (Matrix.of a) :=
    continuous_unipotentOf.comp (hO.neg.prodMk continuous_const)
  have hg : Measurable fun x : Coord (n D) ↦ (recentreU (𝔰 := D.shape) (Matrix.of (A x)))⁻¹ :=
    hr.inv.measurable.comp hA'
  have hk : Measurable fun z : D.shape.G₁ ↦ k₀ * z := measurable_const_mul k₀
  exact (hg.comp measurable_snd).mul (hk.comp measurable_fst)

end Weight

/-! ### The piece input -/

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁} {ρ' : ℝ} {b : SliceBase D γ}

/-- **The Λ-side Loewner pieces of the chart boxes**.
Box `k` is partitioned into measurable pieces `piece k i` (`i : J k`); piece `(k, i)` has a centre
`Λj k i` and the chart `Q k i = P_{Λj}^{1/2}` (`Q` PSD with `Q² = P_{Λj}`, `P_Λ = C_E(Λ)ᴴC_E(Λ)`),
with the Loewner bound `P_{Λj} ≤ 2P_Λ` on the piece. The chart bound is widened to
`(1 + (R₁ + √2·n)²)^ϱ` and the piece count is `≤ T^{2n}ρ^{900n²}`. -/
structure CellInputP (s : SliceShear D ρ' b) where
  J : ClassIdx b → Type
  fintypeJ (k : ClassIdx b) : Fintype (J k)
  piece : (k : ClassIdx b) → J k → Set (Coord (n D))
  measurableSet_piece (k : ClassIdx b) (i : J k) : MeasurableSet (piece k i)
  piece_disjoint (k : ClassIdx b) : Pairwise (Function.onFun Disjoint (piece k))
  iUnion_piece (k : ClassIdx b) : ⋃ i, piece k i = chartBox (ϱ := n D) b.Z 1 k.1
  /-- The chart columns `C_E(Λ)` (`P_Λ = C_E(Λ)ᴴC_E(Λ)`). -/
  CE : Coord (n D) → Matrix (Fin (n D)) (Fin D.shape.ϱ) ℂ
  measurable_CE (a : Fin (n D)) (q : Fin D.shape.ϱ) : Measurable fun x ↦ CE x a q
  /-- The node-offset `C`-part `K(Λ) = Λ⁻¹𝔉X` (`lam_hatY_split`). -/
  K : Coord (n D) → Matrix (Fin (n D)) D.shape.κ ℂ
  /-- **The recentring offset** `A_Λ = C_E(Λ)⁺·Λ⁻¹𝔉X`. -/
  A : Coord (n D) → Matrix (Fin D.shape.ϱ) D.shape.κ ℂ
  A_eq (x : Coord (n D)) : A x = cplus (CE x) * K x
  measurable_A (a : Fin D.shape.ϱ) (q : D.shape.κ) : Measurable fun x ↦ A x a q
  Λj : (k : ClassIdx b) → J k → Coord (n D)
  Λj_mem (k : ClassIdx b) (i : J k) : Λj k i ∈ piece k i
  Q : (k : ClassIdx b) → J k → Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ
  Q_posSemidef (k : ClassIdx b) (i : J k) : (Q k i).PosSemidef
  /-- `Q = P_{Λj}^{1/2}`. -/
  Q_mul_self (k : ClassIdx b) (i : J k) : Q k i * Q k i = (CE (Λj k i))ᴴ * CE (Λj k i)
  isUnit_CE (k : ClassIdx b) (i : J k) (x : Coord (n D)) (hx : x ∈ piece k i) :
    IsUnit ((CE x)ᴴ * CE x).det
  /-- The Loewner bound `P_{Λj} ≤ 2P_Λ` on the piece. -/
  loewner (k : ClassIdx b) (i : J k) (x : Coord (n D)) (hx : x ∈ piece k i) :
    ((2 : ℂ) • ((CE x)ᴴ * CE x) - (Q k i)ᴴ * Q k i).PosSemidef
  /-- **The widened chart bound** `det(1 + P_{Λj}) ≤ (1 + (R₁ + √2·n)²)^ϱ`. -/
  det_one_add_Q_le (k : ClassIdx b) (i : J k) :
    (1 + (Q k i)ᴴ * Q k i).det.re ≤ (1 + (R1 D + √2 * n D) ^ 2) ^ D.shape.ϱ
  /-- **The recentring offset is `O(R₁²)` on the support**
  (`|c_g| ≤ |A|²`, `|Q(𝒴 + A)| ≤ 2R₁`); by `chartS_recentre` this is
  `|S′_g − β_Q(𝒴(k₀z), A_Λᴴ)| ≤ R_c`. -/
  recentre_le (k : ClassIdx b) (i : J k) (x : Coord (n D)) (hx : x ∈ piece k i) (z : D.shape.G₁)
    (hq : shearQ (s.A z) x ≤ R1 D ^ 2) :
    eNorm' (chartS D (Q k i) ((recentreU (A x))⁻¹ * (b.k₀ * z)) - chartS D (Q k i) (b.k₀ * z)) ≤
      Rc D
  /-- **The piece count** `#J k ≤ T^{2n}ρ^{900n²}` (`N′_Λ ≤ T^{2ϱ}ρ^{O(n²)}`). -/
  card_J_le (k : ClassIdx b) : (Fintype.card (J k) : ℝ) ≤ T D γ ^ (2 * n D) * ρ D ^ (900 * n D ^ 2)
  one_le_ρ' : 1 ≤ ρ'
  ρ'_le : ρ' ≤ ρ D

attribute [instance] CellInputP.fintypeJ

variable {s : SliceShear D ρ' b}

/-- The piece index `(k, i)`. -/
abbrev PieceIdx (c : CellInputP s) : Type := Σ k : ClassIdx b, c.J k

/-- The piece set of `(k, i)`. -/
abbrev CellInputP.pc (c : CellInputP s) (p : PieceIdx c) : Set (Coord (n D)) := c.piece p.1 p.2

/-- **The recentred chart coordinate** of piece `p` at `Λ`: `S′ = chartS Q (g_Λ⁻¹·k₀z)`,
`g_Λ = recentreU A_Λ`. -/
abbrev CellInputP.S (c : CellInputP s) (p : PieceIdx c) (z : D.shape.G₁) (x : Coord (n D)) :
    CellIdx D → ℝ :=
  chartS D (c.Q p.1 p.2) ((recentreU (c.A x))⁻¹ * (b.k₀ * z))

lemma CellInputP.measurable_S (c : CellInputP s) (p : PieceIdx c) :
    Measurable fun w : D.shape.G₁ × Coord (n D) ↦ c.S p w.1 w.2 :=
  (measurable_chartS D (c.Q p.1 p.2)).comp (measurable_recentre_mul b.k₀ c.measurable_A)

lemma CellInputP.pc_subset (c : CellInputP s) (p : PieceIdx c) :
    c.pc p ⊆ chartBox (ϱ := n D) b.Z 1 p.1.1 := by
  intro x hx; rw [← c.iUnion_piece p.1]; exact Set.mem_iUnion.2 ⟨p.2, hx⟩

variable (D γ) in
/-- The widened cells (the same for every piece). -/
abbrev cellsP : Finset (CellIdx D → ℤ) := cellsIn (√(DhatP D γ)) (cellSetP D γ)

/-- The class index `((k, i), σ)`. -/
abbrev CellClassIdxP (c : CellInputP s) : Type := Σ _p : PieceIdx c, ↥(cellsP D γ)

/-- **The smoothing input on the pieces**: the node point `X_j(z, Λ)` as in `SmoothInput`. The
phase is `SmoothInputP.ω` (defined). -/
structure SmoothInputP (c : CellInputP s) where
  X : Fin (mC D + 1) → D.shape.G₁ → Coord (n D) → AhatE D
  measurable_X (j) : Measurable fun w : D.shape.G₁ × Coord (n D) ↦ X j w.1 w.2
  norm_X (j z x) : ‖X j z x‖ ^ 2 = shearQ (s.A z) x / nodes (mC D) j

variable {c : CellInputP s}

/-- **The piece phase** `ω_{k,i,j}(z, Λ, ρ̂) = ω_{G(Λ)}(X_j(z, Λ), ρ̂)` with the piece weight
`G(Λ) = Q_{k,i}·C_E(Λ)⁺`, **weighted by the node `x_j`**: the node
point is `X_j = x_j^{-1/2}·ρ̂(Λ⁻¹𝒜̂)`, so the cross term `ω_G(X_j, V_j)` is `x_j⁻¹β`; the factor
`x_j` restores the exact cancellation against the chart's `−β` for every node `j`. -/
def SmoothInputP.ω (d : SmoothInputP c) (p : PieceIdx c) (j : Fin (mC D + 1)) (z : D.shape.G₁)
    (x : Coord (n D)) (r : AhatE D) : CellIdx D → ℝ :=
  nodes (mC D) j • omegaKN D (pieceWeight (c.Q p.1 p.2) (c.CE x) 1) (d.X j z x) r

lemma SmoothInputP.measurable_ω (d : SmoothInputP c) (p : PieceIdx c) (j : Fin (mC D + 1)) :
    Measurable fun w : (D.shape.G₁ × Coord (n D)) × AhatE D ↦ d.ω p j w.1.1 w.1.2 w.2 := by
  have hC : Measurable fun x : Coord (n D) ↦ (c.CE x : Fin (n D) → Fin D.shape.ϱ → ℂ) :=
    measurable_pi_iff.2 fun a ↦ measurable_pi_iff.2 fun q ↦ c.measurable_CE a q
  have hO : Continuous fun C : Fin (n D) → Fin D.shape.ϱ → ℂ ↦
      (Matrix.of C : Matrix (Fin (n D)) (Fin D.shape.ϱ) ℂ) := continuous_id
  have hdet : Continuous fun C : Fin (n D) → Fin D.shape.ϱ → ℂ ↦
      ((Matrix.of C)ᴴ * Matrix.of C).det := by
    fun_prop
  have ht : Measurable fun x : Coord (n D) ↦ (((c.CE x)ᴴ * c.CE x).det)⁻¹ :=
    (hdet.measurable.comp hC).inv
  have e : (fun w : (D.shape.G₁ × Coord (n D)) × AhatE D ↦ d.ω p j w.1.1 w.1.2 w.2) =
      fun w ↦ nodes (mC D) j • omegaPoly D (c.Q p.1 p.2)
        ((c.CE w.1.2 : Fin (n D) → Fin D.shape.ϱ → ℂ),
        (((c.CE w.1.2)ᴴ * c.CE w.1.2).det)⁻¹, d.X j w.1.1 w.1.2, w.2) := by
    funext w
    simp only [SmoothInputP.ω, omegaPoly, pieceWeight_one_eq]
    rfl
  rw [e]
  exact ((continuous_omegaPoly _).measurable.comp
    ((hC.comp (measurable_snd.comp measurable_fst)).prodMk
      ((ht.comp (measurable_snd.comp measurable_fst)).prodMk
        (((d.measurable_X j).comp measurable_fst).prodMk measurable_snd)))).const_smul
      (nodes (mC D) j)

lemma nodes_le_two' (m : ℕ) (j : Fin (m + 1)) : nodes m j ≤ 2 := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp [nodes]
  · exact nodes_le_two h j

lemma eNorm'_smul {ι : Type} [Fintype ι] (a : ℝ) (w : ι → ℝ) :
    eNorm' (a • w) = |a| * eNorm' w := by
  unfold eNorm'
  rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

/-- `4(a + b)b ≤ R_ω` (`R_ω = 2R₁(b_m̂ + R₁) ≥ 2R₁² = 4(a + b)²`). -/
lemma four_mul_ab_le_Romega : 4 * ((aR D + bR D) * bR D) ≤ Romega D := by
  have hb := bR_pos D
  have hab : bR D ≤ aR D + bR D := by unfold aR; have := Rhat_nonneg D; linarith
  have hR := R1_nonneg D
  have hbm : 0 ≤ bm D := by unfold bm; positivity
  have hR2 := R1_sq_eq D
  unfold Romega
  nlinarith [mul_nonneg hR hbm, mul_le_mul_of_nonneg_left hab (by linarith : 0 ≤ aR D + bR D)]

/-- **`|ω| ≤ R_ω` on the support** (the Loewner bound, `x_j ≤ 2` and the two balls). -/
lemma SmoothInputP.ω_le (d : SmoothInputP c) (p : PieceIdx c) (j z) {x : Coord (n D)}
    (hx : x ∈ c.pc p) {r : AhatE D} (hr : r ∈ closedBall (0 : AhatE D) (bR D))
    (hr' : r ∈ closedBall (d.X j z x) (aR D)) : eNorm' (d.ω p j z x r) ≤ Romega D := by
  rw [mem_closedBall, dist_zero_right] at hr
  rw [mem_closedBall, dist_eq_norm] at hr'
  have hX : ‖d.X j z x‖ ≤ aR D + bR D := by
    calc ‖d.X j z x‖ = ‖r - (r - d.X j z x)‖ := by simp
      _ ≤ ‖r‖ + ‖r - d.X j z x‖ := norm_sub_le _ _
      _ ≤ aR D + bR D := by linarith
  have hw := eNorm'_omegaKN_pieceWeight_le' _ _ (c.isUnit_CE p.1 p.2 x hx)
    (c.loewner p.1 p.2 x hx) (d.X j z x) r
  have hXr : ‖d.X j z x‖ * ‖r‖ ≤ (aR D + bR D) * bR D :=
    mul_le_mul hX hr (norm_nonneg _) (by linarith [norm_nonneg (d.X j z x)])
  have hj0 := (nodes_pos (D := D) j).le
  have hj2 := nodes_le_two' (mC D) j
  rw [SmoothInputP.ω, eNorm'_smul, abs_of_nonneg hj0]
  have h0 := eNorm'_nonneg (omegaKN D (pieceWeight (c.Q p.1 p.2) (c.CE x) 1) (d.X j z x) r)
  have h4 := four_mul_ab_le_Romega (D := D)
  nlinarith [mul_le_mul hj2 hw h0 (by norm_num : (0:ℝ) ≤ 2)]

/-! ### The smoothed classes on pieces -/

/-- The node integrand on piece `p`. -/
def nodeIntP (d : SmoothInputP c) (p : PieceIdx c) (j : Fin (mC D + 1)) (σ : CellIdx D → ℤ)
    (z : D.shape.G₁) (x : Coord (n D)) (r : AhatE D) : ℝ :=
  (closedBall (0 : AhatE D) (bR D)).indicator 1 r * (closedBall (d.X j z x) (aR D)).indicator 1 r *
    theta (c.S p z x + d.ω p j z x r - ofInt σ)

/-- The smoothed class integrand on piece `p`. -/
def smoothIntP (d : SmoothInputP c) (p : PieceIdx c) (σ : CellIdx D → ℤ) (z : D.shape.G₁)
    (x : Coord (n D)) : ℝ :=
  shearJ (s.A z) * ∑ j, nodeW D j * ∫ r, nodeIntP d p j σ z x r

/-- **The smoothed (box, piece, σ) class** `χ_{k,i,σ}(z) = ∫_{B_{k,i}} J Σ_j α_j|B_b|⁻¹ ∫ ...`. -/
def cellχsP (d : SmoothInputP c) (i : CellClassIdxP c) (z : D.shape.G₁) : ℂ :=
  ((∫ x in c.pc i.1, smoothIntP d i.1 i.2 z x : ℝ) : ℂ)

/-- **The widened region** of `((k, i), σ)`. -/
def cellRegionSP (c : CellInputP s) (i : CellClassIdxP c) : Set D.shape.G₁ :=
  {z | ∃ x ∈ c.pc i.1, shearQ (s.A z) x ≤ R1 D ^ 2 ∧ ∃ w : CellIdx D → ℝ,
    eNorm' w ≤ Romega D ∧ ∀ q, |c.S i.1 z x q - w q - ofInt (i.2 : CellIdx D → ℤ) q| < 1}

/-! #### Basic bounds -/

lemma nodeIntP_nonneg (d : SmoothInputP c) (p j σ z x r) : 0 ≤ nodeIntP d p j σ z x r := by
  unfold nodeIntP
  refine mul_nonneg (mul_nonneg ?_ ?_) (theta_nonneg _) <;>
    exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

lemma nodeIntP_le (d : SmoothInputP c) (p j σ z x r) :
    nodeIntP d p j σ z x r ≤ (closedBall (0 : AhatE D) (bR D)).indicator 1 r := by
  unfold nodeIntP
  have h1 : (closedBall (d.X j z x) (aR D)).indicator (1 : AhatE D → ℝ) r ≤ 1 := by
    by_cases h : r ∈ closedBall (d.X j z x) (aR D) <;> simp [h]
  have h0 : 0 ≤ (closedBall (0 : AhatE D) (bR D)).indicator (1 : AhatE D → ℝ) r :=
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have h2 : 0 ≤ (closedBall (d.X j z x) (aR D)).indicator (1 : AhatE D → ℝ) r :=
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  calc _ ≤ (closedBall (0 : AhatE D) (bR D)).indicator 1 r * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 h0) (theta_le_one _) (theta_nonneg _)
          (by positivity)
    _ = _ := by ring

lemma measurable_nodeIntP (d : SmoothInputP c) (p j σ) :
    Measurable fun w : (D.shape.G₁ × Coord (n D)) × AhatE D ↦ nodeIntP d p j σ w.1.1 w.1.2 w.2 := by
  unfold nodeIntP
  have hb : Measurable fun w : (D.shape.G₁ × Coord (n D)) × AhatE D ↦
      (closedBall (0 : AhatE D) (bR D)).indicator (1 : AhatE D → ℝ) w.2 :=
    (measurable_one.indicator measurableSet_closedBall).comp measurable_snd
  have hset : MeasurableSet {w : (D.shape.G₁ × Coord (n D)) × AhatE D |
      dist w.2 (d.X j w.1.1 w.1.2) ≤ aR D} :=
    measurableSet_le (measurable_snd.dist ((d.measurable_X j).comp measurable_fst))
      measurable_const
  have ha : Measurable fun w : (D.shape.G₁ × Coord (n D)) × AhatE D ↦
      (closedBall (d.X j w.1.1 w.1.2) (aR D)).indicator (1 : AhatE D → ℝ) w.2 := by
    have e : (fun w : (D.shape.G₁ × Coord (n D)) × AhatE D ↦
        (closedBall (d.X j w.1.1 w.1.2) (aR D)).indicator (1 : AhatE D → ℝ) w.2) =
        {w : (D.shape.G₁ × Coord (n D)) × AhatE D | dist w.2 (d.X j w.1.1 w.1.2) ≤ aR D}.indicator 1 := by
      funext w; simp [Set.indicator, mem_closedBall]
    rw [e]; exact measurable_one.indicator hset
  have ht : Measurable fun w : (D.shape.G₁ × Coord (n D)) × AhatE D ↦
      theta (c.S p w.1.1 w.1.2 + d.ω p j w.1.1 w.1.2 w.2 - ofInt σ) :=
    continuous_theta.measurable.comp
      ((((c.measurable_S p).comp measurable_fst).add
        (d.measurable_ω p j)).sub measurable_const)
  exact (hb.mul ha).mul ht

lemma integrable_nodeIntP (d : SmoothInputP c) (p j σ z x) :
    Integrable (nodeIntP d p j σ z x) := by
  have hm : Measurable (nodeIntP d p j σ z x) :=
    Measurable.comp (g := fun w : (D.shape.G₁ × Coord (n D)) × AhatE D ↦ nodeIntP d p j σ w.1.1 w.1.2 w.2)
      (f := fun r : AhatE D ↦ ((z, x), r)) (measurable_nodeIntP d p j σ) measurable_prodMk_left
  refine Integrable.mono' integrable_ballInd hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun r ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (nodeIntP_nonneg d p j σ z x r)]
  exact nodeIntP_le d p j σ z x r

lemma integral_nodeIntP_le (d : SmoothInputP c) (p j σ z x) :
    ∫ r, nodeIntP d p j σ z x r ≤ (volume (closedBall (0 : AhatE D) (bR D))).toReal := by
  calc ∫ r, nodeIntP d p j σ z x r ≤ ∫ r, (closedBall (0 : AhatE D) (bR D)).indicator 1 r :=
        integral_mono (integrable_nodeIntP d p j σ z x) integrable_ballInd (nodeIntP_le d p j σ z x)
    _ = _ := by rw [integral_indicator_one measurableSet_closedBall]; rfl

lemma measurable_smoothIntP (d : SmoothInputP c) (p σ) :
    Measurable fun w : D.shape.G₁ × Coord (n D) ↦ smoothIntP d p σ w.1 w.2 := by
  unfold smoothIntP
  refine ((measurable_shearJ s.measurable_A).comp measurable_fst).mul
    (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul ?_)
  exact (measurable_nodeIntP d p j σ).stronglyMeasurable.integral_prod_right'.measurable

lemma abs_smoothIntP_le (d : SmoothInputP c) (p σ z x) :
    |smoothIntP d p σ z x| ≤ shearJ (s.A z) * ∑ j, |nodeW D j| *
      (volume (closedBall (0 : AhatE D) (bR D))).toReal := by
  unfold smoothIntP
  rw [abs_mul, abs_of_pos (shearJ_pos _ (linIndep_A s z))]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ ↦ ?_)) (shearJ_pos _ (linIndep_A s z)).le
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_of_nonneg (integral_nonneg (nodeIntP_nonneg d p j σ z x))]
  exact integral_nodeIntP_le d p j σ z x

lemma volume_pc_lt_top (c : CellInputP s) (p : PieceIdx c) : volume (c.pc p) < ⊤ :=
  (measure_mono (c.pc_subset p)).trans_lt (volume_chartBox_lt_top s p.1)

lemma integrableOn_smoothIntP (d : SmoothInputP c) (p σ z) :
    IntegrableOn (smoothIntP d p σ z) (c.pc p) :=
  Measure.integrableOn_of_bounded (volume_pc_lt_top c p).ne
    ((measurable_smoothIntP d p σ).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_smoothIntP_le d p σ z x)

/-! #### The cells of a smoothed piece class -/

/-- **A smoothed piece class's cells are cells of `cellSetP`**: the recentred chart is within
`R_c` of `S′(k₀z)`, the phase within `R_ω`, the cell within `2` per coordinate. -/
theorem mem_cellsP_of_near (c : CellInputP s) (p : PieceIdx c) {z : D.shape.G₁}
    (hz : z ∈ frameBox ρ') (hl : besselLength (γ * z) ≤ ρ') {x : Coord (n D)} (hx : x ∈ c.pc p)
    (hq : shearQ (s.A z) x ≤ R1 D ^ 2) {w : CellIdx D → ℝ}
    (hw : eNorm' w ≤ Romega D) {σ : CellIdx D → ℤ}
    (hσ : ∀ q, |c.S p z x q - w q - ofInt σ q| < 1) : σ ∈ cellsP D γ := by
  set e : CellIdx D → ℝ := c.S p z x - chartS D (c.Q p.1 p.2) (b.k₀ * z) with he
  have heR : eNorm' e ≤ Rc D := c.recentre_le p.1 p.2 x hx z hq
  have hsub : cube (1 : ℝ) σ ⊆ cellSetP D γ := by
    intro y hy
    refine detW_le_of_nearP b c.one_le_ρ' c.ρ'_le (c.Q p.1 p.2) (c.det_one_add_Q_le p.1 p.2)
      hz hl y ?_
    have hy' : cubeIdx 1 y = σ := hy
    have hq' : ∀ q, (y - chartS D (c.Q p.1 p.2) (b.k₀ * z)) q ^ 2 ≤
        12 + 3 * w q ^ 2 + 3 * e q ^ 2 := by
      intro q
      have h1 := congrFun hy' q
      simp only [cubeIdx, div_one] at h1
      have f1 : (σ q : ℝ) ≤ y q := by rw [← h1]; exact Int.floor_le _
      have f2 : y q < σ q + 1 := by rw [← h1]; exact Int.lt_floor_add_one _
      have h2 := abs_lt.1 (hσ q)
      simp only [ofInt] at h2
      set A := y q - c.S p z x q + w q with hA
      have hA4 : A ^ 2 ≤ 4 := by nlinarith
      have e' : (y - chartS D (c.Q p.1 p.2) (b.k₀ * z)) q = A - w q + e q := by
        simp only [Pi.sub_apply, hA, he]; ring
      rw [e']
      nlinarith [sq_nonneg (A + w q), sq_nonneg (A - e q), sq_nonneg (w q + e q)]
    have hw2 : ∑ q, w q ^ 2 ≤ Romega D ^ 2 := by
      rw [← eNorm'_sq]; exact pow_le_pow_left₀ (eNorm'_nonneg _) hw 2
    have he2 : ∑ q, e q ^ 2 ≤ Rc D ^ 2 := by
      rw [← eNorm'_sq]; exact pow_le_pow_left₀ (eNorm'_nonneg _) heR 2
    calc ∑ q, (y - chartS D (c.Q p.1 p.2) (b.k₀ * z)) q ^ 2
        ≤ ∑ q : CellIdx D, (12 + 3 * w q ^ 2 + 3 * e q ^ 2) := Finset.sum_le_sum fun q _ ↦ hq' q
      _ = 12 * (D.shape.ϱ : ℝ) ^ 2 + 3 * ∑ q, w q ^ 2 + 3 * ∑ q, e q ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ ≤ BnearP D := by unfold BnearP; linarith
  have := mem_cellsIn (fun y hy ↦ eNorm'_le_of_mem_cellSetP hy) (y := ofInt σ)
    (by rw [cubeIdx_ofInt]; exact hsub)
  rwa [cubeIdx_ofInt] at this

/-- On the support of a node, `|Λ⁻¹𝒜̂(z)|² ≤ R₁²`. -/
lemma shearQ_le_of_memP (hϱ : 1 ≤ D.shape.ϱ) (d : SmoothInputP c) {j z x} {r : AhatE D}
    (hr : r ∈ closedBall (0 : AhatE D) (bR D)) (hr' : r ∈ closedBall (d.X j z x) (aR D)) :
    shearQ (s.A z) x ≤ R1 D ^ 2 := by
  rw [mem_closedBall, dist_zero_right] at hr
  rw [mem_closedBall, dist_eq_norm] at hr'
  have hX : ‖d.X j z x‖ ≤ aR D + bR D := by
    calc ‖d.X j z x‖ = ‖r - (r - d.X j z x)‖ := by simp
      _ ≤ ‖r‖ + ‖r - d.X j z x‖ := norm_sub_le _ _
      _ ≤ aR D + bR D := by linarith
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hX 2
  rw [d.norm_X, div_le_iff₀ (nodes_pos j)] at h2
  rw [R1_sq_eq]
  have hx2 := nodes_le_two (card_SLIdx_pos (two_le_n hϱ)) j
  nlinarith [sq_nonneg (aR D + bR D)]

/-! #### `Σ_σ χ_{k,i,σ} = ∫_{B_{k,i}} J K`, and `Σ_{i,σ} χ_{k,i,σ} = χ_k` -/

lemma sum_nodeIntP (hϱ : 1 ≤ D.shape.ϱ) (d : SmoothInputP c) (p : PieceIdx c) (j) {z : D.shape.G₁}
    (hz : z ∈ frameBox ρ') (hl : besselLength (γ * z) ≤ ρ') {x : Coord (n D)} (hx : x ∈ c.pc p)
    (r : AhatE D) :
    ∑ σ ∈ cellsP D γ, nodeIntP d p j σ z x r =
      (closedBall (0 : AhatE D) (bR D) ∩ closedBall (d.X j z x) (aR D)).indicator 1 r := by
  unfold nodeIntP
  rw [← Finset.mul_sum]
  by_cases hb : r ∈ closedBall (0 : AhatE D) (bR D)
  · by_cases ha : r ∈ closedBall (d.X j z x) (aR D)
    · have hw := (eNorm'_neg _).trans_le (d.ω_le p j z hx hb ha)
      rw [Set.indicator_of_mem hb, Set.indicator_of_mem ha, Set.indicator_of_mem (Set.mem_inter hb ha),
        sum_theta_eq_one _ _ fun σ hσ ↦ mem_cellsP_of_near c p hz hl hx
          (shearQ_le_of_memP hϱ d hb ha) hw fun q ↦ by
          simpa using abs_lt_one_of_theta_ne_zero hσ q]
      simp
    · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem (fun h : r ∈ closedBall (0 : AhatE D) (bR D) ∩ closedBall (d.X j z x) (aR D) ↦ ha h.2)]; simp
  · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem (fun h : r ∈ closedBall (0 : AhatE D) (bR D) ∩ closedBall (d.X j z x) (aR D) ↦ hb h.1)]; simp

lemma sum_nodeIntP_le (d : SmoothInputP c) (p : PieceIdx c) (j) (F : Finset (CellIdx D → ℤ))
    (z : D.shape.G₁) (x : Coord (n D)) (r : AhatE D) :
    ∑ σ ∈ F, nodeIntP d p j σ z x r ≤
      (closedBall (0 : AhatE D) (bR D) ∩ closedBall (d.X j z x) (aR D)).indicator 1 r := by
  unfold nodeIntP
  rw [← Finset.mul_sum]
  by_cases hb : r ∈ closedBall (0 : AhatE D) (bR D)
  · by_cases ha : r ∈ closedBall (d.X j z x) (aR D)
    · rw [Set.indicator_of_mem hb, Set.indicator_of_mem ha, Set.indicator_of_mem (Set.mem_inter hb ha)]
      simpa using sum_theta_le_one _ F
    · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem (fun h : r ∈ closedBall (0 : AhatE D) (bR D) ∩ closedBall (d.X j z x) (aR D) ↦ ha h.2)]; simp
  · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem (fun h : r ∈ closedBall (0 : AhatE D) (bR D) ∩ closedBall (d.X j z x) (aR D) ↦ hb h.1)]; simp

lemma integral_inter_indicatorP (d : SmoothInputP c) (j z x) :
    ∫ r, (closedBall (0 : AhatE D) (bR D) ∩ closedBall (d.X j z x) (aR D)).indicator 1 r =
      (ftVol (bR D) (aR D) (d.X j z x)).toReal := by
  rw [integral_indicator_one (measurableSet_closedBall.inter measurableSet_closedBall)]; rfl

lemma inv_vol_mul_ftVolP (d : SmoothInputP c) (j z x) :
    ((volume (closedBall (0 : AhatE D) (bR D))).toReal)⁻¹ *
        (ftVol (bR D) (aR D) (d.X j z x)).toReal =
      (ftBump D (mC D)).g (shearQ (s.A z) x / nodes (mC D) j) := by
  rw [ftBump_g, ← d.norm_X j z x, ← flatTop_eq_flatTopG _ _ (norm_eA D), flatTop]
  ring

lemma nodeW_mul_ftVolP (d : SmoothInputP c) (j z x) :
    nodeW D j * (ftVol (bR D) (aR D) (d.X j z x)).toReal =
      (ftBump D (mC D)).α (nodes (mC D)) j *
        (ftBump D (mC D)).g (shearQ (s.A z) x / nodes (mC D) j) := by
  unfold nodeW; rw [mul_assoc, inv_vol_mul_ftVolP]

lemma sum_smoothIntP (hϱ : 1 ≤ D.shape.ϱ) (d : SmoothInputP c) (p : PieceIdx c) {z : D.shape.G₁}
    (hz : z ∈ frameBox ρ') (hl : besselLength (γ * z) ≤ ρ') {x : Coord (n D)} (hx : x ∈ c.pc p) :
    ∑ σ ∈ cellsP D γ, smoothIntP d p σ z x = classIntegrand s hϱ z x := by
  unfold smoothIntP classIntegrand
  rw [← Finset.mul_sum, Finset.sum_comm, profile_k, ← ftBump_g D (mC D)]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun σ _ ↦ integrable_nodeIntP d p j σ z x]
  simp_rw [sum_nodeIntP hϱ d p j hz hl hx]
  rw [integral_inter_indicatorP, nodeW_mul_ftVolP]

/-- On the slice, the class integrand is integrable on each piece. -/
lemma integrableOn_classIntegrand_pc (hϱ : 1 ≤ D.shape.ϱ) (d : SmoothInputP c) (p : PieceIdx c)
    {z : D.shape.G₁} (hz : z ∈ frameBox ρ') (hl : besselLength (γ * z) ≤ ρ') :
    IntegrableOn (classIntegrand s hϱ z) (c.pc p) := by
  have h : IntegrableOn (fun x ↦ ∑ σ ∈ cellsP D γ, smoothIntP d p σ z x) (c.pc p) :=
    integrable_finsetSum _ fun σ _ ↦ integrableOn_smoothIntP d p σ z
  exact h.congr_fun (fun x hx ↦ sum_smoothIntP hϱ d p hz hl hx)
    (c.measurableSet_piece p.1 p.2)

/-- **`Σ_σ χ_{k,i,σ} = ∫_{B_{k,i}} J K`** on the slice. -/
lemma sum_cellχsP (hϱ : 1 ≤ D.shape.ϱ) (d : SmoothInputP c) (p : PieceIdx c) (z : D.shape.G₁)
    (hz : z ∈ frameBox ρ') (hl : besselLength (γ * z) ≤ ρ') :
    ∑ σ : ↥(cellsP D γ), cellχsP d ⟨p, σ⟩ z =
      ((∫ x in c.pc p, classIntegrand s hϱ z x : ℝ) : ℂ) := by
  unfold cellχsP
  rw [Finset.sum_coe_sort (cellsP D γ) (fun σ ↦ (((∫ x in c.pc p,
    smoothIntP d p σ z x) : ℝ) : ℂ)), ← Complex.ofReal_sum,
    ← integral_finsetSum _ fun σ _ ↦ integrableOn_smoothIntP d p σ z]
  congr 1
  exact setIntegral_congr_fun (c.measurableSet_piece p.1 p.2)
    fun x hx ↦ sum_smoothIntP hϱ d p hz hl hx

/-- The pieces of a box partition its integral. -/
lemma sum_integral_piece (c : CellInputP s) (k : ClassIdx b) {f : Coord (n D) → ℝ}
    (hf : ∀ i, IntegrableOn f (c.piece k i)) :
    ∑ i, ∫ x in c.piece k i, f x = ∫ x in chartBox (ϱ := n D) b.Z 1 k.1, f x := by
  rw [← c.iUnion_piece k]
  exact (integral_iUnion_fintype (c.measurableSet_piece k) (c.piece_disjoint k) hf).symm

/-- **`Σ_{i,σ} χ_{k,i,σ} = χ_k`** on the slice. -/
theorem sum_pieces_cellχsP (hϱ : 1 ≤ D.shape.ϱ) (d : SmoothInputP c) (k : ClassIdx b)
    (z : D.shape.G₁) (hz : z ∈ frameBox ρ') (hl : besselLength (γ * z) ≤ ρ') :
    ∑ i : c.J k, ∑ σ : ↥(cellsP D γ), cellχsP d ⟨⟨k, i⟩, σ⟩ z = classχ s hϱ k z := by
  simp_rw [sum_cellχsP hϱ d _ z hz hl]
  rw [← Complex.ofReal_sum]
  unfold classχ boxClass
  congr 1
  exact sum_integral_piece c k fun i ↦ integrableOn_classIntegrand_pc hϱ d ⟨k, i⟩ hz hl

/-! #### `Σ |χ_{k,i,σ}| ≤ (4e)^{m̂}` -/

lemma sum_abs_smoothIntP_le (d : SmoothInputP c) (p : PieceIdx c) (z : D.shape.G₁) (x : Coord (n D)) :
    ∑ σ ∈ cellsP D γ, |smoothIntP d p σ z x| ≤ shearJ (s.A z) * absProfile D (shearQ (s.A z) x) := by
  have hJ := shearJ_pos _ (linIndep_A s z)
  have h1 : ∀ σ, |smoothIntP d p σ z x| ≤
      shearJ (s.A z) * ∑ j, |nodeW D j| * ∫ r, nodeIntP d p j σ z x r := by
    intro σ
    unfold smoothIntP
    rw [abs_mul, abs_of_pos hJ]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ ?_)) hJ.le
    rw [abs_mul, abs_of_nonneg (integral_nonneg (nodeIntP_nonneg d p j σ z x))]
  refine (Finset.sum_le_sum fun σ _ ↦ h1 σ).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hJ.le
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun σ _ ↦ integrable_nodeIntP d p j σ z x]
  have hv : 0 ≤ ((volume (closedBall (0 : AhatE D) (bR D))).toReal)⁻¹ := inv_nonneg.2 toReal_nonneg
  calc |nodeW D j| * ∫ r, ∑ σ ∈ cellsP D γ, nodeIntP d p j σ z x r
      ≤ |nodeW D j| * (ftVol (bR D) (aR D) (d.X j z x)).toReal := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [← integral_inter_indicatorP]
        refine integral_mono (integrable_finsetSum _ fun σ _ ↦ integrable_nodeIntP d p j σ z x)
          ?_ (sum_nodeIntP_le d p j _ z x)
        have h : IntegrableOn (fun _ : AhatE D ↦ (1 : ℝ))
            (closedBall 0 (bR D) ∩ closedBall (d.X j z x) (aR D)) :=
          integrableOn_const (lt_of_le_of_lt (measure_mono Set.inter_subset_left) ball_vol_lt_top).ne
        exact h.integrable_indicator (measurableSet_closedBall.inter measurableSet_closedBall)
    _ = |(ftBump D (mC D)).α (nodes (mC D)) j| *
          (ftBump D (mC D)).g (shearQ (s.A z) x / nodes (mC D) j) := by
        unfold nodeW
        rw [abs_mul, abs_of_nonneg hv, mul_assoc, inv_vol_mul_ftVolP]

/-- **`Σ_{k,i,σ} |χ_{k,i,σ}(z)| ≤ (4e)^{m̂}`** at every `z`. -/
theorem sum_norm_cellχsP_le (hϱ : 1 ≤ D.shape.ϱ) (d : SmoothInputP c) (z : D.shape.G₁) :
    ∑ i, ‖cellχsP d i z‖ ≤ (4 * Real.exp 1) ^ mhat D := by
  set H : Coord (n D) → ℝ := fun x ↦ shearJ (s.A z) * absProfile D (shearQ (s.A z) x) with hH
  have hp : ∀ p : PieceIdx c, ∑ σ : ↥(cellsP D γ), ‖cellχsP d ⟨p, σ⟩ z‖ ≤
      ∫ x in c.pc p, H x := by
    intro p
    unfold cellχsP
    simp only [Complex.norm_real, Real.norm_eq_abs]
    rw [Finset.sum_coe_sort (cellsP D γ) (fun σ ↦ |∫ x in c.pc p, smoothIntP d p σ z x|)]
    calc ∑ σ ∈ cellsP D γ, |∫ x in c.pc p, smoothIntP d p σ z x|
        ≤ ∑ σ ∈ cellsP D γ, ∫ x in c.pc p, |smoothIntP d p σ z x| :=
          Finset.sum_le_sum fun σ _ ↦ abs_integral_le_integral_abs
      _ = ∫ x in c.pc p, ∑ σ ∈ cellsP D γ, |smoothIntP d p σ z x| :=
          (integral_finsetSum _ fun σ _ ↦ (integrableOn_smoothIntP d p σ z).abs).symm
      _ ≤ ∫ x in c.pc p, H x :=
          setIntegral_mono_on (integrable_finsetSum _ fun σ _ ↦
            (integrableOn_smoothIntP d p σ z).abs)
            ((integrableOn_absProfile p.1 z).mono_set (c.pc_subset p))
            (c.measurableSet_piece p.1 p.2)
            fun x _ ↦ sum_abs_smoothIntP_le d p z x
  have hB := fun k : ClassIdx b ↦ measurableSet_chartBox (ϱ := n D) b.Z 1 k.1
  have hdisj := chartBox_disjoint (ϱ := n D) b.Z 1 (R1 D)
  have hoff : ∀ x, x ∉ ⋃ k : ClassIdx b, chartBox (ϱ := n D) b.Z 1 k.1 → H x = 0 := by
    intro x hx
    simp only [hH]
    rw [absProfile_eq_zero hϱ, mul_zero]
    by_contra h
    exact hx (mem_iUnion_chartBox (ϱ := n D) b.Z one_pos
      ((shearQ_le_of_cols s.col (s.A_col z) x).trans (not_lt.1 h)))
  have hUn : IntegrableOn H (⋃ k : ClassIdx b, chartBox (ϱ := n D) b.Z 1 k.1) :=
    integrableOn_finite_iUnion.2 fun k ↦ integrableOn_absProfile k z
  have hInt : Integrable H := hUn.integrable_of_forall_notMem_eq_zero hoff
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  calc ∑ k, ∑ i : c.J k, ∑ σ : ↥(cellsP D γ), ‖cellχsP d ⟨⟨k, i⟩, σ⟩ z‖
      ≤ ∑ k : ClassIdx b, ∑ i : c.J k, ∫ x in c.piece k i, H x :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ hp ⟨k, i⟩
    _ = ∑ k : ClassIdx b, ∫ x in chartBox (ϱ := n D) b.Z 1 k.1, H x :=
        Finset.sum_congr rfl fun k _ ↦ sum_integral_piece c k fun i ↦ hInt.integrableOn
    _ = ∫ x in ⋃ k : ClassIdx b, chartBox (ϱ := n D) b.Z 1 k.1, H x :=
        (integral_iUnion_fintype hB hdisj fun k ↦ hInt.integrableOn).symm
    _ = ∫ x, H x := setIntegral_eq_integral_of_forall_compl_eq_zero hoff
    _ = shearJ (s.A z) * ∫ x, absProfile D (shearQ (s.A z) x) := integral_const_mul _ _
    _ ≤ (4 * Real.exp 1) ^ mC D := integral_absProfile_le hϱ z
    _ = (4 * Real.exp 1) ^ mhat D := by
        show (4 * Real.exp 1) ^ Fintype.card (SLIdx (n D)) = _
        rw [card_SLIdx_eq]

/-! #### Measurability, support, count, and the class weights -/

lemma measurable_cellχsP (d : SmoothInputP c) (i : CellClassIdxP c) : Measurable (cellχsP d i) :=
  Complex.measurable_ofReal.comp
    ((measurable_smoothIntP d i.1 i.2).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (c.pc i.1))).measurable

/-- **Support of a smoothed piece class**: `χ_{k,i,σ}(z) ≠ 0` implies `|Λ⁻¹𝒜̂(z)| ≤ R₁` for some
`Λ ∈ B_{k,i}` and `S′_{k,i}(z) ∈ σ + (−1,1)^{ϱ²} + {|w| ≤ R_ω}`. -/
theorem supp_cellχsP (hϱ : 1 ≤ D.shape.ϱ) (d : SmoothInputP c) (i : CellClassIdxP c)
    (z : D.shape.G₁) (hz : cellχsP d i z ≠ 0) : z ∈ cellRegionSP c i := by
  obtain ⟨x, hx, hne⟩ : ∃ x ∈ c.pc i.1, smoothIntP d i.1 i.2 z x ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (by simp [cellχsP, setIntegral_eq_zero_of_forall_eq_zero h])
  obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, nodeW D j * ∫ r, nodeIntP d i.1 j i.2 z x r ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (by unfold smoothIntP; rw [Finset.sum_eq_zero h, mul_zero])
  obtain ⟨r, hr⟩ : ∃ r, nodeIntP d i.1 j i.2 z x r ≠ 0 := by
    by_contra h
    push Not at h
    exact hj (by rw [integral_eq_zero_of_ae (Filter.Eventually.of_forall h), mul_zero])
  unfold nodeIntP at hr
  have hb : r ∈ closedBall (0 : AhatE D) (bR D) := by
    by_contra h'; exact hr (by rw [Set.indicator_of_notMem h']; ring)
  have ha : r ∈ closedBall (d.X j z x) (aR D) := by
    by_contra h'; exact hr (by rw [Set.indicator_of_notMem h']; ring)
  have ht : theta (c.S i.1 z x + d.ω i.1 j z x r - ofInt (i.2 : CellIdx D → ℤ)) ≠ 0 :=
    fun h ↦ hr (by rw [h, mul_zero])
  have hq := shearQ_le_of_memP hϱ d hb ha
  exact ⟨x, hx, hq, -d.ω i.1 j z x r, (eNorm'_neg _).trans_le (d.ω_le i.1 j z hx hb ha),
    fun q ↦ by simpa using abs_lt_one_of_theta_ne_zero ht q⟩

lemma card_cellsP_le (hT : 1 ≤ T D γ) : ((cellsP D γ).card : ℝ) ≤ NsigBoundP D γ := by
  have h := (card_cellsIn_le (√(DhatP D γ)) (cellSetP D γ)).trans (volume_cellSetP_le D γ hT)
  have h0 : 0 ≤ NsigBoundP D γ := NsigBoundP_nonneg D γ hT
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rwa [ENNReal.toReal_natCast, ENNReal.toReal_ofReal h0] at this

/-- **The class count** `#{(k, i, σ)} ≤ boxBound·T^{2n}ρ^{900n²}·N_σ^P ≤ NclassBound` (no re-freeze:
`boxBound_mul_NsigBound_mul_le` with `X = T^{2n}ρ^{932n²}`). -/
lemma card_cellClassIdxP_le (c : CellInputP s) (hϱ : 1 ≤ D.shape.ϱ) :
    (Fintype.card (CellClassIdxP c) : ℝ) ≤ NclassBound D γ := by
  have hT := b.one_le_T
  have hρ := one_le_ρ D
  have e : (Fintype.card (CellClassIdxP c) : ℝ) =
      ∑ k : ClassIdx b, (Fintype.card (c.J k) : ℝ) * ((cellsP D γ).card : ℝ) := by
    rw [Fintype.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_sigma, smul_eq_mul,
      Fintype.card_coe]
    push_cast
    rw [Finset.sum_mul]
  rw [e]
  have hK : (Fintype.card (ClassIdx b) : ℝ) ≤ boxBound D := by
    have h := card_boxIdx_le (ϱ := n D) b.Z (linIndep_Z s) (two_le_n hϱ) one_pos (R1_nonneg D)
    rw [one_pow, mul_one] at h
    rw [Fintype.card_coe]
    exact h.trans (boxCount_le D hϱ)
  set Y : ℝ := T D γ ^ (2 * n D) * ρ D ^ (900 * n D ^ 2)
  have hY0 : 0 ≤ Y := by have : 0 ≤ T D γ := by linarith
                         positivity
  have hN := card_cellsP_le (D := D) (γ := γ) hT
  have hN0 : 0 ≤ ((cellsP D γ).card : ℝ) := Nat.cast_nonneg _
  have hNs0 := NsigBound_nonneg D γ hT
  have hb0 : 0 ≤ boxBound D := by unfold boxBound; positivity
  have hX : Y * ρ D ^ (32 * n D ^ 2) ≤ T D γ ^ (98 * n D) * ρ D ^ (956 * n D ^ 2) := by
    have h1 : T D γ ^ (2 * n D) ≤ T D γ ^ (98 * n D) := pow_le_pow_right₀ hT (by omega)
    have h2 : ρ D ^ (900 * n D ^ 2) * ρ D ^ (32 * n D ^ 2) ≤ ρ D ^ (956 * n D ^ 2) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hρ (by omega)
    calc Y * ρ D ^ (32 * n D ^ 2) = T D γ ^ (2 * n D) *
          (ρ D ^ (900 * n D ^ 2) * ρ D ^ (32 * n D ^ 2)) := by ring
      _ ≤ _ := mul_le_mul h1 h2 (by positivity) (by positivity)
  calc ∑ k : ClassIdx b, (Fintype.card (c.J k) : ℝ) * ((cellsP D γ).card : ℝ)
      ≤ ∑ _k : ClassIdx b, Y * NsigBoundP D γ :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul (c.card_J_le k) hN hN0 hY0
    _ = Fintype.card (ClassIdx b) * (Y * NsigBoundP D γ) := by simp
    _ ≤ boxBound D * (Y * (NsigBound D γ * ρ D ^ (32 * n D ^ 2))) :=
        mul_le_mul hK (mul_le_mul_of_nonneg_left (NsigBoundP_le D γ hT) hY0)
          (mul_nonneg hY0 (NsigBoundP_nonneg D γ hT)) hb0
    _ = boxBound D * NsigBound D γ * (Y * ρ D ^ (32 * n D ^ 2)) := by ring
    _ ≤ NclassBound D γ :=
        boxBound_mul_NsigBound_mul_le D hϱ γ hT (by positivity) hX

/-- **Headline: the smoothed (box, piece, σ) class weights** `ClassWeights D γ ρ′ ((4e)^{m̂})`
on the Λ-side Loewner pieces, with the per-piece chart `Q_{k,i} = P_{Λ_{k,i}}^{1/2}` and the
piece phase `ω = ω_{pieceWeight}`. -/
def classWeightsσsP (d : SmoothInputP c) (hϱ : 1 ≤ D.shape.ϱ) :
    ClassWeights D γ ρ' ((4 * Real.exp 1) ^ mhat D) where
  K := CellClassIdxP c
  χ := cellχsP d
  measurable_χ := measurable_cellχsP d
  bounded_χ i := ⟨(4 * Real.exp 1) ^ mhat D, fun z ↦
    (Finset.single_le_sum (f := fun i ↦ ‖cellχsP d i z‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ i)).trans (sum_norm_cellχsP_le hϱ d z)⟩
  sum_χ z hz hl := by
    rw [Fintype.sum_sigma, Fintype.sum_sigma]
    simp_rw [sum_pieces_cellχsP hϱ d _ z hz hl]
    exact (boxWeights_classχ s hϱ).1 z ⟨hz, hl⟩
  Λ_nonneg := by positivity
  abs_χ z := sum_norm_cellχsP_le hϱ d z
  label i := ((classLabel i.1.1).1, fun p q ↦ (i.2 : CellIdx D → ℤ) (p, q))
  region := cellRegionSP c
  supp i z hz := supp_cellχsP hϱ d i z hz
  card_le := card_cellClassIdxP_le c hϱ

/-- The piece class weights at a `strip34` datum. -/
def classWeightsσs34P (d : SmoothInputP c) (hD : D.profile = .strip34) :
    ClassWeights D γ ρ' ((4 * Real.exp 1) ^ mhat D) :=
  classWeightsσsP d (one_le_varrho D hD)

end New.Strip34.Cover
