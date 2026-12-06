module

public import Strip.New.Strip.Cover.TubePhi

set_option autoImplicit false

/-! # The `J`-term bounds `CA` and `CO`

* `norm_gramFA_le`, **`norm_JFA_le`**, `norm_gramFO_le`, **`norm_JFO_le`**: with entries `≤ M`,
  every term of the finite-rank expansion of `J(A + O)` has factors `≤ ∏_b ((1 + M)²)^{#{a<b}}`;
* **`entry_le_of_tdU`**: on the cut `‖u_θ(z)‖ ≤ U₀` of `tdC2`, the entries of `Λ⁻¹AK(z)` are
  `≤ √2·U₀` (`x_j ≤ 2`), so **`JFA_le_CAof`** gives the support-restricted `CA = CAof U₀`, `T`-free.
-/

@[expose] public section

noncomputable section
open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder MatrixOrder

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar New.ShearPartition

section Alg
variable {ϱ p : ℕ}

lemma norm_gramFA_le {m : Type} (A : Matrix m (Fin p) ℂ) {M : ℝ} (hM : ∀ i j, ‖A i j‖ ≤ M)
    (i j : m) (k : Fin p × Bool × Bool) : ‖gramFA A i j k‖ ≤ (1 + M) ^ 2 := by
  have h0 : 0 ≤ M := (norm_nonneg _).trans (hM i k.1)
  unfold gramFA
  rw [norm_mul, sq]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (by linarith)
  · split_ifs
    · exact (hM i k.1).trans (by linarith)
    · simp; linarith
  · split_ifs
    · rw [norm_star]; exact (hM j k.1).trans (by linarith)
    · simp; linarith

lemma norm_gramFO_le {m : Type} (O : Matrix m (Fin p) ℂ) {M : ℝ} (hM : ∀ i j, ‖O i j‖ ≤ M)
    (i j : m) (k : Fin p × Bool × Bool) : ‖gramFO O i j k‖ ≤ (1 + M) ^ 2 := by
  have h0 : 0 ≤ M := (norm_nonneg _).trans (hM i k.1)
  unfold gramFO
  rw [norm_mul, sq]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (by linarith)
  · split_ifs
    · simp; linarith
    · exact (hM i k.1).trans (by linarith)
  · split_ifs
    · simp; linarith
    · rw [norm_star]; exact (hM j k.1).trans (by linarith)

/-- The common bound `∏_b ((1 + M)²)^{#{a < b}}` of the `J`-term factors. -/
def jBound (ϱ : ℕ) (M : ℝ) : ℝ := ∏ b : Fin ϱ, ((1 + M) ^ 2) ^ Fintype.card {a : Fin ϱ // a < b}

/-- **`‖JFA A θ‖ ≤ ∏_b ((1 + M)²)^{#{a<b}}`** for entries `≤ M`. -/
theorem norm_JFA_le (A : Matrix (Fin ϱ) (Fin p) ℂ) {M : ℝ} (hM : ∀ i j, ‖A i j‖ ≤ M)
    (θ : JIdx ϱ p) : ‖JFA A θ‖ ≤ jBound ϱ M := by
  unfold JFA jBound
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (h0 := fun _ _ ↦ norm_nonneg _) (h1 := fun b _ ↦ ?_)
  rw [norm_mul, norm_prod]
  have hs : ‖(((Equiv.Perm.sign (θ b).1 : ℤ) : ℂ))‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (θ b).1) with h | h <;> simp [h]
  rw [hs, one_mul, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (h0 := fun _ _ ↦ norm_nonneg _) (h1 := fun i _ ↦ norm_gramFA_le A hM _ _ _)

/-- **`‖JFO O θ‖ ≤ ∏_b ((1 + M)²)^{#{a<b}}`** for entries `≤ M`. -/
theorem norm_JFO_le (O : Matrix (Fin ϱ) (Fin p) ℂ) {M : ℝ} (hM : ∀ i j, ‖O i j‖ ≤ M)
    (θ : JIdx ϱ p) : ‖JFO O θ‖ ≤ jBound ϱ M := by
  unfold JFO jBound
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (h0 := fun _ _ ↦ norm_nonneg _) (h1 := fun b _ ↦ ?_)
  rw [norm_prod, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (h0 := fun _ _ ↦ norm_nonneg _) (h1 := fun i _ ↦ norm_gramFO_le O hM _ _ _)

lemma norm_entry_le_sqrt_frobSq {m q : Type*} [Fintype m] [Fintype q] (C : Matrix m q ℂ)
    (i : m) (j : q) : ‖C i j‖ ≤ √(frobSq C) := by
  refine Real.le_sqrt_of_sq_le ?_
  unfold frobSq
  calc ‖C i j‖ ^ 2 ≤ ∑ j', ‖C i j'‖ ^ 2 :=
        Finset.single_le_sum (f := fun j' ↦ ‖C i j'‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', ‖C i' j'‖ ^ 2 :=
        Finset.single_le_sum (f := fun i' ↦ ∑ j', ‖C i' j'‖ ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

end Alg

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁} {ρ' : ℝ} {b : SliceBase D γ}
  {hρ : 1 ≤ ρ'} {hρρ : ρ' ≤ ρ D}

/-- On `‖u_θ(z)‖ ≤ U₀` the entries of `Λ⁻¹AK(z)` are `≤ √2·U₀`. -/
lemma entry_le_of_tdU (c : CellInputP (sliceShearK b hρ hρρ)) (θ : TubeΘ D) (z : D.shape.G₁)
    {U₀ : ℝ} (hu : ‖tdU c θ z‖ ≤ U₀) (i : Fin (n D)) (j : Fin (sliceCols D.shape)) :
    ‖((lam θ.1)⁻¹ * AK b z) i j‖ ≤ √2 * U₀ := by
  have hn := nodes_pos (D := D) θ.2.1
  have hn2 := nodes_le_two' (mC D) θ.2.1
  have hs : 0 < √(nodes (mC D) θ.2.1) := Real.sqrt_pos.2 hn
  have e : ‖tdU c θ z‖ = (√(nodes (mC D) θ.2.1))⁻¹ * √(frobSq ((lam θ.1)⁻¹ * AK b z)) := by
    show ‖(√(nodes (mC D) θ.2.1))⁻¹ • frobL D ((lam θ.1)⁻¹ * AK b z)‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs), ← norm_frobL_sq,
      Real.sqrt_sq (norm_nonneg _)]
  have hU : 0 ≤ U₀ := (norm_nonneg _).trans hu
  rw [e, inv_mul_le_iff₀ hs] at hu
  have h2 : √(nodes (mC D) θ.2.1) ≤ √2 := Real.sqrt_le_sqrt hn2
  calc ‖((lam θ.1)⁻¹ * AK b z) i j‖ ≤ √(frobSq ((lam θ.1)⁻¹ * AK b z)) :=
        norm_entry_le_sqrt_frobSq _ i j
    _ ≤ √(nodes (mC D) θ.2.1) * U₀ := hu
    _ ≤ √2 * U₀ := mul_le_mul_of_nonneg_right h2 hU

variable (D) in
/-- **The support-restricted `CA`** (`T`-free). -/
def CAof (U₀ : ℝ) : ℝ := jBound (n D) (√2 * U₀)

theorem JFA_le_CAof (c : CellInputP (sliceShearK b hρ hρρ)) (θ : TubeΘ D) (z : D.shape.G₁)
    {U₀ : ℝ} (hu : ‖tdU c θ z‖ ≤ U₀) : ‖JFA ((lam θ.1)⁻¹ * AK b z) θ.2.2‖ ≤ CAof D U₀ :=
  norm_JFA_le _ (entry_le_of_tdU c θ z hu) _

/-! ### `CO` and the node offset `v`: Frobenius bounds on a box -/

section Frob
open scoped Matrix.Norms.Frobenius

lemma frob_le_of_frobSq_le {m l : Type*} [Fintype m] [Fintype l] {M : Matrix m l ℂ} {R : ℝ}
    (hR : 0 ≤ R) (h : frobSq M ≤ R ^ 2) : ‖M‖ ≤ R := by
  rw [frobSq_eq_norm_sq] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero).1 h

lemma frobSq_of_mul_conjTranspose_eq_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    (H : Matrix κ κ ℂ) (h : H * Hᴴ = 1) : frobSq H = Fintype.card κ := by
  unfold frobSq
  have hr : ∀ i, ∑ j, ‖H i j‖ ^ 2 = 1 := fun i ↦ by
    have e := congrArg (fun M : Matrix κ κ ℂ ↦ (M i i).re) h
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.re_sum, Complex.one_re] at e
    rw [← e]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp [hr]

lemma frob_le_of_unitary {κ : Type*} [Fintype κ] [DecidableEq κ] (H : Matrix κ κ ℂ)
    (h : H * Hᴴ = 1) : ‖H‖ ≤ √(Fintype.card κ) :=
  frob_le_of_frobSq_le (Real.sqrt_nonneg _)
    (by rw [frobSq_of_mul_conjTranspose_eq_one H h, Real.sq_sqrt (Nat.cast_nonneg _)])

lemma frobSq_colK (M : Matrix (Fin (n D)) D.shape.κ ℂ) : frobSq (colK D M) = frobSq M := by
  unfold frobSq
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  show ∑ j, ‖(fromCols M (0 : Matrix (Fin (n D)) (Fin (n D)) ℂ)) i
    ((Fintype.equivFin _).symm j)‖ ^ 2 = _
  rw [Equiv.sum_comp (Fintype.equivFin _).symm
    (fun s ↦ ‖(fromCols M (0 : Matrix (Fin (n D)) (Fin (n D)) ℂ)) i s‖ ^ 2),
    Fintype.sum_sum_type]
  simp

lemma mul_colK (L : Matrix (Fin (n D)) (Fin (n D)) ℂ) (M : Matrix (Fin (n D)) D.shape.κ ℂ) :
    L * colK D M = colK D (L * M) := by
  ext i j
  simp only [colK, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Matrix.submatrix_apply, id]
  generalize (Fintype.equivFin (D.shape.κ ⊕ Fin (n D))).symm j = s
  rcases s with k | k <;> simp [Matrix.mul_apply]

lemma offK_eq_colK (b : SliceBase D γ) (f : D.shape.G₁) : offK b f = colK D (offHat b f) := rfl

lemma frob_CEk_le (b : SliceBase D γ) {x : Coord (n D)} {R : ℝ} (hR : 0 ≤ R)
    (hq : shearQ b.Z x ≤ R ^ 2) : ‖CEk b x‖ ≤ R :=
  frob_le_of_frobSq_le hR ((frobSq_CEk_le b x).trans hq)

lemma frob_Kk_le (b : SliceBase D γ) {x : Coord (n D)} {R : ℝ} (hR : 0 ≤ R)
    (hq : shearQ b.Z x ≤ R ^ 2) : ‖Kk b x‖ ≤ R := by
  refine frob_le_of_frobSq_le hR ((frobSq_Kk_le b x).trans ?_)
  rw [realFrameGram_gramSection b.hZ]; exact hq

/-- The common box bound `W = √κ·(Y₀ + 2R)` of `|Λ⁻¹·offHat|_F` and of `|v_j|`, additive in
`Y₀ ≥ |C_E·Y|_F` and the box radius `R ≥ |K|_F`. -/
def wBound (D : Data P) (R Y₀ : ℝ) : ℝ := √(Fintype.card D.shape.κ) * (Y₀ + 2 * R)

theorem frob_lam_offHat_le (b : SliceBase D γ) {x : Coord (n D)} {R Y₀ : ℝ} (hR : 0 ≤ R)
    (hq : shearQ b.Z x ≤ R ^ 2) {f : D.shape.G₁} (hf : f ∈ besselFixer)
    (hY : ‖CEk b x * fcY f‖ ≤ Y₀) :
    ‖(lam x)⁻¹ * offHat b f‖ ≤ wBound D R Y₀ := by
  obtain ⟨hHH, -, -, -, -⟩ := fixerCols_spec hf
  have e : (lam x)⁻¹ * offHat b f = Kk b x * ((fcH f)ᴴ - 1) - CEk b x * fcY f * (fcH f)ᴴ := by
    unfold offHat Kk CEk
    simp only [Matrix.mul_sub, Matrix.mul_assoc]
  have hK := frob_Kk_le b hR hq
  have hH : ‖(fcH f)ᴴ‖ ≤ √(Fintype.card D.shape.κ) := by
    rw [Matrix.frobenius_norm_conjTranspose]; exact frob_le_of_unitary _ hHH
  have h1 : ‖(1 : Matrix D.shape.κ D.shape.κ ℂ)‖ ≤ √(Fintype.card D.shape.κ) :=
    frob_le_of_unitary _ (by simp)
  have hs := Real.sqrt_nonneg (Fintype.card D.shape.κ : ℝ)
  have hY0 : 0 ≤ Y₀ := (norm_nonneg _).trans hY
  rw [e, wBound]
  calc ‖Kk b x * ((fcH f)ᴴ - 1) - CEk b x * fcY f * (fcH f)ᴴ‖
      ≤ ‖Kk b x * ((fcH f)ᴴ - 1)‖ + ‖CEk b x * fcY f * (fcH f)ᴴ‖ := norm_sub_le _ _
    _ ≤ ‖Kk b x‖ * (‖(fcH f)ᴴ‖ + ‖(1 : Matrix D.shape.κ D.shape.κ ℂ)‖) +
        ‖CEk b x * fcY f‖ * ‖(fcH f)ᴴ‖ := by
      gcongr
      · exact (Matrix.frobenius_norm_mul _ _).trans
          (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _))
      · exact Matrix.frobenius_norm_mul _ _
    _ ≤ R * (√(Fintype.card D.shape.κ) + √(Fintype.card D.shape.κ)) +
        Y₀ * √(Fintype.card D.shape.κ) := by gcongr
    _ = √(Fintype.card D.shape.κ) * (Y₀ + 2 * R) := by ring

/-- Entries of `Λ⁻¹·offK` are bounded by `W`. -/
theorem entry_lam_offK_le (b : SliceBase D γ) {x : Coord (n D)} {R Y₀ : ℝ} (hR : 0 ≤ R)
    (hq : shearQ b.Z x ≤ R ^ 2) {f : D.shape.G₁} (hf : f ∈ besselFixer)
    (hY : ‖CEk b x * fcY f‖ ≤ Y₀) (i : Fin (n D)) (j : Fin (sliceCols D.shape)) :
    ‖((lam x)⁻¹ * offK b f) i j‖ ≤ wBound D R Y₀ := by
  refine (norm_entry_le_sqrt_frobSq _ i j).trans ?_
  rw [offK_eq_colK, mul_colK, frobSq_colK, frobSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  exact frob_lam_offHat_le b hR hq hf hY

end Frob

/-! ### Assembly: every field of `TubeCostInput` except `cost_le` -/

section Assembly
open scoped Matrix.Norms.Frobenius
variable {v : NumberField.InfinitePlace D.E} {Ω : Set D.shape.G₁}

variable (D) in
/-- The box radius `R₁ + n` (`shearQ_le_box`). -/
def Rbox : ℝ := R1 D + n D

lemma Rbox_nonneg : 0 ≤ Rbox D := by unfold Rbox; have := R1_nonneg D; positivity

lemma shearQ_le_Rbox (c : CellInputP (sliceShearK b hρ hρρ)) (p : PieceIdx c) {x : Coord (n D)}
    (hx : x ∈ c.pc p) : shearQ b.Z x ≤ Rbox D ^ 2 :=
  shearQ_le_box b p.1 (c.pc_subset p hx)

variable (D) in
/-- The node cut radius `U₀ = W(R₁ + n, Y₀) + a + b`. -/
def U0K (Y₀ : ℝ) : ℝ := wBound D (Rbox D) Y₀ + aR D + bR D

lemma nodeFix_mem (L : SepLift D v γ Ω) (x : D.shape.FixerFactors) :
    nodeFix b (L.t x) ∈ besselFixer :=
  (k₀_mul_fixer b (L.t_mem x) 1).1

/-- The base hypothesis on `|C_E(Λ)·Y_x|` (from `baseQ_le` and the piece fineness). -/
def CYBound (c : CellInputP (sliceShearK b hρ hρρ)) (p : PieceIdx c) (L : SepLift D v γ Ω)
    (Y₀ : ℝ) : Prop :=
  ∀ x ∈ L.𝔅, ∀ Λ ∈ c.pc p, ‖CEk b Λ * fcY (nodeFix b (L.t x))‖ ≤ Y₀

lemma norm_entry_le_frob {m l : Type*} [Fintype m] [Fintype l] (M : Matrix m l ℂ) (i : m)
    (j : l) : ‖M i j‖ ≤ ‖M‖ := by
  refine (norm_entry_le_sqrt_frobSq M i j).trans ?_
  rw [frobSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

lemma JFA_bdd_box (c : CellInputP (sliceShearK b hρ hρρ)) (p : PieceIdx c) (z : D.shape.G₁)
    (θJ : JIdx (n D) (sliceCols D.shape)) : ∃ K : ℝ, ∀ Λ ∈ c.pc p,
      ‖JFA ((lam Λ)⁻¹ * AK b z) θJ‖ ≤ K := by
  refine ⟨jBound (n D) (Rbox D * ‖b.Z⁻¹ * AK b z‖), fun Λ hΛ ↦ norm_JFA_le _ (fun i j ↦ ?_) θJ⟩
  have hZ : IsUnit b.Z.det := isUnit_iff_ne_zero.2 (det_ne_zero_of_mem_openCell b.hZ)
  have e : (lam Λ)⁻¹ * AK b z = ((lam Λ)⁻¹ * b.Z) * (b.Z⁻¹ * AK b z) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc b.Z, Matrix.mul_nonsing_inv _ hZ, Matrix.one_mul]
  refine (norm_entry_le_frob _ i j).trans ?_
  rw [e]
  refine (Matrix.frobenius_norm_mul _ _).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact frob_le_of_frobSq_le Rbox_nonneg (shearQ_le_Rbox c p hΛ)

end Assembly

end New.Strip34.Cover
