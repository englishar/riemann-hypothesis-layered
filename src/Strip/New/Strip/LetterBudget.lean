module

public import Strip.New.Strip.ReorderedCover

set_option autoImplicit false

/-!
# The letter budget (LB) (stage 1 of the 3/4 port)

The pieces:
* the envelopes in an eigenbasis: `Γ*ᴴΓ* ≤ Q` gives `Σ_a |(Γ* U)_{a i}|² ≤ (Uᴴ Q U)_{ii}`, and the
  rows of `y` are the columns of `y⁻¹` through `J₁` (`isotropicColsᴴ y = (y⁻¹ D)ᴴ J₁`);
* the entries of the column letter `colLie` (support `(e, z)`, `(z, e*)`, `(e, e*)`);
* the final product: per-coordinate bounds `1 + N S_d ≤ C w_d` with `∏_d w_d = det(1 + Q)^{2ϱ}`
  give `∏_d (2/ε_d)(1 + N S_d) ≤ (∏_d 2/ε_d) C^{#d} det(1 + Q)^{2ϱ}`.
-/

@[expose] public section

noncomputable section

open Matrix Norms.L2Operator Fintype Function

open scoped ComplexOrder MatrixOrder

namespace New.RealPlace

variable {𝔰 : Shape}

local notation "𝕄" => Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ

/-! ## Envelopes in an eigenbasis -/

/-! ## Rows of `y` through `J₁` -/

/-! ## Entries of the column letter -/

/-! ## The final product over the coordinates -/

section Product

variable {D ι : Type} [Fintype D] [Fintype ι] [DecidableEq ι]

/-- **The split product**: uniform rows `f_d ≤ C w_d` off a set `p` of coordinates and a separate
weight `f_d ≤ K` on it (where `w_d = 1`) give `∏ f ≤ C^{#¬p} K^{#p} ∏ w`. -/
lemma prod_le_split {f w : D → ℝ} {C K : ℝ} (p : D → Prop) [DecidablePred p]
    (hf : ∀ d, 0 ≤ f d) (hw1 : ∀ d, p d → w d = 1) (h : ∀ d, ¬ p d → f d ≤ C * w d)
    (hK : ∀ d, p d → f d ≤ K) :
    ∏ d, f d ≤ C ^ card {d // ¬ p d} * K ^ card {d // p d} * ∏ d, w d := by
  calc ∏ d, f d ≤ ∏ d, (if p d then K else C * w d) :=
        Finset.prod_le_prod₀ (fun d _ ↦ hf d) fun d _ ↦ by
          by_cases hd : p d
          · simpa [hd] using hK d hd
          · simpa [hd] using h d hd
    _ = C ^ card {d // ¬ p d} * K ^ card {d // p d} * ∏ d, w d := by
        rw [Finset.prod_ite, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
          ← Finset.prod_filter_mul_prod_filter_not Finset.univ p (f := w),
          Finset.prod_congr rfl (fun d hd ↦ hw1 d (Finset.mem_filter.1 hd).2), Finset.prod_const_one,
          one_mul, Fintype.card_subtype, Fintype.card_subtype]
        ring

/-- The eigen-weight of a coordinate: `1 + λ_i` if the coordinate carries the eigen-index `i`
(an `α`-coordinate `(j, i)`), `1` otherwise (a `β`-coordinate). -/
def eigenWeight (lam : ι → ℝ) (idx : D → Option ι) (d : D) : ℝ :=
  (idx d).elim 1 fun i ↦ 1 + lam i

/-- If every eigen-index is carried by exactly `k` coordinates (`k = 2ϱ`: the `ϱ` rows
`j` of the `α`-block, two real coordinates each), `∏_d w_d = ∏_i (1 + λ_i)^k`. -/
lemma prod_eigenWeight (lam : ι → ℝ) (idx : D → Option ι) {k : ℕ}
    (hk : ∀ i, card {d // idx d = some i} = k) :
    ∏ d, eigenWeight lam idx d = ∏ i, (1 + lam i) ^ k := by
  have h := Fintype.prod_fiberwise' idx (fun o : Option ι ↦ o.elim (1 : ℝ) fun i ↦ 1 + lam i)
  simp only [Finset.prod_const, Finset.card_univ] at h
  rw [show (fun d ↦ eigenWeight lam idx d) = fun d ↦ (idx d).elim (1 : ℝ) fun i ↦ 1 + lam i
    from rfl, ← h, Fintype.prod_option]
  simp [hk]

/-- `det(1 + Q) = ∏_i (1 + λ_i)` for a unitary eigenbasis `U`. -/
lemma det_one_add_eq_prod_eigen {Q U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1)
    {lam : ι → ℝ} (hD : Uᴴ * Q * U = diagonal fun i ↦ (lam i : ℂ)) :
    (1 + Q).det = ∏ i, ((1 + lam i : ℝ) : ℂ) := by
  have h1 : (Uᴴ * (1 + Q) * U).det = (1 + Q).det := by
    have h := congrArg det hU
    rw [det_mul, det_one] at h
    rw [det_mul, det_mul]
    linear_combination (1 + Q).det * h
  have h2 : Uᴴ * (1 + Q) * U = diagonal fun i ↦ ((1 + lam i : ℝ) : ℂ) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU, hD]
    ext i j; by_cases hij : i = j <;> simp [hij, diagonal]
  rw [← h1, h2, det_diagonal]

lemma det_one_add_re_eq_prod_eigen {Q U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1)
    {lam : ι → ℝ} (hD : Uᴴ * Q * U = diagonal fun i ↦ (lam i : ℂ)) :
    (1 + Q).det.re = ∏ i, (1 + lam i) := by
  rw [det_one_add_eq_prod_eigen hU hU' hD, ← Complex.ofReal_prod, Complex.ofReal_re]

end Product

section LiftConst

open ENNReal

/-- **(LB) with eigen-weights and a separate weight on a set `p` of coordinates** (the last row,
`𝔎_⊥`): uniform rows `1 + N S_d ≤ C w_d` off `p`,
`1 + N S_d ≤ K` on `p` (which carry no eigen-index) give
`liftConst ≤ 𝔳 (∏_d 2/ε_d) C^{#¬p} K^{#p} det(1 + Q)^k 𝔇`. -/
theorem liftConst_le_det_split {𝔳 : ℝ≥0∞} {ε : 𝔰.FrameCoord → ℝ} (hε : ∀ d, 0 < ε d)
    {R : 𝔰.ConvolutionDerivIndex → ℝ} {𝔵 : 𝔰.FrameCoord → 𝔰.BesselIndex → 𝔰.BesselIndex → ℝ}
    {B : 𝔰.EntryIndex → ℝ} {𝔇 : ℝ≥0∞} {C K : ℝ}
    {Q U : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ} (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1)
    {lam : Fin 𝔰.ϱ → ℝ} (hD : Uᴴ * Q * U = diagonal fun i ↦ (lam i : ℂ))
    {idx : 𝔰.FrameCoord → Option (Fin 𝔰.ϱ)} {k : ℕ}
    (hk : ∀ i, card {d // idx d = some i} = k) (p : 𝔰.FrameCoord → Prop) [DecidablePred p]
    (hp : ∀ d, p d → idx d = none)
    (h : ∀ d, ¬ p d → 1 + card 𝔰.ConvolutionDerivIndex *
      ∑ l : 𝔰.ConvolutionDerivIndex, (R l ^ 2 * 𝔵 d l.2.2 l.2.1) ^ 2 * B l.1 ^ 2 ≤
        C * eigenWeight lam idx d)
    (hK : ∀ d, p d → 1 + card 𝔰.ConvolutionDerivIndex *
      ∑ l : 𝔰.ConvolutionDerivIndex, (R l ^ 2 * 𝔵 d l.2.2 l.2.1) ^ 2 * B l.1 ^ 2 ≤ K) :
    BesselSystem.liftConst 𝔳 ε R 𝔵 B 𝔇 ≤
      𝔳 * ENNReal.ofReal ((∏ d, 2 / ε d) *
        (C ^ card {d // ¬ p d} * K ^ card {d // p d} * (1 + Q).det.re ^ k)) * 𝔇 := by
  unfold BesselSystem.liftConst
  gcongr
  rw [Finset.prod_mul_distrib]
  have hS : ∀ d, 0 ≤ 1 + card 𝔰.ConvolutionDerivIndex *
      ∑ l : 𝔰.ConvolutionDerivIndex, (R l ^ 2 * 𝔵 d l.2.2 l.2.1) ^ 2 * B l.1 ^ 2 := fun d ↦ by
    have : 0 ≤ ∑ l : 𝔰.ConvolutionDerivIndex, (R l ^ 2 * 𝔵 d l.2.2 l.2.1) ^ 2 * B l.1 ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    positivity
  have hw1 : ∀ d, p d → eigenWeight lam idx d = 1 := fun d hd ↦ by
    simp [eigenWeight, hp d hd]
  have := prod_le_split p hS hw1 h hK
  rw [prod_eigenWeight lam idx hk, Finset.prod_pow,
    ← det_one_add_re_eq_prod_eigen hU hU' hD] at this
  exact mul_le_mul_of_nonneg_left this
    (Finset.prod_nonneg fun d _ ↦ (div_pos two_pos (hε d)).le)

end LiftConst

/-! ## Class-tube base volumes (Lemmas T1, T2, Cor T1′/T2′, Approach B) -/

section ClassTube

/-- The constant `2^{ϱ+1}` of (N1). -/
abbrev negVolConst (𝔰 : Shape) : ℝ := 2 ^ card (Fin 𝔰.ϱ ⊕ Unit)

/-- The per-factor Levi-ball bound of `negVol_levi_le`. -/
def leviBallBound (𝔰 : Shape) (Q : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) (R : ℝ) : ℝ :=
  (1 + 2 * ((𝔰.ϱ : ℝ) + 1) ^ 2) ^ (𝔰.ϱ + 1) *
    (((2 + R ^ 2) * (1 + (3 / 2 * R ^ 2) ^ 2)) ^ 𝔰.ϱ * (1 + Qᴴ * Q).det.re ^ 3)

/-- `u` lies in the Levi ball of `Q` with radius `R`: `u = n(QỸ, QS̃Qᴴ)⁻¹`, `‖Ỹ‖ ≤ R`, `‖S̃‖ ≤ R²`. -/
def InLeviBall (Q : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) (R : ℝ) (u : 𝔰.G₁) : Prop :=
  ∃ (q : 𝔰.UnipotentParams) (Yt : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ) (St : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ),
    u = (unipotentOf q)⁻¹ ∧ q.1 = Q * Yt ∧ skewOfReal q.2 = Q * St * Qᴴ ∧ ‖Yt‖ ≤ R ∧
      ‖St‖ ≤ R ^ 2

lemma negVol_le_of_inLeviBall {Q : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ} {R : ℝ} (hR : 0 ≤ R)
    {u : 𝔰.G₁} (hu : InLeviBall Q R u) : negVol u ≤ leviBallBound 𝔰 Q R := by
  obtain ⟨q, Yt, St, rfl, h1, h2, hY, hS⟩ := hu
  exact negVol_levi_le q h1 h2 hR hY hS

lemma leviBallBound_nonneg (Q : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) (R : ℝ) :
    0 ≤ leviBallBound 𝔰 Q R := by
  have hz : (0 : ℂ) ≤ (1 + Qᴴ * Q).det :=
    (PosSemidef.one.add (posSemidef_conjTranspose_mul_self _)).det_nonneg
  have := (Complex.le_def.1 hz).1
  unfold leviBallBound
  have : 0 ≤ (1 + Qᴴ * Q).det.re := by simpa using this
  positivity

end ClassTube

/-! ## Letter data with the explicit constant

The per-coordinate bound `1 + N S_d ≤ C (1 + λ_{i(d)})` is no longer a field with a free `C`: it is
the theorem `LetterData.rows` with the explicit constant `letterConst 𝔰 ρ B_max`, derived from
* upper bounds on the radii in product form `R_l² ≤ 𝔶⁻(a, d′) 𝔶⁺(c, b)`, each factor at most `R_A`
  and at most the envelope (`colEnvSq`, `rowEnvSq`: `ϱρ²` on `e`-columns, `ρ²` on `z`, `λ_i`
  on the eigen-columns `e*_i`, `R_A²` on the `x`-columns, rows by the `J`-swap);
* the split upper bound `|𝔵_d(d′, c)| ≤ η_d + ξ_d(d′, c)` of the letter envelope: the non-letter
  part `η_d` (`‖h‖² P⁴³ ‖∂_d Y⊥‖`) small against `R_A²` (`N (η_d R_A²)² ≤ 1`, from
  `‖η_d‖ ≤ (r² R_A⁴ R_Ω²)⁻¹`), and the letter part `ξ_d` with the weighted
  budget `Σ_{d′,c} ξ_d² env(d′) env(c) ≤ 4 n⁴ ρ⁴ (1 + λ_{i(d)})` (α- and β-coordinates);
* the product form `|B_{ab}| ≤ B⁻_a B⁺_b` with `B⁻ ≡ 1`, `B⁺ ≡ B_max := max |B|`, which every
  `B` has, so `κ` need not supply it.

**The last row is charged separately** (`𝔎_⊥^{2n}`, L3b). On the `2n`
last-row coordinates `d = (·, top, c)` (`lastRow d`) one has `∂_d Y⊥ = Z F(e_d) (1 + T)⁻¹`, of norm
`≈ 1/P`: it does not shrink, and the letter `ξ_d` vanishes there. So the uniform rows (and the
`η`/`ξ` fields) are only asked off the last row; on it the envelope has the plain bound
`|𝔵_d| ≤ 𝔵_⊥` (the section-derivative bound `‖h‖² P⁴³ ‖Z‖ ‖M⁻¹‖`, `x_last`), giving the explicit
last-row weight `𝔎_⊥ = perpConst R_A B_max 𝔵_⊥ = 1 + N² B_max² (R_A² 𝔵_⊥)²` (`LetterData.rows_last`).
(LB) is then `liftConst ≤ 𝔳 (∏ 2/ε) C^{#d − 2n} 𝔎_⊥^{2n} det(1 + Q)^k 𝔇`.
-/

section LetterData

open ENNReal

/-- The largest letter constant `B_max = max_{(a,b)} |B_{ab}|`. -/
def entryMax (B : 𝔰.EntryIndex → ℝ) : ℝ :=
  Finset.univ.sup' ⟨(𝔰.z, 𝔰.z), Finset.mem_univ _⟩ fun l ↦ |B l|

lemma abs_le_entryMax (B : 𝔰.EntryIndex → ℝ) (l : 𝔰.EntryIndex) : |B l| ≤ entryMax B :=
  Finset.le_sup' (fun l ↦ |B l|) (Finset.mem_univ l)

lemma sq_le_entryMax_sq (B : 𝔰.EntryIndex → ℝ) (l : 𝔰.EntryIndex) :
    B l ^ 2 ≤ entryMax B ^ 2 := by
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_entryMax B l) 2

/-- **The column envelope** of `y⁻¹` in the eigenframe : `|(ỹ⁻¹)_{a,e_j}|² ≤ ϱρ²`,
`|(ỹ⁻¹)_{a,z}|² ≤ ρ²`, `|(ỹ⁻¹)_{a,e*_i}|² ≤ λ_i`; the `x`-columns only have `‖y‖ ≤ R_A`. -/
def colEnvSq (ρ RA : ℝ) (lam : Fin 𝔰.ϱ → ℝ) : 𝔰.BesselIndex → ℝ
  | Sum.inl _ => 𝔰.ϱ * ρ ^ 2
  | Sum.inr (Sum.inl (Sum.inl _)) => RA ^ 2
  | Sum.inr (Sum.inl (Sum.inr _)) => ρ ^ 2
  | Sum.inr (Sum.inr i) => lam i

/-- **The row envelope** of `y` (rows of `y` are columns of `y⁻¹` through `J₁`, `e ↔ e*`):
`|ỹ_{e_i,b}|² ≤ λ_i`, `|ỹ_{z,b}|² ≤ ρ²`, `|ỹ_{e*_j,b}|² ≤ ϱρ²`. -/
def rowEnvSq (ρ RA : ℝ) (lam : Fin 𝔰.ϱ → ℝ) : 𝔰.BesselIndex → ℝ
  | Sum.inl i => lam i
  | Sum.inr (Sum.inl (Sum.inl _)) => RA ^ 2
  | Sum.inr (Sum.inl (Sum.inr _)) => ρ ^ 2
  | Sum.inr (Sum.inr _) => 𝔰.ϱ * ρ ^ 2

lemma colEnvSq_nonneg {ρ RA : ℝ} {lam : Fin 𝔰.ϱ → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (u : 𝔰.BesselIndex) : 0 ≤ colEnvSq ρ RA lam u := by
  rcases u with _ | ((_ | _) | i)
  · exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  · exact sq_nonneg _
  · exact sq_nonneg _
  · exact hlam i

lemma rowEnvSq_nonneg {ρ RA : ℝ} {lam : Fin 𝔰.ϱ → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (u : 𝔰.BesselIndex) : 0 ≤ rowEnvSq ρ RA lam u := by
  rcases u with i | ((_ | _) | _)
  · exact hlam i
  · exact sq_nonneg _
  · exact sq_nonneg _
  · exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

variable (𝔰) in
/-- The letter budget per coordinate, `4 n⁴ ρ⁴` (`≤ 3ϱ²ρ²(1+λ_i)` on α-coordinates,
`≤ n⁴ρ⁴` on β-coordinates). -/
def letterBudgetConst (ρ : ℝ) : ℝ := 4 * (𝔰.n : ℝ) ^ 4 * ρ ^ 4

variable (𝔰) in
/-- **The explicit letter constant** `C = 1 + 2 N B_max² (1 + r² · 4 n⁴ ρ⁴)`
(`N = #ConvolutionDerivIndex = r⁴`; so `C ≈ 8 r⁶ n⁴ ρ⁴ B_max²`, the `6 r⁶ n⁴ ρ⁴ B_max²` of
up to the factor `4/3` and the `+1`). -/
def letterConst (ρ Bmax : ℝ) : ℝ :=
  1 + 2 * (card 𝔰.ConvolutionDerivIndex : ℝ) * Bmax ^ 2 *
    (1 + (𝔰.r : ℝ) ^ 2 * letterBudgetConst 𝔰 ρ)

variable (𝔰) in
/-- The **last-row coordinates** `(·, top, c)` of the frame chart (`2n` of them,
`card_lastRow`): there `∂_d Y⊥` does not shrink and the letter vanishes. -/
abbrev lastRow (d : 𝔰.FrameCoord) : Prop := d.2.1 = Fin.last 𝔰.ϱ

lemma card_lastRow : card {d : 𝔰.FrameCoord // lastRow 𝔰 d} = 2 * (𝔰.ϱ + 1) := by
  rw [Fintype.card_congr (β := Fin 2 × Fin (𝔰.ϱ + 1))
    { toFun := fun d ↦ (d.1.1, d.1.2.2)
      invFun := fun q ↦ ⟨(q.1, Fin.last 𝔰.ϱ, q.2), rfl⟩
      left_inv := by rintro ⟨⟨t, j, c⟩, h⟩; simp only [lastRow] at h; subst h; rfl
      right_inv := fun _ ↦ rfl }]
  simp

variable (𝔰) in
/-- **The explicit last-row weight** `𝔎_⊥ = 1 + N² B_max² (R_A² 𝔵_⊥)²` for the last-row envelope
bound `𝔵_⊥` (`𝔎_⊥ ≲ P_c^{129}` with `𝔵_⊥ = ‖h‖² P⁴³ ‖Z‖ ‖M⁻¹‖`). -/
def perpConst (RA Bmax XP : ℝ) : ℝ :=
  1 + (card 𝔰.ConvolutionDerivIndex : ℝ) ^ 2 * Bmax ^ 2 * (RA ^ 2 * XP) ^ 2

/-- **The letter data of a cell** for radii `R`, envelope `𝔵`,
frame radius `ρ` and weight-domain bound `R_A`: a sub-piece matrix `Q` with a unitary eigenbasis,
an eigen-index per coordinate carried by `k` coordinates each, and the upper bounds on `R` and `𝔵`
described in the section header. There is no free constant: the letter rows are the theorem
`LetterData.rows`. -/
structure LetterData (ρ RA : ℝ) (R : 𝔰.ConvolutionDerivIndex → ℝ)
    (𝔵 : 𝔰.FrameCoord → 𝔰.BesselIndex → 𝔰.BesselIndex → ℝ) where
  Q : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ
  U : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ
  lam : Fin 𝔰.ϱ → ℝ
  idx : 𝔰.FrameCoord → Option (Fin 𝔰.ϱ)
  k : ℕ
  unitary : Uᴴ * U = 1
  unitary' : U * Uᴴ = 1
  eigen : Uᴴ * Q * U = Matrix.diagonal fun i ↦ (lam i : ℂ)
  card_fiber : ∀ i, card {d // idx d = some i} = k
  /-- The last-row coordinates carry no eigen-index. -/
  idx_last : ∀ d, lastRow 𝔰 d → idx d = none
  lam_nonneg : ∀ i, 0 ≤ lam i
  /-- The radii in product form. -/
  ym : 𝔰.BesselIndex → 𝔰.BesselIndex → ℝ
  yp : 𝔰.BesselIndex → 𝔰.BesselIndex → ℝ
  ym_nonneg : ∀ a d', 0 ≤ ym a d'
  yp_nonneg : ∀ c b, 0 ≤ yp c b
  R_sq_le : ∀ l : 𝔰.ConvolutionDerivIndex, R l ^ 2 ≤ ym l.1.1 l.2.2 * yp l.2.1 l.1.2
  ym_le : ∀ a d', ym a d' ≤ RA
  yp_le : ∀ c b, yp c b ≤ RA
  ym_sq_le : ∀ a d', ym a d' ^ 2 ≤ colEnvSq ρ RA lam d'
  yp_sq_le : ∀ c b, yp c b ^ 2 ≤ rowEnvSq ρ RA lam c
  /-- The split envelope: non-letter part `η` and letter part `ξ`. -/
  xη : 𝔰.FrameCoord → ℝ
  xξ : 𝔰.FrameCoord → 𝔰.BesselIndex → 𝔰.BesselIndex → ℝ
  xη_nonneg : ∀ d, 0 ≤ xη d
  xξ_nonneg : ∀ d d' c, 0 ≤ xξ d d' c
  abs_𝔵_le : ∀ d d' c, |𝔵 d d' c| ≤ xη d + xξ d d' c
  xη_small : ∀ d, ¬ lastRow 𝔰 d → (card 𝔰.ConvolutionDerivIndex : ℝ) * (xη d * RA ^ 2) ^ 2 ≤ 1
  xξ_budget : ∀ d, ¬ lastRow 𝔰 d →
    ∑ d', ∑ c, xξ d d' c ^ 2 * colEnvSq ρ RA lam d' * rowEnvSq ρ RA lam c ≤
      letterBudgetConst 𝔰 ρ * eigenWeight lam idx d
  /-- **The last row**: the envelope bound `𝔵_⊥` (L3b section derivative), charged as `𝔎_⊥`. -/
  XP : ℝ
  x_last : ∀ d, lastRow 𝔰 d → ∀ d' c, |𝔵 d d' c| ≤ XP

namespace LetterData

variable {ρ RA : ℝ} {R : 𝔰.ConvolutionDerivIndex → ℝ}
  {𝔵 : 𝔰.FrameCoord → 𝔰.BesselIndex → 𝔰.BesselIndex → ℝ} (L : LetterData ρ RA R 𝔵)

lemma one_le_eigenWeight (d : 𝔰.FrameCoord) : 1 ≤ eigenWeight L.lam L.idx d := by
  unfold eigenWeight
  rcases L.idx d with _ | i
  · exact le_rfl
  · simpa using L.lam_nonneg i

lemma sum_ym_sq_le (d' : 𝔰.BesselIndex) :
    ∑ a, L.ym a d' ^ 2 ≤ (𝔰.r : ℝ) * colEnvSq ρ RA L.lam d' := by
  calc ∑ a, L.ym a d' ^ 2 ≤ ∑ _a : 𝔰.BesselIndex, colEnvSq ρ RA L.lam d' :=
        Finset.sum_le_sum fun a _ ↦ L.ym_sq_le a d'
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma sum_yp_sq_le (c : 𝔰.BesselIndex) :
    ∑ b, L.yp c b ^ 2 ≤ (𝔰.r : ℝ) * rowEnvSq ρ RA L.lam c := by
  calc ∑ b, L.yp c b ^ 2 ≤ ∑ _b : 𝔰.BesselIndex, rowEnvSq ρ RA L.lam c :=
        Finset.sum_le_sum fun b _ ↦ L.yp_sq_le c b
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- One letter term: `(R_l² 𝔵)² B² ≤ 2B_max²(R_A² η)² + 2B_max²(𝔶⁻𝔶⁺ξ)²`. -/
lemma term_le (B : 𝔰.EntryIndex → ℝ) (l : 𝔰.ConvolutionDerivIndex) (d : 𝔰.FrameCoord) :
    (R l ^ 2 * 𝔵 d l.2.2 l.2.1) ^ 2 * B l.1 ^ 2 ≤
      2 * entryMax B ^ 2 * (RA ^ 2 * L.xη d) ^ 2 +
        2 * entryMax B ^ 2 * (L.ym l.1.1 l.2.2 * L.yp l.2.1 l.1.2 * L.xξ d l.2.2 l.2.1) ^ 2 := by
  have hm0 : 0 ≤ L.ym l.1.1 l.2.2 * L.yp l.2.1 l.1.2 :=
    mul_nonneg (L.ym_nonneg _ _) (L.yp_nonneg _ _)
  have hr : R l ^ 2 ≤ L.ym l.1.1 l.2.2 * L.yp l.2.1 l.1.2 := L.R_sq_le l
  have hmRA : L.ym l.1.1 l.2.2 * L.yp l.2.1 l.1.2 ≤ RA ^ 2 := by
    rw [sq]
    exact mul_le_mul (L.ym_le l.1.1 l.2.2) (L.yp_le l.2.1 l.1.2) (L.yp_nonneg _ _)
      ((L.ym_nonneg l.1.1 l.2.2).trans (L.ym_le l.1.1 l.2.2))
  have hx := L.abs_𝔵_le d l.2.2 l.2.1
  have hη := L.xη_nonneg d
  have hξ := L.xξ_nonneg d l.2.2 l.2.1
  have hB := sq_le_entryMax_sq B l.1
  set m := L.ym l.1.1 l.2.2 * L.yp l.2.1 l.1.2
  set η := L.xη d
  set ξ := L.xξ d l.2.2 l.2.1
  have h1 : (R l ^ 2 * 𝔵 d l.2.2 l.2.1) ^ 2 ≤ (m * (η + ξ)) ^ 2 := by
    rw [← sq_abs, abs_mul, abs_of_nonneg (sq_nonneg (R l))]
    exact pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (abs_nonneg _))
      (mul_le_mul hr hx (abs_nonneg _) hm0) 2
  have e1 : (m * (η + ξ)) ^ 2 ≤ 2 * (m * η) ^ 2 + 2 * (m * ξ) ^ 2 := by
    nlinarith [sq_nonneg (m * η - m * ξ)]
  have e2 : (m * η) ^ 2 ≤ (RA ^ 2 * η) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hm0 hη) (mul_le_mul_of_nonneg_right hmRA hη) 2
  have h2 : (R l ^ 2 * 𝔵 d l.2.2 l.2.1) ^ 2 ≤ 2 * (RA ^ 2 * η) ^ 2 + 2 * (m * ξ) ^ 2 := by
    linarith
  calc (R l ^ 2 * 𝔵 d l.2.2 l.2.1) ^ 2 * B l.1 ^ 2
      ≤ (2 * (RA ^ 2 * η) ^ 2 + 2 * (m * ξ) ^ 2) * entryMax B ^ 2 :=
        mul_le_mul h2 hB (sq_nonneg _) (by positivity)
    _ = _ := by ring

/-- The letter part of the sum: `Σ_l (𝔶⁻𝔶⁺ξ)² ≤ r² · 4n⁴ρ⁴ · w_d`. -/
lemma sum_letter_part_le (d : 𝔰.FrameCoord) (hd : ¬ lastRow 𝔰 d) :
    ∑ l : 𝔰.ConvolutionDerivIndex,
        (L.ym l.1.1 l.2.2 * L.yp l.2.1 l.1.2 * L.xξ d l.2.2 l.2.1) ^ 2 ≤
      (𝔰.r : ℝ) ^ 2 * (letterBudgetConst 𝔰 ρ * eigenWeight L.lam L.idx d) := by
  have h1 := sum_letter_le L.ym L.yp (L.xξ d) (fun _ ↦ (1 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ _ ↦ by simp) (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
  simp only [one_pow, mul_one] at h1
  refine h1.trans ?_
  have hcol := colEnvSq_nonneg (ρ := ρ) (RA := RA) L.lam_nonneg
  have hrow := rowEnvSq_nonneg (ρ := ρ) (RA := RA) L.lam_nonneg
  calc ∑ d', ∑ c, L.xξ d d' c ^ 2 * (∑ a, L.ym a d' ^ 2) * (∑ b, L.yp c b ^ 2)
      ≤ ∑ d', ∑ c, L.xξ d d' c ^ 2 * ((𝔰.r : ℝ) * colEnvSq ρ RA L.lam d') *
          ((𝔰.r : ℝ) * rowEnvSq ρ RA L.lam c) := by
        refine Finset.sum_le_sum fun d' _ ↦ Finset.sum_le_sum fun c _ ↦ ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_left (L.sum_ym_sq_le d') (sq_nonneg _))
          (L.sum_yp_sq_le c) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (mul_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hcol d')))
    _ = (𝔰.r : ℝ) ^ 2 * ∑ d', ∑ c, L.xξ d d' c ^ 2 * colEnvSq ρ RA L.lam d' *
          rowEnvSq ρ RA L.lam c := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d' _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ ↦ by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (L.xξ_budget d hd) (sq_nonneg _)

/-- **The letter rows, derived**: the per-coordinate bound of
the letter sum of Theorem A with the explicit constant `letterConst 𝔰 ρ B_max`. -/
theorem rows (B : 𝔰.EntryIndex → ℝ) (d : 𝔰.FrameCoord) (hd : ¬ lastRow 𝔰 d) :
    1 + card 𝔰.ConvolutionDerivIndex *
        ∑ l : 𝔰.ConvolutionDerivIndex, (R l ^ 2 * 𝔵 d l.2.2 l.2.1) ^ 2 * B l.1 ^ 2 ≤
      letterConst 𝔰 ρ (entryMax B) * eigenWeight L.lam L.idx d := by
  have hw : 1 ≤ eigenWeight L.lam L.idx d := L.one_le_eigenWeight d
  have hN : (0 : ℝ) ≤ card 𝔰.ConvolutionDerivIndex := Nat.cast_nonneg _
  have hK : 0 ≤ letterBudgetConst 𝔰 ρ := by unfold letterBudgetConst; positivity
  have hη : (card 𝔰.ConvolutionDerivIndex : ℝ) * (RA ^ 2 * L.xη d) ^ 2 ≤ 1 := by
    have := L.xη_small d hd; rwa [mul_comm (L.xη d)] at this
  set N : ℝ := ((card 𝔰.ConvolutionDerivIndex : ℕ) : ℝ)
  set Bm := entryMax B
  set w := eigenWeight L.lam L.idx d
  set K := letterBudgetConst 𝔰 ρ
  set r : ℝ := ((𝔰.r : ℕ) : ℝ)
  have hS : ∑ l : 𝔰.ConvolutionDerivIndex, (R l ^ 2 * 𝔵 d l.2.2 l.2.1) ^ 2 * B l.1 ^ 2 ≤
      N * (2 * Bm ^ 2 * (RA ^ 2 * L.xη d) ^ 2) + 2 * Bm ^ 2 * (r ^ 2 * (K * w)) := by
    calc ∑ l : 𝔰.ConvolutionDerivIndex, (R l ^ 2 * 𝔵 d l.2.2 l.2.1) ^ 2 * B l.1 ^ 2
        ≤ ∑ l : 𝔰.ConvolutionDerivIndex, (2 * Bm ^ 2 * (RA ^ 2 * L.xη d) ^ 2 +
            2 * Bm ^ 2 * (L.ym l.1.1 l.2.2 * L.yp l.2.1 l.1.2 * L.xξ d l.2.2 l.2.1) ^ 2) :=
          Finset.sum_le_sum fun l _ ↦ L.term_le B l d
      _ = N * (2 * Bm ^ 2 * (RA ^ 2 * L.xη d) ^ 2) + 2 * Bm ^ 2 * ∑ l : 𝔰.ConvolutionDerivIndex,
            (L.ym l.1.1 l.2.2 * L.yp l.2.1 l.1.2 * L.xξ d l.2.2 l.2.1) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.mul_sum]
      _ ≤ _ := by
          have := L.sum_letter_part_le d hd
          have h2 : 0 ≤ 2 * Bm ^ 2 := by positivity
          have := mul_le_mul_of_nonneg_left this h2
          linarith
  have h3 : N * (N * (2 * Bm ^ 2 * (RA ^ 2 * L.xη d) ^ 2)) ≤ 2 * Bm ^ 2 * N := by
    have h4 : 0 ≤ 2 * Bm ^ 2 * N := by positivity
    have := mul_le_mul_of_nonneg_left hη h4
    nlinarith
  have h5 := mul_le_mul_of_nonneg_left hS hN
  have h6 : 0 ≤ 1 + 2 * N * Bm ^ 2 := by positivity
  have h7 := mul_nonneg h6 (sub_nonneg.2 hw)
  show 1 + N * _ ≤ (1 + 2 * N * Bm ^ 2 * (1 + r ^ 2 * K)) * w
  nlinarith

lemma R_sq_le_RA_sq (L : LetterData ρ RA R 𝔵) (l : 𝔰.ConvolutionDerivIndex) : R l ^ 2 ≤ RA ^ 2 := by
  refine (L.R_sq_le l).trans ?_
  rw [sq]
  exact mul_le_mul (L.ym_le l.1.1 l.2.2) (L.yp_le l.2.1 l.1.2) (L.yp_nonneg _ _)
    ((L.ym_nonneg l.1.1 l.2.2).trans (L.ym_le l.1.1 l.2.2))

/-- **The last-row weight, derived**: on a last-row coordinate,
`1 + N S_d ≤ 𝔎_⊥ = perpConst R_A B_max 𝔵_⊥`. -/
theorem rows_last (B : 𝔰.EntryIndex → ℝ) (d : 𝔰.FrameCoord) (hd : lastRow 𝔰 d) :
    1 + card 𝔰.ConvolutionDerivIndex *
        ∑ l : 𝔰.ConvolutionDerivIndex, (R l ^ 2 * 𝔵 d l.2.2 l.2.1) ^ 2 * B l.1 ^ 2 ≤
      perpConst 𝔰 RA (entryMax B) L.XP := by
  have hterm : ∀ l : 𝔰.ConvolutionDerivIndex,
      (R l ^ 2 * 𝔵 d l.2.2 l.2.1) ^ 2 * B l.1 ^ 2 ≤ entryMax B ^ 2 * (RA ^ 2 * L.XP) ^ 2 := by
    intro l
    have hx := L.x_last d hd l.2.2 l.2.1
    have hX : 0 ≤ L.XP := (abs_nonneg _).trans hx
    have h1 : |R l ^ 2 * 𝔵 d l.2.2 l.2.1| ≤ RA ^ 2 * L.XP := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul (L.R_sq_le_RA_sq l) hx (abs_nonneg _) (sq_nonneg _)
    have h2 : (R l ^ 2 * 𝔵 d l.2.2 l.2.1) ^ 2 ≤ (RA ^ 2 * L.XP) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [mul_comm (entryMax B ^ 2)]
    exact mul_le_mul h2 (sq_le_entryMax_sq B l.1) (sq_nonneg _) (sq_nonneg _)
  have hS := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦ hterm l
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hS
  have hN : (0 : ℝ) ≤ card 𝔰.ConvolutionDerivIndex := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left hS hN
  unfold perpConst
  nlinarith

/-- The (LB) letter constant of a cell:
`(∏_d 2/ε_d) C^{#d − 2n} 𝔎_⊥^{2n} det(1 + Q)^k` with the explicit `C = letterConst 𝔰 ρ B_max` on
the uniform rows and `𝔎_⊥ = perpConst 𝔰 R_A B_max 𝔵_⊥` on the `2n` last-row coordinates. -/
def const (L : LetterData ρ RA R 𝔵) (ε : 𝔰.FrameCoord → ℝ) (B : 𝔰.EntryIndex → ℝ) : ℝ :=
  (∏ d, 2 / ε d) * (letterConst 𝔰 ρ (entryMax B) ^ card {d // ¬ lastRow 𝔰 d} *
    perpConst 𝔰 RA (entryMax B) L.XP ^ card {d // lastRow 𝔰 d} * (1 + L.Q).det.re ^ L.k)

/-- The exponents: `#d − 2n` uniform rows and `2n` last-row weights (`n = ϱ + 1`). -/
lemma card_not_lastRow :
    card {d : 𝔰.FrameCoord // ¬ lastRow 𝔰 d} + 2 * (𝔰.ϱ + 1) = card 𝔰.FrameCoord := by
  rw [← card_lastRow, Fintype.card_subtype_compl, Nat.sub_add_cancel (Fintype.card_subtype_le _)]

/-- **(LB) with the explicit constants**:
`liftConst ≤ 𝔳 (∏_d 2/ε_d) C^{#d−2n} 𝔎_⊥^{2n} det(1+Q)^k 𝔇`. -/
theorem liftConst_le (B : 𝔰.EntryIndex → ℝ) {𝔳 : ℝ≥0∞} {ε : 𝔰.FrameCoord → ℝ}
    (hε : ∀ d, 0 < ε d) {𝔇 : ℝ≥0∞} :
    BesselSystem.liftConst 𝔳 ε R 𝔵 B 𝔇 ≤ 𝔳 * ENNReal.ofReal (L.const ε B) * 𝔇 :=
  liftConst_le_det_split hε L.unitary L.unitary' L.eigen L.card_fiber (lastRow 𝔰) L.idx_last
    (L.rows B) (L.rows_last B)

end LetterData

end LetterData

/-! ## Right invariance of the quotient measure (for the eigenbasis rotation `g₀ = ℓ(U₀)`) -/

end New.RealPlace

/-! ## Letter rows of a reordered cover and the reduced mass -/

