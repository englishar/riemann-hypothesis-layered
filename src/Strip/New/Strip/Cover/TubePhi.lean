module

public import Strip.New.Strip.Cover.TubeDataK
public import Strip.New.Strip.Cover.SepUV
public import Strip.New.Strip.Cover.SepCanonT

set_option autoImplicit false

/-! # The canonical majorant `φ` and `q_le_φ`

The q-side of a piece class depends on `z` only through the canonical coordinates of `k₀z`:
* `T_{k₀}`: `(𝒴, S) ↦ (𝒴H₀ − Y₀, S − skew(𝒴B₀) + skew(C₀))` (`canonY/canonS_inv_mul_of_cols` at
  `k₀⁻¹`), so `canonYS(k₀z) = T_{k₀}(canonYS z)` (`canonYS_k₀`);
* **`uNode`**: `X_j(z, Λ) = uNode(𝒴(k₀z))`, `uNode 𝒴 = x_j^{-1/2}ρ̂((C(𝒴 + A) | 0) + R_Λ)` with
  `R_Λ` the fixed `⊥`-rest (`X_eq_uNode`; its `E_V`-part is `projV_X`);
* **`phiTube`** `θ ξ (𝒴, S) := CA²·1[‖uNode(𝒴′) − ρ̂‖ ≤ a]·1_𝔠(w − S_y′(𝒴′, S′) − x_j ω_G(uNode 𝒴′, ρ̂))`,
  `(𝒴′, S′) = T_{k₀}(𝒴, S)`: **`q_le_phiTube`** (`‖smoothFamQ‖² ≤ φ(canonYS z)` on the tube) and
  **`measurable_phiTube`**.
-/

@[expose] public section

noncomputable section
open MeasureTheory Matrix Metric ENNReal
open scoped Classical

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar New.ShearPartition

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁}

/-! ### `T_{k₀}` -/

/-- The canonical-coordinate map of left translation by `k₀ ∈ besselFixer`. -/
def canonTk (k : D.shape.G₁) (w : CanonYS D) : CanonYS D :=
  (w.1 * fcH k⁻¹ - fcY k⁻¹, w.2 - skewM (w.1 * fcB k⁻¹) + skewM (fcC k⁻¹))

lemma canonYS_k₀ {k : D.shape.G₁} (hk : k ∈ besselFixer) (z : D.shape.G₁) :
    canonYS (k * z) = canonTk k (canonYS z) := by
  obtain ⟨-, -, hE, hX, hD⟩ := fixerCols_spec (inv_mem hk)
  have e : k * z = (k⁻¹)⁻¹ * z := by rw [inv_inv]
  rw [canonYS, canonYS, canonTk, e, canonY_inv_mul_of_cols hE hX, canonS_inv_mul_of_cols hE hD]

lemma continuous_canonTk (k : D.shape.G₁) : Continuous (canonTk (D := D) k) := by
  unfold canonTk skewM; fun_prop

/-! ### The node point as a function of `𝒴(k₀z)` -/

variable {ρ' : ℝ} {b : SliceBase D γ} {hρ : 1 ≤ ρ'} {hρρ : ρ' ≤ ρ D}

/-- The fixed rest `R_Λ = Λ⁻¹AK(1) − (C(𝒴(k₀) + A) | 0)` (`⊥ E_V`). -/
def restK (b : SliceBase D γ) (x : Coord (n D)) : Matrix (Fin (n D)) (Fin (sliceCols D.shape)) ℂ :=
  (lam x)⁻¹ * AK b 1 - colK D (CEk b x * (canonY (b.k₀ * 1) + Ak b x))

/-- `uNode 𝒴 = x_j^{-1/2}ρ̂((C(𝒴 + A) | 0) + R_Λ)`. -/
def uNode (b : SliceBase D γ) (j : Fin (mC D + 1)) (x : Coord (n D))
    (Y : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ) : AhatE D :=
  (√(nodes (mC D) j))⁻¹ • frobL D (colK D (CEk b x * (Y + Ak b x)) + restK b x)

lemma lamAK_split (b : SliceBase D γ) (z : D.shape.G₁) (x : Coord (n D)) :
    kCols D ((lam x)⁻¹ * AK b z) =
      CEk b x * (canonY (b.k₀ * z) + Ak b x) + perpPart (CEk b x) (Kk b x) := by
  rw [kCols_lam_mul, kCols_AK, lam_hatY_split]; rfl

theorem X_eq_uNode (c : CellInputP (sliceShearK b hρ hρρ)) (j : Fin (mC D + 1))
    (z : D.shape.G₁) (x : Coord (n D)) :
    (SmoothInputP.frob c).X j z x = uNode b j x (canonY (b.k₀ * z)) := by
  show (√(nodes (mC D) j))⁻¹ • frobL D ((lam x)⁻¹ * AK b z) = _
  rw [uNode]
  congr 2
  refine ext_kz ?_ ?_
  · rw [lamAK_split, restK, show kCols D (colK D (CEk b x * (canonY (b.k₀ * z) + Ak b x)) +
      ((lam x)⁻¹ * AK b 1 - colK D (CEk b x * (canonY (b.k₀ * 1) + Ak b x)))) =
      kCols D (colK D (CEk b x * (canonY (b.k₀ * z) + Ak b x))) + (kCols D ((lam x)⁻¹ * AK b 1) -
        kCols D (colK D (CEk b x * (canonY (b.k₀ * 1) + Ak b x)))) from rfl,
      kCols_colK, kCols_colK, lamAK_split]
    abel
  · rw [restK, show zCols D (colK D (CEk b x * (canonY (b.k₀ * z) + Ak b x)) +
      ((lam x)⁻¹ * AK b 1 - colK D (CEk b x * (canonY (b.k₀ * 1) + Ak b x)))) =
      zCols D (colK D (CEk b x * (canonY (b.k₀ * z) + Ak b x))) + (zCols D ((lam x)⁻¹ * AK b 1) -
        zCols D (colK D (CEk b x * (canonY (b.k₀ * 1) + Ak b x)))) from rfl,
      zCols_colK, zCols_colK, zCols_lam_mul, zCols_lam_mul, zCols_AK b z 1]
    simp

/-! ### The chart and phase as functions of `canonYS(k₀z)` -/

variable {v : NumberField.InfinitePlace D.E} {Ω : Set D.shape.G₁}

/-- `S_y′(𝒴, S) = skewCoords(Q S Qᴴ) + S′_g − β_Q(𝒴, Aᴴ)` (`chartS_recentre`). -/
def syFun (c : CellInputP (sliceShearK b hρ hρρ)) (p : PieceIdx c) (x : Coord (n D))
    (w : CanonYS D) : CellIdx D → ℝ :=
  skewCoords (c.Q p.1 p.2 * w.2 * (c.Q p.1 p.2)ᴴ) +
    fixerChartShift D (c.Q p.1 p.2) (fcC (recentreU (c.A x))) - chartBilin D (c.Q p.1 p.2) w.1 (c.A x)ᴴ

lemma S_eq_syFun (c : CellInputP (sliceShearK b hρ hρρ)) (p : PieceIdx c) (z : D.shape.G₁)
    (x : Coord (n D)) : c.S p z x = syFun c p x (canonYS (b.k₀ * z)) := by
  show chartS D (c.Q p.1 p.2) ((recentreU (c.A x))⁻¹ * (b.k₀ * z)) = _
  rw [chartS_recentre]; rfl

/-- `ω′(𝒴, ρ̂) = −x_j ω_G(uNode 𝒴, ρ̂)`. -/
def omFun (c : CellInputP (sliceShearK b hρ hρρ)) (p : PieceIdx c) (j : Fin (mC D + 1))
    (x : Coord (n D)) (Y : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ) (r : AhatE D) : CellIdx D → ℝ :=
  -(nodes (mC D) j • omegaKN D (pieceWeight (c.Q p.1 p.2) (c.CE x) 1) (uNode b j x Y) r)

/-- **The canonical majorant** `φ = φ′ ∘ T_{k₀}`. -/
def phiTube (c : CellInputP (sliceShearK b hρ hρρ)) (p : PieceIdx c) (CA : ℝ) (θ : TubeΘ D)
    (ξ : AhatE D × (CellIdx D → ℝ)) (w : CanonYS D) : ℝ≥0∞ :=
  ENNReal.ofReal (CA ^ 2) *
    (if ‖uNode b θ.2.1 θ.1 (canonTk b.k₀ w).1 - ξ.1‖ ≤ aR D ∧
        ξ.2 - syFun c p θ.1 (canonTk b.k₀ w) + omFun c p θ.2.1 θ.1 (canonTk b.k₀ w).1 ξ.1 ∈ cell01
      then 1 else 0)

lemma norm_tdC2_le (c : CellInputP (sliceShearK b hρ hρρ)) (p : PieceIdx c)
    (L : SepLift D v γ Ω) {CA : ℝ}
    {U₀ : ℝ}
    (hJ : ∀ θ : TubeΘ D, θ.1 ∈ c.pc p → ∀ z ∈ L.A, ‖tdU c θ z‖ ≤ U₀ →
      ‖JFA ((lam θ.1)⁻¹ * AK b z) θ.2.2‖ ≤ CA)
    (θ : TubeΘ D) (y : D.shape.G₁) : ‖tdC2 c p L U₀ θ y‖ ≤ |CA| := by
  unfold tdC2
  by_cases hθ : θ.1 ∈ c.pc p
  · by_cases hy : y ∈ L.A
    · by_cases hu : ‖tdU c θ y‖ ≤ U₀
      · rw [Set.indicator_of_mem hθ, Set.indicator_of_mem hy, if_pos hu, one_mul, one_mul, one_mul]
        exact (hJ θ hθ y hy hu).trans (le_abs_self _)
      · rw [if_neg hu, mul_zero, zero_mul, norm_zero]; exact abs_nonneg _
    · rw [Set.indicator_of_notMem hy, mul_zero, zero_mul, zero_mul, norm_zero]; exact abs_nonneg _
  · rw [Set.indicator_of_notMem hθ, zero_mul, zero_mul, zero_mul, norm_zero]; exact abs_nonneg _

/-- **`q_le_φ`** at `canonYS z`. -/
theorem q_le_phiTube (c : CellInputP (sliceShearK b hρ hρρ)) (p : PieceIdx c)
    (L : SepLift D v γ Ω) {CA : ℝ}
    {U₀ : ℝ}
    (hJ : ∀ θ : TubeΘ D, θ.1 ∈ c.pc p → ∀ z ∈ L.A, ‖tdU c θ z‖ ≤ U₀ →
      ‖JFA ((lam θ.1)⁻¹ * AK b z) θ.2.2‖ ≤ CA)
    (θ : TubeΘ D) (ξ : AhatE D × (CellIdx D → ℝ)) (y : D.shape.G₁) :
    ‖smoothFamQ (aR D) (tdC2 c p L U₀) (tdU c) (tdSy c p) (tdω c p) θ ξ y‖ₑ ^ 2 ≤
      phiTube c p CA θ ξ (canonYS y) := by
  have hU : tdU c θ y = uNode b θ.2.1 θ.1 (canonTk b.k₀ (canonYS y)).1 := by
    rw [← canonYS_k₀ b.hk₀]; exact X_eq_uNode c θ.2.1 y θ.1
  have hS : tdSy c p θ y = syFun c p θ.1 (canonTk b.k₀ (canonYS y)) := by
    rw [← canonYS_k₀ b.hk₀]; exact S_eq_syFun c p y θ.1
  have hω : tdω c p θ y ξ.1 = omFun c p θ.2.1 θ.1 (canonTk b.k₀ (canonYS y)).1 ξ.1 := by
    rw [tdω, omFun, hU]
  rw [smoothFamQ, smoothQ, phiTube, hU, hS, hω]
  split_ifs with h
  · simp only [mul_one]
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sq_abs CA]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_tdC2_le c p L hJ θ y) 2
  · simp

/-! ### Measurability of `φ` -/

lemma continuous_uNode_of (b : SliceBase D γ) (j : Fin (mC D + 1)) :
    Continuous fun w : (Matrix (Fin (n D)) (Fin D.shape.ϱ) ℂ × Matrix (Fin D.shape.ϱ) D.shape.κ ℂ) ×
        Matrix (Fin (n D)) (Fin (n D)) ℂ × Matrix (Fin D.shape.ϱ) D.shape.κ ℂ ↦
      (√(nodes (mC D) j))⁻¹ • frobL D (colK D (w.1.1 * (w.2.2 + w.1.2)) +
        (w.2.1 * AK b 1 - colK D (w.1.1 * (canonY (b.k₀ * 1) + w.1.2)))) := by
  have hL : Continuous (frobL D) := (frobL D).continuous_of_finiteDimensional
  have hK : Continuous (colK D) := (colK D).continuous_of_finiteDimensional
  refine (hL.comp ?_).const_smul ((√(nodes (mC D) j))⁻¹ : ℝ)
  refine (hK.comp (continuous_fst.fst.matrix_mul (continuous_snd.snd.add continuous_fst.snd))).add
    ((continuous_snd.fst.matrix_mul continuous_const).sub
      (hK.comp (continuous_fst.fst.matrix_mul (continuous_const.add continuous_fst.snd))))

lemma measurable_uNode (b : SliceBase D γ) (j : Fin (mC D + 1)) :
    Measurable fun w : Coord (n D) × Matrix (Fin D.shape.ϱ) D.shape.κ ℂ ↦ uNode b j w.1 w.2 := by
  have hC : Measurable fun x : Coord (n D) ↦ CEk b x :=
    (continuous_lam_inv_mul (D := D) _).measurable
  have hA : Measurable fun x : Coord (n D) ↦ Ak b x :=
    measurable_pi_iff.2 fun a ↦ measurable_pi_iff.2 fun q ↦ measurable_Ak b a q
  have hl : Measurable fun x : Coord (n D) ↦ (lam x)⁻¹ :=
    (continuous_lam_inv (ϱ := n D)).measurable
  have h := (continuous_uNode_of b j).measurable.comp
    (((hC.comp measurable_fst).prodMk (hA.comp measurable_fst)).prodMk
      ((hl.comp measurable_fst).prodMk measurable_snd))
  simpa only [Function.comp_def, uNode, restK] using h

lemma measurable_syFun (c : CellInputP (sliceShearK b hρ hρρ)) (p : PieceIdx c) :
    Measurable fun w : Coord (n D) × CanonYS D ↦ syFun c p w.1 w.2 := by
  have hA : Measurable fun x : Coord (n D) ↦ c.A x :=
    measurable_pi_iff.2 fun a ↦ measurable_pi_iff.2 fun q ↦ c.measurable_A a q
  have hc : Continuous fun S : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ ↦
      skewCoords (c.Q p.1 p.2 * S * (c.Q p.1 p.2)ᴴ) :=
    continuous_skewCoords.comp ((continuous_const.matrix_mul continuous_id).matrix_mul
      continuous_const)
  have hs2 : Measurable fun w : Coord (n D) × CanonYS D ↦ w.2.2 := measurable_snd.snd
  have h1 : Measurable fun w : Coord (n D) × CanonYS D ↦
      skewCoords (c.Q p.1 p.2 * w.2.2 * (c.Q p.1 p.2)ᴴ) := by
    have := hc.measurable.comp hs2
    simpa only [Function.comp_def] using this
  have hg : Measurable fun w : Coord (n D) × CanonYS D ↦ recentreU (𝔰 := D.shape) (c.A w.1) := by
    have hf : Measurable fun w : Coord (n D) × CanonYS D ↦ w.1 := measurable_fst
    have := (measurable_recentreU_of c.measurable_A).comp hf
    simpa only [Function.comp_def] using this
  have h2 : Measurable fun w : Coord (n D) × CanonYS D ↦
      fixerChartShift D (c.Q p.1 p.2) (fcC (recentreU (c.A w.1))) := by
    have := ((continuous_fixerChartShift (c.Q p.1 p.2)).comp continuous_fcC).measurable.comp hg
    simpa only [Function.comp_def] using this
  have hB : Continuous fun w : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ ×
      Matrix (Fin D.shape.ϱ) D.shape.κ ℂ ↦ chartBilin D (c.Q p.1 p.2) w.1 w.2ᴴ := by
    unfold chartBilin skewM; exact continuous_skewCoords.comp (by fun_prop)
  have hm : Measurable fun w : Coord (n D) × CanonYS D ↦ (w.2.1, c.A w.1) :=
    measurable_snd.fst.prodMk (hA.comp measurable_fst)
  have h3 : Measurable fun w : Coord (n D) × CanonYS D ↦
      chartBilin D (c.Q p.1 p.2) w.2.1 (c.A w.1)ᴴ := by
    have := hB.measurable.comp hm
    simpa only [Function.comp_def] using this
  have h4 := (h1.add h2).sub h3
  simpa only [syFun, Pi.add_def, Pi.sub_def] using h4

set_option maxHeartbeats 1000000 in
/-- **`measurable_φ`**. -/
theorem measurable_phiTube (c : CellInputP (sliceShearK b hρ hρρ)) (p : PieceIdx c) (CA : ℝ) :
    Measurable fun w : (TubeΘ D × TΞ D) × CanonYS D ↦ phiTube c p CA w.1.1 w.1.2 w.2 := by
  refine measurable_of_tubeIdx₂ fun i ↦ ?_
  have hT : Measurable fun w : (Coord (n D) × TΞ D) × CanonYS D ↦ canonTk b.k₀ w.2 :=
    (continuous_canonTk _).measurable.comp measurable_snd
  have hU : Measurable fun w : (Coord (n D) × TΞ D) × CanonYS D ↦
      uNode b i.1 w.1.1 (canonTk b.k₀ w.2).1 := by
    have h := (measurable_uNode b i.1).comp (measurable_fst.fst.prodMk hT.fst)
    simpa only [Function.comp_def] using h
  have hS : Measurable fun w : (Coord (n D) × TΞ D) × CanonYS D ↦
      syFun c p w.1.1 (canonTk b.k₀ w.2) := by
    have h := (measurable_syFun c p).comp (measurable_fst.fst.prodMk hT)
    simpa only [Function.comp_def] using h
  have hω : Measurable fun w : (Coord (n D) × TΞ D) × CanonYS D ↦
      omFun c p i.1 w.1.1 (canonTk b.k₀ w.2).1 w.1.2.1 := by
    have hm : Measurable fun w : (Coord (n D) × TΞ D) × CanonYS D ↦
        (w.1.1, uNode b i.1 w.1.1 (canonTk b.k₀ w.2).1, w.1.2.1) :=
      measurable_fst.fst.prodMk (hU.prodMk measurable_fst.snd.fst)
    have h := ((measurable_omegaPW c.measurable_CE (c.Q p.1 p.2)).comp hm).const_smul
      (nodes (mC D) i.1)
    simpa only [omFun, Function.comp_def, Pi.smul_def, Pi.neg_def] using h.neg
  have hset : MeasurableSet {w : (Coord (n D) × TΞ D) × CanonYS D |
      ‖uNode b i.1 w.1.1 (canonTk b.k₀ w.2).1 - w.1.2.1‖ ≤ aR D ∧
        w.1.2.2 - syFun c p w.1.1 (canonTk b.k₀ w.2) + omFun c p i.1 w.1.1 (canonTk b.k₀ w.2).1
          w.1.2.1 ∈ cell01} :=
    (measurableSet_le (continuous_norm.measurable.comp (hU.sub measurable_fst.snd.fst))
      measurable_const).inter (((measurable_fst.snd.snd.sub hS).add hω) measurableSet_cell01)
  simp only [phiTube]
  exact measurable_const.mul (Measurable.ite hset measurable_const measurable_const)

end New.Strip34.Cover
