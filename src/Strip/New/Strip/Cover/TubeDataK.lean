module

public import Strip.New.Strip.Cover.TubeFubini
public import Strip.New.Strip.Cover.SepBudgetV
public import Strip.New.Strip.Cover.CellInputConcrete
public import Strip.New.Strip.Cover.SmoothSepHyp
public import Strip.New.Strip.Cover.TubeVBlock
public import Strip.New.Strip.Cover.LiftBaseK

set_option autoImplicit false

/-! # The `SmoothTubeData` of a piece class at `SmoothInputP.frob`

For a piece class `i = (p, σ)` of `classWeightsσs34P (SmoothInputP.frob c)` over `sliceShearK`
(with `c.CE = CEk`, `c.A = Ak`) and a rotated lift `L` of its region, on
`Θ = Coord × TubeIdx` with `ν = tubeMeasure c p`:
* `c₁ θ x = JFO(offK_{f(x)}, θ_J)·α_j`, `c₂ θ z = 1_A(z)·JFA(AK z, θ_J)`;
* `u θ z = X_j(z, Λ)`, `v θ x = V_j(Λ; f(x))`, `Sy θ z = S(z, Λ)`,
  `Sx θ x r = S′_{f̃} − σ + x_j ω_G(v, r)`, `ω θ z r = −x_j ω_G(u, r)` (`f(x) = nodeFix b (L.t x)`).

**`tubeDataOf`**: `tube_eq` (from `cellχsP_eq_integral` and `nodeIntP_frob_fixer_eq`),
`measurable_p/q`, `integrable` and `bounded_c₂` are proved; the cost inputs (`φ`, `q_le_φ`,
`cost_le`) and the `J`-term bound on the tube are the hypotheses `TubeCostInput`.
**`SmoothSepHypothesisK`** (at `sliceShearK`) follows from them (`smoothSepHypothesisK_of`).
-/

@[expose] public section

noncomputable section
open MeasureTheory Matrix Metric ENNReal ProbabilityTheory

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar New.ShearPartition

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁}

/-! ### Continuity / measurability of the pieces -/

lemma continuous_nodeFix (b : SliceBase D γ) : Continuous (nodeFix b) := by
  unfold nodeFix; fun_prop

lemma continuous_offHat (b : SliceBase D γ) : Continuous (offHat b) := by
  unfold offHat
  exact (continuous_const.matrix_mul (continuous_fcH.matrix_conjTranspose.sub continuous_const)).sub
    ((continuous_const.matrix_mul continuous_fcY).matrix_mul continuous_fcH.matrix_conjTranspose)

lemma continuous_offK (b : SliceBase D γ) : Continuous (offK b) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [offK, submatrix_apply, id]
  rcases (Fintype.equivFin _).symm j with k | a
  · exact (continuous_apply k).comp ((continuous_apply i).comp (continuous_offHat b))
  · exact continuous_const

lemma measurable_recentreU_of {A : Coord (n D) → Matrix (Fin D.shape.ϱ) D.shape.κ ℂ}
    (hA : ∀ a q, Measurable fun x ↦ A x a q) :
    Measurable fun x ↦ recentreU (𝔰 := D.shape) (A x) := by
  have hA' : Measurable fun x : Coord (n D) ↦ (A x : Fin D.shape.ϱ → D.shape.κ → ℂ) :=
    measurable_pi_iff.2 fun a ↦ measurable_pi_iff.2 fun q ↦ hA a q
  have hr : Continuous fun a : Fin D.shape.ϱ → D.shape.κ → ℂ ↦
      recentreU (𝔰 := D.shape) (Matrix.of a) :=
    continuous_unipotentOf.comp ((continuous_id : Continuous fun a : Fin D.shape.ϱ → D.shape.κ → ℂ ↦
      (Matrix.of a : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ)).neg.prodMk continuous_const)
  exact hr.measurable.comp hA'

lemma continuous_fixerChartShift (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) :
    Continuous (fixerChartShift D Q) := by
  unfold fixerChartShift skewM
  exact continuous_skewCoords.comp (by fun_prop)

/-- The piece phase, jointly measurable in `(Λ, X, r)`. -/
lemma measurable_omegaPW {CE : Coord (n D) → Matrix (Fin (n D)) (Fin D.shape.ϱ) ℂ}
    (hCE : ∀ a q, Measurable fun x ↦ CE x a q) (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) :
    Measurable fun w : Coord (n D) × AhatE D × AhatE D ↦
      omegaKN D (pieceWeight Q (CE w.1) 1) w.2.1 w.2.2 := by
  have hC : Measurable fun x : Coord (n D) ↦ (CE x : Fin (n D) → Fin D.shape.ϱ → ℂ) :=
    measurable_pi_iff.2 fun a ↦ measurable_pi_iff.2 fun q ↦ hCE a q
  have hdet : Continuous fun C : Fin (n D) → Fin D.shape.ϱ → ℂ ↦
      ((Matrix.of C)ᴴ * Matrix.of C).det := by fun_prop
  have ht : Measurable fun x : Coord (n D) ↦ (((CE x)ᴴ * CE x).det)⁻¹ :=
    (hdet.measurable.comp hC).inv
  have e : (fun w : Coord (n D) × AhatE D × AhatE D ↦
      omegaKN D (pieceWeight Q (CE w.1) 1) w.2.1 w.2.2) =
      fun w ↦ omegaPoly D Q ((CE w.1 : Fin (n D) → Fin D.shape.ϱ → ℂ),
        (((CE w.1)ᴴ * CE w.1).det)⁻¹, w.2.1, w.2.2) := by
    funext w
    simp only [omegaPoly, pieceWeight_one_eq]
    rfl
  rw [e]
  exact (continuous_omegaPoly _).measurable.comp
    ((hC.comp measurable_fst).prodMk ((ht.comp measurable_fst).prodMk measurable_snd))

lemma measurable_matMul' {α : Type*} [MeasurableSpace α] {m k l : Type*} [Fintype m] [Fintype k]
    [Fintype l] {f : α → Matrix m k ℂ} {g : α → Matrix k l ℂ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun a ↦ f a * g a := by
  refine measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun q _ ↦
    ((measurable_pi_apply q).comp ((measurable_pi_apply i).comp hf)).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply q).comp hg))

lemma continuous_frobVV_of (b : SliceBase D γ) (j : Fin (mC D + 1)) :
    Continuous fun w : Matrix (Fin (n D)) (Fin D.shape.ϱ) ℂ ×
        Matrix (Fin D.shape.ϱ) D.shape.κ ℂ × D.shape.G₁ ↦
      (√(nodes (mC D) j))⁻¹ • frobL D (colK D (w.1 * (fcB w.2.2 + (fcH w.2.2 - 1) * w.2.1ᴴ)ᴴ)) := by
  have hL : Continuous (frobL D) := (frobL D).continuous_of_finiteDimensional
  have hK : Continuous (colK D) := (colK D).continuous_of_finiteDimensional
  refine (hL.comp (hK.comp ?_)).const_smul ((√(nodes (mC D) j))⁻¹ : ℝ)
  exact continuous_fst.matrix_mul ((continuous_fcB.comp continuous_snd.snd).add
    (((continuous_fcH.comp continuous_snd.snd).sub continuous_const).matrix_mul
      continuous_snd.fst.matrix_conjTranspose)).matrix_conjTranspose

lemma measurable_frobVV (b : SliceBase D γ) (j : Fin (mC D + 1)) :
    Measurable fun w : D.shape.G₁ × Coord (n D) ↦ frobVV b j w.1 w.2 := by
  have hC : Measurable fun x : Coord (n D) ↦ CEk b x :=
    (continuous_lam_inv_mul (D := D) _).measurable
  have hA : Measurable fun x : Coord (n D) ↦ Ak b x :=
    measurable_pi_iff.2 fun a ↦ measurable_pi_iff.2 fun q ↦ measurable_Ak b a q
  have h := (continuous_frobVV_of b j).measurable.comp
    ((hC.comp measurable_snd).prodMk ((hA.comp measurable_snd).prodMk measurable_fst))
  simpa only [Function.comp_def, frobVV, btK] using h

/-! ### The tube data -/

variable {ρ' : ℝ} {b : SliceBase D γ} {hρ : 1 ≤ ρ'} {hρρ : ρ' ≤ ρ D}
  {c : CellInputP (sliceShearK b hρ hρρ)}
  {v : NumberField.InfinitePlace D.E} {Ω : Set D.shape.G₁}

abbrev TubeΘ (D : Data P) : Type := Coord (n D) × TubeIdx D

section Defs
variable (c : CellInputP (sliceShearK b hρ hρρ)) (p : PieceIdx c) (σ : CellIdx D → ℤ)
  (L : SepLift D v γ Ω)

def tdC1 (θ : TubeΘ D) (x : D.shape.FixerFactors) : ℂ :=
  JFO ((lam θ.1)⁻¹ * offK b (nodeFix b (L.t x))) θ.2.2 * (nodeW D θ.2.1 : ℂ)

def tdU (θ : TubeΘ D) (z : D.shape.G₁) : AhatE D := (SmoothInputP.frob c).X θ.2.1 z θ.1

/-- The tube coefficient, cut to `‖u_θ(z)‖ ≤ U₀` (the `J`-term is only needed where
the node kernel can be non-zero, i.e. `‖u‖ ≤ a + b + ‖v‖`). -/
def tdC2 (U₀ : ℝ) (θ : TubeΘ D) (z : D.shape.G₁) : ℂ :=
  (c.pc p).indicator (fun _ ↦ (1 : ℂ)) θ.1 * L.A.indicator (fun _ ↦ (1 : ℂ)) z *
    (if ‖tdU c θ z‖ ≤ U₀ then (1 : ℂ) else 0) * JFA ((lam θ.1)⁻¹ * AK b z) θ.2.2

def tdV (θ : TubeΘ D) (x : D.shape.FixerFactors) : AhatE D :=
  frobVV b θ.2.1 (nodeFix b (L.t x)) θ.1

def tdSy (θ : TubeΘ D) (z : D.shape.G₁) : CellIdx D → ℝ := c.S p z θ.1

def tdSx (θ : TubeΘ D) (x : D.shape.FixerFactors) (r : AhatE D) : CellIdx D → ℝ :=
  fixerChartShift D (c.Q p.1 p.2)
      (fcC ((recentreU (c.A θ.1))⁻¹ * nodeFix b (L.t x) * recentreU (c.A θ.1))) - ofInt σ +
    nodes (mC D) θ.2.1 • omegaKN D (pieceWeight (c.Q p.1 p.2) (c.CE θ.1) 1) (tdV (b := b) L θ x) r

def tdω (θ : TubeΘ D) (z : D.shape.G₁) (r : AhatE D) : CellIdx D → ℝ :=
  -(nodes (mC D) θ.2.1 • omegaKN D (pieceWeight (c.Q p.1 p.2) (c.CE θ.1) 1) (tdU c θ z) r)

end Defs

/-! ### Measurability of the two sides -/

lemma measurable_of_tubeIdx₂ {Ξ Z W : Type*} [MeasurableSpace Ξ] [MeasurableSpace Z]
    [MeasurableSpace W] {f : ((Coord (n D) × TubeIdx D) × Ξ) × Z → W}
    (h : ∀ i, Measurable fun w : (Coord (n D) × Ξ) × Z ↦ f (((w.1.1, i), w.1.2), w.2)) :
    Measurable f := by
  have hg : Measurable fun w : ((Coord (n D) × Ξ) × Z) × TubeIdx D ↦
      f (((w.1.1.1, w.2), w.1.1.2), w.1.2) :=
    measurable_from_prod_countable_left (β := TubeIdx D) h
  have he : Measurable fun w : ((Coord (n D) × TubeIdx D) × Ξ) × Z ↦
      (((w.1.1.1, w.1.2), w.2), w.1.1.2) :=
    ((measurable_fst.fst.fst.prodMk measurable_fst.snd).prodMk measurable_snd).prodMk
      measurable_fst.fst.snd
  exact hg.comp he

section Meas
variable (c : CellInputP (sliceShearK b hρ hρρ)) (p : PieceIdx c) (σ : CellIdx D → ℤ)
  (L : SepLift D v γ Ω)

abbrev TΞ (D : Data P) : Type := AhatE D × (CellIdx D → ℝ)

lemma measurable_tdP :
    Measurable fun w : (TubeΘ D × TΞ D) × D.shape.FixerFactors ↦
      smoothFamP (bR D) (tdC1 (b := b) L) (tdV (b := b) L) (tdSx c p σ L) w.1.1 w.1.2 w.2 := by
  refine measurable_of_tubeIdx₂ fun i ↦ ?_
  have hT : Measurable fun w : (Coord (n D) × TΞ D) × D.shape.FixerFactors ↦
      nodeFix b (L.t w.2) :=
    (continuous_nodeFix b).measurable.comp (L.t_meas.comp measurable_snd)
  have hV0 : Measurable fun w : (Coord (n D) × TΞ D) × D.shape.FixerFactors ↦
      frobVV b i.1 (nodeFix b (L.t w.2)) w.1.1 := by
    have h1 := (measurable_frobVV b i.1).comp (hT.prodMk measurable_fst.fst)
    simpa only [Function.comp_def] using h1
  have hV : Measurable fun w : (Coord (n D) × TΞ D) × D.shape.FixerFactors ↦
      tdV (b := b) L (w.1.1, i) w.2 := by
    simpa only [tdV] using hV0
  have hg : Measurable fun w : (Coord (n D) × TΞ D) × D.shape.FixerFactors ↦
      recentreU (𝔰 := D.shape) (c.A w.1.1) :=
    (measurable_recentreU_of c.measurable_A).comp measurable_fst.fst
  have hsh : Measurable fun w : (Coord (n D) × TΞ D) × D.shape.FixerFactors ↦
      fixerChartShift D (c.Q p.1 p.2)
        (fcC ((recentreU (c.A w.1.1))⁻¹ * nodeFix b (L.t w.2) * recentreU (c.A w.1.1))) :=
    (continuous_fixerChartShift _).measurable.comp (continuous_fcC.measurable.comp
      (((continuous_inv.measurable.comp hg).mul hT).mul hg))
  have hω : Measurable fun w : (Coord (n D) × TΞ D) × D.shape.FixerFactors ↦
      omegaKN D (pieceWeight (c.Q p.1 p.2) (c.CE w.1.1) 1) (frobVV b i.1 (nodeFix b (L.t w.2)) w.1.1)
        w.1.2.1 := by
    have hm : Measurable fun w : (Coord (n D) × TΞ D) × D.shape.FixerFactors ↦
        (w.1.1, frobVV b i.1 (nodeFix b (L.t w.2)) w.1.1, w.1.2.1) :=
      measurable_fst.fst.prodMk (hV0.prodMk measurable_fst.snd.fst)
    have h1 := (measurable_omegaPW c.measurable_CE (c.Q p.1 p.2)).comp hm
    simpa only [Function.comp_def] using h1
  have hSx : Measurable fun w : (Coord (n D) × TΞ D) × D.shape.FixerFactors ↦
      tdSx c p σ L (w.1.1, i) w.2 w.1.2.1 := by
    have h1 := (hsh.sub (measurable_const (a := ofInt σ))).add (hω.const_smul (nodes (mC D) i.1))
    simpa only [tdSx, tdV, Pi.add_def, Pi.sub_def, Pi.smul_def] using h1
  have hC1 : Measurable fun w : (Coord (n D) × TΞ D) × D.shape.FixerFactors ↦
      tdC1 (b := b) L (w.1.1, i) w.2 := by
    have hc : Continuous fun w : Coord (n D) × D.shape.G₁ ↦ JFO ((lam w.1)⁻¹ * offK b w.2) i.2 :=
      (continuous_JFO i.2).comp (((continuous_lam_inv (ϱ := n D)).comp continuous_fst).matrix_mul
        ((continuous_offK b).comp continuous_snd))
    have h1 := (hc.measurable.comp (measurable_fst.fst.prodMk hT)).mul_const (nodeW D i.1 : ℂ)
    simpa only [tdC1, Function.comp_def] using h1
  have hset : MeasurableSet {w : (Coord (n D) × TΞ D) × D.shape.FixerFactors |
      ‖w.1.2.1 + tdV (b := b) L (w.1.1, i) w.2‖ ≤ bR D ∧
        w.1.2.2 + tdSx c p σ L (w.1.1, i) w.2 w.1.2.1 ∈ cell01} :=
    (measurableSet_le (continuous_norm.measurable.comp (measurable_fst.snd.fst.add hV))
      measurable_const).inter ((measurable_fst.snd.snd.add hSx) measurableSet_cell01)
  simp only [smoothFamP, smoothP]
  exact hC1.mul (Measurable.ite hset measurable_const measurable_const)

lemma measurable_tdQ (U₀ : ℝ) :
    Measurable fun w : (TubeΘ D × TΞ D) × D.shape.G₁ ↦
      smoothFamQ (aR D) (tdC2 c p L U₀) (tdU c) (tdSy c p) (tdω c p) w.1.1 w.1.2 w.2 := by
  refine measurable_of_tubeIdx₂ fun i ↦ ?_
  have hU : Measurable fun w : (Coord (n D) × TΞ D) × D.shape.G₁ ↦ tdU c (w.1.1, i) w.2 := by
    simp only [tdU, SmoothInputP.frob]
    exact (((measurable_lam_inv_mul_A b).comp (measurable_snd.prodMk measurable_fst.fst)).const_smul
      ((√(nodes (mC D) i.1))⁻¹ : ℝ))
  have hSy : Measurable fun w : (Coord (n D) × TΞ D) × D.shape.G₁ ↦ tdSy c p (w.1.1, i) w.2 := by
    have hm : Measurable fun w : (Coord (n D) × TΞ D) × D.shape.G₁ ↦ (w.2, w.1.1) :=
      measurable_snd.prodMk measurable_fst.fst
    have h1 := (c.measurable_S p).comp hm
    simpa only [Function.comp_def, tdSy] using h1
  have hω : Measurable fun w : (Coord (n D) × TΞ D) × D.shape.G₁ ↦
      tdω c p (w.1.1, i) w.2 w.1.2.1 := by
    simp only [tdω]
    exact (((measurable_omegaPW c.measurable_CE (c.Q p.1 p.2)).comp
      (measurable_fst.fst.prodMk (hU.prodMk measurable_fst.snd.fst))).const_smul
      (nodes (mC D) i.1)).neg
  have hAK : Measurable fun z : D.shape.G₁ ↦ AK b z :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ (sliceShearK b hρ hρρ).measurable_A i j
  have hA : MeasurableSet L.A := L.isCompact_A.isClosed.measurableSet
  have hC2 : Measurable fun w : (Coord (n D) × TΞ D) × D.shape.G₁ ↦
      tdC2 c p L U₀ (w.1.1, i) w.2 := by
    have hP : MeasurableSet (c.pc p) := c.measurableSet_piece p.1 p.2
    have h1 : Measurable fun w : (Coord (n D) × TΞ D) × D.shape.G₁ ↦
        (c.pc p).indicator (fun _ ↦ (1 : ℂ)) w.1.1 :=
      (measurable_const.indicator hP).comp measurable_fst.fst
    have h2 : Measurable fun w : (Coord (n D) × TΞ D) × D.shape.G₁ ↦
        L.A.indicator (fun _ ↦ (1 : ℂ)) w.2 :=
      (measurable_const.indicator hA).comp measurable_snd
    have h3 : Measurable fun w : (Coord (n D) × TΞ D) × D.shape.G₁ ↦
        JFA ((lam w.1.1)⁻¹ * AK b w.2) i.2 :=
      (continuous_JFA i.2).measurable.comp (measurable_matMul'
        ((continuous_lam_inv (ϱ := n D)).measurable.comp measurable_fst.fst) (hAK.comp measurable_snd))
    have h5 : Measurable fun w : (Coord (n D) × TΞ D) × D.shape.G₁ ↦
        (if ‖tdU c (w.1.1, i) w.2‖ ≤ U₀ then (1 : ℂ) else 0) :=
      Measurable.ite (measurableSet_le (continuous_norm.measurable.comp hU) measurable_const)
        measurable_const measurable_const
    have h4 := ((h1.mul h2).mul h5).mul h3
    simpa only [tdC2, Pi.mul_def] using h4
  have hset : MeasurableSet {w : (Coord (n D) × TΞ D) × D.shape.G₁ |
      ‖tdU c (w.1.1, i) w.2 - w.1.2.1‖ ≤ aR D ∧
        w.1.2.2 - tdSy c p (w.1.1, i) w.2 + tdω c p (w.1.1, i) w.2 w.1.2.1 ∈ cell01} :=
    (measurableSet_le (continuous_norm.measurable.comp (hU.sub measurable_fst.snd.fst))
      measurable_const).inter (((measurable_fst.snd.snd.sub hSy).add hω) measurableSet_cell01)
  simp only [smoothFamQ, smoothQ]
  exact hC2.mul (Measurable.ite hset measurable_const measurable_const)

end Meas

/-! ### `tube_eq` and integrability -/

section Tube
variable (c : CellInputP (sliceShearK b hρ hρρ)) (hCE : ∀ x, c.CE x = CEk b x)
  (hA : ∀ x, c.A x = Ak b x) (i : CellClassIdxP c) (L : SepLift D v γ Ω)

/-- The node kernel vanishes when `‖u y‖ > a + b + ‖v x‖` (the two balls are disjoint). -/
lemma smoothKernel_eq_zero_of_lt {X Y E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι] [DecidableEq ι] {b a : ℝ} {u : Y → E} {v : X → E}
    {Sy : Y → ι → ℝ} {Sx : X → E → ι → ℝ} {ω : Y → E → ι → ℝ} {x : X} {y : Y}
    (h : a + b + ‖v x‖ < ‖u y‖) : smoothKernel b a u v Sy Sx ω x y = 0 := by
  have e : ({r : E | ‖r + v x‖ ≤ b} ∩ {r | ‖u y - r‖ ≤ a}) = ∅ := by
    ext r
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and,
      not_le]
    intro h1
    by_contra h2
    have : ‖u y‖ ≤ ‖u y - r‖ + ‖r + v x‖ + ‖v x‖ := by
      calc ‖u y‖ = ‖(u y - r) + (r + v x) - v x‖ := by congr 1; abel
        _ ≤ ‖(u y - r) + (r + v x)‖ + ‖v x‖ := norm_sub_le _ _
        _ ≤ _ := by gcongr; exact norm_add_le _ _
    linarith [not_lt.1 h2]
  simp [smoothKernel, e]

include hCE hA in
/-- **`tube_eq`** for a piece class on a lift (`E_V` offset, `Λ⁻¹`-normalised
`J`-expansion). -/
theorem td_tube_eq {U₀ : ℝ} (x : D.shape.FixerFactors)
    (hV : ∀ θ : TubeΘ D, θ.1 ∈ c.pc i.1 → ‖tdV (b := b) L θ x‖ + aR D + bR D ≤ U₀)
    (z : D.shape.G₁) (hz : z ∈ L.A)
    (hJ : JBound c i.1 (L.t x) z) :
    cellχsP (SmoothInputP.frob c) i (L.t x * z) =
      ∫ θ, tdC1 (b := b) L θ x * tdC2 c i.1 L U₀ θ z *
        smoothKernel (bR D) (aR D) (tdU c θ) (tdV (b := b) L θ) (tdSy c i.1 θ)
          (tdSx c i.1 i.2 L θ) (tdω c i.1 θ) x z ∂(tubeMeasure c i.1) := by
  rw [cellχsP_eq_integral _ i (L.t_mem x) z hJ]
  refine integral_congr_ae ((tubeMeasure_ae_mem i.1).mono fun θ hθ ↦ ?_)
  have hk := nodeIntP_frob_fixer_eqV c hCE hA i.1 θ.2.1 i.2 (L.t_mem x) z hθ
  by_cases hu : ‖tdU c θ z‖ ≤ U₀
  swap
  · have hlt : aR D + bR D + ‖frobVV b θ.2.1 (nodeFix b (L.t x)) θ.1‖ <
        ‖(SmoothInputP.frob c).X θ.2.1 z θ.1‖ := by
      have := hV θ hθ
      simp only [tdV] at this
      simp only [tdU] at hu
      linarith [not_le.1 hu]
    simp only [tubeG, tdC1, tdC2, if_neg hu, mul_zero, zero_mul]
    rw [hk, smoothKernel_eq_zero_of_lt, mul_zero]
    exact hlt
  simp only [tubeG, tdC1, tdC2, Set.indicator_of_mem hz, Set.indicator_of_mem hθ, one_mul,
    if_pos hu]
  rw [hk]
  simp only [smoothKernel, tdU, tdV, tdSy, tdSx, tdω]
  ring

/-- `smoothFamP` is the indicator of its support times `c₁`. -/
lemma smoothFamP_eq_indicator {Θ X E ι : Type} [NormedAddCommGroup E] (b : ℝ) (c₁ : Θ → X → ℂ)
    (v : Θ → X → E) (Sx : Θ → X → E → ι → ℝ) (θ : Θ) (ξ : E × (ι → ℝ)) (x : X) :
    smoothFamP b c₁ v Sx θ ξ x =
      {ξ : E × (ι → ℝ) | ‖ξ.1 + v θ x‖ ≤ b ∧ ξ.2 + Sx θ x ξ.1 ∈ cell01}.indicator
        (fun _ ↦ c₁ θ x) ξ := by
  unfold smoothFamP smoothP
  by_cases h : ‖ξ.1 + v θ x‖ ≤ b ∧ ξ.2 + Sx θ x ξ.1 ∈ cell01
  · rw [if_pos h, mul_one, Set.indicator, if_pos (by exact h)]
  · rw [if_neg h, mul_zero, Set.indicator, if_neg (by exact h)]

lemma measurable_tdSx (θ : TubeΘ D) (x : D.shape.FixerFactors) :
    Measurable (tdSx c i.1 i.2 L θ x) := by
  show Measurable fun r ↦ fixerChartShift D (c.Q i.1.1 i.1.2)
      (fcC ((recentreU (c.A θ.1))⁻¹ * nodeFix b (L.t x) * recentreU (c.A θ.1))) - ofInt i.2 +
    nodes (mC D) θ.2.1 • omegaKN D (pieceWeight (c.Q i.1.1 i.1.2) (c.CE θ.1) 1)
      (tdV (b := b) L θ x) r
  exact measurable_const.add ((continuous_omegaKN_right _ _).measurable.const_smul
    (nodes (mC D) θ.2.1))

lemma measurable_tdω (θ : TubeΘ D) (z : D.shape.G₁) : Measurable (tdω c i.1 θ z) := by
  show Measurable fun r ↦ -(nodes (mC D) θ.2.1 • omegaKN D
    (pieceWeight (c.Q i.1.1 i.1.2) (c.CE θ.1) 1) (tdU c θ z) r)
  exact ((continuous_omegaKN_right _ _).measurable.const_smul (nodes (mC D) θ.2.1)).neg

lemma td_integrable (x : D.shape.FixerFactors)
    (hO : ∃ K : ℝ, ∀ θ : TubeΘ D, θ.1 ∈ c.pc i.1 → ‖tdC1 (b := b) L θ x‖ ≤ K) :
    Integrable (fun w : TubeΘ D × TΞ D ↦
      smoothFamP (bR D) (tdC1 (b := b) L) (tdV (b := b) L) (tdSx c i.1 i.2 L) w.1 w.2 x)
      ((tubeMeasure c i.1).prod (volume.prod volume)) := by
  set B : ℝ≥0∞ := volume (closedBall (0 : AhatE D) (bR D))
  have hB : B ≠ ⊤ := measure_closedBall_lt_top.ne
  have hm : Measurable fun w : TubeΘ D × TΞ D ↦
      smoothFamP (bR D) (tdC1 (b := b) L) (tdV (b := b) L) (tdSx c i.1 i.2 L) w.1 w.2 x := by
    have hx : Measurable fun w : TubeΘ D × TΞ D ↦ (w, x) := measurable_id.prodMk measurable_const
    have h1 := (measurable_tdP c i.1 i.2 L).comp hx
    simpa only [Function.comp_def] using h1
  have hS : ∀ θ, MeasurableSet {ξ : TΞ D | ‖ξ.1 + tdV (b := b) L θ x‖ ≤ bR D ∧
      ξ.2 + tdSx c i.1 i.2 L θ x ξ.1 ∈ cell01} := fun θ ↦
    measurableSet_smoothP_supp (bR D) (tdV (b := b) L θ) (tdSx c i.1 i.2 L θ) x
      (measurable_tdSx c i L θ x)
  have hV : ∀ θ, (volume.prod volume) {ξ : TΞ D | ‖ξ.1 + tdV (b := b) L θ x‖ ≤ bR D ∧
      ξ.2 + tdSx c i.1 i.2 L θ x ξ.1 ∈ cell01} = B := fun θ ↦
    volume_smoothP_supp (bR D) (tdV (b := b) L θ) (tdSx c i.1 i.2 L θ) x
      (measurable_tdSx c i L θ x)
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨Filter.Eventually.of_forall fun θ ↦ ?_, ?_⟩
  · simp_rw [smoothFamP_eq_indicator]
    exact (integrable_indicator_iff (hS θ)).2 (integrableOn_const (by rw [hV θ]; exact hB))
  · have e : (fun θ : TubeΘ D ↦ ∫ ξ, ‖smoothFamP (bR D) (tdC1 (b := b) L) (tdV (b := b) L)
        (tdSx c i.1 i.2 L) θ ξ x‖ ∂(volume.prod volume)) =
        fun θ ↦ ‖tdC1 (b := b) L θ x‖ * B.toReal := by
      funext θ
      simp_rw [smoothFamP_eq_indicator, norm_indicator_eq_indicator_norm]
      rw [integral_indicator (hS θ), setIntegral_const, Measure.real, hV θ, smul_eq_mul, mul_comm]
    rw [e]
    have hc : Measurable fun θ : TubeΘ D ↦ ‖tdC1 (b := b) L θ x‖ := by
      refine measurable_from_prod_countable_left (β := TubeIdx D) fun j ↦ ?_
      have hJ : Continuous fun Λ : Coord (n D) ↦
          JFO ((lam Λ)⁻¹ * offK b (nodeFix b (L.t x))) j.2 * (nodeW D j.1 : ℂ) :=
        ((continuous_JFO j.2).comp (continuous_lam_inv_mul (D := D) _)).mul continuous_const
      simpa only [tdC1] using hJ.norm.measurable
    obtain ⟨K, hK⟩ := hO
    refine Integrable.of_bound (hc.mul_const _).aestronglyMeasurable (|K| * B.toReal)
      ((tubeMeasure_ae_mem i.1).mono fun θ hθ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right ((hK θ hθ).trans (le_abs_self _)) ENNReal.toReal_nonneg

end Tube

/-- **The cost inputs** of a piece class on a lift (the
budget side): the `J`-term bound on the tube, the canonical majorant `φ` and the cost bound. -/
structure TubeCostInput (c : CellInputP (sliceShearK b hρ hρρ)) (i : CellClassIdxP c)
    (L : SepLift D v γ Ω) where
  /-- the node cut radius: `‖v_θ(x)‖ + a + b ≤ U₀` on the base. -/
  U₀ : ℝ
  V_le : ∀ x ∈ L.𝔅, ∀ θ : TubeΘ D, θ.1 ∈ c.pc i.1 → ‖tdV (b := b) L θ x‖ + aR D + bR D ≤ U₀
  CA : ℝ
  /-- **support-restricted** `J`-term bound. -/
  JFA_le : ∀ θ : TubeΘ D, θ.1 ∈ c.pc i.1 → ∀ z ∈ L.A, ‖tdU c θ z‖ ≤ U₀ →
    ‖JFA ((lam θ.1)⁻¹ * AK b z) θ.2.2‖ ≤ CA
  /-- qualitative (`T`-dependent) bound, for integrability only. -/
  JFA_bdd : ∀ z ∈ L.A, ∀ θJ : JIdx (n D) (sliceCols D.shape), ∃ K : ℝ, ∀ Λ ∈ c.pc i.1,
    ‖JFA ((lam Λ)⁻¹ * AK b z) θJ‖ ≤ K
  CO : D.shape.FixerFactors → ℝ
  JFO_le : ∀ x (θ : TubeΘ D), θ.1 ∈ c.pc i.1 →
    ‖JFO ((lam θ.1)⁻¹ * offK b (nodeFix b (L.t x))) θ.2.2‖ ≤ CO x
  φ : TubeΘ D → AhatE D × (CellIdx D → ℝ) → CanonYS D → ℝ≥0∞
  measurable_φ : Measurable fun w : (TubeΘ D × (AhatE D × (CellIdx D → ℝ))) × CanonYS D ↦
    φ w.1.1 w.1.2 w.2
  q_le_φ (θ ξ) : ∀ y ∈ L.A, ‖smoothFamQ (aR D) (tdC2 c i.1 L U₀) (tdU c) (tdSy c i.1)
    (tdω c i.1) θ ξ y‖ₑ ^ 2 ≤ φ θ ξ (canonYS y)
  cost_le : ∫⁻ θ, supCost ((D.shape.fixerMeasure L.c)[|(L.𝔅)]) (volume.prod volume)
    (smoothFamP (bR D) (tdC1 (b := b) L) (tdV (b := b) L) (tdSx c i.1 i.2 L) θ) (fun ξ ↦ L.canonQ (φ θ ξ))
      ∂(tubeMeasure c i.1) ≤ ENNReal.ofReal (SepBound D γ)

/-- **The smoothed tube data of a piece class on a lift**. -/
def tubeDataOf (c : CellInputP (sliceShearK b hρ hρρ)) (hCE : ∀ x, c.CE x = CEk b x)
    (hA : ∀ x, c.A x = Ak b x) (i : CellClassIdxP c) (L : SepLift D v γ Ω)
    (ci : TubeCostInput c i L) :
    SmoothTubeData L (fun x z ↦ cellχsP (SmoothInputP.frob c) i (L.t x * z)) (AhatE D)
      (CellIdx D) (ENNReal.ofReal (SepBound D γ)) where
  Θ := TubeΘ D
  ν := tubeMeasure c i.1
  b := bR D
  a := aR D
  c₁ := tdC1 (b := b) L
  c₂ := tdC2 c i.1 L ci.U₀
  u := tdU c
  vv := tdV (b := b) L
  Sy := tdSy c i.1
  Sx := tdSx c i.1 i.2 L
  ω := tdω c i.1
  measurable_Sx θ x := measurable_tdSx c i L θ x
  measurable_ω θ y := measurable_tdω c i θ y
  measurable_p := measurable_tdP c i.1 i.2 L
  measurable_q := measurable_tdQ c i.1 L ci.U₀
  bounded_c₂ := ⟨|ci.CA|, fun θ y ↦ by
    unfold tdC2
    by_cases hθ : θ.1 ∈ c.pc i.1
    · by_cases hy : y ∈ L.A
      · by_cases hu : ‖tdU c θ y‖ ≤ ci.U₀
        · rw [Set.indicator_of_mem hθ, Set.indicator_of_mem hy, if_pos hu, one_mul, one_mul,
            one_mul]
          exact (ci.JFA_le θ hθ y hy hu).trans (le_abs_self _)
        · rw [if_neg hu, mul_zero, zero_mul, norm_zero]; exact abs_nonneg _
      · rw [Set.indicator_of_notMem hy, mul_zero, zero_mul, zero_mul, norm_zero]
        exact abs_nonneg _
    · rw [Set.indicator_of_notMem hθ, zero_mul, zero_mul, zero_mul, norm_zero]
      exact abs_nonneg _⟩
  integrable := Filter.Eventually.of_forall fun x ↦ td_integrable c i L x
    ⟨|ci.CO x| * ∑ j : Fin (mC D + 1), ‖(nodeW D j : ℂ)‖, fun θ hθ ↦ by
      rw [tdC1, norm_mul]
      exact mul_le_mul ((ci.JFO_le x θ hθ).trans (le_abs_self _))
        (Finset.single_le_sum (f := fun j : Fin (mC D + 1) ↦ ‖(nodeW D j : ℂ)‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ θ.2.1)) (norm_nonneg _) (abs_nonneg _)⟩
  tube_eq := (ae_cond_mem₀ L.measurableSet_𝔅.nullMeasurableSet).mono
    fun x hx z hz ↦ td_tube_eq c hCE hA i L x (ci.V_le x hx) z hz
    fun θJ ↦ by
      obtain ⟨K, hK⟩ := ci.JFA_bdd z hz θJ
      exact ⟨|K| * |ci.CO x|, fun Λ hΛ ↦ by
        rw [norm_mul]
        exact mul_le_mul ((hK Λ hΛ).trans (le_abs_self _))
          ((ci.JFO_le x (Λ, (0, θJ)) hΛ).trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _)⟩
  φ := ci.φ
  measurable_φ := ci.measurable_φ
  q_le_φ := ci.q_le_φ
  cost_le := ci.cost_le

end New.Strip34.Cover
