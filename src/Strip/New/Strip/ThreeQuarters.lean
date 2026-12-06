module

import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Strip.Lib.General.Analysis.PackingAndSobolev
import Strip.New.Reduction.OneSidedBound
import Strip.New.Spanning.Bessel.FillingData
public import Strip.New.Spanning.Bessel.SobolevBound
public import Strip.New.Spanning.RemainingTerms.OpenCellLedger
import Strip.New.Spanning.Unfolding.Moments
public import Strip.New.Strip.LetterBudget
public import Strip.New.Strip.Linear
public import Strip.New.Strip.LoewnerNet
public import Strip.New.Strip.RotatedCover
import Strip.New.Strip.SchurCore
public import Strip.New.Strip.SchurKZ
public import Strip.New.Strip.SchurSplit

set_option autoImplicit false

/-!
# The Galois-free strip `Re s > 3/4`, conditional on named hypotheses (stage 1, second split)

`New.Strip34.dirichletL_ne_zero_three_quarters` and `New.Strip34.riemannZeta_ne_zero_three_quarters`
are proved from the bundle `New.Strip34.Hypotheses`, given as an explicit argument, and nothing
else: this file has no `sorry`. The bundle is: a scale assignment `Λhat` and a remainder constant
`N`, with constants `κ⋆ = New.Strip34.flSchurConstants Λhat N` and

* (i) `New.Strip34.RemainderConstHypothesis N` (Definition 3.3). With the isotypic core, now the
  theorem `New.Strip34.isotypicCoreHypothesis` (`Strip.New.Strip.SchurCore`), it gives
  `New.Strip34.SchurSpectralHypothesis N` (spectral, no cut pieces: the remainder projection
  `Q = 1 - P_{Λs}` commutes with right translation and kills `∑ IsoSpan`, and the split of
  Proposition 3.6 holds with `N`). Theorem S (`New.BesselSystem.hasSchurBoundPerLetterOn_pieceFn`,
  proved) turns it into `New.Strip34.SchurPerLetterHypothesis κ⋆`
  (`New.Strip34.schurPerLetterHypothesis_flSchurConstants`): the per-letter Schur bound on balls
  for every piece with (P1)–(P4) — `1 ≤ R`, an admissible cut (`New.IsAdmissibleCut`), FL-T at the
  empty word only (`New.CutApprox`) and the gate `N R · deg · ϑ ≤ 1`;
* (ii) the geometric inputs, each a named Prop: (a) `New.Strip34.LoewnerNetCountHypothesis` (the
  Löwner net count) is now a theorem (`New.Strip34.loewnerNetCount`, from
  `New.RealPlace.exists_loewnerNet`) and is no longer in the bundle; (b) `New.Strip34.SliceModelHypothesis κ` (slice model /
  containment: reordered cell covers with letter rows whose sub-piece matrices come from the nets),
  (c) `New.Strip34.MassCaptureHypothesis κ` (the reduced mass is at most `New.pairingBoundSq₃`).
  (b) and (c) are no longer in the bundle: the old (c) was false; the bundle uses the
  merged existential `New.Strip34.SliceMassHypothesis κ`.
  They give `New.Strip34.CellLiftHypothesis κ` (`New.Strip34.cellLiftHypothesis_of`): the letter
  part of the Theorem A/B constant is discharged by (LB) (`New.RealPlace.liftConst_le_det`).

Theorem A (`New.RealPlace.lintegral_lift_integral_le`) and Theorem B for one cell
(`New.BesselSystem.isCutCellBound_of_columns`) are proved in `Strip.New.Strip.PerLetter`; together
they give the stage-1 `New.Strip34.CellCoverHypothesis` (`New.Strip34.cellCoverHypothesis`).

Theorem C is proved: `New.BesselSystem.enorm_integral_piKernel_cut_le_of_cellCover`, and at
the filling `New.Filling.HasCellCovers.hasOpenCellPairing₃`; so `New.Strip34.OpenCellHypothesis` is
now a theorem of the bundle (`New.Strip34.openCellHypothesis`).

F1 (`∑_s |ψ_U^♮(s)|² ≤ 2`) is no longer a hypothesis: `New.Filling.reducedCharMeanBound` proves it
for all admissible filling data by Lemma R on the radical level
(`New.Floors.IntegralPlace.IsLargeLatticeData.exists_volume_stableProducts_le_of_isRadical`) and the
`K`-restricted shell bound with rank `t + 10⁷ n³ ≤ k`
(`New.Floors.IntegralPlace.IsLargeLatticeData.setLIntegral_integral_sq_le_main_add_error`); see
`New.Strip34.finiteShell`.

Everything else is proved: the `n³` product bound (`New.Filling.prod_pairingBoundSq₃_le`), the fork
`New.Filling.OpenCellLedger` / `New.Filling.IsQuartic`, the ungated filling `New.Data.filling`, the
budget at `strip34` (`New.Data.mainAmount_le_budget_strip34`) and the generic star inequality
(`New.Strip.star_inequality_of_budget`).

Layout:
* §0 the profile `⟨4, 3, 10⟩` and the gap;
* §1 (moved to `Strip.New.Strip.PerLetter`: L3a–d, `SchurLeOn`, Theorems A and B);
* §2 Theorem M (proved: pure linear algebra);
* §3 shapes of the spectral statements over an interface (definitions only, not used by §4);
* §4 the hypotheses and the wiring to `Re s > 3/4`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix Real Fintype Set Function

namespace New

/-! ## §0 The profile `⟨4, 3⟩` -/

/-! ## §2 Theorem M concretely

Indices `0, …, 2ϱ + 1` are written as pairs `(b, ±)`, `b ≤ ϱ`: `μ₊ b = μ_{2b}`, `μ₋ b = μ_{2b+1}`.
`E_*` is `{ψ_i = w_i q(μ_i) : deg q < ϱ}`; the moment identities are
`∑_b (w₊ b² μ₊ b ^ c - w₋ b² μ₋ b ^ c) = 0` for `c < 2ϱ`. The oriented adjacent frame leaves out the
pair `m`; `(Φ(t)ψ)_b = (t₊ b ψ₊ b - t₋ b ψ₋ b)/√2` for `b ≠ m`. -/

/-! ## §3 The spectral statements, over an interface

The source has none of: the Plancherel decomposition of `L²(S∖G)` (or `L²(R∖G)`), the masses
`ρ_{ψV}(π′)`, the formal degrees `d′`, the shift `sh(π′)`, the class-one Jacquet functional, the
Flensted-Jensen coefficient `c_λ`, the polynomial algebra `𝒫^S` with its `E`-degree. They are fields
of `FLInterface` below. **This is mismatch class "missing definition"**: the statements in this
section are *shapes*, not faithful formalisations. -/

/-- The objects of the FL route that the source lacks, for one place and one term (base point
`Z₀`). -/
structure FLInterface where
  /-- `n = ϱ + 1` and the rank `r = k + 2n - 1`; `k`, `b` the source's sizes. -/
  n : ℕ
  r : ℕ
  k : ℕ
  b : ℝ
  /-- The gap `h` the consumer carries (`D.gap = 2 r¹⁰`). -/
  gap : ℕ
  /-- The pieces `ψ` of the partition (bulk, outer `ψ_{∞,j}`, far). -/
  Piece : Type
  /-- Words `w` of right derivatives `V_w` (letters `(a, b)`). -/
  Word : Type
  wordLength : Word → ℕ
  /-- Tempered `π′` in the support of `Ind`; `IsDiscrete`, the shift `sh`, the `T`-window. -/
  Rep : Type
  IsDiscrete : Rep → Prop
  shift : Rep → ℕ
  inWindow : Rep → Prop
  /-- `μ_Pl`-almost everywhere. -/
  plancherelAE : (Rep → Prop) → Prop
  /-- `ρ_{ψ V_w}(π′)`, `D_{V_w}`, `D_F`. -/
  mass : Piece → Word → Rep → ℝ
  DV : Word → ℝ
  DF : ℝ
  /-- `‖V_w‖²`, `‖F‖²`, and the best `L²` error `E_t(ψ; V_w)² = inf_{p ∈ 𝒫^S_{<t}} ‖(ψ - p)V_w‖²`. -/
  normSqV : Word → ℝ
  normSqF : ℝ
  approxErrSq : Piece → Word → ℕ → ℝ
  /-- `‖P_{≥t}(ψ V_w)‖²`. -/
  highShiftSq : Piece → Word → ℕ → ℝ
  /-- `IsBulk ψ`: `ψ` is a bulk piece `ψ_i` (Theorem J applies). -/
  IsBulk : Piece → Prop
  /-- `κ₀(s)` of the source argument. -/
  kappa0 : ℝ → ℝ
  /-- The paper hypotheses P1–P4, L2, L4, L5, O1–O4 of the source argument, as opaque propositions. -/
  hyps : Prop

namespace FLInterface

variable (X : FLInterface)

/-- **Theorem J** (Jackson approximation, bulk pieces): for bulk pieces, `t ≤ t_max = c′/(3000 n²)`,
`c′ = h - 2|w|`:
`E_t(ψ;V_w)² ≤ A_J² e^{-2 (t/Ω_J)^{1/2}} ‖V_w‖² + e^{-r⁴/400} ‖F‖²`, `Ω_J ≤ C_J n^{12.5} log²(n+1)`,
`log A_J ≤ C_A n² log(n+1)`. -/
def ThmJ (CJ CA : ℝ) : Prop :=
  ∀ (ψ : X.Piece), X.IsBulk ψ → ∀ (w : X.Word) (t : ℕ), X.wordLength w ≤ 2 * X.n ^ 2 → 1 ≤ t →
    (t : ℝ) ≤ ((X.gap : ℝ) - 2 * X.wordLength w) / (3000 * X.n ^ 2) →
    X.approxErrSq ψ w t ≤
      exp (2 * CA * X.n ^ 2 * log (X.n + 1)) *
          exp (-2 * √(t / (CJ * (X.n : ℝ) ^ (25 / 2 : ℝ) * log (X.n + 1) ^ 2))) * X.normSqV w +
        exp (-(X.r : ℝ) ^ 4 / 400) * X.normSqF

end FLInterface

/-! ## §4 Wiring to `Re s > 3/4` -/

namespace Strip34

open DirichletCharacter Filter Data

/-- **The open-cell hypothesis (stage 0).** At every datum `D` of the profile `strip34`, the filling
`D.filling` satisfies the one-pairing bound of the open cell with the `n³` local constant
`pairingBoundSq₃ γ deg ρ d = (ρ^(12n)/𝗀)^(10¹⁵ n) · ρ^(10¹⁵ n²) · d²/(deg c_G (𝗀/2)^(k−1))`
(`New.Filling.HasOpenCellPairing`): for `γ`, `y'` with `y'`, `γ⁻¹ y'` in the boxes and a weight `φ`
as there, `‖∫ φ · W♭(y) ⊗ W♭(γ⁻¹y)^*‖ ≤ (∏_v pairingBoundSq₃(γ_v))^(1/2) + ∫ ‖φ‖ ‖K_full − K_cut‖`.

This is Theorem C of the paper argument (proved on paper: a sum over cut pieces
of Theorem B) with the local open-cell constant (any `564 e₃ + 37 e₃′ + 276 ≤ 10¹⁸` works; here
`e₃ = e₃′ = 10¹⁵`, generous by three orders over the ledger, ≈ 10⁶ n³). Its inputs on paper:
* spectral — FL-T per letter in `SchurLeOn` form, Theorem K
 and rapid decay `RealPlace.RapidDecay 𝔰 C D` with `log C ≤ A r² log r`
  (P1c), which replaces the
  ball volume in the remainder and removes the per-place `1/x_v` loss;
* geometric — the dual-frame bound (DF) for the letter and mass budgets (LB), (MB)
  (open).
Theorem C is formalised (`New.Strip34.openCellHypothesis`, from `CellCoverHypothesis`); Theorems A and
B with the chart and letter rows are not. At every other profile the corresponding statement with
`pairingBoundSq` is a theorem (`New.Filling.hasOpenCellPairing_pairingBoundSq`). -/
def OpenCellHypothesis : Prop :=
  ∀ (P : Parameters) (D : Data P), D.profile = .strip34 →
    D.filling.HasOpenCellPairing fun v γ ↦
      pairingBoundSq₃ γ (D.filling.besselSystem v).deg D.filling.frameBoxRadius
        (Fintype.card (D.filling.besselSystem v).Index)

/-- **F1, the finite-shell bound, proved.** At every datum `D` the mean `ψ_U^♮` of the reduced
character over conjugates satisfies `∑_s |ψ_U^♮(s)|² ≤ 2` (`New.Filling.ReducedCharMeanBound`). This
was the stage-0 hypothesis `FiniteShellHypothesis`; it is now the instance
`New.Filling.reducedCharMeanBound` (Lemma R on the radical level and the mass integral restricted to
`K`, rank condition `t + 10⁷ n³ ≤ k`, from `pow_three_le_k`). -/
theorem finiteShell {P : Parameters} (D : Data P) : D.filling.ReducedCharMeanBound := inferInstance

/-- **The spectral constants** of the per-letter Schur input: for each datum `D`, place `v`, cut
piece `ψ` and radius `R`, an admissibility predicate `piece` (which pieces and radii the input covers:
on paper the kernel pieces with the tube radii) and the per-letter constants
`B`, `𝔇`. The constants of the specification are **`B_l = 2b⁵ + 2Λ_l`** (`Λ` the symmetric
scales of the cut) and **`𝔇 = C_𝔇 · |I| / deg`** with `C_𝔇 = (1 + exp (r / (3000 n²)))²`; `𝔇 = |I| / deg`
exactly (the earlier reading) is not claimed: `C_𝔇 ≥ max_{l′} deg / d(l′) ≥ 1`. -/
structure SchurConstants where
  piece : ∀ (P : Parameters) (D : Data P), NumberField.InfinitePlace D.E → C(D.shape.G₁, ℝ) →
    ℝ → Prop
  B : ∀ (P : Parameters) (D : Data P), NumberField.InfinitePlace D.E → C(D.shape.G₁, ℝ) → ℝ →
    D.shape.EntryIndex → ℝ
  𝔇 : ∀ (P : Parameters) (D : Data P), NumberField.InfinitePlace D.E → C(D.shape.G₁, ℝ) → ℝ →
    ENNReal

/-- **(i) The spectral input: FL-T per letter in `SchurLeOn` form**
(PL-Schur). For every admissible cut piece `ψ` and radius `R`, the cut
function `ψ · W` of `D.filling.besselSystem v` has the per-letter Schur bound on the ball `‖y‖ ≤ R`
(`New.RealPlace.HasSchurBoundPerLetterOn`) with the constants `B`, `𝔇 < ∞` of `κ`. Rapid decay and
the discrete split enter only in the proof of this statement. -/
def SchurPerLetterHypothesis (κ : SchurConstants) : Prop :=
  ∀ (P : Parameters) (D : Data P), D.profile = .strip34 →
    ∀ (v : NumberField.InfinitePlace D.E) (ψ : C(D.shape.G₁, ℝ)) (R : ℝ), κ.piece P D v ψ R →
      κ.𝔇 P D v ψ R ≠ ⊤ ∧
      RealPlace.HasSchurBoundPerLetterOn R ((D.filling.besselSystem v).pieceFn ψ)
        (D.filling.besselSystem v).rep (κ.B P D v ψ R) (κ.𝔇 P D v ψ R)

/-! ### Hypothesis (i) restated: the spectral facts and FL-T at the empty word -/

open DiscreteSeries in
/-- The full function of a discrete series Bessel system is fixed by `deg · c_l`: the converse of
`New.IsBesselFunction.integral_dsKernel_mul_eq_of_convolve_eq` (W2). -/
lemma _root_.New.IsBesselFunction.convolve_dsIdem_eq_of_integral_dsKernel_mul {𝔰 : Shape}
    {ε : 𝔰.BesselIndex → ℤˣ} [UnitarySignFrame 𝔰 ε] {I : Type}
    [Fintype I] [DecidableEq I] {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ}
    {F : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : IsBesselFunction rep F) {l : HCParam ε} {A : ℕ}
    (h_gap : l.HasLargeGap A)
    (h : ∀ (y : 𝔰.G₁) (j : I),
      ∫ g : USign ε, l.dsKernel g * F (y * frameEquiv.symm g) j = F y j) :
    convolve F (fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) = F := by
  have h_ker : IsIdempotentKernel fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g :=
    isIdempotentKernel_dsCoeffInFrame h_gap
  have h_inv (g : 𝔰.G₁) :
      l.formalDegree * l.dsCoeffInFrame g⁻¹ = l.dsKernel (frameEquiv g) :=
    (h_ker.apply_inv g).trans (by simp [HCParam.dsKernel, HCParam.dsCoeffInFrame])
  funext y
  ext j
  calc convolve F (fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) y j
      = ∫ g : 𝔰.G₁, ((l.formalDegree * l.dsCoeffInFrame g⁻¹) • F (y * g)) j :=
        eval_integral_piLp (hF.integrable_smul h_ker.integrable.comp_inv y).eval_piLp j
    _ = ∫ g : USign ε, l.dsKernel g * F (y * frameEquiv.symm g) j := by
        simp [← integral_comp_frameEquiv (J := 𝔰.J₁), h_inv]
    _ = F y j := h y j

/-- **The spectral input of hypothesis (i)** (Facts 3.1,
Lemma 3.2, Proposition 3.6), with an `L²`-remainder constant `N` (Definition 3.3; on paper
`N R = μ(B_R)` by Lemma 3.4 (1), or the rapid-decay constant of Lemma 3.4 (2)): at every datum and
place, for every finite set `Λs` of parameters of one order with `HasLargeGap (10 r⁵)`, there is
a remainder projection `Q` (on paper `1 - P_{Λs}`, the projection onto `(⊕_{l ∈ Λs} 𝓗(l))^⊥`)
which commutes with right translation and kills `∑ IsoSpan(l)` (`New.IsSpectralRemainder`), and
for every `R ≥ 1`, `N R ≥ 0` and the split `New.SpectralSplitOn` holds (S2 + SC, S3, Lemma 3.2 and
`N`). Nothing here refers to a cut piece. -/
def SchurSpectralHypothesis (N : ∀ (P : Parameters) (D : Data P), ℝ → ℝ) : Prop :=
  ∀ (P : Parameters) (D : Data P), D.profile = .strip34 → ∀ (v : NumberField.InfinitePlace D.E)
    (Λs : Finset (HCParam (D.signsY 0 · : D.shape.BesselIndex → ℤˣ))),
    (∀ l ∈ Λs, l.HasLargeGap (10 * D.shape.r ^ 5)) →
    (∀ l ∈ Λs, ∀ l' ∈ Λs, ∀ i j, l i < l j ↔ l' i < l' j) →
    ∃ Q : BesselL2 D.shape (D.filling.besselSystem v).Index →L[ℂ]
        BesselL2 D.shape (D.filling.besselSystem v).Index,
      IsSpectralRemainder (D.filling.besselSystem v).rep Λs Q ∧
      ∀ R : ℝ, 1 ≤ R → 0 ≤ N P D R ∧ SpectralSplitOn (D.filling.besselSystem v).rep Λs Q (N P D R) R

/-- **The constants `κ⋆`.** `Λhat` is the scale assignment
(per piece, symmetric scales of an admissible cut), `N` the remainder constant. A piece `(ψ, R)` is
admissible when (P1) `1 ≤ R`; (P2) `ψ` is an admissible cut with scales `Λhat ψ`
(`New.IsAdmissibleCut`, derivative bounds to order `4n²`); (P3) FL-T at the **empty word only**:
`CutApprox ψ Λs ϑ` for a finite set `Λs` of one order with `HasLargeGap (10 r⁵)`, with
`deg ≤ C · d(l)` on `Λs` and `C ≤ exp (r / (1500 n²))` (on paper Proposition 7.1 for
`Λs = Λ_{t⋆+1}(l₀)`); (P4) the gate `N R · deg · ϑ ≤ 1`. The letter constant is `2b⁵ + 2Λ_l`, the
mass constant `(1 + exp (r / (3000 n²)))² |I| / deg`. -/
def flSchurConstants
    (Λhat : ∀ (P : Parameters) (D : Data P), NumberField.InfinitePlace D.E → C(D.shape.G₁, ℝ) →
      D.shape.EntryIndex → ℝ)
    (N : ∀ (P : Parameters) (D : Data P), ℝ → ℝ) : SchurConstants where
  piece P D v ψ R := 1 ≤ R ∧ IsAdmissibleCut ψ (Λhat P D v ψ) ∧
    ∃ (Λs : Finset (HCParam (D.signsY 0 · : D.shape.BesselIndex → ℤˣ))) (C ϑ : ℝ),
      (∀ l ∈ Λs, l.HasLargeGap (10 * D.shape.r ^ 5)) ∧
      (∀ l ∈ Λs, ∀ l' ∈ Λs, ∀ i j, l i < l j ↔ l' i < l' j) ∧
      0 ≤ C ∧ C ≤ Real.exp (D.shape.r / (1500 * D.shape.n ^ 2)) ∧
      (∀ l ∈ Λs, (D.filling.besselSystem v).deg ≤ C * l.formalDegree) ∧
      0 ≤ ϑ ∧ CutApprox (D.filling.besselSystem v) ψ Λs ϑ ∧
      N P D R * (D.filling.besselSystem v).deg * ϑ ≤ 1
  B P D v ψ _ l := 2 * D.b ^ 5 + 2 * Λhat P D v ψ l
  𝔇 P D v _ _ := ENNReal.ofReal ((1 + Real.exp (D.shape.r / (3000 * D.shape.n ^ 2))) ^ 2 /
    (D.filling.besselSystem v).deg) * Fintype.card (D.filling.besselSystem v).Index

/-- **Theorem 8.1**: the spectral input gives hypothesis (i) for `κ⋆`, at every scale assignment
(Theorem S, `New.BesselSystem.hasSchurBoundPerLetterOn_pieceFn`, with `B = 2b⁵ ≥ B⋆`, `√C ≤
exp (r / (3000 n²))` and the gate `√(N deg ϑ) ≤ 1`). -/
theorem schurPerLetterHypothesis_flSchurConstants (Λhat) (N) (hN : SchurSpectralHypothesis N) :
    SchurPerLetterHypothesis (flSchurConstants Λhat N) := by
  intro P D hD v ψ R hpiece
  obtain ⟨hR, hψ, Λs, C, ϑ, hgap, hord, hC0, hCexp, hC, hϑ0, hϑ, hgate⟩ := hpiece
  set X := D.filling.besselSystem v
  refine ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _), ?_⟩
  obtain ⟨Q, hQ, hsplit⟩ := hN P D hD v Λs hgap hord
  obtain ⟨hN0, hsp⟩ := hsplit R hR
  -- the system: W2, gap, entry bound
  have hDS := D.isDiscreteSeriesBessel_filling_besselSystem v
  have hgap0 : (toHCParam (D.signsY 0 · : D.shape.BesselIndex → ℤˣ) (D.paramW v)).HasLargeGap
      (D.r ^ 7) := (D.hasGap_signsY_paramW v).mono D.nat_le_of_hasLogBound
  have hL : ∀ a : D.shape.BesselIndex,
      |(toHCParam (D.signsY 0 · : D.shape.BesselIndex → ℤˣ) (D.paramW v)) a| ≤ ↑(3 * D.a) :=
    D.abs_paramW_le v
  have hconv := (X.isCutPair.isBesselFunction .full).convolve_dsIdem_eq_of_integral_dsKernel_mul hgap0
    hDS.integral_dsKernel_mul
  -- `B⋆ ≤ 2 b⁵`
  have hb5 : ((D.shape.r : ℝ) + 1) ^ 4 * (((3 * D.a : ℕ) : ℝ) + D.shape.r + 1 +
      ((2 * D.shape.n ^ 2 : ℕ) : ℝ)) ≤ D.b ^ 5 := D.le_of_hasLogBound
  have hB : ((((D.shape.r + 1) ^ 4 * (3 * D.a + D.shape.r + 1 + 4 * D.shape.n ^ 2) : ℕ) : ℝ)) ≤
      2 * D.b ^ 5 := by
    push_cast at hb5 ⊢
    have h1 : (0 : ℝ) ≤ ((D.shape.r : ℝ) + 1) ^ 4 := by positivity
    have h2 : (0 : ℝ) ≤ (D.shape.n : ℝ) ^ 2 := by positivity
    have h3 : (0 : ℝ) ≤ 3 * (D.a : ℝ) + D.shape.r + 1 := by positivity
    nlinarith [mul_nonneg h1 h2, mul_nonneg h1 h3]
  have hS := X.hasSchurBoundPerLetterOn_pieceFn hgap0 hL hconv hψ hB hQ hC0 hC hϑ0 hϑ hN0 hsp
  refine hS.mono_const ?_
  -- the constant
  have hdeg := X.deg_pos
  have hn : (D.shape.n : ℝ) ≠ 0 := by positivity
  have hsC : √C ≤ Real.exp (D.shape.r / (3000 * D.shape.n ^ 2)) := by
    have e : Real.exp (D.shape.r / (1500 * D.shape.n ^ 2)) =
        Real.exp (D.shape.r / (3000 * D.shape.n ^ 2)) ^ 2 := by
      rw [← Real.exp_natCast_mul]; congr 1; field_simp; ring
    calc √C ≤ √(Real.exp (D.shape.r / (1500 * D.shape.n ^ 2))) := Real.sqrt_le_sqrt hCexp
      _ = Real.exp (D.shape.r / (3000 * D.shape.n ^ 2)) := by
        rw [e, Real.sqrt_sq (Real.exp_pos _).le]
  have hsg : √(N P D R * X.deg * ϑ) ≤ 1 :=
    (Real.sqrt_le_sqrt hgate).trans_eq Real.sqrt_one
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  refine div_le_div_of_nonneg_right ?_ hdeg.le
  have := add_le_add hsC hsg
  nlinarith [Real.sqrt_nonneg C, Real.sqrt_nonneg (N P D R * X.deg * ϑ)]

/-! ### The geometric input split into named parts (stage 1, letter part discharged) -/

/-- **The isotypic core** (Lemmas S2 and S3 of the isotypic argument; a theorem, `isotypicCoreHypothesis`): at every datum and place, for every finite set `Λs` of
parameters of one order with `HasLargeGap (10 r⁵)`, `New.IsotypicCore` holds: every `G ∈ IsoSpan(l)`
has `SchurLe G (‖G‖² / d(l))`, and `IsoSpan(l) ⊥ IsoSpan(l')` for `l ≠ l'`. No constants. -/
def IsotypicCoreHypothesis : Prop :=
  ∀ (P : Parameters) (D : Data P), D.profile = .strip34 → ∀ (v : NumberField.InfinitePlace D.E)
    (Λs : Finset (HCParam (D.signsY 0 · : D.shape.BesselIndex → ℤˣ))),
    (∀ l ∈ Λs, l.HasLargeGap (10 * D.shape.r ^ 5)) →
    (∀ l ∈ Λs, ∀ l' ∈ Λs, ∀ i j, l i < l j ↔ l' i < l' j) →
    IsotypicCore (D.filling.besselSystem v).rep Λs

/-- **The isotypic core holds** (`New.isotypicCore_of_gap`: S2 from S1 and Schur's bound on
`G₁`, S3 from the `K`-type vanishing of `c_λ`). -/
theorem isotypicCoreHypothesis : IsotypicCoreHypothesis :=
  fun _ _ _ _ _ hgap hord ↦ isotypicCore_of_gap hgap hord

/-- **The remainder constant** (Definition 3.3): for `R ≥ 1`, `N R ≥ 0` is an `L²`-remainder
constant at radius `R` on `ℋ` (on paper Lemma 3.4 (2), rapid decay; Lemma 3.4 (1) gives the
volume constant as a theorem, `remainderConstHypothesis_volConst`). -/
def RemainderConstHypothesis (N : ∀ (P : Parameters) (D : Data P), ℝ → ℝ) : Prop :=
  ∀ (P : Parameters) (D : Data P), D.profile = .strip34 → ∀ (v : NumberField.InfinitePlace D.E),
    ∀ R : ℝ, 1 ≤ R → 0 ≤ N P D R ∧ IsRemainderConst (D.filling.besselSystem v).rep (N P D R) R

lemma fiftyFive_le_shape_r {P : Parameters} (D : Data P) : 55 ≤ D.shape.r := by
  have h1 : D.m ≤ D.r + 1 := D.nat_le_of_hasLogBound
  have h2 := D.ten_thousand_le_m
  have h3 : D.shape.r = D.r := D.card_rowIndex
  omega

/-- **Satisfiability**: the volume constant `μ(B_R) ≤ (2nr)^{2n²} R^{2nr}` is a remainder constant
(Lemma 3.4 (1)), so `RemainderConstHypothesis` is a theorem for `N = volConst`. -/
theorem remainderConstHypothesis_volConst :
    RemainderConstHypothesis (fun _ D R ↦ volConst D.shape R) :=
  fun _ D _ _ R hR ↦ ⟨volConst_nonneg _ (by linarith), isRemainderConst_volConst
    (fiftyFive_le_shape_r D) R⟩

/-- **Proposition 3.6 at every datum**: the isotypic core and a remainder constant give the old
spectral input, with the concrete `Q = specQ` (Lemma 3.2: `isSpectralRemainder_specQ`). -/
theorem schurSpectralHypothesis_of_core {N : ∀ (P : Parameters) (D : Data P), ℝ → ℝ}
    (hcore : IsotypicCoreHypothesis) (hN : RemainderConstHypothesis N) :
    SchurSpectralHypothesis N := by
  intro P D hD v Λs hgap hord
  refine ⟨specQ _ Λs, isSpectralRemainder_specQ Λs, fun R hR ↦ ⟨(hN P D hD v R hR).1, ?_⟩⟩
  exact spectralSplitOn_specQ (fun l hl ↦ ⟨_, hgap l hl⟩) (hcore P D hD v Λs hgap hord)
    (hN P D hD v R hR).2

/-- **The ledger input** of the 3/4 chain: an open-cell ledger (`New.Filling.OpenCellLedger`) at every
datum of the profile `strip34`. The old bundle `Hypotheses` gives it through Theorem C and
`OpenCellLedger.ofPairing₃` (`Hypotheses.ledger`); the averaged bundle `HypothesesAvg`
(`Strip.New.Strip.AveragedCellCover`) through the averaged Theorem C and `OpenCellLedger.ofPairingRem₃`. -/
def LedgerHypothesis : Prop :=
  ∀ (P : Parameters) (D : Data P), D.profile = .strip34 → Nonempty D.filling.OpenCellLedger

/-! ### The 3/4 chain from the ledger input -/

/-- **The star inequality at `strip34`**, from the hypotheses: the ledger comes from
`CellCoverHypothesis` through Theorem C (`openCellHypothesis`) and the `n³` product bound, F1 from `finiteShell` (proved), and the
budget is `New.Data.mainAmount_le_budget_strip34`. -/
theorem star_inequality_of_ledger (h : LedgerHypothesis) {P : Parameters} (D : Data P)
    (hD : D.profile = .strip34) : D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5 := by
  letI : D.filling.OpenCellLedger := (h P D hD).some
  haveI : D.filling.ReducedCharMeanBound := finiteShell D
  exact New.Strip.star_inequality_of_budget D (D.mainAmount_le_budget_strip34 hD)

/-- **The main inequality at `strip34`** from the ledger input: every datum of the profile
`strip34` satisfies `m · rem ≤ f a log⁵ b` (`star_inequality_of_ledger`). -/
theorem hasMainInequality_of_ledger (h : LedgerHypothesis) :
    ExponentProfile.strip34.HasMainInequality :=
  fun D hD ↦ star_inequality_of_ledger h D hD

/-- The edge of the half-plane at `strip34` is `1 - 1/4 = 3/4`. -/
lemma one_sub_inv_mDen_strip34 : (1 : ℝ) - 1 / (ExponentProfile.strip34.mDen : ℝ) = 3 / 4 := by
  norm_num [ExponentProfile.strip34]

/-- **Zero-free strip `Re s > 3/4`**, conditional on the ledger input. This is the generic
`New.ExponentProfile.HasMainInequality.dirichletL_ne_zero` at the profile `strip34` (`μ = 4`), as
for the other strips (`New.Strip.dirichletL_ne_zero_of_one_sub_inv_lt`). -/
theorem dirichletL_ne_zero_three_quarters_of_ledger (h : LedgerHypothesis) :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      3 / 4 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0 := by
  intro N _ χ s hs h_pole
  exact ExponentProfile.HasMainInequality.dirichletL_ne_zero (hasMainInequality_of_ledger h)
    ExponentProfile.isStandard_strip34 N χ s (one_sub_inv_mDen_strip34 ▸ hs) h_pole

/-- **ζ has no zeros in `Re s > 3/4`**, conditional on the ledger input. -/
theorem riemannZeta_ne_zero_three_quarters_of_ledger (hyp : LedgerHypothesis) (s : ℂ)
    (hs : 3 / 4 < s.re) : riemannZeta s ≠ 0 := by
  have h := dirichletL_ne_zero_three_quarters_of_ledger hyp 1 (1 : DirichletCharacter ℂ 1) s hs
  by_cases hs1 : s = 1
  · subst hs1; exact riemannZeta_one_ne_zero
  · simpa only [DirichletCharacter.LFunction_modOne_eq] using h (Or.inr hs1)

end Strip34

end New

end
