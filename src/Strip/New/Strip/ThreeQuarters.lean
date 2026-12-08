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

set_option autoImplicit false

/-!
# The Galois-free strip `Re s > 3/4`, conditional on named hypotheses (stage 1, second split)

`New.Strip34.dirichletL_ne_zero_three_quarters` and `New.Strip34.riemannZeta_ne_zero_three_quarters`
are proved from the bundle `New.Strip34.Hypotheses`, given as an explicit argument, and nothing
else: this file has no `sorry`. The constants are `κ⋆ = New.Strip34.oneSchurConstants`, at the one
kernel piece `ψ = 1`, and

* (i) `New.Strip34.SchurPerLetterHypothesis κ⋆` is a theorem
  (`New.Strip34.schurPerLetterHypothesis_one`): at `ψ = 1` the per-letter Schur bound on balls is
  the field `hasSchurBound` of the Bessel system, with letter constant `2b⁵`;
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

/-! ### Hypothesis (i) at the one kernel piece `ψ = 1` -/

/-- **The constants `κ⋆`** at the one kernel piece: a piece `(ψ, R)` is admissible when `1 ≤ R`
and `ψ = 1`. The letter constant is `2b⁵`, the mass constant `(1 + exp (r / (3000 n²)))² |I| / deg`.
-/
def oneSchurConstants : SchurConstants where
  piece _ D _ ψ R := 1 ≤ R ∧ ψ = 1
  B _ D _ _ _ _ := 2 * D.b ^ 5
  𝔇 _ D v _ _ := ENNReal.ofReal ((1 + Real.exp (D.shape.r / (3000 * D.shape.n ^ 2))) ^ 2 /
    (D.filling.besselSystem v).deg) * Fintype.card (D.filling.besselSystem v).Index

/-- **Hypothesis (i) holds for `κ⋆`**: at `ψ = 1` the cut function is the Bessel function itself,
and its per-letter Schur bound is the field `hasSchurBound` of the Bessel system at `P = 2b⁵ ≥ b⁵`,
restricted to balls; `|I| / deg ≤ 𝔇` since `(1 + exp x)² ≥ 1`. -/
theorem schurPerLetterHypothesis_one : SchurPerLetterHypothesis oneSchurConstants := by
  rintro P D - v ψ R ⟨-, rfl⟩
  set X := D.filling.besselSystem v
  have hb : 0 < D.b := Real.exp_pos _
  have hdeg := X.deg_pos
  refine ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _), ?_⟩
  obtain ⟨V, hWV, hV⟩ := X.hasSchurBound (2 * D.b ^ 5) (by
    change D.b ^ 5 ≤ 2 * D.b ^ 5; linarith [pow_pos hb 5])
  refine ⟨V, ?_, fun w ↦ ⟨(hV w).1, (hV w).2.1, fun hw φ hφ _ ↦ ?_⟩⟩
  · rw [← hWV]; ext y : 1; simp [BesselSystem.pieceFn_apply]
  · refine ((hV w).2.2 hw φ hφ).trans (mul_le_mul' ?_ le_rfl)
    simp only [oneSchurConstants, List.map_const', List.prod_replicate, ← pow_mul]
    refine mul_le_mul' le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    rw [inv_eq_one_div]
    refine div_le_div_of_nonneg_right ?_ hdeg.le
    exact one_le_pow₀ (by linarith [Real.exp_pos (D.shape.r / (3000 * D.shape.n ^ 2))])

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
