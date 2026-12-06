module

public import Strip.New.Exponents
public import Strip.New.Reduction.ShortAndEnough
public import Strip.New.Reduction.OneSidedBound
public import Strip.New.Reduction.Data.Existence
public import Strip.New.Reduction.Data.Magnitudes
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.ZeroReflection
public import Strip.New.Spanning.Frames.FiniteShells
public import Strip.New.Spanning.Frames.FiniteDepth
public import Strip.New.Spanning.Frames.Depth
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.Star.Real
public import Strip.New.Spanning.Frames.Gains
public import Strip.New.Spanning.Frames.TwoGauges

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option autoImplicit false

/-!
# Galois-free zero-free strips `Re s > 6/7`, `Re s > 5/6` and `Re s > 4/5`

The main inequality is run on admissible data of a strip profile (`ExponentProfile.IsStrip`,
`New.Data.profile`): `ExponentProfile.strip` (`m ≈ x^(1/7)`, `r ≈ e^50 x^(6/7)`),
`ExponentProfile.strip56` (`m ≈ x^(1/6)`, `r ≈ e^50 x^(5/6)`) or `ExponentProfile.strip45`
(`m ≈ x^(1/5)`, `r ≈ e^50 x^(4/5)`). At these scales the main amount fits in the error budget
(`New.Data.mainAmount_le_budget`), so no Galois
input is needed. The proof takes the route S1 + B1:
* S1: Theorem C at the trivial twist is the product formula for one Gram determinant
  (`New.Data.covolume_add_index_nonneg_one`): `0 ≤ c + 2 δ` for any independent family;
* B1: one translate `𝔭 = D.normalizedPoincare 1` has rank at least `(1 - 10 b⁻⁴) dim src` on the
  ramified source forms (`New.Data.le_finrank_range_normalizedPoincare_one`), from the
  near-isometry `New.Data.isNearIsometry_e₀_comp_scaledPoincare`.
So Theorem B (enough forms: the spreading, the second moment, the main-term sieve) is not used.
Theorem A (short forms, small index) is shared with the proof of RH.

The one-sided bound and the criterion that turn the main inequality into a zero-free half-plane are
shared with the proof of RH (`Strip.New.Reduction.OneSidedBound`).

Main results:
* `New.Strip.dirichletL_ne_zero_of_one_sub_inv_lt`: for a strip profile with `m ≈ x^(1/μ)`, no
  Dirichlet `L`-function vanishes in `Re s > 1 - 1/μ`;
* `New.Strip.riemannZeta_ne_zero_of_re_gt`, `New.Strip.dirichletL_ne_zero_of_re_gt`: `Re s > 6/7`;
* `New.Strip.riemannZeta_ne_zero_of_re_gt_five_sixths`,
  `New.Strip.dirichletL_ne_zero_of_re_gt_five_sixths`: `Re s > 5/6`.
The `4/5` statements are in `Strip.New.Strip.FourFifths`; the public names of the three strips of
this file (`ExponentProfile.IsStrip`) are `New.Strip.zeroFree_*` (`SixSevenths`, `FiveSixths`,
`FourFifths`). The fourth strip, `Re s > 3/4` (profile `strip34`), is not an `IsStrip` profile: it
is in `Strip.New.Strip.ThreeQuarters` and `Strip.New.Strip.Cover`, and takes from this file only the
budget at `strip34` (`New.Data.mainAmount_le_budget_strip34`) and the profile-free star inequality
(`New.Strip.star_inequality_of_budget`).
The profiles `strip56` and `strip45` have `k ≈ m⁵` and `k ≈ m⁴` only, so they could not run the
main-term sieve of Theorem B
(`New.Filling.HasMainScale`); the route S1 + B1 does not need it. The remaining terms are paid with
the error unit `uexp₄ = 10¹³ n⁴` (`New.Filling.pow_le_tailScale`).
-/

@[expose] public section

namespace New

open Module in
/-- A near isometry `A` (`New.IsNearIsometry`) with error `ε` has a kernel of dimension at most
`ε dim S`: on `U = ker A` the map `A pr_U` vanishes. -/
lemma IsNearIsometry.finrank_ker_le {S T : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    {A : S →ₗ[ℂ] T} {ε : ℝ} (hA : IsNearIsometry A ε) :
    (finrank ℂ (LinearMap.ker A) : ℝ) ≤ ε * finrank ℂ S := by
  have h_zero : A ∘ₗ orthoProj (LinearMap.ker A) = 0 := by
    refine LinearMap.ext fun x ↦ ?_
    have hx : orthoProj (LinearMap.ker A) x ∈ LinearMap.ker A := by
      simp only [orthoProj]
      exact SetLike.coe_mem _
    simpa using hx
  have h := hA (LinearMap.ker A)
  have h0 : hilbertSchmidtNorm (0 : S →ₗ[ℂ] T) = 0 := by simp [hilbertSchmidtNorm]
  rw [h_zero, h0] at h
  linarith

end New

namespace New.Data

open Submodule Module Real Finset Matrix LevelPlaces.LevelForm LinearMap

variable {P : Parameters}

/-- The profiles of the Galois-free strips: `ExponentProfile.strip` (`Re s > 6/7`, `m ≈ x^{1/7}`),
`ExponentProfile.strip56` (`Re s > 5/6`, `m ≈ x^{1/6}`) and `ExponentProfile.strip45`
(`Re s > 4/5`, `m ≈ x^{1/5}`). For all three, `m r ≈ e⁵⁰ x`. -/
def _root_.New.ExponentProfile.IsStrip (pf : ExponentProfile) : Prop :=
  pf = .strip ∨ pf = .strip56 ∨ pf = .strip45

lemma _root_.New.ExponentProfile.IsStrip.isStandard {pf : ExponentProfile} (h : pf.IsStrip) :
    pf.IsStandard := by
  rcases h with rfl | rfl | rfl
  · exact ExponentProfile.isStandard_strip
  · exact ExponentProfile.isStandard_strip56
  · exact ExponentProfile.isStandard_strip45

/-- **Non-vacuity of the crude target for the strip profiles.** `M ≤ 3E − b` holds for every datum
of the profiles `ExponentProfile.strip`, `ExponentProfile.strip56` and `ExponentProfile.strip45`:
the profile's size bounds give `m k · 25 f b log b + b ≤ 3 f a log⁴ b`, and
`directionAmount ≤ 25 f b log b`. (For the profile of RH, `m k` is about
`x⁴` and the crude target fails.) -/
theorem mainAmount_le_budget (D : Data P) (hpf : D.profile.IsStrip) :
    D.mainAmount ≤ 3 * (D.f * D.a * D.logB ^ 4) - D.b := by
  have h_dir := D.directionAmount_mem_Icc.2
  have h_prod : D.m * D.k * (25 * D.f * D.b * D.logB) + D.b ≤ 3 * (D.f * D.a * D.logB ^ 4) := by
    rcases hpf with h | h | h
    · haveI : Fact (D.profile = .strip) := ⟨h⟩
      exact D.le_of_hasLogBound
    · haveI : Fact (D.profile = .strip56) := ⟨h⟩
      exact D.le_of_hasLogBound
    · haveI : Fact (D.profile = .strip45) := ⟨h⟩
      exact D.le_of_hasLogBound
  have hmk : (0 : ℝ) ≤ D.m * D.k := by positivity
  have : D.mainAmount ≤ D.m * D.k * (25 * D.f * D.b * D.logB) := by
    rw [mainAmount]
    exact mul_le_mul_of_nonneg_left h_dir hmk
  linarith

/-- The budget `M ≤ 3E − b` at the profile `strip34` (`m k ≈ e⁵⁰ x`, as at the other strips). -/
theorem mainAmount_le_budget_strip34 (D : Data P) (h34 : D.profile = .strip34) :
    D.mainAmount ≤ 3 * (D.f * D.a * D.logB ^ 4) - D.b := by
  have h_dir := D.directionAmount_mem_Icc.2
  have h_prod : D.m * D.k * (25 * D.f * D.b * D.logB) + D.b ≤ 3 * (D.f * D.a * D.logB ^ 4) := by
    haveI : Fact (D.profile = .strip34) := ⟨h34⟩
    exact D.le_of_hasLogBound
  have hmk : (0 : ℝ) ≤ D.m * D.k := by positivity
  have : D.mainAmount ≤ D.m * D.k * (25 * D.f * D.b * D.logB) := by
    rw [mainAmount]
    exact mul_le_mul_of_nonneg_left h_dir hmk
  linarith

variable (D : Data P) [D.filling.OpenCellLedger] [D.filling.ReducedCharMeanBound]

/-! ### S1: Theorem C at the trivial twist

At the trivial twist the volume ratio `Z(1) / Z(1)` is `1`. S1 does not call the twisted comparison
`New.TwistedLattice.covolume_add_index_nonneg`: it is the untwisted case, proved directly. It needs
no completion of the family to a basis and no Galois input, being the product formula for the Gram
determinant of the family itself. -/

/-- The trivial `m`-fold twist has modulus of norm `1`, so it is allowed at every prime. -/
lemma isAllowed_targetLattice_one (l : ℕ) : D.targetLattice.IsAllowed l (1 : D.MFoldTwist) := by
  have hQ : (1 : D.MFoldTwist).Q = ∅ := by
    show ((1 : D.MFoldTwist).toTwist).Q = ∅
    rw [MFoldTwist.toTwist_one]
    exact Twist.Q_one
  show l.Coprime (1 : D.MFoldTwist).normQ
  simp [TameChar.normQ, hQ]

/-- **S1: Theorem C at the trivial twist.** A linearly independent family `y` of target forms of
index at most `δ` and covolume at most `c` in the target lattice has `0 ≤ c + 2 δ`: the Gram
determinant `Gram(1)` of `Θ₁ y` is nonzero, its conjugates are at most `exp c`
(`CovolumeLe.norm_map_det_gram_le`) and its valuations are at most `exp (2 δ)` in total
(`heightLe_pow_mul_det_gram`), so by the product formula
(`TauCeti.PrimePadicIso.HeightLe.neg_le_of_norm_map_le`: a nonzero algebraic number cannot be small
at every place) `-2 δ ≤ c`. The Siegel-zero side library applies the same lemma to its
interpolation determinant (`SiegelZeros.Radicands.sum_le_log_factorial_add`). -/
theorem covolume_add_index_nonneg_one {n : ℕ} {y : Fin n → D.targetForms} {δ c : ℝ}
    (hy : LinearIndependent ℂ y) (hδ : D.targetLattice.IndexLe y δ)
    (hc : D.targetLattice.CovolumeLe y c) : 0 ≤ c + 2 * δ := by
  let z : Fin 0 → D.targetForms := Fin.elim0
  have h_indep : LinearIndependent ℂ (Sum.elim y z) :=
    hy.sum_type (linearIndependent_empty_type) (by simp [z])
  let G : ℂ := (gram ℂ (D.targetLattice.lift 1 ∘ Sum.elim y z)).det
  have hG : G ≠ 0 := det_gram_ne_zero_iff_linearIndependent.2
    (h_indep.map' _ (LinearMap.ker_eq_bot.2 (injective_lift_targetLattice 1)))
  have hz : D.targetLattice.CovolumeLe z ((0 : ℕ) * 0) :=
    TwistedLattice.covolumeLe_of_normSqAt_le (z := z) (h := 0) fun i ↦ i.elim0
  have hc' : D.targetLattice.CovolumeLe (Sum.elim y z) (c + 0) := by
    simpa using hc.sumElim hz
  have h_fin : HeightLe (fun ι : PrimePadicIso ↦
      ((‖(1 : ℂ)‖ : ℂ) ^ 2) ^ 0 * (gram ℂ (D.targetLattice.lift ((fun _ ↦ 1) ι) ∘
        Sum.elim y z)).det) (2 * δ) :=
    TwistedLattice.heightLe_pow_mul_det_gram (z := z) hδ
      (fun ι ↦ D.isAllowed_targetLattice_one ι.prime) (γ := fun _ ↦ 1)
      (fun _ i ↦ i.elim0) (fun _ i ↦ i.elim0)
  have h_G : HeightLe (fun _ : PrimePadicIso ↦ G) (2 * δ) := by
    convert h_fin using 2
    simp only [pow_zero, one_mul]
    rfl
  linarith [h_G.neg_le_of_norm_map_le hG hc'.norm_map_det_gram_le]

/-! ### B1: one translate suffices

The near-isometry `e₀ P` (`New.Data.isNearIsometry_e₀_comp_scaledPoincare`) has a kernel of
dimension at most `5 b⁻⁴ D_X`; so the single translate `𝔭 = D.normalizedPoincare 1` has rank at
least `(1 - 10 b⁻⁴) dim src` on the ramified source forms. With S1 this replaces Theorem B (enough
forms: the spreading, the second moment and the main term) in the strip. -/

/-- The kernel of `D.goodPoincare 1 = #Ḡ · e₀ 𝒫` has dimension at most `5 b⁻⁴ D_X`. -/
lemma finrank_ker_goodPoincare_one_le :
    (finrank ℂ (LinearMap.ker (D.goodPoincare 1)) : ℝ) ≤
      5 * (D.b ^ 4)⁻¹ * finrank ℂ D.SourceForm := by
  have h := D.isNearIsometry_e₀_comp_scaledPoincare.finrank_ker_le
  have h_comap : LinearMap.ker (((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀).rangeRestrict ∘ₗ
      D.principalRep (D.spaceY 0) 1 ∘ₗ D.scaledPoincare) =
      (LinearMap.ker (D.goodPoincare 1)).comap D.sourceFormCoords.symm.toLinearMap :=
    D.comap_scaledPoincare_eq_comap_goodPoincare 1 ⊥
  rw [LinearMap.ker_comp, LinearMap.ker_rangeRestrict, map_one, Module.End.one_eq_id,
    LinearMap.id_comp, ← LinearMap.ker_comp, Submodule.comap_equiv_eq_map_symm] at h_comap
  rw [h_comap, LinearEquiv.symm_symm, LinearEquiv.finrank_map_eq,
    ← D.sourceFormCoords.finrank_eq] at h
  exact h

/-- **B1.** The single translate `𝔭 = D.normalizedPoincare 1` has rank at least
`(1 - 10 b⁻⁴) dim src` on the ramified source forms `src = D.ramifiedSourceForms`. -/
theorem le_finrank_range_normalizedPoincare_one :
    (1 - 10 * (D.b ^ 4)⁻¹) * finrank ℂ D.ramifiedSourceForms ≤
      finrank ℂ (D.normalizedPoincare 1).range := by
  let g := D.goodPoincare 1
  let R := D.ramifiedSourceForms
  have h_rank := LinearMap.finrank_range_add_finrank_ker (g ∘ₗ R.subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp] at h_rank
  have h_ker : finrank ℂ ((LinearMap.ker g).comap R.subtype) ≤ finrank ℂ (LinearMap.ker g) := by
    rw [(Submodule.equivMapOfInjective _ R.injective_subtype _).finrank_eq,
      Submodule.map_comap_subtype]
    exact Submodule.finrank_mono inf_le_right
  have h_two : (finrank ℂ D.SourceForm : ℝ) ≤ 2 * finrank ℂ R := by
    exact_mod_cast D.finrank_sourceForm_le_two_mul
  have hb : 0 ≤ 5 * (D.b ^ 4)⁻¹ := by positivity
  have h_ker_le := D.finrank_ker_goodPoincare_one_le
  rw [D.range_normalizedPoincare]
  have h_rank' : (finrank ℂ (R.map g) : ℝ) + finrank ℂ ((LinearMap.ker g).comap R.subtype) =
      finrank ℂ R := by exact_mod_cast h_rank
  have h_ker' : (finrank ℂ ((LinearMap.ker g).comap R.subtype) : ℝ) ≤
      finrank ℂ (LinearMap.ker g) := by exact_mod_cast h_ker
  nlinarith

end New.Data

namespace New.Strip

open Real Finset Data Module Submodule

/-- **The star inequality, from the budget.** For data with an open-cell ledger and the
finite-shell bound F1 (`New.Filling.OpenCellLedger`, `New.Filling.ReducedCharMeanBound`), the main
amount within the budget `3 f a log⁴ b - b` gives `m · rem ≤ f a log⁵ b`. Profile-free. F1 is a
proved instance at every admissible filling (`New.Filling.reducedCharMeanBound`). The ledger comes
from `New.Filling.IsQuartic` at the full-scale profiles (`New.Filling.openCellLedger_of_isQuartic`)
and, at `strip34`, from the cover layer (`Strip.New.Strip.Cover`). -/
theorem star_inequality_of_budget {P : Parameters} (D : Data P) [D.filling.OpenCellLedger]
    [D.filling.ReducedCharMeanBound]
    (hM : D.mainAmount ≤ 3 * (D.f * D.a * D.logB ^ 4) - D.b) :
    D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5 := by
  let loss : ℝ := D.f * D.a * D.logB ^ 4
  let logNormSq : ℝ := D.mainAmount - D.m * D.totalRemainder + loss
  let dimR : ℕ := finrank ℂ D.ramifiedSourceForms
  let short : Set D.ramifiedSourceForms :=
    {φ ∈ D.integralRamified | ∀ (g : D.chosenGL) (σ : ℂ ≃+* ℂ),
      (D.Θ 1 (D.normalizedPoincare g φ)).normSqAt σ ≤ exp logNormSq}
  have h_span : span ℂ short = ⊤ := D.span_short_integralRamified_eq_top
  obtain ⟨n, y, h_indep, h_many, hy⟩ : ∃ (n : ℕ) (y : Fin n → D.targetForms),
      LinearIndependent ℂ y ∧ n = finrank ℂ (D.normalizedPoincare 1).range ∧
      ∀ i : Fin n, y i ∈ D.normalizedPoincare 1 '' short := by
    let images : Set D.targetForms := D.normalizedPoincare 1 '' short
    have span_eq : span ℂ images = (D.normalizedPoincare 1).range := by
      simp only [images, span_image, h_span, Submodule.map_top]
    obtain ⟨y, hy_mem, -, h_indep⟩ := exists_fun_fin_finrank_span_eq ℂ images
    exact ⟨_, y, h_indep, by rw [span_eq], hy_mem⟩
  have h_cov : D.targetLattice.CovolumeLe y (n * logNormSq) := by
    refine TwistedLattice.covolumeLe_of_normSqAt_le fun i σ ↦ ?_
    obtain ⟨φ, ⟨-, hφ_short⟩, hφ_eq⟩ := hy i
    rw [normSqAt_targetLattice, ← hφ_eq]
    exact hφ_short 1 σ
  have h_index : D.targetLattice.IndexLe y (dimR * (2 * D.errorUnit)) :=
    D.indexLe_of_mem_image_normalizedPoincare 1 fun i ↦ by
      obtain ⟨φ, ⟨hφ_int, -⟩, hφ_eq⟩ := hy i
      exact ⟨φ, hφ_int, hφ_eq⟩
  have h_gram : 0 ≤ n * logNormSq + 2 * (dimR * (2 * D.errorUnit)) :=
    D.covolume_add_index_nonneg_one h_indep h_index h_cov
  -- One translate has rank at least `dim src / 2 > 0`.
  have h_rank := D.le_finrank_range_normalizedPoincare_one
  rw [← h_many] at h_rank
  have h_share : 10 * (D.b ^ 4)⁻¹ ≤ 2⁻¹ := D.le_of_hasLogBound
  have : Nontrivial D.SourceForm := D.sourceFormCoords.nontrivial
  have h_dimR_pos : (0 : ℝ) < dimR := by
    have h_two := D.finrank_sourceForm_le_two_mul
    have h_pos : 0 < finrank ℂ D.SourceForm := finrank_pos
    exact_mod_cast (show 0 < dimR by omega)
  have h_half : (dimR : ℝ) ≤ n * 2 := by nlinarith
  have hn_pos : (0 : ℝ) < n := by linarith
  -- The main amount fits in the budget, so `m · rem ≤ 4 loss + 8 errorUnit`.
  have hb_pos : 0 < D.b := exp_pos _
  have h_errorUnit_nonneg : 0 ≤ D.errorUnit := (HasLogBound.pos D).le
  have h_err : 4 * loss + 8 * D.errorUnit ≤ D.f * D.a * D.logB ^ 5 := D.le_of_hasLogBound
  refine le_of_mul_le_mul_left ?_ hn_pos
  have h_idx : (dimR : ℝ) * (4 * D.errorUnit) ≤ n * (8 * D.errorUnit) := by nlinarith
  calc n * (D.m * D.totalRemainder) ≤ n * (D.mainAmount + loss) + dimR * (4 * D.errorUnit) := by
        simp only [logNormSq] at h_gram
        linarith
    _ ≤ n * (4 * loss + 8 * D.errorUnit) := by nlinarith
    _ ≤ n * (D.f * D.a * D.logB ^ 5) := by gcongr

/-- **Main inequality, Galois-free**, for the strip profiles (as `New.star_inequality`), by the
route S1 + B1: one translate `𝔭 = D.normalizedPoincare 1` of rank at least `dim src / 2`
(`New.Data.le_finrank_range_normalizedPoincare_one`, from the near-isometry), and Theorem C at the
trivial twist (`New.Data.covolume_add_index_nonneg_one`). The main amount fits in the error budget
(`New.Data.mainAmount_le_budget`). -/
theorem star_inequality {P : Parameters} (D : Data P) (hpf : D.profile.IsStrip) :
    D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5 := by
  haveI : D.profile.IsFullScale := by
    rcases hpf with h | h | h <;> rw [h] <;> infer_instance
  exact star_inequality_of_budget D (D.mainAmount_le_budget hpf)

/-- The main inequality holds at every datum of a strip profile (`New.Strip.star_inequality`). -/
lemma _root_.New.ExponentProfile.IsStrip.hasMainInequality {pf : ExponentProfile} (hpf : pf.IsStrip) :
    pf.HasMainInequality :=
  fun D hD ↦ star_inequality D (hD ▸ hpf)

/-- **Zero-free strip, Galois-free**, for a strip profile `pf` with `μ = pf.mDen`: no Dirichlet
`L`-function vanishes in `Re s > 1 - 1/μ` (`s ≠ 1` for the principal character). The one-sided bound
and the criterion are those of the proof of RH (`New.ExponentProfile.HasMainInequality.dirichletL_ne_zero`,
`Strip.New.Reduction.OneSidedBound`). -/
theorem dirichletL_ne_zero_of_one_sub_inv_lt {pf : ExponentProfile} (hpf : pf.IsStrip) :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 - 1 / (pf.mDen : ℝ) < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0 :=
  ExponentProfile.HasMainInequality.dirichletL_ne_zero hpf.hasMainInequality hpf.isStandard

/-- **Zero-free strip, Galois-free.** No Dirichlet `L`-function vanishes in `Re s > 6/7`
(`s ≠ 1` for the principal character); from the profile `ExponentProfile.strip`. -/
theorem dirichletL_ne_zero_of_re_gt : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    6 / 7 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0 := by
  intro N _ χ s hs h_pole
  have h_edge : (1 : ℝ) - 1 / (ExponentProfile.strip.mDen : ℝ) = 6 / 7 := by
    norm_num [ExponentProfile.strip]
  exact dirichletL_ne_zero_of_one_sub_inv_lt (Or.inl rfl) N χ s (h_edge ▸ hs) h_pole

/-- **ζ has no zeros in `Re s > 6/7`**, Galois-free (from the strip profile). -/
theorem riemannZeta_ne_zero_of_re_gt (s : ℂ) (hs : 6 / 7 < s.re) : riemannZeta s ≠ 0 := by
  have h := dirichletL_ne_zero_of_re_gt 1 (1 : DirichletCharacter ℂ 1) s hs
  by_cases hs1 : s = 1
  · subst hs1; exact riemannZeta_one_ne_zero
  · simpa only [DirichletCharacter.LFunction_modOne_eq] using h (Or.inr hs1)

/-- **Zero-free strip `Re s > 5/6`, Galois-free.** No Dirichlet `L`-function vanishes in
`Re s > 5/6` (`s ≠ 1` for the principal character); from the profile `ExponentProfile.strip56`. -/
theorem dirichletL_ne_zero_of_re_gt_five_sixths :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      5 / 6 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0 := by
  intro N _ χ s hs h_pole
  have h_edge : (1 : ℝ) - 1 / (ExponentProfile.strip56.mDen : ℝ) = 5 / 6 := by
    norm_num [ExponentProfile.strip56]
  exact dirichletL_ne_zero_of_one_sub_inv_lt (Or.inr (Or.inl rfl)) N χ s (h_edge ▸ hs) h_pole

/-- **ζ has no zeros in `Re s > 5/6`**, Galois-free (from the profile `ExponentProfile.strip56`). -/
theorem riemannZeta_ne_zero_of_re_gt_five_sixths (s : ℂ) (hs : 5 / 6 < s.re) :
    riemannZeta s ≠ 0 := by
  have h := dirichletL_ne_zero_of_re_gt_five_sixths 1 (1 : DirichletCharacter ℂ 1) s hs
  by_cases hs1 : s = 1
  · subst hs1; exact riemannZeta_one_ne_zero
  · simpa only [DirichletCharacter.LFunction_modOne_eq] using h (Or.inr hs1)

end New.Strip
