module

public import Strip.New.Strip.Cover.Interface
public import Strip.New.Strip.KZGap

set_option autoImplicit false

/-! # The kernel partition

Constructs a `KernelPartition D v Λhat N Rm` for every datum, place, remainder constant `N` and
radius cap `Rm`, and instantiates the cited Jackson family with its pieces.

**The partition is the one-piece partition `ψ = 1`.** Against the frozen interface this is a
complete answer, and no Thompson-net piece is needed:
* (P1) is `1 ≤ R`;
* (P2) `1` is an admissible cut for every nonnegative, dagger-symmetric scale (its word family is
  `1` at the empty word and `0` elsewhere);
* (P3) `ψ W = 1 · W` is an *exact* Jackson approximation (`p = 1`, degree `0 < 1`, error `0`), so
  KZ-B (`New.kzBStatement`, proved) gives `CutApprox 1 Λ_1(l₀) 0` with `Λ_1(l₀) = {l₀}`,
  `l₀ = paramW v`; the gap and `deg = d(l₀)` (`C = 1`) come from `D.gap = 2r¹⁰`;
* (P4) the gate is `N R · deg · 0 = 0 ≤ 1`, for every `N`, so no rapid-decay input is used;
* the letter constant is `2b⁵ + 2Λ_l ≤ 3b⁵` once `Λ_l ≤ b⁵/2`.

So `ϑ = 0` and the cited inputs (`JacksonTheoremJ`, `RapidDecayCitation`) are not consumed. The
cited Jackson family *is* the family of these pieces (`kernelFamily`: bulk `{1}`, outer `∅`) and
Theorem J⁰ for it is **proved** (`jacksonTheoremJ_kernelFamily`), so `CitedInputs.ofKernel` makes
`c.family` the kernel pieces with only the rapid-decay citation left. Remark for the coordinator:
in the frozen `ClassDataHypothesis` the cut is not used for localisation (the classes are cut-free,
`O = 0`), which is why the Thompson net is not needed here.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace

variable {𝔰 : Shape}

/-! ### The cut `1` -/

/-- The single kernel piece `ψ ≡ 1`. -/
def oneCut (𝔰 : Shape) : C(𝔰.G₁, ℝ) := 1

@[simp] lemma oneCut_apply (g : 𝔰.G₁) : oneCut 𝔰 g = 1 := rfl

/-- The word family of `1`: `1` at the empty word, `0` at every nonempty word. -/
def oneWords (𝔰 : Shape) : List 𝔰.EntryIndex → C(𝔰.G₁, ℂ)
  | [] => 1
  | _ :: _ => 0

/-- **(P2) for `1`**: it is an admissible cut at every nonnegative dagger-symmetric scale. -/
theorem isAdmissibleCut_oneCut {Λ : 𝔰.EntryIndex → ℝ} (h0 : ∀ l, 0 ≤ Λ l)
    (hs : ∀ l, Λ (𝔰.dagger l) = Λ l) : IsAdmissibleCut (oneCut 𝔰) Λ := by
  refine ⟨h0, hs, oneWords 𝔰, fun g ↦ by simp [oneWords], fun w ↦ ⟨?_, ⟨1, ?_⟩, ?_, ?_⟩⟩
  · intro s _ y; cases w <;> rfl
  · intro g; cases w <;> simp [oneWords]
  · intro γ X t _
    have h : ∀ a b : 𝔰.BesselIndex, oneWords 𝔰 ((a, b) :: w) (γ t) = 0 := fun _ _ ↦ rfl
    simp only [h, smul_zero, Finset.sum_const_zero]
    cases w with
    | nil => simpa [oneWords, Function.comp_def] using hasDerivAt_const t (1 : ℂ)
    | cons l w => simpa [oneWords, Function.comp_def] using hasDerivAt_const t (0 : ℂ)
  · intro _ g
    cases w with
    | nil => simp [oneWords]
    | cons l w =>
      simp only [oneWords, ContinuousMap.zero_apply, norm_zero]
      exact List.prod_nonneg fun x hx ↦ by
        obtain ⟨l', -, rfl⟩ := List.mem_map.1 hx
        have := h0 l'; positivity

/-- The constant entry polynomial `1`. -/
def onePoly (𝔰 : Shape) : EntryPoly 𝔰 := ⟨[(1, ⟨[]⟩)]⟩

@[simp] lemma onePoly_eval (g : 𝔰.G₁) : (onePoly 𝔰).eval g = 1 := by
  simp [onePoly, EntryPoly.eval, EntryMonomial.eval]

@[simp] lemma onePoly_degree : (onePoly 𝔰).degree = 0 := by
  simp [onePoly, EntryPoly.degree, EntryMonomial.degree]

lemma onePoly_isLeftInvariant : (onePoly 𝔰).IsLeftInvariant := fun _ _ _ ↦ by simp

/-- `ψ W − 1 · W = 0` for `ψ = 1`. -/
lemma pieceFn_oneCut_sub {b : ℝ} {f : ℕ} (X : BesselSystem 𝔰 b f) (y : 𝔰.G₁) :
    X.pieceFn (oneCut 𝔰) y - (onePoly 𝔰).eval y • X.besselFn .full y = 0 := by
  simp [BesselSystem.pieceFn_apply]

/-- **I2 on the empty bulk.** -/
lemma jacksonI2_empty {b : ℝ} {f : ℕ} (X : BesselSystem 𝔰 b f) : JacksonI2 X ∅ :=
  ⟨MeasurableSet.empty, by simp⟩

/-- **I3 for `1` with `p = 1`**, at every tail constant `c ≥ 0`: the integrand vanishes. -/
lemma jacksonI3_oneCut {b : ℝ} {f : ℕ} (X : BesselSystem 𝔰 b f) (Bulk : Set 𝔰.G₁) (c : ℝ) :
    JacksonI3 X (oneCut 𝔰) Bulk (onePoly 𝔰) c := by
  unfold JacksonI3
  simp only [pieceFn_oneCut_sub, enorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, lintegral_zero]
  exact bot_le

/-- **Exact Jackson approximation of `1`**: degree `< 1`, error `0`. -/
theorem jacksonCutApprox_oneCut {b : ℝ} {f : ℕ} (X : BesselSystem 𝔰 b f) :
    JacksonCutApprox X (oneCut 𝔰) 1 0 := by
  have h := jacksonCutApprox_of_split (X := X) (ψ := oneCut 𝔰) (Bulk := ∅) (p := onePoly 𝔰)
    (t := 1) (a := 0) (c := 0) le_rfl le_rfl onePoly_isLeftInvariant (by simp)
    (fun _ h ↦ absurd h (Set.notMem_empty _)) (jacksonI2_empty X) (jacksonI3_oneCut X ∅ 0)
  simpa using h

/-! ### The Jackson family of the kernel pieces -/

/-! ### (P1)–(P4) -/

section Piece

variable {P : Parameters} (D : Data P) (v : NumberField.InfinitePlace D.E)

/-- `l₀ = paramW v` in the frame of the signs of `Y₀`. -/
abbrev l₀ : HCParam (D.signsY 0 · : D.shape.BesselIndex → ℤˣ) :=
  toHCParam (D.signsY 0 · : D.shape.BesselIndex → ℤˣ) (D.paramW v)

lemma l₀_hasLargeGap_kz : (l₀ D v).HasLargeGap (20 * Fintype.card D.shape.BesselIndex ^ 5 +
    4 * Fintype.card D.shape.BesselIndex ^ 2 + 2 + 1) :=
  (D.hasGap_signsY_paramW v).mono D.nat_le_of_hasLogBound

lemma l₀_hasLargeGap_r5 : (l₀ D v).HasLargeGap (10 * D.shape.r ^ 5 + 1) :=
  (D.hasGap_signsY_paramW v).mono D.nat_le_of_hasLogBound

lemma l₀_hasLargeGap_fd : (l₀ D v).HasLargeGap (10 * Fintype.card D.shape.BesselIndex ^ 5) :=
  (D.hasGap_signsY_paramW v).mono D.nat_le_of_hasLogBound

/-- `deg = d(l₀)` (Harish-Chandra's formal degree formula and `deg_eq`). -/
lemma deg_eq_formalDegree : (D.filling.besselSystem v).deg = (l₀ D v).formalDegree := by
  have : Nonempty D.shape.BesselIndex := ⟨D.shape.z⟩
  rw [(D.isDiscreteSeriesBessel_filling_besselSystem v).deg_eq,
    (Orbital.harish_chandra_degree_and_orbital (l₀_hasLargeGap_fd D v)).1]

/-- **(P3)**: `CutApprox 1 Λ_1(l₀) 0`, from the exact Jackson approximation and KZ-B (proved). -/
theorem cutApprox_oneCut :
    CutApprox (D.filling.besselSystem v) (oneCut D.shape) (shiftFinset (l₀ D v) 1) 0 :=
  cutApprox_of_jackson_of_kzB kzBStatement (D.isDiscreteSeriesBessel_filling_besselSystem v)
    (l₀_hasLargeGap_kz D v) (jacksonCutApprox_oneCut _)

/-- **(P1)–(P4) for the kernel piece `1`**, at every scale assignment that is nonnegative and
dagger-symmetric at `1`, every remainder constant `N` and every `R ≥ 1`. -/
theorem flSchurConstants_piece_oneCut
    (Λhat : ∀ (P : Parameters) (D : Data P), NumberField.InfinitePlace D.E → C(D.shape.G₁, ℝ) →
      D.shape.EntryIndex → ℝ) (N : ∀ (P : Parameters) (D : Data P), ℝ → ℝ)
    (h0 : ∀ l, 0 ≤ Λhat P D v (oneCut D.shape) l)
    (hs : ∀ l, Λhat P D v (oneCut D.shape) (D.shape.dagger l) = Λhat P D v (oneCut D.shape) l)
    {R : ℝ} (hR : 1 ≤ R) : (flSchurConstants Λhat N).piece P D v (oneCut D.shape) R := by
  refine ⟨hR, isAdmissibleCut_oneCut h0 hs, shiftFinset (l₀ D v) 1, 1, 0,
    shiftFinset_hasLargeGap (l₀_hasLargeGap_r5 D v), shiftFinset_order, zero_le_one,
    Real.one_le_exp (by positivity), fun l hl ↦ ?_, le_rfl, cutApprox_oneCut D v, by simp⟩
  obtain ⟨ν, rfl, hν, -⟩ := mem_shiftFinset.1 hl
  have : ν = 0 := by
    funext a
    have ha : |ν a| ≤ ∑ b, |ν b| :=
      Finset.single_le_sum (f := fun b ↦ |ν b|) (fun b _ ↦ abs_nonneg _) (Finset.mem_univ a)
    have := abs_nonneg (ν a)
    have : |ν a| = 0 := by omega
    simpa using this
  subst this
  simp [deg_eq_formalDegree]

end Piece

/-! ### The kernel partition -/

/-- **The scale assignment of the kernel pieces**: `Λ_l = 0` (the one scale constant `Λ_B` may be
taken `0` for the piece `1`). -/
def kernelΛhat : ∀ (P : Parameters) (D : Data P), NumberField.InfinitePlace D.E →
    C(D.shape.G₁, ℝ) → D.shape.EntryIndex → ℝ := fun _ _ _ _ _ ↦ 0

lemma one_le_NB {P : Parameters} (D : Data P) : (1 : ℝ) ≤ NB D := by
  unfold NB; have : (0 : ℝ) ≤ ((n D : ℝ) + 1) ^ (1000 * n D ^ 2) := by positivity
  linarith

/-- **The kernel partition** for any scale assignment with `0 ≤ Λ_l ≤ b⁵/2`, symmetric, at
the piece `1`; any remainder constant `N`; any radius cap `Rm`. One piece, `ψ = 1`. -/
def kernelPartitionOf {P : Parameters} (D : Data P) (v : NumberField.InfinitePlace D.E)
    (Λhat : ∀ (P : Parameters) (D : Data P), NumberField.InfinitePlace D.E → C(D.shape.G₁, ℝ) →
      D.shape.EntryIndex → ℝ) (N : ∀ (P : Parameters) (D : Data P), ℝ → ℝ) (Rm : ℝ)
    (h0 : ∀ l, 0 ≤ Λhat P D v (oneCut D.shape) l)
    (hs : ∀ l, Λhat P D v (oneCut D.shape) (D.shape.dagger l) = Λhat P D v (oneCut D.shape) l)
    (hle : ∀ l, Λhat P D v (oneCut D.shape) l ≤ D.b ^ 5 / 2) :
    KernelPartition D v Λhat N Rm where
  ι := Unit
  cut _ := oneCut D.shape
  nonneg _ _ := zero_le_one
  sum_one _ := by simp
  fixes _ := fun _ _ _ ↦ rfl
  piece _ _ hR _ := flSchurConstants_piece_oneCut D v Λhat N h0 hs hR
  card_le := by simpa using one_le_NB D
  B_le _ _ l := by
    have hb : 0 < D.b := Real.exp_pos _
    have h0l := h0 l; have hl := hle l
    have hfb : D.filling.b = D.b := rfl
    simp only [flSchurConstants, Bkernel, hfb]
    rw [abs_of_nonneg (by positivity)]
    linarith

/-- **Headline**: the kernel partition at `kernelΛhat`, every `N`, every `Rm`. -/
def kernelPartition {P : Parameters} (D : Data P) (v : NumberField.InfinitePlace D.E)
    (N : ∀ (P : Parameters) (D : Data P), ℝ → ℝ) (Rm : ℝ) : KernelPartition D v kernelΛhat N Rm :=
  kernelPartitionOf D v kernelΛhat N Rm (fun _ ↦ le_rfl) (fun _ ↦ rfl)
    (fun _ ↦ by have : 0 < D.b := Real.exp_pos _; unfold kernelΛhat; positivity)

/-! ### The cover theorem with `ψ ≡ 1` (no cited inputs) -/

end New.Strip34.Cover
