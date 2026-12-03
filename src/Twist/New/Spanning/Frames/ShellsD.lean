module

public import Strip.New.Spanning.Frames.Shells
import Strip.New.Spanning.Frames.Gains
import Strip.New.Spanning.Frames.OneFrame

/-!
# The sum over the shells with general depth exponents

`New.Floors.Gauge.IsShell` hard-codes the depth relation: if `σ < 1` and
`Γ.loss ^ (1200 n²) ≤ σ ^ (400 n²) · height`, every active point has a vector of depth `σ⁻²`.
This file (before `RealShells` and `FiniteShells`, so that both places can use it) replaces the pair
`(400 n², 1200 n²)` by arbitrary exponents `(D, Λ)` (`New.Floors.Gauge.IsShellD`) and redoes the
summation over the shells (`New.Floors.Gauge.lintegral_le_of_shellsD`): the shell loss is
`Γ.loss ^ (2 Λ (1 + 10⁵ n²) + 2·10⁶ n³ + 1)` and the volume exponent must exceed
`2 D (1 + 10⁵ n²)`.
-/

@[expose] public section

noncomputable section

namespace New.Floors

open MeasureTheory ENNReal Fintype PlaceData Finset Place

section General

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {𝔰 : Shape} {T : 𝔰.Form A}
  [IsHermitianUnit T.splitGram] {F : PlaceData ι T m} {I : Type} [Fintype I]

/-- A shell with depth exponents `(D, Λ)`: as `Gauge.IsShell`, but far means deep as soon as
`Γ.loss ^ Λ ≤ σ ^ D · height`. `Gauge.IsShell` is the case `D = 400 n²`, `Λ = 1200 n²`. -/
structure Gauge.IsShellD (Γ : Gauge F) (D Λ : ℕ) (j : ℕ) (p q : ℕ → Aˣ)
    (W : T.G → EuclideanSpace ℂ I) (S : Set T.G) (height : ℝ≥0∞) : Prop where
  one_le_height : 1 ≤ height
  height_ne_top : height ≠ ∞
  exists_cover : ∃ 𝒢 : Finset (Gauge F), (#𝒢 : ℝ≥0∞) ≤ 2 * height ^ (9 * 𝔰.n) ∧
    S ⊆ ⋃ Γ' ∈ 𝒢, Γ'.positionsOfSize ∧ ∀ Γ' ∈ 𝒢, Γ'.loss ≤ Γ.loss * height ^ 2
  hasDeepVector : ∀ x ∈ S, ∀ σ : ℝ≥0∞, σ < 1 → Γ.loss ^ Λ ≤ σ ^ D * height →
    F.HasDeepVector j p q W x (σ ^ 2)⁻¹

variable {Γ : Gauge F} {D Λ j r : ℕ} {p q : ℕ → Aˣ} {W : T.G → EuclideanSpace ℂ I} {S : Set T.G}
  {height : ℝ≥0∞}

lemma Gauge.IsShellD.subset_positions (hS : Γ.IsShellD D Λ j p q W S height) :
    S ⊆ F.positions := by
  obtain ⟨𝒢, -, h_subset, -⟩ := hS.exists_cover
  exact h_subset.trans (Set.iUnion₂_subset fun Γ' _ ↦ Set.sep_subset _ _)

lemma Gauge.IsShellD.inv_height_mul_height (hS : Γ.IsShellD D Λ j p q W S height) :
    height⁻¹ * height = 1 :=
  ENNReal.inv_mul_cancel (one_pos.trans_le hS.one_le_height).ne' hS.height_ne_top

variable [F.groupMeasure.IsHaarMeasure] {f : T.G → ℝ≥0∞} {e V : ℝ≥0∞}

/-- One shell (copy of `Gauge.IsShell.setLIntegral_le`; it only uses the cover). -/
theorem Gauge.IsShellD.setLIntegral_le (hS : Γ.IsShellD D Λ j p q W S height) (hW : F.IsCut W)
    (hj : j ≤ 𝔰.ϱ) (hq : Γ.IsHead j q)
    (h_gain : ∀ x ∈ S, f x ^ 2 ≤ e ^ 2 * Γ.weightedSquareProduct j p q W x) :
    F.headDensity j p q * ∫⁻ x in S, f x ∂F.groupMeasure ≤
      e * Γ.loss ^ (2 * 10 ^ 6 * 𝔰.n ^ 3) * height ^ (10 ^ 5 * 𝔰.n ^ 2) * F.shellNormalization
        W := by
  obtain ⟨𝒢, h_card, h_subset, h_lambda⟩ : ∃ 𝒢 : Finset (Gauge F),
      (#𝒢 : ℝ≥0∞) ≤ 2 * height ^ (9 * 𝔰.n) ∧ S ⊆ ⋃ Γ' ∈ 𝒢, Γ'.positionsOfSize ∧
        ∀ Γ' ∈ 𝒢, Γ'.loss ≤ Γ.loss * height ^ 2 := hS.exists_cover
  let B : ℝ≥0∞ := e * (Γ.loss ^ (1500000 * 𝔰.n ^ 3) * Γ.loss ^ (25000 * 𝔰.n ^ 2) * Γ.loss) *
    height ^ (50000 * 𝔰.n ^ 2) * F.shellNormalization W
  have h_piece (Γ' : 𝒢) :
      F.headDensity j p q * ∫⁻ x in S ∩ Γ'.val.positionsOfSize, f x ∂F.groupMeasure ≤ B := by
    have h_gain_piece : ∀ x ∈ S ∩ Γ'.val.positionsOfSize,
        f x ^ 2 ≤ e ^ 2 * Γ.weightedSquareProduct j p q W x := fun x hx ↦ h_gain x hx.1
    grw [Γ.headDensity_mul_lintegral_le_mul_pairingNormSq Γ' hW hj hq Set.inter_subset_right
      h_gain_piece,
      h_lambda Γ' Γ'.prop]
    simp only [B, shellNormalization]
    exact le_of_eq (by ring)
  have h_cover : S ⊆ ⋃ Γ' : 𝒢, S ∩ Γ'.val.positionsOfSize := fun x hx ↦ by
    obtain ⟨Γ', hΓ', h_close⟩ := Set.mem_iUnion₂.1 (h_subset hx)
    exact Set.mem_iUnion.2 ⟨⟨Γ', hΓ'⟩, hx, h_close⟩
  have h_scale : Γ.loss ^ (1500000 * 𝔰.n ^ 3) * Γ.loss ^ (25000 * 𝔰.n ^ 2) * Γ.loss * Γ.loss ≤
      Γ.loss ^ (2 * 10 ^ 6 * 𝔰.n ^ 3) := by
    rw [← pow_add, ← pow_succ, ← pow_succ]
    exact pow_le_pow_right₀ Γ.one_le_loss (by lia)
  have h_height : height ^ (50000 * 𝔰.n ^ 2) * height ^ (9 * 𝔰.n) ≤
      height ^ (10 ^ 5 * 𝔰.n ^ 2) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hS.one_le_height (by lia)
  calc F.headDensity j p q * ∫⁻ x in S, f x ∂F.groupMeasure
      ≤ ∑' Γ' : 𝒢, F.headDensity j p q *
          ∫⁻ x in S ∩ Γ'.val.positionsOfSize, f x ∂F.groupMeasure := by
        grw [lintegral_mono_set h_cover, lintegral_iUnion_le, ENNReal.tsum_mul_left]
    _ ≤ #𝒢 * B := by
        grw [tsum_le_tsum h_piece]
        simp
    _ ≤ e * Γ.loss ^ (2 * 10 ^ 6 * 𝔰.n ^ 3) * height ^ (10 ^ 5 * 𝔰.n ^ 2) * F.shellNormalization
      W := by
        grw [h_card, Γ.two_le_loss, ← h_scale, ← h_height]
        simp only [B]
        exact le_of_eq (by ring)

/-- The gain on a remote shell, for depth exponents `(D, Λ)`: if `height > Γ.loss ^ (2 Λ)` and
`τ ^ (2 D) = height⁻¹`, the integral of the majorant over the shell gains `τ ^ volumeExponent`. -/
theorem Gauge.IsShellD.setLIntegral_formMajorant_le (hS : Γ.IsShellD D Λ j p q W S height)
    (hD : 0 < D) (hW : F.IsCut W) (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p)
    (hq : Γ.IsHead j q) (h_mass : F.FloorMassLe j V 1) (hV : 1 ≤ V) {τ : ℝ≥0∞}
    (h_remote : Γ.loss ^ (2 * Λ) < height) (hτ : τ ^ (2 * D) = height⁻¹) :
    F.headDensity j p q * ∫⁻ x in S, F.formMajorant j p q W x ∂F.groupMeasure ≤
      V * τ ^ F.volumeExponent * Γ.loss ^ (2 * 10 ^ 6 * 𝔰.n ^ 3) * height ^ (10 ^ 5 * 𝔰.n ^ 2) *
        F.shellNormalization W := by
  have τ_lt : τ < 1 := lt_of_pow_lt_pow_left' (2 * D) <| by
    rw [hτ, one_pow, ENNReal.inv_lt_one]
    exact (one_le_pow₀ Γ.one_le_loss).trans_lt h_remote
  have h_root : Γ.loss ^ Λ ≤ τ ^ D * height := by
    rw [← ENNReal.pow_le_pow_left_iff two_ne_zero]
    calc (Γ.loss ^ Λ) ^ 2
        = Γ.loss ^ (2 * Λ) := by ring
      _ ≤ τ ^ (2 * D) * height * height := by
          rw [hτ, hS.inv_height_mul_height, one_mul]
          exact h_remote.le
      _ = (τ ^ D * height) ^ 2 := by ring
  refine hS.setLIntegral_le hW hj hq fun x hx ↦ ?_
  have h_deep : F.HasDeepVector j p q W x (τ ^ 2)⁻¹ := hS.hasDeepVector x hx τ τ_lt h_root
  grw [Γ.formMajorant_sq_le_of_hasDeepVector hW hj hp (hS.subset_positions hx) h_mass hV h_deep]
  exact le_of_eq (by ring)

/-- A shell of height `height` costs `height⁻¹` times `Γ.loss ^ (2 Λ (1 + 10⁵ n²) + 2·10⁶ n³)`,
provided the volume exponent exceeds `2 D (1 + 10⁵ n²) + r`. -/
theorem Gauge.IsShellD.setLIntegral_le_inv_height (hS : Γ.IsShellD D Λ j p q W S height)
    (hD : 0 < D) (hW : F.IsCut W) (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p)
    (hq : Γ.IsHead j q) (h_mass : F.FloorMassLe j V 1) (hV : 1 ≤ V) (he : e ≤ 1)
    (hf : ∀ x : T.G, f x ≤ F.formMajorant j p q W x)
    (h_gain : ∀ x ∈ S,
      f x ^ 2 ≤ (V * e ^ F.volumeExponent) ^ 2 * Γ.weightedSquareProduct j p q W x)
    (hr : 2 * D * (1 + 10 ^ 5 * 𝔰.n ^ 2) + r ≤ F.volumeExponent) :
    F.headDensity j p q * ∫⁻ x in S, f x ∂F.groupMeasure ≤
      height⁻¹ * (V * e ^ r * Γ.loss ^ (2 * Λ * (1 + 10 ^ 5 * 𝔰.n ^ 2) + 2 * 10 ^ 6 * 𝔰.n ^ 3) *
        F.shellNormalization W) := by
  set K : ℕ := 1 + 10 ^ 5 * 𝔰.n ^ 2 with hK
  have h_cancel : height⁻¹ * height = 1 := hS.inv_height_mul_height
  let τ : ℝ≥0∞ := height⁻¹ ^ ((2 * D : ℕ) : ℝ)⁻¹
  have hτ : τ ^ (2 * D) = height⁻¹ := rpow_inv_natCast_pow (Nat.mul_ne_zero two_ne_zero hD.ne') _
  have hτ_pay : τ ^ (2 * D * K) * height ^ K ≤ 1 := by
    rw [pow_mul, hτ, ← mul_pow, h_cancel, one_pow]
  -- the general bound with a gain `g ≤ e`
  have h_main : ∀ g : ℝ≥0∞, g ≤ e → g ^ (2 * D * K) * height ^ K ≤ Γ.loss ^ (2 * Λ * K) →
      F.headDensity j p q * ∫⁻ x in S, f x ∂F.groupMeasure ≤
        V * g ^ F.volumeExponent * Γ.loss ^ (2 * 10 ^ 6 * 𝔰.n ^ 3) *
          height ^ (10 ^ 5 * 𝔰.n ^ 2) * F.shellNormalization W →
      F.headDensity j p q * ∫⁻ x in S, f x ∂F.groupMeasure ≤
        height⁻¹ * (V * e ^ r * Γ.loss ^ (2 * Λ * K + 2 * 10 ^ 6 * 𝔰.n ^ 3) *
          F.shellNormalization W) := by
    intro g hg h_pay h_bound
    have h_exp : g ^ F.volumeExponent ≤ g ^ (2 * D * K) * e ^ r := by
      grw [pow_le_pow_right_of_le_one' (hg.trans he) hr, pow_add, ← hg]
    calc _ ≤ V * g ^ F.volumeExponent * Γ.loss ^ (2 * 10 ^ 6 * 𝔰.n ^ 3) *
          height ^ (10 ^ 5 * 𝔰.n ^ 2) * F.shellNormalization W := h_bound
      _ = height⁻¹ * height * (V * g ^ F.volumeExponent * Γ.loss ^ (2 * 10 ^ 6 * 𝔰.n ^ 3) *
          height ^ (10 ^ 5 * 𝔰.n ^ 2) * F.shellNormalization W) := by rw [h_cancel, one_mul]
      _ ≤ height⁻¹ * (V * e ^ r * (g ^ (2 * D * K) * height ^ K) *
          Γ.loss ^ (2 * 10 ^ 6 * 𝔰.n ^ 3) * F.shellNormalization W) := by
        grw [h_exp]
        exact le_of_eq (by rw [hK]; ring)
      _ ≤ _ := by
        grw [h_pay]
        exact le_of_eq (by rw [pow_add]; ring)
  by_cases h_remote : Γ.loss ^ (2 * Λ) < height ∧ τ < e
  · refine h_main τ h_remote.2.le (hτ_pay.trans (one_le_pow₀ Γ.one_le_loss)) ?_
    grw [lintegral_mono hf]
    exact hS.setLIntegral_formMajorant_le hD hW hj hp hq h_mass hV h_remote.1 hτ
  · refine h_main e le_rfl ?_ (hS.setLIntegral_le hW hj hq h_gain)
    rcases not_and_or.1 h_remote with h_close | h_le
    · grw [he, one_pow, one_mul, le_of_not_gt h_close, ← pow_mul]
    · grw [le_of_not_gt h_le, hτ_pay]
      exact one_le_pow₀ Γ.one_le_loss

/-- **The sum over the shells, with depth exponents `(D, Λ)`.** The loss is
`Γ.loss ^ (2 Λ (1 + 10⁵ n²) + 2·10⁶ n³ + 1)`, and the volume exponent has to exceed
`2 D (1 + 10⁵ n²) + r`. -/
theorem Gauge.lintegral_le_of_shellsD {S : ℕ → Set T.G} (hD : 0 < D)
    (hS : ∀ i : ℕ, Γ.IsShellD D Λ j p q W (S i) (2 ^ i)) (h_cover : f.support ⊆ ⋃ i : ℕ, S i)
    (hW : F.IsCut W) (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p)
    (hq : Γ.IsHead j q) (h_mass : F.FloorMassLe j V 1) (hV : 1 ≤ V)
    (hf : ∀ x : T.G, f x ≤ F.formMajorant j p q W x)
    (h_gain : e < 1 → ∀ x ∈ F.positions,
      f x ^ 2 ≤ (V * e ^ F.volumeExponent) ^ 2 * Γ.weightedSquareProduct j p q W x)
    (hr : 2 * D * (1 + 10 ^ 5 * 𝔰.n ^ 2) + r ≤ F.volumeExponent) :
    F.headDensity j p q * ∫⁻ x : T.G, f x ∂F.groupMeasure ≤
      V * min 1 e ^ r *
        Γ.loss ^ (2 * Λ * (1 + 10 ^ 5 * 𝔰.n ^ 2) + 2 * 10 ^ 6 * 𝔰.n ^ 3 + 1) *
          F.shellNormalization W := by
  have h_sum : ∑' i : ℕ, ((2 : ℝ≥0∞) ^ i)⁻¹ ≤ 2 := by
    simp [ENNReal.inv_pow, ENNReal.tsum_geometric]
  set B : ℝ≥0∞ := V * min 1 e ^ r *
    Γ.loss ^ (2 * Λ * (1 + 10 ^ 5 * 𝔰.n ^ 2) + 2 * 10 ^ 6 * 𝔰.n ^ 3) * F.shellNormalization W
    with hB
  have h_shell (i : ℕ) :
      F.headDensity j p q * ∫⁻ x in S i, f x ∂F.groupMeasure ≤ (2 ^ i)⁻¹ * B := by
    have h_gain_min : ∀ x ∈ S i,
        f x ^ 2 ≤ (V * min 1 e ^ F.volumeExponent) ^ 2 * Γ.weightedSquareProduct j p q W x := by
      intro x hx
      obtain he_lt | he_ge := lt_or_ge e 1
      · rw [min_eq_right he_lt.le]
        exact h_gain he_lt x ((hS i).subset_positions hx)
      · grw [min_eq_left he_ge, one_pow, mul_one, hf]
        exact Γ.formMajorant_sq_le_of_floorMassLe hW hj hp ((hS i).subset_positions hx) h_mass
    exact (hS i).setLIntegral_le_inv_height hD hW hj hp hq h_mass hV (min_le_left 1 e) hf
      h_gain_min hr
  calc F.headDensity j p q * ∫⁻ x : T.G, f x ∂F.groupMeasure
      = F.headDensity j p q * ∫⁻ x in ⋃ i, S i, f x ∂F.groupMeasure := by
        rw [setLIntegral_eq_of_support_subset h_cover]
    _ ≤ ∑' i : ℕ, F.headDensity j p q * ∫⁻ x in S i, f x ∂F.groupMeasure := by
        grw [lintegral_iUnion_le, ENNReal.tsum_mul_left]
    _ ≤ ∑' i : ℕ, (2 ^ i)⁻¹ * B := tsum_le_tsum h_shell
    _ ≤ Γ.loss * B := by
        grw [ENNReal.tsum_mul_right, h_sum, Γ.two_le_loss]
    _ = _ := by
        rw [hB, pow_succ]
        ring

/-- The loss exponent of `lintegral_le_of_shellsD` at the linear exponents
`(D, Λ) = (100 n, 1000 n)` is at most `4 · 10⁸ n³`, the budget of the place ℂ. -/
theorem linear_loss_exponent_le (n : ℕ) (hn : 1 ≤ n) :
    2 * (1000 * n) * (1 + 10 ^ 5 * n ^ 2) + 2 * 10 ^ 6 * n ^ 3 + 1 ≤ 4 * 10 ^ 8 * n ^ 3 := by
  have h3 : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ hn
  have h13 : n ≤ n ^ 3 := Nat.le_self_pow (by norm_num) n
  have e : 2 * (1000 * n) * (1 + 10 ^ 5 * n ^ 2) = 2000 * n + 200000000 * n ^ 3 := by ring
  rw [e]
  omega

/-- The volume condition at `D = 100 n` is implied by the one at `9 · 10⁷ n⁴`. -/
theorem linear_volume_le (n r V : ℕ) (hn : 1 ≤ n) (h : 9 * 10 ^ 7 * n ^ 4 + r ≤ V) :
    2 * (100 * n) * (1 + 10 ^ 5 * n ^ 2) + r ≤ V := by
  have h14 : n ≤ n ^ 4 := Nat.le_self_pow (by norm_num) n
  have h34 : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have e : 2 * (100 * n) * (1 + 10 ^ 5 * n ^ 2) = 200 * n + 20000000 * n ^ 3 := by ring
  rw [e]
  omega

end General

end New.Floors


@[expose] public section

noncomputable section

namespace New.Floors

open MeasureTheory ENNReal Fintype PlaceData Finset Place

section General

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {𝔰 : Shape} {T : 𝔰.Form A}
  [IsHermitianUnit T.splitGram] {F : PlaceData ι T m} {I : Type} [Fintype I]

variable {Γ : Gauge F} {D Λ j r : ℕ} {p q : ℕ → Aˣ} {W : T.G → EuclideanSpace ℂ I} {S : Set T.G}
  {height : ℝ≥0∞}

variable [F.groupMeasure.IsHaarMeasure] {f : T.G → ℝ≥0∞} {e V : ℝ≥0∞}

/-- With the mass factor `2 ^ (99 · 13 n)` of the finite places, the loss exponent at
`(D, Λ) = (100 n, 1000 n)` is at most `10⁹ n³`. -/
theorem linear_loss_exponent_le_finite (n : ℕ) (hn : 1 ≤ n) :
    99 * (n * 13) + (2 * (1000 * n) * (1 + 10 ^ 5 * n ^ 2) + 2 * 10 ^ 6 * n ^ 3 + 1) ≤
      10 ^ 9 * n ^ 3 := by
  have h3 : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ hn
  have h13 : n ≤ n ^ 3 := Nat.le_self_pow (by norm_num) n
  have e : 2 * (1000 * n) * (1 + 10 ^ 5 * n ^ 2) = 2000 * n + 200000000 * n ^ 3 := by ring
  rw [e]
  omega

end General

end New.Floors
