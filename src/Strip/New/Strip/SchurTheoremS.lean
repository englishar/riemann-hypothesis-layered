module

public import Strip.New.Strip.SchurCut

set_option autoImplicit false

/-!
# Theorem S

The spectral side of hypothesis (i), in ideal form:

* `New.IsoSpan rep l`: finite sums `∑ F_i ⋆ x_i` with `F_i ∈ dsGenSpace rep l = 𝓛(l)` and
  `dsIdem l ⋆ x_i = x_i`; `New.IsIsoApprox rep Λs G`: `G = ∑_{l ∈ Λs} G_l`, `G_l ∈ IsoSpan rep l`.
* `New.IsSpectralRemainder rep Λs Q`: `Q` is an orthogonal projection of `L²(ν)` commuting with
  right translation on `ℋ` (Lemma 3.2) and killing `∑_{l ∈ Λs} IsoSpan(l)`; on paper
  `Q = 1 - P_{Λs}`, the projection onto the orthogonal complement of `⊕_{l ∈ Λs} 𝓗(l)`.
* `New.SpectralSplitOn rep Λs Q N R`: the output of Proposition 3.6 (S2, S3, Lemma 3.2 and an
  `L²`-remainder constant `N` at radius `R`): for every `F ∈ ℋ` and every `c` with
  `1 ≤ c · d(l)` on `Λs`, `SchurLeOn R F ((√(c ‖F‖²) + √(N ‖Q F‖²))²)`.
* `New.CutApprox X ψ Λs ϑ` (Definition 6.1, FL-T at the empty word): `ψ W` is within `ϑ ‖W‖` of
  `∑_{l ∈ Λs} IsoSpan(l)`.

**Theorem S** (`New.BesselSystem.hasSchurBoundPerLetterOn_pieceFn`): for an admissible cut `ψ`
with symmetric scales `Λ`, `B ≥ (r+1)⁴(L + r + 1 + 4n²)`, `CutApprox ψ Λs ϑ`, `deg ≤ C d(l)` on `Λs`,
and the spectral data `(Q, N)`:
`HasSchurBoundPerLetterOn R (ψ W) rep (B + 2Λ) ((√C + √(N deg ϑ))² / deg · |I|)`.
The proof is Lemma 4.3 (norms of the Leibniz family), Proposition 5.3 (interpolation through `Q`,
from Lemmas 5.1 and 5.2) and the split.
-/

@[expose] public section

noncomputable section

namespace New

open MeasureTheory Filter Topology Matrix
open scoped InnerProductSpace ENNReal

variable {𝔰 : Shape} {I : Type} [Fintype I] [DecidableEq I] {ε : 𝔰.BesselIndex → ℤˣ}
  [DiscreteSeries.UnitarySignFrame 𝔰 ε] {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ}

/-- `IsoSpan(l)`: the finite sums `∑ F_i ⋆ x_i` with `F_i` in the generating space
`𝓛(l) = dsGenSpace rep l` and `dsIdem l ⋆ x_i = x_i`. Its `L²(ν)` closure is the isotypic space
`𝓗(l)`. -/
def IsoSpan (rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ) (l : HCParam ε) :
    Set (𝔰.G₁ → EuclideanSpace ℂ I) :=
  {W | ∃ (m : ℕ) (F : Fin m → 𝔰.G₁ → EuclideanSpace ℂ I) (x : Fin m → 𝔰.G₁ → ℂ),
    (∀ i, F i ∈ dsGenSpace rep l) ∧ (∀ i, Integrable (x i) ∧ convolve (dsIdem l) (x i) = x i) ∧
    W = fun y ↦ ∑ i, convolve (F i) (x i) y}

/-- `G ∈ ∑_{l ∈ Λs} IsoSpan(l)`. -/
def IsIsoApprox (rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ) (Λs : Finset (HCParam ε))
    (G : 𝔰.G₁ → EuclideanSpace ℂ I) : Prop :=
  ∃ Gl : HCParam ε → 𝔰.G₁ → EuclideanSpace ℂ I, (∀ l ∈ Λs, Gl l ∈ IsoSpan rep l) ∧
    G = fun y ↦ ∑ l ∈ Λs, Gl l y

/-- The remainder projection `Q = 1 - P_{Λs}`: orthogonal, commuting with right translation on `ℋ`
(Lemma 3.2), and zero on `∑_{l ∈ Λs} IsoSpan(l)`. -/
structure IsSpectralRemainder (rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ)
    (Λs : Finset (HCParam ε)) (Q : BesselL2 𝔰 I →L[ℂ] BesselL2 𝔰 I) : Prop where
  proj : IsInvariantProj rep Q
  kills : ∀ G : 𝔰.G₁ → EuclideanSpace ℂ I, IsIsoApprox rep Λs G → MemLp G 2 besselQuotMeasure →
    Q (toH G) = 0

/-- **The split (Proposition 3.6)**, as a statement about `Q` and an `L²`-remainder constant `N` at
radius `R`: for every `c ≥ 0` with `1 ≤ c · d(l)` for `l ∈ Λs` and every `F ∈ ℋ`,
`SchurLeOn R F ((√(c ‖F‖²) + √(N ‖Q F‖²))²)`. On paper: `P F = ∑ P_{𝓗(l)} F` with orthogonal
parts (S3), each with `SchurLe (‖P_{𝓗(l)} F‖² / d(l))` (S2 with Lemma SC, Lemma 3.2), and
`‖T_φ Q F‖² ≤ N ‖φ‖₂² ‖Q F‖²` (Definition 3.3). -/
def SpectralSplitOn (rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ)
    (Λs : Finset (HCParam ε)) (Q : BesselL2 𝔰 I →L[ℂ] BesselL2 𝔰 I) (N R : ℝ) : Prop :=
  ∀ c : ℝ, 0 ≤ c → (∀ l ∈ Λs, 1 ≤ c * l.formalDegree) →
    ∀ F : 𝔰.G₁ → EuclideanSpace ℂ I, IsBesselL2 rep F →
      SchurLeOn R F (ENNReal.ofReal ((√(c * ‖toH F‖ ^ 2) + √(N * ‖Q (toH F)‖ ^ 2)) ^ 2))

/-- **Definition 6.1 (FL-T at the empty word)**: `dist_ℋ(ψW, ∑_{l ∈ Λs} IsoSpan(l)) ≤ ϑ ‖W‖`. -/
def CutApprox {b : ℝ} {f : ℕ} (X : BesselSystem 𝔰 b f) (ψ : C(𝔰.G₁, ℝ))
    (Λs : Finset (HCParam ε)) (ϑ : ℝ) : Prop :=
  ∀ δ > 0, ∃ G : 𝔰.G₁ → EuclideanSpace ℂ X.Index, IsIsoApprox X.rep Λs G ∧
    MemLp G 2 besselQuotMeasure ∧
    ∫⁻ y, ‖X.pieceFn ψ y - G y‖ₑ ^ 2 ∂besselQuotMeasure ≤
      ENNReal.ofReal ((ϑ + δ) ^ 2) * Fintype.card X.Index

lemma norm_toH_le_of_lintegral {F : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : MemLp F 2 besselQuotMeasure)
    {a : ℝ} (ha : 0 ≤ a) (h : ∫⁻ y, ‖F y‖ₑ ^ 2 ∂besselQuotMeasure ≤ ENNReal.ofReal (a ^ 2)) :
    ‖toH F‖ ≤ a := by
  rw [← ofReal_norm_toH_sq hF, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) ha two_ne_zero).1 h

lemma prod_daggerWord {Λ : 𝔰.EntryIndex → ℝ} (hΛ : ∀ l, Λ (𝔰.dagger l) = Λ l) (B : ℝ)
    (w : List 𝔰.EntryIndex) :
    (((w.map 𝔰.dagger).reverse ++ w).map fun l ↦ B + 2 * Λ l).prod =
      (w.map fun l ↦ B + 2 * Λ l).prod ^ 2 := by
  rw [List.map_append, List.prod_append, List.map_reverse, List.prod_reverse, List.map_map, sq]
  congr 2
  exact List.map_congr_left fun l _ ↦ by simp [hΛ]

lemma list_prod_map_sq {α : Type*} (g : α → ℝ) :
    ∀ w : List α, (w.map fun l ↦ g l ^ 2).prod = (w.map g).prod ^ 2
  | [] => by simp
  | l :: w => by simp [list_prod_map_sq g w, mul_pow]

lemma RealPlace.HasSchurBoundPerLetterOn.mono_const {R : ℝ} {W : 𝔰.G₁ → EuclideanSpace ℂ I}
    {B : 𝔰.EntryIndex → ℝ} {D D' : ENNReal} (h : RealPlace.HasSchurBoundPerLetterOn R W rep B D)
    (hD : D ≤ D') : RealPlace.HasSchurBoundPerLetterOn R W rep B D' := by
  obtain ⟨V, hW, hV⟩ := h
  exact ⟨V, hW, fun w ↦ ⟨(hV w).1, (hV w).2.1, fun hw ↦ ((hV w).2.2 hw).mono le_rfl
    (mul_le_mul' le_rfl hD)⟩⟩

/-! ### Sanity checks: the spectral input is satisfiable in form -/

namespace BesselSystem

variable {b : ℝ} {f : ℕ}

/-- **Theorem S**. -/
theorem hasSchurBoundPerLetterOn_pieceFn (X : BesselSystem 𝔰 b f) {l₀ : HCParam ε} {A L : ℕ}
    (h_gap : l₀.HasLargeGap A) (hL : ∀ a : 𝔰.BesselIndex, |l₀ a| ≤ L)
    (hconv : convolve (X.besselFn .full) (fun g : 𝔰.G₁ ↦ l₀.formalDegree * l₀.dsCoeffInFrame g) =
      X.besselFn .full)
    {ψ : C(𝔰.G₁, ℝ)} {Λ : 𝔰.EntryIndex → ℝ} (hψ : IsAdmissibleCut ψ Λ) {B : ℝ}
    (hB : ((((𝔰.r + 1) ^ 4 * (L + 𝔰.r + 1 + 4 * 𝔰.n ^ 2) : ℕ) : ℝ)) ≤ B)
    {Λs : Finset (HCParam ε)} {Q : BesselL2 𝔰 X.Index →L[ℂ] BesselL2 𝔰 X.Index}
    (hQ : IsSpectralRemainder X.rep Λs Q) {C ϑ N R : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ l ∈ Λs, X.deg ≤ C * l.formalDegree) (hϑ0 : 0 ≤ ϑ) (hϑ : CutApprox X ψ Λs ϑ)
    (hN0 : 0 ≤ N) (hsplit : SpectralSplitOn X.rep Λs Q N R) :
    RealPlace.HasSchurBoundPerLetterOn R (X.pieceFn ψ) X.rep (fun l ↦ B + 2 * Λ l)
      (ENNReal.ofReal ((√C + √(N * X.deg * ϑ)) ^ 2 / X.deg) * Fintype.card X.Index) := by
  set W := X.besselFn .full with hW_def
  have hW : IsBesselFunction X.rep W := X.isCutPair.isBesselFunction .full
  have W_int : Integrable W besselQuotMeasure := X.isCutPair.integrable .full
  have W_sq : ∫⁻ y, ‖W y‖ₑ ^ 2 ∂besselQuotMeasure = Fintype.card X.Index :=
    X.isCutPair.lintegral_sq_full_eq
  have hcard : ((Fintype.card X.Index : ℝ≥0∞)) = ENNReal.ofReal (Fintype.card X.Index : ℝ) := by
    simp
  set K : ℝ := √(Fintype.card X.Index : ℝ) with hK_def
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  have hKsq : K ^ 2 = Fintype.card X.Index := Real.sq_sqrt (by positivity)
  have hdeg := X.deg_pos
  have hB0 : 0 ≤ B := le_trans (by positivity) hB
  obtain ⟨V, hV0, hV, hVl2⟩ := exists_derivFamily_of_convolve_eq hW W_int h_gap hL hconv
  obtain ⟨ψw, hψw⟩ := hψ.exists_cutFamily
  set V' := cutWord ψw V with hV'_def
  have hV' : IsDerivFamily X.rep V' := isDerivFamily_cutWord hψw hV
  -- Lemma 2.1: `‖V u‖ ≤ B^{|u|} √|I|`
  have hVn : ∀ u : List 𝔰.EntryIndex, u.length ≤ 4 * 𝔰.n ^ 2 →
      ‖toH (V u)‖ ≤ B ^ u.length * K := by
    intro u hu
    have hβ : ((((𝔰.r + 1) ^ 4 * (L + 𝔰.r + 1 + u.length) : ℕ) : ℝ)) ≤ B := by
      refine le_trans ?_ hB
      exact_mod_cast Nat.mul_le_mul_left _ (by omega)
    refine norm_toH_le_of_lintegral (hV.l2 u).memLp (by positivity) ?_
    refine (hVl2 u).trans ?_
    rw [W_sq, hcard, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_pow, ← pow_mul, hKsq, mul_comm 2 u.length]
    gcongr
  -- Lemma 4.3
  have hV'n : ∀ u : List 𝔰.EntryIndex, u.length ≤ 4 * 𝔰.n ^ 2 →
      ‖toH (V' u)‖ ≤ (u.map fun l ↦ B + 2 * Λ l).prod * K :=
    norm_toH_cutWord_le hψw hV hK0 hVn
  -- `V′ [] = ψ W`
  have hV'0 : X.pieceFn ψ = V' [] := by
    ext1 g
    rw [hV'_def, cutWord_nil, hψw.nil, hV0, pieceFn_apply]
  -- FL-T at the empty word: `‖Q (ψ W)‖ ≤ ϑ √|I|`
  have hQ0 : ‖Q (toH (V' []))‖ ≤ ϑ * K := by
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨G, hG, hGm, hGd⟩ := hϑ (η / (K + 1)) (by positivity)
    have hV'm : MemLp (V' []) 2 besselQuotMeasure := (hV'.l2 []).memLp
    have h1 : Q (toH (V' [])) = Q (toH (fun y ↦ V' [] y - G y)) := by
      rw [toH_sub hV'm hGm, map_sub, hQ.kills G hG hGm, sub_zero]
    have h2 : ‖toH (fun y ↦ V' [] y - G y)‖ ≤ (ϑ + η / (K + 1)) * K := by
      refine norm_toH_le_of_lintegral (hV'm.sub hGm) (by positivity) ?_
      rw [← hV'0, mul_pow, hKsq, ENNReal.ofReal_mul (by positivity), ← hcard]
      exact hGd
    rw [h1]
    refine (hQ.proj.orth.norm_le _).trans (h2.trans ?_)
    have : η / (K + 1) * K ≤ η := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    nlinarith
  refine ⟨V', congrArg DFunLike.coe hV'0, fun w ↦ ⟨(hV'.l2 w).bessel, hV'.deriv w, fun hw ↦ ?_⟩⟩
  set Pw := (w.map fun l ↦ B + 2 * Λ l).prod with hPw
  have hPw0 : 0 ≤ Pw := List.prod_nonneg fun x hx ↦ by
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
    linarith [hψ.nonneg l]
  -- Proposition 5.3 with the gate inputs
  have hnorm : ‖toH (V' w)‖ ≤ Pw * K := hV'n w (by omega)
  have hQw : ‖Q (toH (V' w))‖ ^ 2 ≤ ϑ * Pw ^ 2 * K ^ 2 := by
    have h1 := hV'.norm_sq_proj_le hQ.proj w
    have h2 := hV'n ((w.map 𝔰.dagger).reverse ++ w) (by simp; omega)
    rw [prod_daggerWord hψ.symm] at h2
    calc ‖Q (toH (V' w))‖ ^ 2 ≤ ‖Q (toH (V' []))‖ * ‖toH (V' ((w.map 𝔰.dagger).reverse ++ w))‖ := h1
      _ ≤ (ϑ * K) * (Pw ^ 2 * K) := mul_le_mul hQ0 h2 (norm_nonneg _) (by positivity)
      _ = ϑ * Pw ^ 2 * K ^ 2 := by ring
  -- the split
  set c := C / X.deg with hc
  have hc0 : 0 ≤ c := div_nonneg hC0 hdeg.le
  have hcl : ∀ l ∈ Λs, 1 ≤ c * l.formalDegree := fun l hl ↦ by
    rw [hc, div_mul_eq_mul_div, le_div_iff₀ hdeg, one_mul]; exact hC l hl
  refine (hsplit c hc0 hcl _ (hV'.l2 w)).mono le_rfl ?_
  -- arithmetic
  have e1 : √(c * ‖toH (V' w)‖ ^ 2) ≤ √c * (Pw * K) := by
    rw [Real.sqrt_mul hc0, Real.sqrt_sq (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)
  have e2 : √(N * ‖Q (toH (V' w))‖ ^ 2) ≤ √(N * ϑ) * (Pw * K) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Pw * K), ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have := mul_le_mul_of_nonneg_left hQw hN0
    nlinarith
  have e3 : (√(c * ‖toH (V' w)‖ ^ 2) + √(N * ‖Q (toH (V' w))‖ ^ 2)) ^ 2 ≤
      (Pw * K) ^ 2 * (√c + √(N * ϑ)) ^ 2 := by
    rw [← mul_pow]
    have hs : √(c * ‖toH (V' w)‖ ^ 2) + √(N * ‖Q (toH (V' w))‖ ^ 2) ≤
        Pw * K * (√c + √(N * ϑ)) := by nlinarith
    exact pow_le_pow_left₀ (by positivity) hs 2
  have e4 : (√c + √(N * ϑ)) ^ 2 = (√C + √(N * X.deg * ϑ)) ^ 2 / X.deg := by
    have hsd : √X.deg ^ 2 = X.deg := Real.sq_sqrt hdeg.le
    have hsd0 : 0 < √X.deg := Real.sqrt_pos.2 hdeg
    have h1 : √c = √C / √X.deg := by rw [hc, Real.sqrt_div' C hdeg.le]
    have h2 : √(N * ϑ) = √(N * X.deg * ϑ) / √X.deg := by
      rw [eq_div_iff hsd0.ne', ← Real.sqrt_mul (by positivity)]
      congr 1; ring
    rw [h1, h2, ← add_div, div_pow, hsd]
  have hsq : (w.map fun l ↦ (B + 2 * Λ l) ^ 2).prod = Pw ^ 2 := by
    rw [hPw]; exact list_prod_map_sq _ w
  rw [hsq, hcard, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (e3.trans_eq ?_)
  rw [e4, mul_pow, hKsq]
  ring

end BesselSystem

end New
