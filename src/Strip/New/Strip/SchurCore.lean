module

import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Sheaves.Presheaf
import Strip.Lib.Analytic.ThetaTori.AppellHumbertData
import Strip.Lib.DiscreteSeries.Bessel.SchurBound
import Strip.Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure
import Strip.Lib.DiscreteSeries.Bruhat.ComplexPlace
import Strip.Lib.DiscreteSeries.FlenstedJensen.PsiKTypes
import Strip.Lib.DiscreteSeries.Haar.TotalMass
import Strip.Lib.DiscreteSeries.Holomorphic.HighestVectorExtension
import Strip.Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors
import Strip.Lib.DiscreteSeries.Rigidity.RepresentationsAndCasimirs
import Strip.New.Spanning.Bessel.SchurBound
public import Strip.New.Strip.SchurSplit
import TauCeti.MeasureTheory.Constructions.Polish.Units
import TauCeti.Topology.Algebra.Group.Basic
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.MetricSpace.Polish.Matrix

set_option autoImplicit false

/-!
# The isotypic core

For a Bessel function `F` and its right translates, `k_{F,F'}(g) = ∫ ⟪F y, F' (y g)⟫ dν`.

* `New.pairKernel`: `k_{F,F'}`; it is reproduced on the right by `dsIdem l'` if `F' ∈ 𝓛(l')`
  and on the left by `dsIdem l` if `F ∈ 𝓛(l)`.
* **Two-function Schur relation** (polarised F13): for `F, F' ∈ 𝓛(l)`,
  `k_{F,F'} = dsIdem l / d(l) · ⟪F, F'⟫`.
* **Vanishing** (S3 kernel): for `l ≠ l'` of the same order, `k_{F,F'} = 0`, by the `K`-type
  identities of `c_λ` (lowest `K`-type once, no `K`-types outside `Λ + rootCone`).
* **S1**: `⟪F ⋆ x, F' ⋆ x'⟫_ν = d⁻¹ ⟪F, F'⟫_ν ⟪x, x'⟫_{L²(G₁)}`.
* **S2** (`New.IsoSpan.schurLe`): every `W ∈ IsoSpan(l)` has `SchurLe W (‖W‖² / d(l))`: factor the
  Gram matrix of the `F_i` as `Bᴴ B`, so `‖∑ F_i ⋆ u_i‖² = d⁻¹ ∑_k ‖∑_i B_{ki} u_i‖²` (S1), and
  apply Schur's bound on `G₁` (F13 with trivial subgroup and `F = dsIdem l`) to each `z_k`.
* **S3** (`New.IsoSpan.inner_toH_eq_zero`): `IsoSpan(l) ⊥ IsoSpan(l')` for `l ≠ l'` of one order.
* **`New.isotypicCore_of_gap`**: `IsotypicCore rep Λs` for every `Λs` of one order with gaps.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 1000000

namespace New

open MeasureTheory Filter Topology Matrix Set DiscreteSeries
open scoped InnerProductSpace ENNReal ComplexConjugate

variable {𝔰 : Shape} {I : Type} [Fintype I] [DecidableEq I] {ε : 𝔰.BesselIndex → ℤˣ}
  [DiscreteSeries.UnitarySignFrame 𝔰 ε] {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ}

/-! ### The pair kernel -/

/-- `k_{F,F'}(g) = ∫ ⟪F y, F' (y g)⟫ dν`. -/
def pairKernel (F F' : 𝔰.G₁ → EuclideanSpace ℂ I) (g : 𝔰.G₁) : ℂ :=
  ∫ y, ⟪F y, F' (y * g)⟫_ℂ ∂besselQuotMeasure

variable {F F' : 𝔰.G₁ → EuclideanSpace ℂ I}

lemma pairKernel_shift (hF : IsBesselFunction rep F) (hF' : IsBesselFunction rep F')
    (s t : 𝔰.G₁) :
    ∫ y, ⟪F (y * s), F' (y * t)⟫_ℂ ∂besselQuotMeasure = pairKernel F F' (s⁻¹ * t) := by
  have := hF.integral_inner_translate (hF'.translate (s⁻¹ * t)) s
  simpa [pairKernel, mul_assoc] using this

lemma isBoundedMeasurable_pairKernel (hF : IsBesselFunction rep F)
    (hF_int : Integrable F besselQuotMeasure) (hF' : IsBesselFunction rep F') :
    IsBoundedMeasurable (pairKernel F F') := by
  have hFm : StronglyMeasurable F := hF.stronglyMeasurable
  have hF'm : StronglyMeasurable F' := hF'.stronglyMeasurable
  obtain ⟨C, hC⟩ := hF'.bounded
  refine ⟨StronglyMeasurable.integral_prod_right (f := fun g y ↦ ⟪F y, F' (y * g)⟫_ℂ)
    (by fun_prop), ∫ y, ‖F y‖ * C ∂besselQuotMeasure, fun g ↦ norm_integral_le_of_norm_le
      (hF_int.norm.mul_const C) (.of_forall fun y ↦ ?_)⟩
  exact (norm_inner_le_norm ..).trans (by grw [hC (y * g)])

/-- Right reproduction: if `F' ⋆ ψ' = F'`, then `k g = ∫ ψ' t⁻¹ k (g t)`. -/
lemma pairKernel_right {ψ' : 𝔰.G₁ → ℂ} (hψ' : Integrable ψ') (hF : IsBesselFunction rep F)
    (hF' : IsBesselFunction rep F') (hF'_int : Integrable F' besselQuotMeasure)
    (hF'_conv : convolve F' ψ' = F') (g : 𝔰.G₁) :
    pairKernel F F' g = ∫ t, ψ' t⁻¹ * pairKernel F F' (g * t) := by
  have h1 : pairKernel F F' g = ∫ y, ⟪F (y * g⁻¹), convolve F' ψ' y⟫_ℂ ∂besselQuotMeasure := by
    rw [hF'_conv]
    have := pairKernel_shift hF hF' g⁻¹ 1
    simp only [mul_one, inv_inv] at this
    exact this.symm
  rw [h1, hF'.toIsBoundedMeasurable.integral_inner_convolve rfl (by simp) hF'.map_unipotent_mul
    hF'_int hψ' (hF.translate g⁻¹).toIsBoundedMeasurable]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [pairKernel_shift hF hF', inv_inv]

/-- Left reproduction: if `F ⋆ ψ = F` with `ψ g⁻¹ = conj (ψ g)`, then `k g = ∫ ψ t k (t⁻¹ g)`. -/
lemma pairKernel_left {ψ : 𝔰.G₁ → ℂ} (hψ : Integrable ψ) (hψ_inv : ∀ g, ψ g⁻¹ = conj (ψ g))
    (hF : IsBesselFunction rep F) (hF_int : Integrable F besselQuotMeasure)
    (hF_conv : convolve F ψ = F) (hF' : IsBesselFunction rep F') (g : 𝔰.G₁) :
    pairKernel F F' g = ∫ t, ψ t * pairKernel F F' (t⁻¹ * g) := by
  have h1 : pairKernel F F' g =
      conj (∫ y, ⟪F' (y * g), convolve F ψ y⟫_ℂ ∂besselQuotMeasure) := by
    rw [hF_conv, pairKernel, ← integral_conj]
    simp_rw [inner_conj_symm]
  rw [h1, hF.toIsBoundedMeasurable.integral_inner_convolve rfl (by simp) hF.map_unipotent_mul
    hF_int hψ (hF'.translate g).toIsBoundedMeasurable, ← integral_conj]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [map_mul, hψ_inv, RCLike.conj_conj, ← pairKernel_shift hF hF' t g, ← integral_conj]
  simp_rw [inner_conj_symm]

/-- Copy of the private `IsIdempotentKernel.eq_div_mul_apply_one` (SchurBound.lean), on `G₁`. -/
lemma eq_div_mul_apply_one_G₁ {ψ : 𝔰.G₁ → ℂ} {d : ℝ} (hψ : IsIdempotentKernel ψ)
    (hψ_one : ψ 1 = d) {k : 𝔰.G₁ → ℂ} (k_bdd : IsBoundedMeasurable k)
    (right : ∀ g, k g = ∫ t, ψ t⁻¹ * k (g * t))
    (left : ∀ g, k g = ∫ t, ψ t * k (t⁻¹ * g)) (g : 𝔰.G₁) :
    k g = ψ g / d * k 1 := calc
  k g = ∫ s, ψ s * ∫ t, ψ t⁻¹ * k (s⁻¹ * g * t) := by simp only [left g, ← right]
  _ = ∫ t, (∫ s, ψ s * ψ ((s * t)⁻¹ * g)) * k t := by
    simpa only [smul_eq_mul, _root_.mul_inv_rev, inv_inv, mul_assoc] using
      (integral_conv (fun s ↦ s⁻¹ * g) hψ.integrable hψ.integrable.comp_inv k_bdd).2
  _ = ψ g / d * ∫ t, ψ t⁻¹ * k t := by
    simp only [hψ.convolution_eq, hψ_one, ← integral_const_mul]
    congr with t
    ring
  _ = ψ g / d * k 1 := by simp only [right 1, one_mul]

/-- **Two-function Schur relation** (F13 polarised): for `F, F' ∈ 𝓛(l)`,
`∫ ⟪F y, F' (y g)⟫ dν = dsIdem l g / d(l) · ∫ ⟪F, F'⟫ dν`. -/
theorem pairKernel_eq_of_mem_dsGenSpace {l : HCParam ε} {A : ℕ} (h_gap : l.HasLargeGap A)
    (hF : F ∈ dsGenSpace rep l) (hF' : F' ∈ dsGenSpace rep l) (g : 𝔰.G₁) :
    pairKernel F F' g =
      dsIdem l g / l.formalDegree * ∫ y, ⟪F y, F' y⟫_ℂ ∂besselQuotMeasure := by
  have hψ := isIdempotentKernel_dsIdem (𝔰 := 𝔰) h_gap
  have h1 : pairKernel F F' 1 = ∫ y, ⟪F y, F' y⟫_ℂ ∂besselQuotMeasure := by simp [pairKernel]
  rw [← h1]
  exact eq_div_mul_apply_one_G₁ hψ (by simp [dsIdem, HCParam.dsCoeffInFrame])
    (isBoundedMeasurable_pairKernel hF.1 hF.2.1 hF'.1)
    (pairKernel_right hψ.integrable hF.1 hF'.1 hF'.2.1 hF'.2.2)
    (pairKernel_left hψ.integrable hψ.apply_inv hF.1 hF.2.1 hF.2.2 hF'.1) g

/-- **The pairing of two convolutions** through the pair kernel (Fubini twice). -/
theorem integral_inner_convolve_convolve (hF : IsBesselFunction rep F)
    (hF_int : Integrable F besselQuotMeasure) (hF' : IsBesselFunction rep F')
    (hF'_int : Integrable F' besselQuotMeasure) {x x' : 𝔰.G₁ → ℂ} (hx : Integrable x)
    (hx' : Integrable x') :
    ∫ y, ⟪convolve F x y, convolve F' x' y⟫_ℂ ∂besselQuotMeasure =
      ∫ b, x' b⁻¹ * ∫ a, conj (x a⁻¹) * pairKernel F F' (a⁻¹ * b) := by
  rw [hF'.toIsBoundedMeasurable.integral_inner_convolve rfl (by simp) hF'.map_unipotent_mul
    hF'_int hx' (hF.convolve_of_integrable hx).toIsBoundedMeasurable]
  refine integral_congr_ae (.of_forall fun b ↦ ?_)
  dsimp only
  congr 1
  have h1 : ∫ y, ⟪convolve F x y, F' (y * b)⟫_ℂ ∂besselQuotMeasure =
      conj (∫ y, ⟪F' (y * b), convolve F x y⟫_ℂ ∂besselQuotMeasure) := by
    rw [← integral_conj]; simp_rw [inner_conj_symm]
  rw [h1, hF.toIsBoundedMeasurable.integral_inner_convolve rfl (by simp) hF.map_unipotent_mul
    hF_int hx (hF'.translate b).toIsBoundedMeasurable, ← integral_conj]
  refine integral_congr_ae (.of_forall fun a ↦ ?_)
  dsimp only
  rw [map_mul, ← pairKernel_shift hF hF' a b, ← integral_conj]
  simp_rw [inner_conj_symm]

/-- **Lemma S1**: for `F, F' ∈ 𝓛(l)` and `dsIdem l ⋆ x = x`,
`⟪F ⋆ x, F' ⋆ x'⟫_ν = ⟪F, F'⟫_ν / d(l) · ∫ conj x · x'`. -/
theorem integral_inner_convolve_convolve_same {l : HCParam ε} {A : ℕ} (h_gap : l.HasLargeGap A)
    (hF : F ∈ dsGenSpace rep l) (hF' : F' ∈ dsGenSpace rep l) {x x' : 𝔰.G₁ → ℂ}
    (hx : Integrable x) (hx_conv : convolve (dsIdem l) x = x) (hx' : Integrable x') :
    ∫ y, ⟪convolve F x y, convolve F' x' y⟫_ℂ ∂besselQuotMeasure =
      (∫ y, ⟪F y, F' y⟫_ℂ ∂besselQuotMeasure) / l.formalDegree * ∫ b, conj (x b) * x' b := by
  rw [integral_inner_convolve_convolve hF.1 hF.2.1 hF'.1 hF'.2.1 hx hx']
  have hψ := isIdempotentKernel_dsIdem (𝔰 := 𝔰) h_gap
  set P := ∫ y, ⟪F y, F' y⟫_ℂ ∂besselQuotMeasure
  have inner (b : 𝔰.G₁) : ∫ a, conj (x a⁻¹) * pairKernel F F' (a⁻¹ * b) =
      P / l.formalDegree * conj (x b⁻¹) := by
    simp_rw [pairKernel_eq_of_mem_dsGenSpace h_gap hF hF']
    have hc : ∫ a, x a⁻¹ * dsIdem l (b⁻¹ * a) = x b⁻¹ := by
      have := congrFun hx_conv b⁻¹
      simpa [convolve, smul_eq_mul, mul_comm] using this
    calc ∫ a, conj (x a⁻¹) * (dsIdem l (a⁻¹ * b) / l.formalDegree * P)
        = P / l.formalDegree * conj (∫ a, x a⁻¹ * dsIdem l (b⁻¹ * a)) := by
          rw [← integral_conj, ← integral_const_mul]
          refine integral_congr_ae (.of_forall fun a ↦ ?_)
          simp only [map_mul, ← hψ.apply_inv, _root_.mul_inv_rev, inv_inv]
          ring
      _ = _ := by rw [hc]
  simp_rw [inner]
  calc ∫ b, x' b⁻¹ * (P / l.formalDegree * conj (x b⁻¹))
      = ∫ b, P / l.formalDegree * (conj (x b⁻¹) * x' b⁻¹) :=
        integral_congr_ae (.of_forall fun b ↦ by ring)
    _ = _ := by rw [integral_const_mul, integral_inv_eq_self (fun b ↦ conj (x b) * x' b)]

/-! ### Vanishing for distinct parameters of one order (the kernel of S3) -/

/-- The maximal compact subgroup `K ⊂ U(diag ε)`, carried into `G₁` by the frame. -/
def kEmbed (κ : maxCompactU ε) : 𝔰.G₁ := (frameEquiv : 𝔰.G₁ ≃ₜ* USign ε).symm (κ : USign ε)

lemma continuous_kEmbed : Continuous (kEmbed (𝔰 := 𝔰) (ε := ε)) :=
  (frameEquiv : 𝔰.G₁ ≃ₜ* USign ε).symm.continuous.comp continuous_subtypeVal

omit [DiscreteSeries.UnitarySignFrame 𝔰 ε] in
lemma integrable_conj_weightMinors (ν : 𝔰.BesselIndex → ℤ) :
    Integrable (fun κ : maxCompactU ε ↦ conj (weightMinors ν κ)) (haarK ε) :=
  integrable_of_compactSpace (by fun_prop (disch := simp [GeneralLinearGroup.det_ne_zero]))

lemma dsIdem_mul_kEmbed_mul (l : HCParam ε) (g c : 𝔰.G₁) (κ : maxCompactU ε) :
    dsIdem l (g * kEmbed κ * c) = l.formalDegree *
      l.dsCoeff ↑((frameEquiv : 𝔰.G₁ ≃ₜ* USign ε) g * κ * (frameEquiv : 𝔰.G₁ ≃ₜ* USign ε) c) := by
  simp [dsIdem, HCParam.dsCoeffInFrame, kEmbed, map_mul]

variable {l l' : HCParam ε} {A A' : ℕ}

/-- **The lowest `K`-type of `l'` on the right**: if `F' ∈ 𝓛(l')`, then
`N_{Λ'} k(g) = ∫_K conj m_{Λ'}(κ) k(g κ) dκ` for `k = k_{F,F'}`. -/
theorem pairKernel_kType (hl' : l'.HasLargeGap A') (hF : IsBesselFunction rep F)
    (hF_int : Integrable F besselQuotMeasure) (hF' : F' ∈ dsGenSpace rep l') (g : 𝔰.G₁) :
    (l'.lowestKType.kTypeNormSq : ℂ) * pairKernel F F' g =
      ∫ κ : maxCompactU ε, conj (weightMinors l'.lowestKType κ) *
        pairKernel F F' (g * kEmbed κ) ∂haarK ε := by
  have hψ' := isIdempotentKernel_dsIdem (𝔰 := 𝔰) hl'
  have k_bdd := isBoundedMeasurable_pairKernel hF hF_int hF'.1
  have hR (z : 𝔰.G₁) := pairKernel_right hψ'.integrable hF hF'.1 hF'.2.1 hF'.2.2 z
  have h_conv := (integral_conv kEmbed (integrable_conj_weightMinors (ε := ε) l'.lowestKType)
    (α := fun a ↦ dsIdem l' a⁻¹) hψ'.integrable.comp_inv
    (k_bdd.comp (measurable_const_mul g)) continuous_kEmbed.measurable).2
  have h_inner (a : 𝔰.G₁) : ∫ κ : maxCompactU ε, conj (weightMinors l'.lowestKType κ) *
      dsIdem l' ((kEmbed κ)⁻¹ * a)⁻¹ ∂haarK ε =
      l'.lowestKType.kTypeNormSq * dsIdem l' a⁻¹ := by
    have := integral_conj_weightMinors_lowestKType_mul_dsCoeff hl'
      ((frameEquiv : 𝔰.G₁ ≃ₜ* USign ε) a⁻¹) 1
    have e (κ : maxCompactU ε) : dsIdem l' ((kEmbed κ)⁻¹ * a)⁻¹ = l'.formalDegree *
        l'.dsCoeff ↑((frameEquiv : 𝔰.G₁ ≃ₜ* USign ε) a⁻¹ * κ * 1) := by
      rw [show ((kEmbed κ)⁻¹ * a)⁻¹ = a⁻¹ * kEmbed κ * 1 by simp [_root_.mul_inv_rev],
        dsIdem_mul_kEmbed_mul, map_one]
    simp_rw [e, mul_left_comm _ (l'.formalDegree : ℂ), integral_const_mul, this]
    simp [dsIdem, HCParam.dsCoeffInFrame, dsCoeff_one]
    ring
  simp only [smul_eq_mul, h_inner] at h_conv
  rw [hR g]
  calc (l'.lowestKType.kTypeNormSq : ℂ) * ∫ t, dsIdem l' t⁻¹ * pairKernel F F' (g * t)
      = ∫ t, (l'.lowestKType.kTypeNormSq * dsIdem l' t⁻¹) * pairKernel F F' (g * t) := by
        rw [← integral_const_mul]; simp only [mul_assoc]
    _ = _ := by
      rw [← h_conv]
      refine integral_congr_ae (.of_forall fun κ ↦ ?_)
      dsimp only
      rw [hR (g * kEmbed κ)]
      simp only [mul_assoc]

/-- **Vanishing (the kernel of S3)**: if `F ∈ 𝓛(l)`, `F' ∈ 𝓛(l')`, the lowest `K`-type `Λ'` of
`l'` is `K`-dominant for `-l` and `Λ' - Λ ∉ rootCone l`, then `k_{F,F'} = 0`. -/
theorem pairKernel_eq_zero (hl : l.HasLargeGap A) (hl' : l'.HasLargeGap A')
    (hdom : IsKDominant ε (-l) l'.lowestKType)
    (hcone : l'.lowestKType - l.lowestKType ∉ l.rootCone)
    (hF : F ∈ dsGenSpace rep l) (hF' : F' ∈ dsGenSpace rep l') (g : 𝔰.G₁) :
    pairKernel F F' g = 0 := by
  have hψ := isIdempotentKernel_dsIdem (𝔰 := 𝔰) hl
  have k_bdd := isBoundedMeasurable_pairKernel hF.1 hF.2.1 hF'.1
  have hL (z : 𝔰.G₁) := pairKernel_left hψ.integrable hψ.apply_inv hF.1 hF.2.1 hF.2.2 hF'.1 z
  have hN : (l'.lowestKType.kTypeNormSq : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (kTypeNormSq_pos _).ne'
  refine (mul_eq_zero.1 ?_).resolve_left hN
  rw [pairKernel_kType hl' hF.1 hF.2.1 hF' g]
  have h_sub (κ : maxCompactU ε) : pairKernel F F' (g * kEmbed κ) =
      ∫ c, dsIdem l (g * c) * pairKernel F F' (c⁻¹ * kEmbed κ) := by
    rw [hL, ← integral_mul_left_eq_self _ g]
    refine integral_congr_ae (.of_forall fun c ↦ ?_)
    simp [_root_.mul_inv_rev, mul_assoc]
  have h_conv := (integral_conv (fun κ ↦ (kEmbed κ)⁻¹)
    (integrable_conj_weightMinors (ε := ε) l'.lowestKType)
    (α := fun c ↦ dsIdem l (g * c)) (hψ.integrable.comp_mul_left g)
    (k_bdd.comp measurable_inv) continuous_kEmbed.inv.measurable).2
  have h_inner (c : 𝔰.G₁) : ∫ κ : maxCompactU ε, conj (weightMinors l'.lowestKType κ) *
      dsIdem l (g * ((kEmbed κ)⁻¹⁻¹ * c)) ∂haarK ε = 0 := by
    simp_rw [inv_inv, ← mul_assoc, dsIdem_mul_kEmbed_mul, mul_left_comm _ (l.formalDegree : ℂ),
      integral_const_mul, integral_conj_weightMinors_mul_dsCoeff_eq_zero hl _ _ hdom hcone,
      mul_zero]
  simp only [smul_eq_mul, h_inner, zero_mul, integral_zero] at h_conv
  rw [← h_conv]
  refine integral_congr_ae (.of_forall fun κ ↦ ?_)
  dsimp only
  rw [h_sub]
  simp

/-! ### Distinct parameters of one order -/

omit [DiscreteSeries.UnitarySignFrame 𝔰 ε] in
lemma twoRho_congr (hord : ∀ i j, l i < l j ↔ l' i < l' j) (r : 𝔰.BesselIndex → 𝔰.BesselIndex → Prop)
    [DecidableRel r] (i : 𝔰.BesselIndex) : twoRho l r i = twoRho l' r i := by
  simp only [twoRho, hord]

omit [DiscreteSeries.UnitarySignFrame 𝔰 ε] in
/-- For parameters of one order with gaps, `Λ(l) = Λ(l')` forces `l = l'`. -/
lemma eq_of_lowestKType_eq {h h' : ℕ} (hl : l.HasGap h) (hl' : l'.HasGap h')
    (hord : ∀ i j, l i < l j ↔ l' i < l' j) (hΛ : l.lowestKType = l'.lowestKType) : l = l' := by
  funext i
  have h1 := congrFun hΛ i
  simp only [HCParam.lowestKType, paramAddRho, twoRho_congr hord] at h1
  obtain ⟨a, ha⟩ := hl.parity i
  obtain ⟨b, hb⟩ := hl'.parity i
  omega

omit [DiscreteSeries.UnitarySignFrame 𝔰 ε] in
/-- For parameters of one order with gaps and `l ≠ l'`, one of `Λ' - Λ ∉ rootCone l`,
`Λ - Λ' ∉ rootCone l'` holds (the cone is pointed). -/
lemma lowestKType_sub_notMem_rootCone {h h' : ℕ} (hl : l.HasGap h) (hl' : l'.HasGap h')
    (hord : ∀ i j, l i < l j ↔ l' i < l' j) (hne : l ≠ l') :
    l'.lowestKType - l.lowestKType ∉ l.rootCone ∨
      l.lowestKType - l'.lowestKType ∉ l'.rootCone := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  set β := l'.lowestKType - l.lowestKType
  have hzero (o : 𝔰.BesselIndex → ℤ) (ho : ∀ i j, l j < l i → o i < o j) : o ⬝ᵥ β = 0 := by
    have a1 := h1 o ho
    have a2 := h2 o fun i j hij ↦ ho i j ((hord j i).2 hij)
    have : l.lowestKType - l'.lowestKType = -β := by simp [β]
    rw [this, dotProduct_neg] at a2
    omega
  have o0 : ∀ i j, l j < l i → (fun a ↦ -2 * l a) i < (fun a ↦ -2 * l a) j := by
    intro i j hij; simp only; omega
  have hβ : β = 0 := by
    funext c
    have o1 : ∀ i j, l j < l i → (fun a ↦ -2 * l a + (Pi.single c (1 : ℤ) : 𝔰.BesselIndex → ℤ) a) i <
        (fun a ↦ -2 * l a + (Pi.single c (1 : ℤ) : 𝔰.BesselIndex → ℤ) a) j := by
      intro i j hij
      simp only [Pi.single_apply]
      split_ifs <;> omega
    have e0 := hzero _ o0
    have e1 := hzero _ o1
    have : (fun a ↦ -2 * l a + (Pi.single c (1 : ℤ) : 𝔰.BesselIndex → ℤ) a) ⬝ᵥ β =
        (fun a ↦ -2 * l a) ⬝ᵥ β + β c := by
      simp only [dotProduct, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [Pi.zero_apply]
    omega
  exact hne (eq_of_lowestKType_eq hl hl' hord (sub_eq_zero.1 hβ).symm)

omit [DiscreteSeries.UnitarySignFrame 𝔰 ε] in
lemma isKDominant_lowestKType_of_order {h' : ℕ} (hl' : l'.HasGap h')
    (hord : ∀ i j, l i < l j ↔ l' i < l' j) : IsKDominant ε (-l) l'.lowestKType :=
  fun i j he hlt ↦ hl'.isKDominant_lowestKType i j he (by
    simp only [Pi.neg_apply, neg_lt_neg_iff] at hlt ⊢; exact (hord j i).1 hlt)

/-- **`𝓛(l) ⊥ 𝓛(l')` with all right translates**, for `l ≠ l'` of one order with gaps. -/
theorem pairKernel_eq_zero_of_ne (hl : l.HasLargeGap A) (hl' : l'.HasLargeGap A')
    (hord : ∀ i j, l i < l j ↔ l' i < l' j) (hne : l ≠ l')
    (hF : F ∈ dsGenSpace rep l) (hF' : F' ∈ dsGenSpace rep l') (g : 𝔰.G₁) :
    pairKernel F F' g = 0 := by
  rcases lowestKType_sub_notMem_rootCone hl hl' hord hne with h | h
  · exact pairKernel_eq_zero hl hl' (isKDominant_lowestKType_of_order hl' hord) h hF hF' g
  · have h0 := pairKernel_eq_zero hl' hl
      (isKDominant_lowestKType_of_order hl fun i j ↦ (hord i j).symm) h hF' hF g⁻¹
    have e : pairKernel F F' g = conj (pairKernel F' F g⁻¹) := by
      rw [← mul_one g⁻¹, ← pairKernel_shift hF'.1 hF.1, ← integral_conj]
      simp_rw [inner_conj_symm, mul_one]
      rfl
    rw [e, h0, map_zero]

/-! ### S3 on `IsoSpan` -/

lemma dsGenSpace.convolve {l : HCParam ε} {F : 𝔰.G₁ → EuclideanSpace ℂ I}
    (hF : F ∈ dsGenSpace rep l) {x : 𝔰.G₁ → ℂ} (hx : Integrable x) :
    IsBesselFunction rep (convolve F x) ∧ Integrable (convolve F x) besselQuotMeasure :=
  ⟨hF.1.convolve_of_integrable hx,
    hF.1.integrable_convolve_orbit rfl (by simp) hF.1.map_unipotent_mul hF.2.1 hx⟩

/-- The `L²(ν)` pairing of two elements of `IsoSpan`, expanded. -/
lemma integral_inner_isoSpan_eq_sum {l l' : HCParam ε} {m m' : ℕ}
    {F : Fin m → 𝔰.G₁ → EuclideanSpace ℂ I} {x : Fin m → 𝔰.G₁ → ℂ}
    {F' : Fin m' → 𝔰.G₁ → EuclideanSpace ℂ I} {x' : Fin m' → 𝔰.G₁ → ℂ}
    (hF : ∀ i, F i ∈ dsGenSpace rep l) (hx : ∀ i, Integrable (x i))
    (hF' : ∀ j, F' j ∈ dsGenSpace rep l') (hx' : ∀ j, Integrable (x' j)) :
    ∫ y, ⟪∑ i, convolve (F i) (x i) y, ∑ j, convolve (F' j) (x' j) y⟫_ℂ ∂besselQuotMeasure =
      ∑ i, ∑ j, ∫ y, ⟪convolve (F i) (x i) y, convolve (F' j) (x' j) y⟫_ℂ ∂besselQuotMeasure := by
  have hint (i : Fin m) (j : Fin m') : Integrable (fun y ↦
      ⟪convolve (F i) (x i) y, convolve (F' j) (x' j) y⟫_ℂ) besselQuotMeasure :=
    ((dsGenSpace.convolve (hF i) (hx i)).1.toIsBoundedMeasurable).integrable_inner
      (dsGenSpace.convolve (hF' j) (hx' j)).2
  simp_rw [sum_inner, inner_sum]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint i j

/-- **Lemma S3 (B4)**: `IsoSpan(l) ⊥ IsoSpan(l')` in `L²(ν)` for `l ≠ l'` of one order with gaps. -/
theorem IsoSpan.inner_toH_eq_zero (hl : l.HasLargeGap A) (hl' : l'.HasLargeGap A')
    (hord : ∀ i j, l i < l j ↔ l' i < l' j) (hne : l ≠ l')
    {W W' : 𝔰.G₁ → EuclideanSpace ℂ I} (hW : W ∈ IsoSpan rep l) (hW' : W' ∈ IsoSpan rep l') :
    ⟪toH W, toH W'⟫_ℂ = 0 := by
  rw [inner_toH (IsoSpan.memLp hW) (IsoSpan.memLp hW')]
  obtain ⟨m, F, x, hF, hx, rfl⟩ := hW
  obtain ⟨m', F', x', hF', hx', rfl⟩ := hW'
  rw [integral_inner_isoSpan_eq_sum hF (fun i ↦ (hx i).1) hF' (fun j ↦ (hx' j).1)]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [integral_inner_convolve_convolve (hF i).1 (hF i).2.1 (hF' j).1 (hF' j).2.1 (hx i).1
    (hx' j).1]
  simp [pairKernel_eq_zero_of_ne hl hl' hord hne (hF i) (hF' j)]

/-! ### S2: the Schur bound on `IsoSpan` -/

/-- **Schur's bound on `G₁` itself** (F13 for the trivial subgroup, with `F = dsIdem l`): if
`dsIdem l ⋆ z = z`, then `‖z ⋆ φ̌‖₂² ≤ ‖z‖₂² ‖φ‖₂² / d(l)`. -/
theorem lintegral_convolve_inv_le {l : HCParam ε} {A : ℕ} (h_gap : l.HasLargeGap A)
    {z : 𝔰.G₁ → ℂ} (hz : Integrable z) (hz_conv : convolve (dsIdem l) z = z)
    {φ : 𝔰.G₁ → ℂ} (hφ : Integrable φ) :
    ∫⁻ y, ‖convolve z (fun a ↦ φ a⁻¹) y‖ₑ ^ 2 ≤
      ENNReal.ofReal ((∫ g, ‖z g‖ ^ 2) / l.formalDegree) * ∫⁻ y, ‖φ y‖ₑ ^ 2 := by
  have hψ := isIdempotentKernel_dsIdem (𝔰 := 𝔰) h_gap
  have hψ_bdd : IsBoundedMeasurable (dsIdem (𝔰 := 𝔰) l) :=
    isBoundedMeasurable_formalDegree_mul_dsCoeffInFrame h_gap
  have hψ_one : dsIdem (𝔰 := 𝔰) l 1 = l.formalDegree := by
    simp [dsIdem, HCParam.dsCoeffInFrame]
  have hd : 0 < l.formalDegree := formalDegree_pos h_gap
  have hψψ : convolve (dsIdem (𝔰 := 𝔰) l) (dsIdem l) = dsIdem l :=
    convolve_formalDegree_mul_dsCoeffInFrame_self h_gap
  have h := hψ_bdd.lintegral_sq_convolve_convolve_le quotMeasure_bot (c := 1) (by simp) (by simp)
    hψ.integrable hz hψ hψ_one hψψ hψ_bdd hz_conv hφ
  simp only [hz_conv] at h
  have hnorm : ∫⁻ y, ‖dsIdem (𝔰 := 𝔰) l y‖ₑ ^ 2 = ENNReal.ofReal l.formalDegree := by
    have h1 : ((l.formalDegree : ℝ) : ℂ) = (∫ g, ‖dsIdem (𝔰 := 𝔰) l g‖ ^ 2 : ℝ) := by
      simpa [hψ_one, hψ.apply_inv, Complex.mul_conj', ← integral_complex_ofReal] using
        (hψ.convolution_self 1).symm
    rw [lintegral_enorm_sq hψ.integrable hψ_bdd.memLp_top, ← Complex.ofReal_injective h1]
  rw [hnorm, ← ENNReal.ofReal_mul (inv_nonneg.2 hd.le), inv_mul_cancel₀ hd.ne',
    ENNReal.ofReal_one, mul_one] at h
  exact h

/-- A finite Gram matrix factors as `Bᴴ B` (through an orthonormal basis of the span). -/
lemma exists_gram_factor {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {m : ℕ}
    (f : Fin m → E) : ∃ (K : ℕ) (B : Fin K → Fin m → ℂ),
      ∀ i j, ⟪f i, f j⟫_ℂ = ∑ k, conj (B k i) * B k j := by
  let V := Submodule.span ℂ (Set.range f)
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range f)
  let b := stdOrthonormalBasis ℂ V
  have hmem (i : Fin m) : f i ∈ V := Submodule.subset_span (Set.mem_range_self i)
  refine ⟨_, fun k i ↦ ⟪(b k : E), f i⟫_ℂ, fun i j ↦ ?_⟩
  have := b.sum_inner_mul_inner (⟨f i, hmem i⟩ : V) ⟨f j, hmem j⟩
  simp only [Submodule.coe_inner] at this
  rw [← this]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_conj_symm]

/-- **The norm of `∑ F_i ⋆ u_i`** through a factorisation of the Gram matrix of the `F_i`
(Lemma S1 summed): `‖∑ F_i ⋆ u_i‖_ν² = d⁻¹ ∑_k ‖∑_i B_{ki} u_i‖²_{L²(G₁)}`. -/
theorem integral_norm_sq_sum_convolve {l : HCParam ε} {A : ℕ} (h_gap : l.HasLargeGap A)
    {m K : ℕ} {F : Fin m → 𝔰.G₁ → EuclideanSpace ℂ I} {u : Fin m → 𝔰.G₁ → ℂ}
    (hF : ∀ i, F i ∈ dsGenSpace rep l) (hu : ∀ i, Integrable (u i))
    (hu_conv : ∀ i, convolve (dsIdem l) (u i) = u i) (B : Fin K → Fin m → ℂ)
    (hB : ∀ i j, ∫ y, ⟪F i y, F j y⟫_ℂ ∂besselQuotMeasure = ∑ k, conj (B k i) * B k j) :
    ∫ y, ‖∑ i, convolve (F i) (u i) y‖ ^ 2 ∂besselQuotMeasure =
      l.formalDegree⁻¹ * ∑ k, ∫ g, ‖∑ i, B k i * u i g‖ ^ 2 := by
  have hbdd (i : Fin m) : IsBoundedMeasurable (u i) := by
    have := (isBoundedMeasurable_formalDegree_mul_dsCoeffInFrame h_gap).convolve_right (hu i)
    rwa [show (fun g : 𝔰.G₁ ↦ (l.formalDegree : ℂ) * l.dsCoeffInFrame g) = dsIdem l from rfl,
      hu_conv i] at this
  have hprod (i j : Fin m) : Integrable (fun g ↦ conj (u i g) * u j g) := by
    obtain ⟨C, hC⟩ := (hbdd i).bounded
    refine ((hu j).norm.const_mul C).mono' (((hbdd i).stronglyMeasurable.aestronglyMeasurable.star).mul
      (hu j).1) (.of_forall fun g ↦ ?_)
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_right (hC g) (norm_nonneg _)
  apply Complex.ofReal_injective
  push_cast
  have lhs : ((∫ y, ‖∑ i, convolve (F i) (u i) y‖ ^ 2 ∂besselQuotMeasure : ℝ) : ℂ) =
      ∑ i, ∑ j, ∑ k, conj (B k i) * B k j * (l.formalDegree : ℂ)⁻¹ *
        ∫ g, conj (u i g) * u j g := by
    rw [← integral_complex_ofReal]
    have e : (fun y ↦ ((‖∑ i, convolve (F i) (u i) y‖ ^ 2 : ℝ) : ℂ)) =
        fun y ↦ ⟪∑ i, convolve (F i) (u i) y, ∑ j, convolve (F j) (u j) y⟫_ℂ := by
      funext y; simp [inner_self_eq_norm_sq_to_K]
    rw [e, integral_inner_isoSpan_eq_sum hF hu hF hu]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_inner_convolve_convolve_same h_gap (hF i) (hF j) (hu i) (hu_conv i) (hu j), hB,
      Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have rhs (k : Fin K) : ((∫ g, ‖∑ i, B k i * u i g‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, conj (B k i) * B k j * ∫ g, conj (u i g) * u j g := by
    rw [← integral_complex_ofReal]
    have e : (fun g ↦ ((‖∑ i, B k i * u i g‖ ^ 2 : ℝ) : ℂ)) =
        fun g ↦ ∑ i, ∑ j, conj (B k i) * B k j * (conj (u i g) * u j g) := by
      funext g
      rw [Complex.ofReal_pow, ← Complex.conj_mul', map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [map_mul]
      ring
    rw [e, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hprod i j).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hprod i j).const_mul _]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  rw [lhs]
  simp_rw [rhs, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]; arg 2; ext i; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  ring

lemma convolve_sum_left {m : ℕ} {u : Fin m → 𝔰.G₁ → ℂ} (hu : ∀ i, IsBoundedMeasurable (u i))
    (c : Fin m → ℂ) {w : 𝔰.G₁ → ℂ} (hw : Integrable w) (g : 𝔰.G₁) :
    convolve (fun y ↦ ∑ i, c i * u i y) w g = ∑ i, c i * convolve (u i) w g := by
  simp only [convolve, smul_eq_mul, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ ?_]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun a ↦ by ring)
  · have := ((hu i).integrable_smul hw.comp_inv g).const_mul (c i)
    simpa only [smul_eq_mul, mul_left_comm (c i)] using this

lemma convolve_sum_right {m : ℕ} {ψ : 𝔰.G₁ → ℂ} (hψ : IsBoundedMeasurable ψ)
    {x : Fin m → 𝔰.G₁ → ℂ} (hx : ∀ i, Integrable (x i)) (c : Fin m → ℂ) (g : 𝔰.G₁) :
    convolve ψ (fun y ↦ ∑ i, c i * x i y) g = ∑ i, c i * convolve ψ (x i) g := by
  simp only [convolve, smul_eq_mul, Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ ↦ ?_]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun a ↦ by ring)
  · have := (hψ.integrable_smul (hx i).comp_inv g).const_mul (c i)
    simpa only [smul_eq_mul, mul_assoc] using this

/-- **Lemma S2**: every `W ∈ IsoSpan(l)` has `SchurLe W (‖W‖² / d(l))`. -/
theorem IsoSpan.schurLe {l : HCParam ε} {A : ℕ} (h_gap : l.HasLargeGap A)
    {W : 𝔰.G₁ → EuclideanSpace ℂ I} (hW : W ∈ IsoSpan rep l) :
    SchurLe W (ENNReal.ofReal (‖toH W‖ ^ 2 / l.formalDegree)) := by
  intro φ hφ
  have hd := formalDegree_pos h_gap
  have hψ := isIdempotentKernel_dsIdem (𝔰 := 𝔰) h_gap
  have hψ_bdd : IsBoundedMeasurable (dsIdem (𝔰 := 𝔰) l) :=
    isBoundedMeasurable_formalDegree_mul_dsCoeffInFrame h_gap
  have hWm := IsoSpan.memLp hW
  have hWbi := IsoSpan.bessel_integrable hW
  obtain ⟨m, F, x, hF, hx, rfl⟩ := hW
  -- the Gram factorisation of the `F i`
  have hFm (i : Fin m) : MemLp (F i) 2 besselQuotMeasure :=
    (hF i).1.toIsBoundedMeasurable.memLp_two (hF i).2.1
  obtain ⟨K, B, hB⟩ := exists_gram_factor (fun i ↦ toH (F i))
  have hB' (i j : Fin m) : ∫ y, ⟪F i y, F j y⟫_ℂ ∂besselQuotMeasure =
      ∑ k, conj (B k i) * B k j := by
    rw [← inner_toH (hFm i) (hFm j)]; exact hB i j
  have hxb (i : Fin m) : IsBoundedMeasurable (x i) := by
    have := hψ_bdd.convolve_right (hx i).1
    rwa [(hx i).2] at this
  set z : Fin K → 𝔰.G₁ → ℂ := fun k g ↦ ∑ i, B k i * x i g with hz
  have hz_int (k : Fin K) : Integrable (z k) :=
    integrable_finsetSum _ fun i _ ↦ (hx i).1.const_mul _
  have hz_conv (k : Fin K) : convolve (dsIdem l) (z k) = z k := by
    funext g
    rw [convolve_sum_right hψ_bdd (fun i ↦ (hx i).1)]
    simp only [(hx _).2, z]
  -- `‖W‖²` and `‖T_φ W‖²` through the factorisation
  have hnorm : ‖toH (fun y ↦ ∑ i, convolve (F i) (x i) y)‖ ^ 2 =
      l.formalDegree⁻¹ * ∑ k, ∫ g, ‖z k g‖ ^ 2 := by
    rw [← integral_norm_sq_sum_convolve h_gap hF (fun i ↦ (hx i).1) (fun i ↦ (hx i).2) B hB']
    have h1 := ofReal_norm_toH_sq hWm
    rw [lintegral_enorm_sq hWbi.2 hWbi.1.toIsBoundedMeasurable.memLp_top] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (by positivity)
      (integral_nonneg fun _ ↦ by positivity)).1 h1
  set u : Fin m → 𝔰.G₁ → ℂ := fun i ↦ convolve (x i) (fun a ↦ φ a⁻¹) with hu
  have hu_int (i : Fin m) : Integrable (u i) := integrable_convolve (hx i).1 hφ.comp_inv
  have hu_conv (i : Fin m) : convolve (dsIdem l) (u i) = u i := by
    simp only [u]; rw [← hψ_bdd.convolve_assoc (hx i).1 hφ.comp_inv, (hx i).2]
  have hT : New.tphi φ (fun y ↦ ∑ i, convolve (F i) (x i) y) =
      fun γ ↦ ∑ i, convolve (F i) (u i) γ := by
    rw [tphi_finsetSum Finset.univ hφ (G := fun i ↦ convolve (F i) (x i))
      fun i _ ↦ ((hF i).1.convolve_of_integrable (hx i).1).toIsBoundedMeasurable]
    funext γ
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [tphi_eq_convolve, (hF i).1.toIsBoundedMeasurable.convolve_assoc (hx i).1 hφ.comp_inv]
  have hTmem : (fun γ ↦ ∑ i, convolve (F i) (u i) γ) ∈ IsoSpan rep l :=
    ⟨m, F, u, hF, fun i ↦ ⟨hu_int i, hu_conv i⟩, rfl⟩
  have hTbi := IsoSpan.bessel_integrable hTmem
  have hzu (k : Fin K) (g : 𝔰.G₁) : ∑ i, B k i * u i g = convolve (z k) (fun a ↦ φ a⁻¹) g :=
    (convolve_sum_left hxb (B k) hφ.comp_inv g).symm
  have hzb (k : Fin K) : IsBoundedMeasurable (convolve (z k) (fun a ↦ φ a⁻¹)) := by
    have := hψ_bdd.convolve_right (hz_int k)
    rw [hz_conv k] at this
    exact this.convolve_right hφ.comp_inv
  have hc_nonneg (k : Fin K) : 0 ≤ ∫ g, ‖convolve (z k) (fun a ↦ φ a⁻¹) g‖ ^ 2 :=
    integral_nonneg fun _ ↦ by positivity
  calc ∫⁻ γ, ‖∫ y, φ y • (fun y ↦ ∑ i, convolve (F i) (x i) y) (γ * y)‖ₑ ^ 2 ∂besselQuotMeasure
      = ∫⁻ γ, ‖∑ i, convolve (F i) (u i) γ‖ₑ ^ 2 ∂besselQuotMeasure := by
        refine lintegral_congr fun γ ↦ ?_
        rw [← congrFun hT γ]
        rfl
    _ = ENNReal.ofReal (l.formalDegree⁻¹ *
          ∑ k, ∫ g, ‖convolve (z k) (fun a ↦ φ a⁻¹) g‖ ^ 2) := by
        rw [lintegral_enorm_sq hTbi.2 hTbi.1.toIsBoundedMeasurable.memLp_top,
          integral_norm_sq_sum_convolve h_gap hF hu_int hu_conv B hB']
        simp_rw [hzu]
    _ = ENNReal.ofReal l.formalDegree⁻¹ *
          ∑ k, ∫⁻ g, ‖convolve (z k) (fun a ↦ φ a⁻¹) g‖ₑ ^ 2 := by
        rw [ENNReal.ofReal_mul (inv_nonneg.2 hd.le), ENNReal.ofReal_sum_of_nonneg
          fun k _ ↦ hc_nonneg k]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [lintegral_enorm_sq (integrable_convolve (hz_int k) hφ.comp_inv) (hzb k).memLp_top]
    _ ≤ ENNReal.ofReal l.formalDegree⁻¹ *
          ∑ k, ENNReal.ofReal ((∫ g, ‖z k g‖ ^ 2) / l.formalDegree) * ∫⁻ y, ‖φ y‖ₑ ^ 2 := by
        gcongr with k
        exact lintegral_convolve_inv_le h_gap (hz_int k) (hz_conv k) hφ
    _ = _ := by
        rw [← Finset.sum_mul, ← mul_assoc, ← ENNReal.ofReal_sum_of_nonneg
          fun k _ ↦ div_nonneg (integral_nonneg fun _ ↦ by positivity) hd.le,
          ← ENNReal.ofReal_mul (inv_nonneg.2 hd.le), hnorm, ← Finset.sum_div, mul_div_assoc]

/-! ### The isotypic core -/

/-- **The isotypic core is a theorem**: for parameters of one order with
gaps, `IsotypicCore rep Λs` holds. No Theorem OS / KZ-G is needed: S2 is S1 plus Schur's bound on
`G₁`, and S3 is the `K`-type vanishing of `c_λ` outside `Λ + rootCone`. -/
theorem isotypicCore_of_gap {Λs : Finset (HCParam ε)} {A : ℕ}
    (hgap : ∀ l ∈ Λs, l.HasLargeGap A)
    (hord : ∀ l ∈ Λs, ∀ l' ∈ Λs, ∀ i j, l i < l j ↔ l' i < l' j) :
    IsotypicCore rep Λs :=
  ⟨fun l hl _ hG ↦ IsoSpan.schurLe (hgap l hl) hG,
    fun l hl l' hl' hne _ hG _ hG' ↦
      IsoSpan.inner_toH_eq_zero (hgap l hl) (hgap l' hl') (hord l hl l' hl') hne hG hG'⟩

end New
