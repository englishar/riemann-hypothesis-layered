module

import Mathlib.CategoryTheory.Countable
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Topology.Separation.CompletelyRegular
public import Strip.Lib.DiscreteSeries.Bruhat.FourierKernels
public import Strip.New.Spanning.Frames.Correlations
import Strip.Lib.Base
import Strip.Lib.General.Measure.IntegralOperators
import Strip.New.Spanning.Frames.QuadricVolumes
public import Strip.New.Spanning.Frames.QuadricPlancherel
public import Twist.Lib.DiscreteSeries.Bruhat.FloorGroups

/-! # `Strip.New.Spanning.Frames.QuadricPlancherel`: `Twist` part

The `Twist`-layer declarations of `Strip.New.Spanning.Frames.QuadricPlancherel`, split out of it in the layered
refactor (stage 5: the local bounds move up). See `Strip.New.Spanning.Frames.QuadricPlancherel` for the overview. -/

@[expose] public section

namespace New.Floors.Gauge

open Matrix MeasureTheory BesselIndex ENNReal Fintype FloorGroups ProbabilityTheory Size Set
  PlaceData U
  Place Finset

variable {A ι : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {𝔰 : Shape} [Fintype ι] [DecidableEq ι] {m j : ℕ}
  {T : 𝔰.Form A} [IsHermitianUnit T.splitGram]
  {F : PlaceData ι T m} (Γ : Gauge F) {x t q : T.G} {b : Fin 𝔰.n} (a : Fin 𝔰.ϱ) {k : T.G → T.G → ℂ}
  {d : T.G} {p : ℕ → Aˣ}

/-! ### Correlations along a Heisenberg group -/

omit [TopologicalSpace A] [MeasureSpace A] [Place A] [IsHermitianUnit T.splitGram] in
/-- Let p, q be sequences of units and j ≤ a + 1. Conjugation by the diagonal element
`weylRatio j p q`, with entry p_b / q_b at e_b for b < j, multiplies the character
`simpleRootSum` (the sum of the entries just above the diagonal of the
frame block) on the Heisenberg group `floorUnipotent a` by p_a / q_a if a < j, and by 1
otherwise. -/
lemma simpleRootSum_weylRatio_conj {q : ℕ → Aˣ} {s : T.G} (hs : s ∈ floorUnipotent a)
    (hj : j ≤ a + 1) :
    simpleRootSum (weylRatio j p q * s * (weylRatio j p q)⁻¹) =
      (if a < j then (p a / q a).val else 1) * simpleRootSum s := by
  simp_rw [simpleRootSum, mul_sum]
  congr with b
  -- conjugation by a diagonal matrix scales each entry
  simp only [Subgroup.coe_mul, Units.val_mul, weylRatio_inv, coe_weylRatio,
    diagonal_mul, mul_diagonal]
  obtain rfl | hab := eq_or_ne a b
  · -- the factor is `p a / q a` in row `a` if `a < j`, and `1` in column `a + 1` as `j ≤ a + 1`
    grind
  · -- just above the diagonal only the entry of floor `a` survives
    simp only [floorUnipotent_superdiag_eq_zero b hs (Fin.val_ne_of_ne hab), mul_zero, zero_mul]

/-- Let j ≤ a + 1 and ε ≤ 1, let k satisfy `F.IsPairingKernel (a + 1) k (weylRatio j p q)`, and let
n = `P.heisenbergElem a t` with t = (ω, β). Then `F.partialCorrelation (a + 1) k` at (n^ε x, n y) is
the integral over σ, for `F.floorMeasure (a + 1)`, of ψ(-ξ h(ω, σ⁻¹ f_(a+1))) times
`F.partialCorrelation (a + 2) k` at (σ x, σ y). Here ψ is the additive character of the place `P`, h
is the form with Gram matrix `T.splitGram`, and f = (e_0, …, e_{ϱ-1}, z) is the frame. The frequency
ξ is (p_a / q_a - ε) / M if a < j (that is, j = a + 1), and (1 - ε) / M otherwise. -/
lemma partialCorrelation_weylRatio_heisenbergElem {q : ℕ → Aˣ} {ε : ℕ} (hε : ε ≤ 1) (hj : j ≤ a + 1)
    (hk : F.IsPairingKernel (a + 1) k (weylRatio j p q))
    (t : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A) × skewAdjoint A) (x y : T.G) :
    F.partialCorrelation (a + 1) k (P.heisenbergElem a t ^ ε * x) (P.heisenbergElem a t * y) =
      ∫ σ : T.G,
        ψ (-(F.levelUnit⁻¹.val * ((if a < j then (p a / q a).val else 1) - ε)) *
            star (inclMatrix A Subtype.val *ᵥ t.1) ⬝ᵥ T.splitGram *ᵥ orbitPoint a.succ σ) *
          F.partialCorrelation (a + 1 + 1) k (σ * x) (σ * y) ∂F.floorMeasure (a + 1) := by
  refine partialCorrelation_heisenbergElem_eq_integral a hk (fun s hs ↦ ?_) t x y
  have h_pow : simpleRootSum (s ^ ε) = ε * simpleRootSum s := by
    obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 hε <;>
      simp [simpleRootSum_eq_zero_of_mem_besselH]
  rw [simpleRootSum_weylRatio_conj a hs hj, h_pow]
  ring

end New.Floors.Gauge
