module

import Mathlib.Algebra.Order.Star.Int
public import Strip.New.Spanning.Frames.Correlations
import Strip.Lib.Base
import Strip.New.Spanning.Frames.QuadricPlancherel
import Strip.New.Spanning.Frames.QuadricVolumes
import Strip.New.Spanning.Frames.TwoGauges
public import Strip.New.Spanning.Frames.Depth
public import Twist.New.Spanning.Frames.TwoGauges

/-! # `Strip.New.Spanning.Frames.Depth`: `Twist` part

The `Twist`-layer declarations of `Strip.New.Spanning.Frames.Depth`, split out of it in the layered
refactor (stage 5: the local bounds move up). See `Strip.New.Spanning.Frames.Depth` for the overview. -/

@[expose] public section

namespace New.Floors

open Matrix MeasureTheory Measure ENNReal Sum Set Function FloorGroups Size Place TraceOne PlaceData
  HyperbolicBasis Finset

variable {A ι : Type} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]
  [Place A] [Fintype ι] [DecidableEq ι] {m j : ℕ} {p : ℕ → Aˣ} {a : Fin 𝔰.ϱ} {T : 𝔰.Form A}
  [IsHermitianUnit T.splitGram] {F : PlaceData ι T m} {Γ : Gauge F} {g x y : T.G}

namespace Gauge

/-- One translate bounds the sizes of g and w_p⁻¹ g. Let j ≤ ϱ, let the head p of length j be
adapted (`Γ.IsHead`), and let g and w_p⁻¹ g be near at j (`F.IsNear`: a translate by an element of
`partialUnitriangularGroup j` lies in the box), where w_p = `weylElem j p`. Then for some σ in
`floorGroup j` the entries of σ g have size 60 n² and those of σ w_p⁻¹ g have size 99 n²
(`Γ.HasMatrixSize`), where n = `𝔰.n`. -/
lemma exists_hasMatrixSize_of_isNear (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p) (hg : F.IsNear j g)
    (h_near : F.IsNear j ((weylElem j p)⁻¹ * g)) :
    ∃ σ ∈ floorGroup j,
      Γ.HasMatrixSize (60 * 𝔰.n ^ 2) (σ * g).val.val ∧
      Γ.HasMatrixSize (99 * 𝔰.n ^ 2) (σ * ((weylElem j p)⁻¹ * g)).val.val := by
  obtain ⟨ξ, hξ, h_box⟩ : ∃ ξ ∈ partialUnitriangularGroup j, ξ * g ∈ F.boxSet := hg
  obtain ⟨σ, hσ, ν, hν, rfl⟩ := exists_floorGroup_mul_unipotentBelow hξ
  -- Apply `hasMatrixSize_of_isHead` to `σ * g` and `σ * ν * σ⁻¹`; `σ` commutes with `weylElem j p`.
  have h_comm : σ * ((weylElem j p)⁻¹ * g) = (weylElem j p)⁻¹ * (σ * g) :=
    (weylElem_mul_left_comm hσ).right.symm
  have h_conj : σ * ν * σ⁻¹ ∈ T.unipotentBelow j := conj_mem_unipotentBelow hσ hν
  have h_conj_box : σ * ν * σ⁻¹ * (σ * g) ∈ F.boxSet := by simpa using h_box
  rw [← isNear_mul_iff (mem_partialUnitriangularGroup_of_mem_floorGroup hσ), h_comm] at h_near
  refine ⟨σ, hσ, ?_⟩
  rw [h_comm]
  exact hasMatrixSize_of_isHead Γ.hasMatrixSize_boxSet hj h_near
    ⟨unipotentBelow_le_partialUnitriangularGroup h_conj, h_conj_box⟩ hp h_conj

end Gauge

end New.Floors
