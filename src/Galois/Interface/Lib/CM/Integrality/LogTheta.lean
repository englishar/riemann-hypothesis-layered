module

public import Mathlib.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.MvPowerSeries.Derivative
import TauCeti.RingTheory.MvPowerSeries.Rescale
import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.RingTheory.PowerSeries.Rescale
public import Strip.Lib.General.NumberTheory.PadicLimitsValuation
public import Strip.Lib.CM.FormalGroup.IntegralParameter
import Strip.Lib.CM.Integrality.IsogenyIntegrality
import Strip.Lib.General.Algebra.SeriesBounds
import Mathlib.NumberTheory.NumberField.ClassNumber
public import Strip.Lib.CM.Integrality.LogTheta

/-! # `Strip.Lib.CM.Integrality.LogTheta`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.CM.Integrality.LogTheta`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.CM.Integrality.LogTheta` for the overview. -/

@[expose] public section

/-!
## Integral expansions in several variables and the group law

Euler's addition formula gives `y(z₀ + z₁)` as a polynomial in `a₁`, `x(z_i)`, `y(z_i)` and the
inverse of the unit `1 - x(z₀) x(z₁)`.
-/

section EulerAdditionFormula

open MvPowerSeries Finset Fin

namespace New

section AdditionFormula
variable {A : Type} [CommRing A] (a x₀ y₀ x₁ y₁ u : A)

/-- Euler's formula for the `y`-coordinate of the sum of two points `(x₀, y₀)` and `(x₁, y₁)` on
the cubic `y² + a x y = x³ + x` with origin `(0, 0)`; here `u` stands for `1 / (1 - x₀ x₁)`.
The factor `1 + x₀ x₁ u` then equals `u`; in this form the value at `x₀ = y₀ = 0` is `y₁` for every
`u`. -/
def eulerAddition : A :=
  (1 + x₀ * x₁ * u) ^ 2 * ((1 + x₀ * x₁) * (y₀ + y₁) - a * (y₀ * y₁)) +
    u ^ 3 * ((3 + x₀ * x₁) * (x₀ + x₁) + a ^ 2 * (x₀ * x₁)) * (x₀ * y₁ + x₁ * y₀ + a * (x₀ * x₁))

variable {a x₀ y₀ x₁ y₁ u}

/-- A subring that contains `a`, the coordinates `x₀`, `y₀`, `x₁`, `y₁` and `u` contains the value
of Euler's formula at them. -/
lemma eulerAddition_mem {S : Subring A} (ha : a ∈ S) (hx₀ : x₀ ∈ S) (hy₀ : y₀ ∈ S) (hx₁ : x₁ ∈ S)
    (hy₁ : y₁ ∈ S) (hu : u ∈ S) : eulerAddition a x₀ y₀ x₁ y₁ u ∈ S := by
  unfold eulerAddition
  repeat' apply_rules [add_mem, sub_mem, mul_mem, pow_mem, one_mem, ofNat_mem]

/-- Euler's formula is constant when the two points move on the cubic in opposite directions along
the invariant vector field `x' = 2 y + a x`, `y' = 1 + 3 x² - a y`: a derivation `D` with `D a = 0`
that acts in this way on two points of the cubic kills Euler's formula, if
`u (1 - x₀ x₁) = 1`. -/
lemma derivation_eulerAddition {R : Type} [CommRing R] [Algebra R A] (D : Derivation R A A)
    (h₀ : y₀ ^ 2 + a * x₀ * y₀ = x₀ ^ 3 + x₀) (h₁ : y₁ ^ 2 + a * x₁ * y₁ = x₁ ^ 3 + x₁)
    (hu : u * (1 - x₀ * x₁) = 1) (ha : D a = 0)
    (hx₀ : D x₀ = 2 * y₀ + a * x₀) (hy₀ : D y₀ = 1 + 3 * x₀ ^ 2 - a * y₀)
    (hx₁ : D x₁ = -(2 * y₁ + a * x₁)) (hy₁ : D y₁ = -(1 + 3 * x₁ ^ 2 - a * y₁)) :
    D (eulerAddition a x₀ y₀ x₁ y₁ u) = 0 := by
  simp only [eulerAddition, map_add, map_sub, D.leibniz, D.leibniz_pow, D.map_one_eq_zero,
    show D 3 = 0 from D.map_natCast 3, D.leibniz_of_mul_eq_one hu, ha, hx₀, hy₀, hx₁, hy₁,
    smul_eq_mul, nsmul_eq_mul]
  -- What remains is a polynomial identity modulo `h₀`, `h₁` and `hu`.
  grind

end AdditionFormula

namespace CMLattice

variable {d : ℕ} (C : CMLattice d) {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {I X : Type} [Fintype I] [Fintype X] {μ : I → X → ℂ_[p]} {H : MvPowerSeries X ℂ_[p]}

/-- An element of `𝒪[[y(μ_i z)]]` whose constant term has norm one is a unit of that ring. -/
lemma exists_mul_eq_one_of_mem_multiSeriesRing (hH : H ∈ C.multiSeriesRing μ)
    (h_unit : ‖constantCoeff H‖ = 1) : ∃ K ∈ C.multiSeriesRing μ, H * K = 1 := by
  obtain ⟨G, rfl⟩ := C.mem_multiSeriesRing_iff.1 hH
  rw [constantCoeff_subst_translatedY_subst, constantCoeff_map] at h_unit
  obtain ⟨G', hG'⟩ := (isUnit_iff_constantCoeff.2
    (isUnit_integer_iff_norm_eq_one.2 h_unit) : IsUnit G).exists_right_inv
  refine ⟨_, C.mem_multiSeriesRing_iff.2 ⟨G', rfl⟩, ?_⟩
  rw [← coe_substAlgHom (C.hasSubst_translatedY_subst μ), ← map_mul, ← map_mul, hG', map_one,
    map_one]

/-- The series `x(c z)` and `y(c z)`, for the Taylor series `x` of `translatedX` and `y` of
`translatedY`, satisfy the equation `y² + a₁ x y = x³ + x` of the cubic. -/
lemma taylorVia_curve_eq_subst_linearSeries (c : X → ℂ_[p]) :
    (taylorVia ιₚ C.translatedY).subst (linearSeries c) ^ 2 +
        MvPowerSeries.C (ιₚ C.a₁) * (taylorVia ιₚ C.translatedX).subst (linearSeries c) *
          (taylorVia ιₚ C.translatedY).subst (linearSeries c) =
      (taylorVia ιₚ C.translatedX).subst (linearSeries c) ^ 3 +
        (taylorVia ιₚ C.translatedX).subst (linearSeries c) := by
  simpa only [← PowerSeries.coe_substAlgHom (hasSubst_linearSeries c), map_add, map_mul, map_pow,
    PowerSeries.C_eq_algebraMap, AlgHom.commutes, MvPowerSeries.c_eq_algebraMap] using
    congrArg (PowerSeries.substAlgHom (hasSubst_linearSeries c)) (C.taylorVia_curve_eq ιₚ)

/-- The equation `x' = 2 y + a₁ x`, read at a linear form: the partial derivative of `x(c z)` in
the variable `z_j` is `c j` times `2 y(c z) + a₁ x(c z)`. -/
lemma pderiv_translatedX_subst_linearSeries (c : X → ℂ_[p]) (j : X) :
    pderiv j ((taylorVia ιₚ C.translatedX).subst (linearSeries c)) =
      c j • (2 * (taylorVia ιₚ C.translatedY).subst (linearSeries c) +
        MvPowerSeries.C (ιₚ C.a₁) * (taylorVia ιₚ C.translatedX).subst (linearSeries c)) := by
  rw [pderiv_subst_linearSeries, derivative_taylorVia_translatedX]
  simp only [← PowerSeries.coe_substAlgHom (hasSubst_linearSeries c), map_add, map_mul, map_ofNat,
    PowerSeries.C_eq_algebraMap, AlgHom.commutes, MvPowerSeries.c_eq_algebraMap]

/-- The equation `y' = 1 + 3 x² - a₁ y`, read at a linear form: the partial derivative of `y(c z)`
in the variable `z_j` is `c j` times `1 + 3 x(c z)² - a₁ y(c z)`. -/
lemma pderiv_translatedY_subst_linearSeries (c : X → ℂ_[p]) (j : X) :
    pderiv j ((taylorVia ιₚ C.translatedY).subst (linearSeries c)) =
      c j • (1 + 3 * (taylorVia ιₚ C.translatedX).subst (linearSeries c) ^ 2 -
        MvPowerSeries.C (ιₚ C.a₁) * (taylorVia ιₚ C.translatedY).subst (linearSeries c)) := by
  rw [pderiv_subst_linearSeries, derivative_taylorVia_translatedY]
  simp only [← PowerSeries.coe_substAlgHom (hasSubst_linearSeries c), map_add, map_sub, map_mul,
    map_pow, map_one, map_ofNat, PowerSeries.C_eq_algebraMap, AlgHom.commutes,
    MvPowerSeries.c_eq_algebraMap]

variable {C}

omit [PadicPlace p] in
/-- A series in two variables is determined by its image under `∂₀ - ∂₁` and its value at
`z₀ = 0`. -/
lemma eq_of_pderiv_sub_eq_of_rescale_eq {E F : MvPowerSeries (Fin 2) ℂ_[p]}
    (h_deriv : E.pderiv 0 - E.pderiv 1 = F.pderiv 0 - F.pderiv 1)
    (h_zero : E.rescale ![0, 1] = F.rescale ![0, 1]) : E = F := by
  -- Compare the coefficients of `z ^ D` by induction on the exponent `D 0` of `z₀`.
  ext D
  induction hD : D 0 generalizing D with
  | zero =>
    simpa [coeff_rescale, Finsupp.prod_pow, hD] using congrArg (coeff D) h_zero
  | succ n ih =>
    -- In the coefficient of `h_deriv` at `D' = D - single 0 1` the terms of `∂₁` agree by `ih`.
    set D' : Fin 2 →₀ ℕ := D - Finsupp.single 0 1 with hD'
    have h_one : coeff (D' + Finsupp.single 1 1) E = coeff (D' + Finsupp.single 1 1) F :=
      ih _ (by simp [hD', hD])
    have h_add : D' + Finsupp.single 0 1 = D := tsub_add_cancel_of_le (by simp [hD])
    simpa [coeff_pderiv, h_one, h_add, Nat.cast_add_one_ne_zero] using congrArg (coeff D') h_deriv

variable (C)

/-- Let `d` be a prime that is 7 modulo 8 and `ιₚ : ℂ → ℂ_[p]` a `p`-adic place. Let `y(z)` be the
Taylor series at `0` of `translatedY`, `y(z) = ½(℘′(z + t) − a₁x(z))` with `x(z) = ℘(z + t) − ℘(t)`,
with coefficients mapped to `ℂ_[p]` by `ιₚ`. The group law is integral: `y(z₀ + z₁)` lies in
`𝒪[[y(z₀), y(z₁)]]`, the ring `multiSeriesRing` of integral power series in `y(z₀)` and `y(z₁)`;
here `linearSeries 1` is `z₀ + z₁` and the rows of the matrix are the forms `z₀` and `z₁`. This is
the integrality of the formal group law of a Weierstrass curve (Silverman, The Arithmetic of
Elliptic Curves, IV.1 and IV.2) for the cubic of `C`, proved by Euler's addition formula. -/
lemma translatedY_add_mem_multiSeriesRing [PrimeSevenModEight d] :
    (taylorVia ιₚ C.translatedY).subst (linearSeries 1) ∈ C.multiSeriesRing !![1, 0; 0, 1] := by
  -- Euler's formula gives an element of the ring. It equals `y(z₀ + z₁)`, because both series are
  -- killed by `∂₀ - ∂₁` and equal `y(z₁)` at `z₀ = 0`.
  let μ : Fin 2 → Fin 2 → ℂ_[p] := !![1, 0; 0, 1]
  let x (i : Fin 2) : MvPowerSeries (Fin 2) ℂ_[p] :=
    (taylorVia ιₚ C.translatedX).subst (linearSeries (μ i))
  let y (i : Fin 2) : MvPowerSeries (Fin 2) ℂ_[p] :=
    (taylorVia ιₚ C.translatedY).subst (linearSeries (μ i))
  let a : MvPowerSeries (Fin 2) ℂ_[p] := .C (ιₚ C.a₁)
  have hx (i : Fin 2) : x i ∈ C.multiSeriesRing μ :=
    subst_mem_multiSeriesRing μ C.taylorVia_translatedX_mem_integralSeriesRing i
  have hy (i : Fin 2) : y i ∈ C.multiSeriesRing μ :=
    subst_mem_multiSeriesRing μ C.isSeriesGenerator_translatedY.generator_mem i
  have hx_zero := C.constantCoeff_taylorVia_translatedX (p := p)
  -- `1 - x₀ x₁` has constant term `1`, so it has an inverse `u` in the ring.
  obtain ⟨u, hu, h_inv⟩ : ∃ u ∈ C.multiSeriesRing μ, (1 - x 0 * x 1) * u = 1 := by
    refine C.exists_mul_eq_one_of_mem_multiSeriesRing (sub_mem (one_mem _) (mul_mem (hx 0) (hx 1)))
      ?_
    simp [x, PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_linearSeries (μ 0)) _ hx_zero]
  suffices h : (taylorVia ιₚ C.translatedY).subst (linearSeries 1) =
      eulerAddition a (x 0) (y 0) (x 1) (y 1) u by
    rw [h]
    exact eulerAddition_mem (C.C_mem_multiSeriesRing C.norm_a₁_le_one)
      (hx 0) (hy 0) (hx 1) (hy 1) hu
  -- The equation of the cubic and the differential equations of `x` and `y`, in each variable.
  have h_curve (i : Fin 2) : y i ^ 2 + a * x i * y i = x i ^ 3 + x i :=
    C.taylorVia_curve_eq_subst_linearSeries (μ i)
  have hx_deriv (i j : Fin 2) : pderiv j (x i) = μ i j • (2 * y i + a * x i) :=
    C.pderiv_translatedX_subst_linearSeries (μ i) j
  have hy_deriv (i j : Fin 2) : pderiv j (y i) = μ i j • (1 + 3 * x i ^ 2 - a * y i) :=
    C.pderiv_translatedY_subst_linearSeries (μ i) j
  refine eq_of_pderiv_sub_eq_of_rescale_eq ?_ ?_
  · -- Under `∂₀ - ∂₁` the two points move in opposite directions along the vector field.
    let D : Derivation ℂ_[p] (MvPowerSeries (Fin 2) ℂ_[p]) (MvPowerSeries (Fin 2) ℂ_[p]) :=
      pderiv 0 - pderiv 1
    have hDx₀ : D (x 0) = 2 * y 0 + a * x 0 := by simp [D, hx_deriv, μ]
    have hDy₀ : D (y 0) = 1 + 3 * x 0 ^ 2 - a * y 0 := by simp [D, hy_deriv, μ]
    have hDx₁ : D (x 1) = -(2 * y 1 + a * x 1) := by simp [D, hx_deriv, μ]
    have hDy₁ : D (y 1) = -(1 + 3 * x 1 ^ 2 - a * y 1) := by simp [D, hy_deriv, μ]
    have h_euler : D (eulerAddition a (x 0) (y 0) (x 1) (y 1) u) = 0 :=
      derivation_eulerAddition D (h_curve 0) (h_curve 1) (by rwa [mul_comm])
        (by simp [D, a, pderiv_C]) hDx₀ hDy₀ hDx₁ hDy₁
    rw [← sub_apply (pderiv 0) (pderiv 1) (eulerAddition ..), h_euler]
    simp [pderiv_subst_linearSeries]
  · -- At `z₀ = 0` both `x₀` and `y₀` vanish.
    have h_kill {g : PowerSeries ℂ_[p]} (hg : g.constantCoeff = 0) :
        rescale ![0, 1] (g.subst (linearSeries (μ 0))) = 0 := by
      rw [rescale_subst_linearSeries_eq_mul, show linearSeries (![0, 1] * μ 0) = 0 by
        simp [linearSeries, μ], PowerSeries.subst_zero_of_constantCoeff_zero hg]
    have h_keep : ![0, 1] * μ 1 = ![0, 1] * 1 := by simp [funext_iff, Fin.forall_fin_two, μ]
    simp only [eulerAddition, map_add, map_sub, map_mul, map_pow, map_one, x, y, h_kill hx_zero,
      h_kill C.isSeriesGenerator_translatedY.constantCoeff_eq_zero,
      rescale_subst_linearSeries_eq_mul, h_keep]
    ring

end CMLattice

end New

end EulerAdditionFormula
