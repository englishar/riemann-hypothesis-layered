module

import TauCeti.NumberTheory.Padics.Coupling.Derivative
public import Strip.New.Derivatives.Divisibility.NormalForm

/-! # `Strip.New.Derivatives.Divisibility.NormalForm`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.New.Derivatives.Divisibility.NormalForm`, split out of it in the layered
refactor (stage 3). See `Strip.New.Derivatives.Divisibility.NormalForm` for the overview.

* `New.residue_coeff_pderiv_couplingSum`,
  `New.exists_eq_single_of_residue_coeff_pderiv_ne_zero`: the derivatives of `Ξ` modulo the maximal
  ideal, if `0 ∉ S`. They are not needed for the divisibility bound, only for its sharpness. -/

@[expose] public section

open MvPowerSeries WithPiTopology IsLocalRing

namespace New

variable {p : ℕ} [Fact p.Prime] {Φ c : Type} [Fintype Φ] [Fintype c]

variable {S : Set ℕ} {pr : ℕ → Φ → Φ} {ϖ : ℂ_[p]} {l : ℕ → ℕ → valRingCp p}
  {F : MvPowerSeries (Φ × c) ℂ_[p]}

variable [DecidableEq Φ] [DecidableEq c]

/-- Let `Ξ = couplingSum S pr l` be the series `∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j`. Let `0 ∉ S` and
`e ∈ S`, and let `y = (pr e τ, i)` be the partner of `x = (τ, i)` for `e`. Modulo the maximal ideal
of `valRingCp p`, the coefficient of the one monomial `z_x ^ p ^ e` in `∂Ξ / ∂z_y` is `λ_{e 0}`. -/
lemma residue_coeff_pderiv_couplingSum (hS : 0 ∉ S) {e : ℕ} (he : e ∈ S) (x : Φ × c) :
    residue (valRingCp p)
        (coeff (.single x (p ^ e)) (pderiv (pr e x.1, x.2) (couplingSum S pr l))) =
      residue (valRingCp p) (l e 0) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hle := MvPowerSeries.norm_coeff_pderiv_couplingSum_sub_le_of_mem (K := ℂ_[p]) (pr := pr)
    hp hS (fun a b ↦ (l a b).property) he x
  rw [← seriesToCp_couplingSum, ← map_pderiv, coeff_map] at hle
  have hlt : ‖((coeff (.single x (p ^ e)) (pderiv (pr e x.1, x.2) (couplingSum S pr l)) -
      l e 0 : valRingCp p) : ℂ_[p])‖ < 1 :=
    hle.trans_lt (by rw [norm_p_eq_inv]; exact inv_lt_one_of_one_lt₀ (mod_cast hp))
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff,
    isUnit_integer_iff_norm_eq_one]
  exact hlt.ne

/-- Let `Ξ = couplingSum S pr l` be the series `∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j`. If `0 ∉ S`, then
modulo the maximal ideal of `𝒪 = valRingCp p` the series `∂Ξ / ∂z_y` has only monomials
`z_x ^ p ^ e` with `e ∈ S` and `y = (pr e τ, i)` the partner of `x = (τ, i)` for `e`. -/
lemma exists_eq_single_of_residue_coeff_pderiv_ne_zero (hS : 0 ∉ S) {y : Φ × c} {d : Φ × c →₀ ℕ}
    (h_ne : residue (valRingCp p) (coeff d (pderiv y (couplingSum S pr l))) ≠ 0) :
    ∃ e ∈ S, ∃ x : Φ × c, (pr e x.1, x.2) = y ∧ d = .single x (p ^ e) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hunit : ‖((coeff d (pderiv y (couplingSum S pr l)) : valRingCp p) : ℂ_[p])‖ = 1 :=
    isUnit_integer_iff_norm_eq_one.1 ((residue_ne_zero_iff_isUnit _).1 h_ne)
  refine MvPowerSeries.exists_eq_single_of_norm_lt_norm_coeff_pderiv (K := ℂ_[p]) hp hS
    (fun a b ↦ (l a b).property) ?_
  rw [← seriesToCp_couplingSum, ← map_pderiv, coeff_map, Subring.coe_subtype, hunit, norm_p_eq_inv]
  exact inv_lt_one_of_one_lt₀ (mod_cast hp)

end New
