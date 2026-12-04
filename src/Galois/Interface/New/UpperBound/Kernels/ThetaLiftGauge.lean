module

import Mathlib.Algebra.Ring.IsFormallyReal
public import Strip.Lib.Weil.DualPair.KernelLaws
public import Strip.New.UpperBound.Kernels.JetConjugatesAndBounds
public import Strip.New.Derivatives.Divisibility.Count
import Strip.Lib.Adelic.AutomorphicForms.PAdicGauge
import Strip.Lib.General.LinearAlgebra.MatrixNormBounds
import Strip.New.Derivatives.Vacuum.Divisibility
import Strip.New.Derivatives.Vacuum.JetIntegrality
public import Twist.New.UpperBound.Kernels.ThetaLiftGauge
public import Twist.New.UpperBound.Kernels.JetConjugatesAndBounds

/-! # `Strip.New.UpperBound.Kernels.ThetaLiftGauge`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.New.UpperBound.Kernels.ThetaLiftGauge`, split out of it in the layered
refactor (stage 3). See `Strip.New.UpperBound.Kernels.ThetaLiftGauge` for the overview. -/

@[expose] public section

/-! ## Functions modulo an ideal on the vacuum as combinations of translates -/

namespace New.Parameters

open NumberField Fintype Ideal Seesaw Function

variable {P : Parameters} {s : ℕ}
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {𝔪 : Modulus (E P s)} {Ψ : Matrix n' n 𝔪.ResidueRing → ℂ}

/-- If a positive integer `k` lies in the ideal of the modulus `𝔪`, then the residue ring
`𝔪.ResidueRing` has at most `k ^ (2 * Core.numInfPlaces (P.E s))` elements. Here
`Core.numInfPlaces (P.E s)` is the number of infinite places of the CM field `P.E s`. -/
lemma _root_.New.Modulus.card_residueRing_le {k : ℕ} (hk_mem : (k : 𝓞 (P.E s)) ∈ 𝔪.ideal)
    (hk : 0 < k) : Nat.card 𝔪.ResidueRing ≤ k ^ (2 * Core.numInfPlaces (P.E s)) := by
  -- The left side is the norm of `𝔪.ideal`, which divides the norm of the ideal `(k)`.
  have h_dvd : absNorm 𝔪.ideal ∣ absNorm (span {(k : 𝓞 (E P s))}) :=
    map_dvd absNorm (dvd_span_singleton.2 hk_mem)
  rw [absNorm_span_natCast_eq_pow_numInfPlaces] at h_dvd
  change Nat.card (_ ⧸ 𝔪.ideal) ≤ _
  rw [← Ideal.absNorm_eq_natCard]
  exact Nat.le_of_dvd (by positivity) h_dvd

/-- Let `𝔪` be a modulus of the CM field `P.E s` and `Ψ` a complex function on the `n' × n` matrices
modulo `𝔪` with `‖σ (Ψ x)‖ ≤ M` for all automorphisms `σ` of `ℂ` and all `x`. Its vacuum datum,
scaled by `P.vacuumScale s ^ card (n' × n)`, is a combination of translates of the integral vacuum
`intVacuum` by finite adelic vectors (`finHeisenbergOp`). For each `σ` the conjugates of the
coefficients have total absolute value at most `M` times the number of matrices modulo `𝔪`. -/
lemma isAdmissibleCombination_vacuumDatum (M : ℝ)
    (hM : ∀ (σ : ℂ ≃+* ℂ) (x : Matrix n' n 𝔪.ResidueRing), ‖σ (Ψ x)‖ ≤ M) :
    IsAdmissibleCombination
      (fun y : n' × n → 𝔸f (P.E s) ↦
        ((stdSpace (E P s) n).hom (stdSpace (E P s) n')).finHeisenbergOp y
          (intVacuum ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))))
      (A := Set.univ) (n := 0) (d := 0) (p := True) (card (n' × n → 𝔪.ResidueRing) * M)
      (P.vacuumScale s ^ card (n' × n) •
        (vacuumDatum (stdSpace (E P s) n) (stdSpace (E P s) n') 𝔪 Ψ).val) := by
  refine isAdmissibleCombination_vacuumDatum_of_sum_le fun σ ↦ ?_
  grw [hM]
  simp

/-- Let `Ψ` be a complex function on the `n' × n` matrices modulo the modulus `𝔪` of the CM field
`P.E s`, with `‖σ (Ψ x)‖ ≤ M` for all automorphisms `σ` of `ℂ` and all `x`. Then its vacuum datum,
scaled to be integral, is a finite combination of translates of the integral vacuum, and for every
`σ` the absolute values of the conjugates of its coefficients have sum at most `M` times the number
of matrices modulo `𝔪`. -/
lemma isVacuumCombination_vacuumDatum (M : ℝ)
    (hM : ∀ (σ : ℂ ≃+* ℂ) (x : Matrix n' n 𝔪.ResidueRing), ‖σ (Ψ x)‖ ≤ M) :
    P.IsVacuumCombination ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))
      (card (n' × n → 𝔪.ResidueRing) * M)
      (P.vacuumScale s ^ card (n' × n) •
        (vacuumDatum (stdSpace (E P s) n) (stdSpace (E P s) n') 𝔪 Ψ).val) :=
  P.isVacuumCombination_of_isAdmissibleCombination (isAdmissibleCombination_vacuumDatum M hM)

end New.Parameters
