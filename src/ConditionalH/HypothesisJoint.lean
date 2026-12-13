module

public import ConditionalH.JointGateway
public import ConditionalH.Main

/-!
# Hypothesis (H), joint form: one determinant clause (CCdet) in place of the `m` Gram clauses

This file is part of the side library `ConditionalH` and not of the proof. The proof of GRH is
Levent Alpöge's, with Claude. The joint clause (CCdet) arose while studying which part of the Galois input
the closing step needs.

(H) (`New.Data.HypothesisH`) asks, at every `ι` and for the chosen twist `τ_ι`, for `m` separate
Gram clauses `gram j`: `‖ι det (pr U_{τ ^ j})‖ ≤ exp (d r β j l)`, with `∑_l β j l ≤ B₀` for each `j`
(the clause G1). The joint form `New.Data.HypothesisHJoint` keeps the coprimality, ramified (G3) and
main-pair (G2) clauses unchanged and replaces the `m` Gram clauses and their budgets by one clause,
(CCdet) (`New.TwistedLattice.DetCertificateAt`, for the target lattice and the joint compression
determinant `New.Data.jointCompressionDet`):

  for all families `v`, `v'` of target forms with `Θ_τ v_i` integral at `ι` and `Θ_τ v'_i` integral at
  `ῑ`, `‖ι (det ⟨Θ_τ v'_i, Θ_τ v_k⟩ · ∏_j det (pr U_{τ ^ j}))‖ ≤ exp (β l)`,

with one budget `∑_l β l ≤ d m r B₀`. The chain Gram determinant may pay for the single-lift projection
denominators jointly; no single `det (pr U_{τ ^ j})` is bounded.

* `New.Data.GoodTwistAtJoint`, `New.Data.HypothesisHJoint`, `New.HypothesisHJoint`: the statement.
* `New.Data.hypothesisHJoint_of_H`, `New.hypothesisHJoint_of_H`: **(H) ⇒ joint (H)**. The joint form is
  no stronger than (H): its loss is `β l = d r ∑_j β j l`, and the chain factor is integral.
* `New.Data.partialTargetJoint_of_HJoint`, `New.grh_of_HJoint`, `New.riemannHypothesis_of_HJoint`:
  **joint (H) ⇒ GRH, RH**, through `ConditionalH.JointGateway` (the closing step with (CCdet) in place
  of the height of `Z(1) / Z(ξ_ι)`). As for (H), the dependency closure of these theorems contains no
  theorem of `Galois.Proof` (no Galois input).

What stays open is exactly (CCdet) at every `ι` (with G2, G3 as in (H)): what remains of the
rank-`d` denominator clause G1.
-/

@[expose] public section

namespace New.Data

open Finset Real Module

variable {P : Parameters} (D : Data P)
  [D.profile.IsFullScale]

/-- **The local clause of joint (H)** at `ι` (prime `l = ι.prime`) for one `m`-fold twist `τ`, given
the `ι`-independent constants `c₀`, losses `eMain`, `eRam` (as in `GoodTwistAt`) and the joint loss
`β` (nats per prime):
* `coprime`, `ram` (G3), `main` (G2): as in `GoodTwistAt`;
* `joint` (CCdet): for all families `v`, `v'` of target forms whose lifts `Θ_τ v_i` are integral at
  `ι` and `Θ_τ v'_i` integral at `ῑ`,
  `‖ι (det ⟨Θ_τ v'_i, Θ_τ v_k⟩ · ∏_{1 ≤ j ≤ m} det (pr U_{τ ^ j}))‖ ≤ exp (β l)`.

It replaces the `m` clauses `gram j` of `GoodTwistAt`. -/
structure GoodTwistAtJoint (ι : PrimePadicIso) (τ : D.MFoldTwist)
    (c₀ : ∀ (j : D.LiftIndex) (p : D.CriticalPair), p.IsMainPair j → ℂ)
    (eMain : D.LiftIndex → D.CriticalPair → ℕ → ℝ)
    (eRam : D.LiftIndex → D.CriticalPair → ℤˣ → ℕ → ℝ) (β : ℕ → ℝ) : Prop where
  /-- The prime of `ι` does not divide the norm of the modulus of `τ`. -/
  coprime : Nat.Coprime ι.prime τ.normQ
  /-- Ramified pairs (G3), as in `GoodTwistAt.ram`. -/
  ram (j : D.LiftIndex) (p : D.CriticalPair) (s : ℤˣ) (hp : p.IsRamified) :
    ‖ι.iso (p.ratio (τ.powTwist j) s)⁻¹‖ ≤ exp (eRam j p s ι.prime)
  /-- Main pairs (G2), as in `GoodTwistAt.main`. -/
  main (j : D.LiftIndex) (p : D.CriticalPair) (hp : p.IsMainPair j) :
    ‖ι.iso (c₀ j p hp * star (c₀ j p hp))‖ *
        ((ι.prime : ℝ) ^ (-D.localPrimeSumTotal ι.prime)) ^ 2 * exp (-eMain j p ι.prime) ≤
      ‖ι.iso ((‖CriticalPair.trivialLift hp.hasLiftRank (τ.powTwist j)‖ : ℂ) ^ 2)‖
  /-- The joint determinant clause (CCdet): the chain Gram determinant of integral families times the
  product over the `m` single lifts of `det (pr U_{τ ^ j})` has `ι`-adic size at most `exp (β l)`. -/
  joint : D.targetLattice.DetCertificateAt D.jointCompressionDet ι τ (β ι.prime)

/-- **Hypothesis (H), joint form**, for the data `D`. As `HypothesisH`, with the Gram losses
`β j l` (`∑_l β j l ≤ B₀` for each `j`) and the `m` clauses `gram j` replaced by one loss `β l` with
`∑_{l ∈ T} β l ≤ d m r B₀` (`d = targetDim`, `B₀ = denominatorBudget`) and the clause `joint`
(CCdet). -/
def HypothesisHJoint : Prop :=
  ∃ (c₀ : ∀ (j : D.LiftIndex) (p : D.CriticalPair), p.IsMainPair j → ℂ)
    (eMain : D.LiftIndex → D.CriticalPair → ℕ → ℝ)
    (eRam : D.LiftIndex → D.CriticalPair → ℤˣ → ℕ → ℝ) (β : ℕ → ℝ),
    (∀ j p (hp : p.IsMainPair j),
      c₀ j p hp ≠ 0 ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (c₀ j p hp)‖ ≤ exp D.denominatorBudget) ∧
    (∀ j p, p.IsMainPair j → ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) →
      ∑ l ∈ T, eMain j p l ≤ 3 * D.denominatorBudget) ∧
    (∀ j p s, p.IsRamified → ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) →
      ∑ l ∈ T, eRam j p s l ≤ D.x₁) ∧
    (∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) →
      ∑ l ∈ T, β l ≤ D.targetDim * (D.m * (D.r * D.denominatorBudget))) ∧
    ∀ ι : PrimePadicIso, ∃ τ : D.MFoldTwist, D.GoodTwistAtJoint ι τ c₀ eMain eRam β

variable {D}

/-- **(H) implies its joint form.** Keep `c₀`, `eMain`, `eRam`; take the joint loss
`β l = d r ∑_j β j l`. The product of the `m` Gram clauses bounds `‖ι ∏_j det (pr U_{τ ^ j})‖`, and
the chain factor of (CCdet) is integral (`TwistedLattice.detCertificateAt_of_norm_le`). -/
theorem hypothesisHJoint_of_H (h : D.HypothesisH) : D.HypothesisHJoint := by
  obtain ⟨c₀, eMain, eRam, β, hc₀, h_main, h_ram, h_gram, h_local⟩ := h
  choose τ hτ using h_local
  -- The joint budget, through `PartialTargetAbs.partialTargetJoint`.
  have h_abs : D.PartialTargetAbs := ⟨τ,
    { coprime := fun ι ↦ (hτ ι).coprime
      height_le := fun j p s hp ↦ .of_le (h_ram j p s hp) fun ι ↦ (hτ ι).ram j p s hp },
    fun j ↦ ⟨β j, h_gram j, fun ι ↦ (hτ ι).gram j⟩,
    fun j p hp ↦ ⟨c₀ j p hp, eMain j p, (hc₀ j p hp).1, (hc₀ j p hp).2, h_main j p hp,
      fun ι ↦ (hτ ι).main j p hp⟩⟩
  refine ⟨c₀, eMain, eRam, fun l ↦ D.targetDim * (D.r * ∑ j : D.LiftIndex, β j l), hc₀, h_main,
    h_ram, fun T hT ↦ ?_, fun ι ↦ ⟨τ ι, ?_⟩⟩
  · rw [← mul_sum, ← mul_sum, sum_comm]
    have h_le : ∑ j : D.LiftIndex, ∑ l ∈ T, β j l ≤ ∑ _j : D.LiftIndex, D.denominatorBudget :=
      sum_le_sum fun j _ ↦ h_gram j T hT
    rw [sum_const, Finset.card_univ, D.card_liftIndex, nsmul_eq_mul] at h_le
    calc _ ≤ (D.targetDim : ℝ) * (D.r * (D.m * D.denominatorBudget)) := by gcongr
      _ = _ := by ring
  refine
    { coprime := (hτ ι).coprime
      ram := (hτ ι).ram
      main := (hτ ι).main
      joint := TwistedLattice.detCertificateAt_of_norm_le (hτ ι).coprime ?_ }
  rw [jointCompressionDet, map_prod, norm_prod, mul_sum, mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
  have := (hτ ι).gram j
  rwa [← D.targetDim_eq_finrank_goodForms_spaceW j] at this

/-- **Joint (H) gives the joint partial target.** Choose the twist `τ_ι` at every `ι`. -/
theorem partialTargetJoint_of_HJoint (h : D.HypothesisHJoint) : D.PartialTargetJoint := by
  obtain ⟨c₀, eMain, eRam, β, hc₀, h_main, h_ram, h_joint, h_local⟩ := h
  choose τ hτ using h_local
  exact ⟨τ,
    { coprime := fun ι ↦ (hτ ι).coprime
      height_le := fun j p s hp ↦ .of_le (h_ram j p s hp) fun ι ↦ (hτ ι).ram j p s hp },
    ⟨β, h_joint, fun ι ↦ (hτ ι).joint⟩,
    fun j p hp ↦ ⟨c₀ j p hp, eMain j p, (hc₀ j p hp).1, (hc₀ j p hp).2, h_main j p hp,
      fun ι ↦ (hτ ι).main j p hp⟩⟩

end New.Data

namespace New

/-- **Hypothesis (H), joint form**, for all data (`New.Data.HypothesisHJoint`). -/
def HypothesisHJoint : Prop :=
  ∀ (P : Parameters) (D : Data P) [D.profile.IsFullScale], D.HypothesisHJoint

/-- **(H) implies its joint form**, for all data. -/
theorem hypothesisHJoint_of_H (h : HypothesisH) : HypothesisHJoint :=
  fun P D _ ↦ Data.hypothesisHJoint_of_H (h P D)

/-- **GRH, half-plane form, from joint (H).** No Dirichlet `L`-function vanishes in `re s > 1/2`
(with `s ≠ 1` for a principal character), given the joint form of (H). As for `New.grh_of_H`, the
dependency closure contains no theorem of `Galois.Proof`. -/
theorem grh_of_HJoint (h : HypothesisHJoint) : DirichletLNonvanishingRightOfHalf :=
  grh_of_partialTargetJointExist fun P D _ ↦ Data.partialTargetJoint_of_HJoint (h P D)

/-- **The Riemann hypothesis from joint (H).** -/
theorem riemannHypothesis_of_HJoint (h : HypothesisHJoint) : RiemannHypothesis :=
  zeta_zeros_on_line (grh_of_HJoint h)

end New
