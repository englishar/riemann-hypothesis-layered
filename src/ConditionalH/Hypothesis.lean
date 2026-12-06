module

public import ConditionalH.Gateway
public import Twist.New.Reduction.OneSidedBound

/-!
# Hypothesis (H): one good twist per `ι`, and GRH from it

This file is step P4 of the conditional design (in our notes). It states the
hypothesis (H) of the conditional theorem "GRH, Galois-free, given (H)" over the objects of
`Data P`, and derives from it the partial target of `ConditionalH.Gateway` by choosing
one twist per `ι` (the `choose` skeleton of `New.exists_isRegularFamily_of_galoisInput`).

* `New.Data.GoodTwistAt ι τ c₀ eMain eRam β`: the local clause of (H) at `ι` for the twist `τ`.
* `New.Data.HypothesisH`: (H) for the data `D`. `New.HypothesisH`: (H) for all data.
* `New.Data.partialTargetAbs_of_H`: (H) ⇒ `PartialTargetAbs`.
* `New.grh_of_H`: (H) ⇒ GRH in half-plane form. `New.riemannHypothesis_of_H` (in
  `ConditionalH.Main`): (H) ⇒ RH.

**Units.** Every loss is in nats per rational prime: a loss `E l` means `‖ι y‖ ≤ exp (E l)` for
every `ι` over `l`, and a budget `B` means `∑_{l ∈ T} E l ≤ B` for every finite set `T` of primes.
The losses depend on the condition and on `l = ι.prime` only, so they are shared by all `ι` over
`l`, as heights (`HeightLe`) require.

**What (H) is.** After `choose`, (H) is the partial target with the multiplier of the ramified
heights fixed to `1` per `ι`: a repackaging of the gateway, not a reduction of it. Its
number-theoretic content is the field-free Newton form (H♮) of the design, which is not stated here.
(H) quantifies over an arbitrary `m`-fold twist `τ_ι`; no tame structure is asked of it.
-/

@[expose] public section

namespace New.Data

open Finset Real Module

variable {P : Parameters} (D : Data P)
  [D.profile.IsFullScale]

/-- **The local clause of (H)** at `ι` (prime `l = ι.prime`) for one `m`-fold twist `τ`, given the
`ι`-independent constants `c₀` and losses `eMain`, `eRam`, `β` (nats, indexed by the condition and
by `l`). For every `1 ≤ j ≤ m`, with `ϑ = τ ^ j`:
* `coprime`: `l` does not divide the norm `τ.normQ` of the modulus of `τ`;
* `ram` (G3, ramified pairs): for every ramified pair `p` and sign `s`,
  `‖ι (p.ratio ϑ s)⁻¹‖ ≤ exp (eRam j p s l)`, with no multiplier (H = 1 per `ι`);
* `main` (G2, main pairs): for every main pair `p` of `j`,
  `‖ι (c₀ c̄₀)‖ · (l ^ (-F(l)))² · exp (-eMain j p l) ≤ ‖ι ‖φ_ϑ‖²‖`, with `φ_ϑ = trivialLift` the
  twisted lift of `p` and `F(l) = D.localPrimeSumTotal l` its forced divisibility;
* `gram` (G1, Gram determinant): `‖ι det (pr U_ϑ)‖ ≤ exp (d r β j l)`, with
  `pr U_ϑ = liftCompression (comparisonOp j) ϑ`, `d` the dimension of the good forms on `W_j` and
  `r = D.r`. -/
structure GoodTwistAt (ι : PrimePadicIso) (τ : D.MFoldTwist)
    (c₀ : ∀ (j : D.LiftIndex) (p : D.CriticalPair), p.IsMainPair j → ℂ)
    (eMain : D.LiftIndex → D.CriticalPair → ℕ → ℝ)
    (eRam : D.LiftIndex → D.CriticalPair → ℤˣ → ℕ → ℝ) (β : D.LiftIndex → ℕ → ℝ) : Prop where
  /-- The prime of `ι` does not divide the norm of the modulus of `τ`. -/
  coprime : Nat.Coprime ι.prime τ.normQ
  /-- Ramified pairs (G3): the inverse ratio at `τ ^ j` and sign `s` has `ι`-adic size at most
  `exp (eRam j p s l)`. -/
  ram (j : D.LiftIndex) (p : D.CriticalPair) (s : ℤˣ) (hp : p.IsRamified) :
    ‖ι.iso (p.ratio (τ.powTwist j) s)⁻¹‖ ≤ exp (eRam j p s ι.prime)
  /-- Main pairs (G2): the squared norm of the twisted lift is `ι`-adically at least
  `‖ι (c₀ c̄₀)‖ (l ^ (-F(l)))² exp (-eMain j p l)`. -/
  main (j : D.LiftIndex) (p : D.CriticalPair) (hp : p.IsMainPair j) :
    ‖ι.iso (c₀ j p hp * star (c₀ j p hp))‖ *
        ((ι.prime : ℝ) ^ (-D.localPrimeSumTotal ι.prime)) ^ 2 * exp (-eMain j p ι.prime) ≤
      ‖ι.iso ((‖CriticalPair.trivialLift hp.hasLiftRank (τ.powTwist j)‖ : ℂ) ^ 2)‖
  /-- Gram determinant (G1): `det (pr U_{τ ^ j})` has `ι`-adic size at most `exp (d r β j l)`. -/
  gram (j : D.LiftIndex) :
    ‖ι.iso (liftCompression (comparisonOp j) (τ.powTwist j)).det‖ ≤
      exp (finrank ℂ (D.goodForms (D.spaceW j)) * (D.r * β j ι.prime))

/-- **Hypothesis (H)** for the data `D`. There are `ι`-independent constants and losses:
* for each main pair `p` of `j` a number `c₀ j p ≠ 0` whose conjugates have size at most
  `exp B₀`, `B₀ = denominatorBudget`;
* main losses `eMain j p l` with `∑_{l ∈ T} eMain j p l ≤ 3 B₀` for each main pair;
* ramified losses `eRam j p s l` with `∑_{l ∈ T} eRam j p s l ≤ x₁` for each ramified pair and sign;
* Gram losses `β j l` with `∑_{l ∈ T} β j l ≤ B₀` for each `j`;

(sums over every finite set `T` of primes), such that for every `ι : ℂ ≃ ℚ̄_l` some ONE `m`-fold
twist `τ_ι` satisfies the local clause `GoodTwistAt` at `ι` for all conditions at once.

The budgets are those that the gateway's consumers afford exactly: `3 B₀` for main pairs (the
constant `6 B₀ - directionAmount` of `New.Data.heightLe_inv_ratio`), `x₁` for ramified pairs
(`HasSmallRatios`) and `B₀` for the Gram determinant (`IsDenominatorBound`). -/
def HypothesisH : Prop :=
  ∃ (c₀ : ∀ (j : D.LiftIndex) (p : D.CriticalPair), p.IsMainPair j → ℂ)
    (eMain : D.LiftIndex → D.CriticalPair → ℕ → ℝ)
    (eRam : D.LiftIndex → D.CriticalPair → ℤˣ → ℕ → ℝ) (β : D.LiftIndex → ℕ → ℝ),
    (∀ j p (hp : p.IsMainPair j),
      c₀ j p hp ≠ 0 ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (c₀ j p hp)‖ ≤ exp D.denominatorBudget) ∧
    (∀ j p, p.IsMainPair j → ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) →
      ∑ l ∈ T, eMain j p l ≤ 3 * D.denominatorBudget) ∧
    (∀ j p s, p.IsRamified → ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) →
      ∑ l ∈ T, eRam j p s l ≤ D.x₁) ∧
    (∀ j (T : Finset ℕ), (∀ l ∈ T, l.Prime) → ∑ l ∈ T, β j l ≤ D.denominatorBudget) ∧
    ∀ ι : PrimePadicIso, ∃ τ : D.MFoldTwist, D.GoodTwistAt ι τ c₀ eMain eRam β

variable {D}

/-- **(H) gives the partial target** (P4). Choose the twist `τ_ι` of (H) at every `ι`. Its coprimality
and ramified clauses give small ratios (`HeightLe.of_le`, multiplier `1`), its Gram clauses the
determinant budget, and its main clauses the absolute rank-one target. -/
theorem partialTargetAbs_of_H (h : D.HypothesisH) : D.PartialTargetAbs := by
  obtain ⟨c₀, eMain, eRam, β, hc₀, h_main, h_ram, h_gram, h_local⟩ := h
  choose τ hτ using h_local
  exact ⟨τ,
    { coprime := fun ι ↦ (hτ ι).coprime
      height_le := fun j p s hp ↦ .of_le (h_ram j p s hp) fun ι ↦ (hτ ι).ram j p s hp },
    fun j ↦ ⟨β j, h_gram j, fun ι ↦ (hτ ι).gram j⟩,
    fun j p hp ↦ ⟨c₀ j p hp, eMain j p, (hc₀ j p hp).1, (hc₀ j p hp).2, h_main j p hp,
      fun ι ↦ (hτ ι).main j p hp⟩⟩

end New.Data

namespace New

/-- **Hypothesis (H)** for all data (`New.Data.HypothesisH`). -/
def HypothesisH : Prop :=
  ∀ (P : Parameters) (D : Data P) [D.profile.IsFullScale], D.HypothesisH

/-- (H) gives single-lift heights for all data. -/
theorem liftHeightsExist_of_H (h : HypothesisH) : LiftHeightsExist :=
  fun P D _ ↦ (Data.partialTargetAbs_of_H (h P D)).liftHeights

/-- **GRH, half-plane form, from (H).** No Dirichlet `L`-function vanishes in `re s > 1/2` (with
`s ≠ 1` for a principal character), given (H). The dependency closure contains no theorem of the
Galois library. -/
theorem grh_of_H (h : HypothesisH) : DirichletLNonvanishingRightOfHalf :=
  grh_of_liftHeightsExist (liftHeightsExist_of_H h)

end New
