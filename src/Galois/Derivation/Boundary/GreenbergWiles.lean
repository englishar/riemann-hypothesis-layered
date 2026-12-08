module

public import Galois.Proof.Lib.ClassField.GreenbergWiles.Relations

/-!
# Boundary box 2a: the Greenberg–Wiles count, as a lower bound for relations

`New.Classical.GreenbergWilesBound` is the form of the Greenberg–Wiles formula that the proof uses.
Let `K` be totally complex, `M` a finite discrete Galois module over `K` killed by `ℓ ^ r` with
`r ≠ 0`, with local conditions `D` at a finite set `S` of primes, and let `σ` fix the `ℓ`-power
roots of unity, be central modulo the open subgroup of `D` and fix no nonzero element of `M`. If `p`
can be avoided, there is a finite set `T ⊇ S` of primes prime to `p` with
`#Z(∅) · #M ^ (#S + r₂) ≤ #(relations off T) · #M · ∏_{v ∈ S} #A_v`.

**Weaker than the textbook statement.** The formula of Greenberg and Wiles is an equality of
ratios of Selmer and dual Selmer groups. This is only one inequality, and the dual Selmer group is
replaced by the module of relations (`New.RelationSetting.relations`), functions on an open
subgroup with the properties of restrictions of dual cocycles.

Source: H. Darmon, F. Diamond, R. Taylor, Fermat's Last Theorem (1995; revised 2007), Thm 2.19. The
statement is copied from `New.RelationSetting.exists_card_cocycles_le`, which proves it
(`New.Classical.proof`).
-/

-- The classical inputs of the Galois re-cut enter as `[Fact _]` instances on closed propositions.
set_option linter.concreteInstances false

@[expose] public section

namespace New.Classical

open commutatorElement in
/-- **Box 2a (Greenberg–Wiles, one inequality).** See the module docstring. -/
def GreenbergWilesBound : Prop :=
  ∀ {K R : Type} [Field K] [New.EmbeddedNumberField K] [CommRing R]
    {M : New.DiscreteModule R Gal(New.Ω/K)} {ℓ r : ℕ} [Fact (Nat.Prime ℓ)]
    [NumberField.IsTotallyComplex K] [Finite M.V] (D : New.RelationSetting M (ℓ ^ r)),
    r ≠ 0 → ∀ {σ : Gal(New.Ω/K)}, New.cyclotomicChar New.Ω ℓ σ = 1 →
      (∀ g : Gal(New.Ω/K), ⁅σ, g⁆ ∈ D.subgroup) → (∀ a : M.V, M.ρ σ a = a → a = 0) →
      ∀ {p : ℕ} [NeZero p], D.Avoids p →
        ∃ T : Finset (New.FinPlace K), D.localPrimes ⊆ T ∧ (∀ v ∈ T, ↑p ∉ v.asIdeal) ∧
          Nat.card (D.cocycles ∅) *
              Nat.card M.V ^ (D.localPrimes.card + Fintype.card (NumberField.InfinitePlace K)) ≤
            Nat.card (D.relations T) * Nat.card M.V *
              ∏ v ∈ D.localPrimes, Nat.card (D.localCocycles v)

open commutatorElement in
/-- `GreenbergWilesBound` as a lemma, for use under `[Fact GreenbergWilesBound]`: the hypothesis
that the code threads in place of the library proof. -/
theorem exists_card_cocycles_le [h : Fact GreenbergWilesBound] :
    ∀ {K R : Type} [Field K] [New.EmbeddedNumberField K] [CommRing R]
      {M : New.DiscreteModule R Gal(New.Ω/K)} {ℓ r : ℕ} [Fact (Nat.Prime ℓ)]
      [NumberField.IsTotallyComplex K] [Finite M.V] (D : New.RelationSetting M (ℓ ^ r)),
      r ≠ 0 → ∀ {σ : Gal(New.Ω/K)}, New.cyclotomicChar New.Ω ℓ σ = 1 →
        (∀ g : Gal(New.Ω/K), ⁅σ, g⁆ ∈ D.subgroup) → (∀ a : M.V, M.ρ σ a = a → a = 0) →
        ∀ {p : ℕ} [NeZero p], D.Avoids p →
          ∃ T : Finset (New.FinPlace K), D.localPrimes ⊆ T ∧ (∀ v ∈ T, ↑p ∉ v.asIdeal) ∧
            Nat.card (D.cocycles ∅) *
                Nat.card M.V ^ (D.localPrimes.card + Fintype.card (NumberField.InfinitePlace K)) ≤
              Nat.card (D.relations T) * Nat.card M.V *
                ∏ v ∈ D.localPrimes, Nat.card (D.localCocycles v) :=
  h.out

end New.Classical
