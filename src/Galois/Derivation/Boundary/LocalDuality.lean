module

public import Galois.Proof.Lib.ClassField.LocalDuality.CrystallineDuality

/-!
# Boundary box 2b: crystalline local duality, one divisibility

`New.Classical.CrystallineDualityDivisibility`: for potentially crystalline lattices `L`, `L'` in
perfect equivariant duality into `ℤ_ℓ(1)`, and `V = L / ℓᵐ L`: if the reductions `A` of the
crystalline cocycles `Z_f(L)` and the elements of `S` are cup-orthogonal to `H`, then
`[S : S ∩ A]` divides `[Z_f(L') : H ∩ Z_f(L')]`. Copied from
`New.Period.IsPotentiallyCrystalline.relIndex_dvd_of_orthogonal`.

**Weaker than the textbook statement.** Bloch–Kato's theorem says that `H¹_f(L)` and `H¹_f(L')`
are exact annihilators under local Tate duality; this box keeps one divisibility. The numerical form
of Tate duality and the Euler characteristic formula that its proof uses
(`New.card_mul_card_le_of_le_pairingAnnihilator`) is not used outside the library, so it is not a
box of its own.

Source: J.-P. Serre, Galois Cohomology (1997), II §5.2 Thm 2 and §5.7; J. S. Milne, Arithmetic
Duality Theorems (2006), I.2; S. Bloch, K. Kato, L-functions and Tamagawa numbers of motives
(1990), Prop. 3.8. The statement is proved in `New.Classical.proof`.
-/

-- The classical inputs of the Galois re-cut enter as `[Fact _]` instances on closed propositions.
set_option linter.concreteInstances false

@[expose] public section

namespace New.Classical

/-- **Box 2b, crystalline local duality (one divisibility).** See the module docstring. -/
def CrystallineDualityDivisibility : Prop :=
  ∀ {ℓ : ℕ} [New.ThePrime ℓ] {R Γ : Type} [CommRing R] [New.PadicIntegerRing R ℓ] [Group Γ]
    {L L' : New.Lift.GalLattice R Γ} [TopologicalSpace Γ] [𝒥 : New.Period.OverGp Γ ℓ],
    Topology.IsOpenEmbedding 𝒥.toGp →
      New.Period.IsPotentiallyCrystalline L.ρ → New.Period.IsPotentiallyCrystalline L'.ρ →
      ∀ (b : L'.Carrier ≃ₗ[ℤ_[ℓ]] Module.Dual ℤ_[ℓ] L.Carrier),
        (∀ (g : Γ) (x : L'.Carrier) (y : L.Carrier),
          b (L'.ρ g x) (L.ρ g y) = New.Period.χ g • b x y) →
        ∀ {m : ℕ} {V : New.DiscreteModule ℤ_[ℓ] Γ} [Finite V.V] {q : L.Carrier →ₗ[ℤ_[ℓ]] V.V},
          (∀ (g : Γ) (x : L.Carrier), q (L.ρ g x) = V.ρ g (q x)) →
          Function.Surjective q → q.toAddMonoidHom.ker = New.Period.pPowMultiples L.Carrier m →
          ∀ {H : AddSubgroup (Γ → L'.Carrier)} {S : AddSubgroup (Γ → V.V)},
            (∀ z ∈ New.Period.crysCocycles L.ρ, New.Period.IsCupOrthogonal b m q H (q ∘ z)) →
            (∀ s ∈ S, New.Period.IsCupOrthogonal b m q H s) →
              ((New.Period.crysCocycles L.ρ).toAddSubgroup.map
                  (q.toAddMonoidHom.compLeft Γ)).relIndex S ∣
                H.relIndex (New.Period.crysCocycles L'.ρ).toAddSubgroup

/-- `CrystallineDualityDivisibility` as a lemma, for use under
`[Fact CrystallineDualityDivisibility]`: the hypothesis that the code threads in place of the
library proof. -/
theorem relIndex_dvd_of_orthogonal [h : Fact CrystallineDualityDivisibility] :
    ∀ {ℓ : ℕ} [New.ThePrime ℓ] {R Γ : Type} [CommRing R] [New.PadicIntegerRing R ℓ] [Group Γ]
      {L L' : New.Lift.GalLattice R Γ} [TopologicalSpace Γ] [𝒥 : New.Period.OverGp Γ ℓ],
      Topology.IsOpenEmbedding 𝒥.toGp →
        New.Period.IsPotentiallyCrystalline L.ρ → New.Period.IsPotentiallyCrystalline L'.ρ →
        ∀ (b : L'.Carrier ≃ₗ[ℤ_[ℓ]] Module.Dual ℤ_[ℓ] L.Carrier),
          (∀ (g : Γ) (x : L'.Carrier) (y : L.Carrier),
            b (L'.ρ g x) (L.ρ g y) = New.Period.χ g • b x y) →
          ∀ {m : ℕ} {V : New.DiscreteModule ℤ_[ℓ] Γ} [Finite V.V] {q : L.Carrier →ₗ[ℤ_[ℓ]] V.V},
            (∀ (g : Γ) (x : L.Carrier), q (L.ρ g x) = V.ρ g (q x)) →
            Function.Surjective q → q.toAddMonoidHom.ker = New.Period.pPowMultiples L.Carrier m →
            ∀ {H : AddSubgroup (Γ → L'.Carrier)} {S : AddSubgroup (Γ → V.V)},
              (∀ z ∈ New.Period.crysCocycles L.ρ, New.Period.IsCupOrthogonal b m q H (q ∘ z)) →
              (∀ s ∈ S, New.Period.IsCupOrthogonal b m q H s) →
                ((New.Period.crysCocycles L.ρ).toAddSubgroup.map
                    (q.toAddMonoidHom.compLeft Γ)).relIndex S ∣
                  H.relIndex (New.Period.crysCocycles L'.ρ).toAddSubgroup :=
  h.out

end New.Classical
