module

public import Galois.Proof.Lib.PadicHodge.BlochKato

/-!
# Boundary box 3: the rank of the crystalline cocycles

`New.Classical.CrystallineCocycleRank`: for a potentially crystalline lattice `T` of rank `d` over a
group `Γ` mapping onto an open subgroup of index `n` of the Galois group of `ℚ_p`, with Hodge–Tate
jumps `J` over `ℤ_p`, the crystalline cocycles `Z_f(T)` are finitely generated of rank
`d + n · #{j ∈ J : j < 0}`.

**Weaker than the textbook statement.** Bloch and Kato compute `dim H¹_f` of a de Rham
representation from `D_dR / Fil⁰` and `H⁰`. This box is the case of potentially crystalline lattices
with the rank of the cocycles, not of the cohomology; it is the dimension formula plus the rank of the
coboundaries.

Source: S. Bloch, K. Kato, L-functions and Tamagawa numbers of motives (1990), Cor. 3.8.4. The
statement is copied from `New.Period.crysCocycles.finrank_eq`. The first box to swap for Tau Ceti's
`HodgeTate/CocycleRank`.
-/

-- The classical inputs of the Galois re-cut enter as `[Fact _]` instances on closed propositions.
set_option linter.concreteInstances false

@[expose] public section

namespace New.Classical

/-- **Box 3 (Bloch–Kato rank).** See the module docstring. -/
def CrystallineCocycleRank : Prop :=
  ∀ {p : ℕ} [New.ThePrime p] {Γ R T : Type} [Group Γ] [CommRing R] [Algebra ℤ_[p] R]
    [AddCommGroup T] [Module R T] [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T]
    [𝒥 : New.Period.OverGp Γ p] {ρ : Representation R Γ T} [Module.Free ℤ_[p] T]
    [Module.Finite ℤ_[p] T],
    New.Period.IsPotentiallyCrystalline ρ → ∀ {J : Multiset ℤ},
      New.Period.HasJumps (New.Period.overZp ρ) (Algebra.ofId ℤ_[p] ℂ_[p]) J →
        Module.Finite ℤ_[p] (New.Period.crysCocycles ρ) ∧
          Module.finrank ℤ_[p] (New.Period.crysCocycles ρ) =
            Module.finrank ℤ_[p] T + 𝒥.toGp.range.index * J.countP (· < 0)

/-- `CrystallineCocycleRank` as a lemma, for use under `[Fact CrystallineCocycleRank]`: the
hypothesis that the code threads in place of the library proof. -/
theorem crysCocycles_finrank_eq [h : Fact CrystallineCocycleRank] :
    ∀ {p : ℕ} [New.ThePrime p] {Γ R T : Type} [Group Γ] [CommRing R] [Algebra ℤ_[p] R]
      [AddCommGroup T] [Module R T] [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T]
      [𝒥 : New.Period.OverGp Γ p] {ρ : Representation R Γ T} [Module.Free ℤ_[p] T]
      [Module.Finite ℤ_[p] T],
      New.Period.IsPotentiallyCrystalline ρ → ∀ {J : Multiset ℤ},
        New.Period.HasJumps (New.Period.overZp ρ) (Algebra.ofId ℤ_[p] ℂ_[p]) J →
          Module.Finite ℤ_[p] (New.Period.crysCocycles ρ) ∧
            Module.finrank ℤ_[p] (New.Period.crysCocycles ρ) =
              Module.finrank ℤ_[p] T + 𝒥.toGp.range.index * J.countP (· < 0) :=
  h.out

end New.Classical
