module

public import Galois.Proof.Lib.GaloisRep.TaylorWiles

/-!
# Boundary box 8: Higman's criterion at Taylor–Wiles places

`New.Classical.HigmanOperator`: for auxiliary places `w j` off the base level and a finite group
`Δ` embedded in `∏_j GL_N(k_{w_j})`, `N = |n|`, some operator `Ψ` on forms of principal level that
keeps the integral forms has `∑_{g ∈ Δ} g⁻¹ Ψ g = c`, with `c` the common multiple of the stabiliser
orders fixed by the base level.

**Weaker than the textbook statement.** Higman's criterion says that a module is relatively
projective when such an operator exists with `c = 1`; in Taylor–Wiles patching it gives freeness over
the group ring of `Δ`. Here `c` need not be `1`, and only the operator is stated.

Source: D. G. Higman, Modules with a group of operators, Duke Math. J. 21 (1954); R. Taylor,
A. Wiles, Ring-theoretic properties of certain Hecke algebras, Ann. of Math. 141 (1995). The
statement is copied from `New.Patching.BaseLevel.exists_higman_operator`, with `Δ` in `Type`.
-/

-- The classical inputs of the Galois re-cut enter as `[Fact _]` instances on closed propositions.
set_option linter.concreteInstances false

@[expose] public section

namespace New.Classical

/-- **Box 8 (Higman's criterion up to `c`).** See the module docstring. -/
def HigmanOperator : Prop :=
  ∀ {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ] {E : Type} [Field E] [New.CMType E] {n : Type}
    [Fintype n] [DecidableEq n] {V : New.Space E n 1} {κ : New.Weight E} {J : Type} [Fintype J]
    {ν c : ℕ} {D : New.Patching.BaseLevel V κ c} [Algebra E New.Ω]
    {Q : New.Patching.TaylorWilesPlaces E J (ℓ ^ ν)},
    (∀ j : J, D.IsOffLevel (ℓ := ℓ) ![] (Q.place j)) →
    ∀ {Δ : Type} [Group Δ] [Fintype Δ]
      (φ : Δ →* (j : J) → GL (Fin (Fintype.card n)) (New.ResField (Q.place j))),
      Function.Injective φ →
        ∃ Ψ : D.integralEnd Q.place,
          ∑ g : Δ, D.residueRep Q (φ g⁻¹) * Ψ * D.residueRep Q (φ g) = c

/-- `HigmanOperator` as a lemma, for use under `[Fact HigmanOperator]`: the hypothesis that the code
threads in place of the library proof. -/
theorem exists_higman_operator [h : Fact HigmanOperator] :
    ∀ {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ] {E : Type} [Field E] [New.CMType E] {n : Type}
      [Fintype n] [DecidableEq n] {V : New.Space E n 1} {κ : New.Weight E} {J : Type} [Fintype J]
      {ν c : ℕ} {D : New.Patching.BaseLevel V κ c} [Algebra E New.Ω]
      {Q : New.Patching.TaylorWilesPlaces E J (ℓ ^ ν)},
      (∀ j : J, D.IsOffLevel (ℓ := ℓ) ![] (Q.place j)) →
      ∀ {Δ : Type} [Group Δ] [Fintype Δ]
        (φ : Δ →* (j : J) → GL (Fin (Fintype.card n)) (New.ResField (Q.place j))),
        Function.Injective φ →
          ∃ Ψ : D.integralEnd Q.place,
            ∑ g : Δ, D.residueRep Q (φ g⁻¹) * Ψ * D.residueRep Q (φ g) = c :=
  h.out

end New.Classical
