module

public import Galois.Interface.New.Congruences.FirstOrder.TraceRelations

/-!
# Boundary box 6: odd class groups of abelian CM fields

`New.Classical.OddClasses`: the odd parts of the class groups of an abelian CM field `E` inside the
cyclotomic field of conductor `N`, with Tate-twisted coefficients, have length at most `v(X)` for one
integer `0 < X ≤ 2 ^ (4 (N + t + 3) ^ 27) h_E` (`New.Selmer.OddClassSpec`). This is the field
`New.GaloisInput.oddClasses`, unchanged.

**Weaker than the textbook statement.** The bound is uniform and crude; the classical input is the
analytic class number formula and Stickelberger-type annihilation of odd class groups, used only
through this bound.

The statement uses `New.Selmer.OddClassSpec`, defined in
`Galois.Interface.New.Congruences.FirstOrder.TraceRelations`, so its closure still contains a
`Congruences` module. It is proved from `New.exists_length_shaOdd_le` (`New.Classical.proof`).
-/

-- The classical inputs of the Galois re-cut enter as `[Fact _]` instances on closed propositions.
set_option linter.concreteInstances false

@[expose] public section

namespace New.Classical

/-- **Box 6 (odd class groups).** See the module docstring. -/
def OddClasses : Prop :=
  ∀ (N t : ℕ) [NeZero N] (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E]
    [Algebra E New.Ω], (∀ x : E, algebraMap E New.Ω x ∈ New.cycloField N) →
      ∃ X : ℕ, New.Selmer.OddClassSpec N t E X

/-- `OddClasses` as a lemma, for use under `[Fact OddClasses]`: the hypothesis that the code
threads in place of the library proof. -/
theorem exists_length_shaOdd_le [h : Fact OddClasses] :
    ∀ (N t : ℕ) [NeZero N] (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E]
      [Algebra E New.Ω], (∀ x : E, algebraMap E New.Ω x ∈ New.cycloField N) →
        ∃ X : ℕ, New.Selmer.OddClassSpec N t E X :=
  h.out

end New.Classical
