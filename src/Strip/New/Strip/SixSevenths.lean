import Strip.New.Strip.Linear

set_option autoImplicit false

/-!
# The zero-free strip `Re s > 6/7`, unconditionally

The main inequality for data of the profile `ExponentProfile.strip` (`Strip.New.Strip.Linear`), by the
route S1 + B1: Theorem C at the trivial twist and one translate of the Poincaré map, whose rank
comes from the near-isometry. The main-term sieve of Theorem B is not used.
-/

namespace New.Strip

/-- **No zeros of ζ with `Re s > 6/7`**, unconditionally and without Galois input. -/
theorem zeroFree_six_sevenths (s : ℂ) (hs : 6 / 7 < s.re) : riemannZeta s ≠ 0 :=
  riemannZeta_ne_zero_of_re_gt s hs

/-- **No Dirichlet `L`-function vanishes in `Re s > 6/7`** (`s ≠ 1` for the principal
character). -/
theorem dirichletL_ne_zero_six_sevenths :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      6 / 7 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0 :=
  dirichletL_ne_zero_of_re_gt

end New.Strip
