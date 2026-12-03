import Strip.New.Strip.Linear

set_option autoImplicit false

/-!
# The zero-free strip `Re s > 5/6`, unconditionally

The main inequality for data of the profile `ExponentProfile.strip56` (`m ≈ x^{1/6}`,
`r ≈ e⁵⁰ x^{5/6}`, `Strip.New.Strip.Linear`), by the route S1 + B1: Theorem C at the trivial twist and one
translate of the Poincaré map, whose rank comes from the near-isometry. The main-term sieve of
Theorem B, which needs `k ≳ m⁶` (`New.Filling.HasMainScale`), is not used; the remaining terms are
paid with the error unit `uexp₄ = 10¹³ n⁴`.
-/

namespace New.Strip

/-- **No zeros of ζ with `Re s > 5/6`**, unconditionally and without Galois input. -/
theorem zeroFree_five_sixths (s : ℂ) (hs : 5 / 6 < s.re) : riemannZeta s ≠ 0 :=
  riemannZeta_ne_zero_of_re_gt_five_sixths s hs

/-- **No Dirichlet `L`-function vanishes in `Re s > 5/6`** (`s ≠ 1` for the principal
character). -/
theorem dirichletL_ne_zero_five_sixths :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      5 / 6 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0 :=
  dirichletL_ne_zero_of_re_gt_five_sixths

end New.Strip
