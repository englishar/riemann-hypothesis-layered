import Strip.New.Strip.Cover.FinalMain

set_option autoImplicit false

/-!
# The zero-free strip `Re s > 6/7`, unconditionally

A corollary of the 3/4 theorems (`New.Strip34.Cover.riemannZeta_ne_zero_three_quarters_strip34`,
`New.Strip34.Cover.dirichletL_ne_zero_three_quarters_strip34`), since `3/4 < 6/7`. The
direct proof at the profile `ExponentProfile.strip` is not needed any more.
-/

namespace New.Strip

/-- **No zeros of ζ with `Re s > 6/7`**, unconditionally and without Galois input. -/
theorem zeroFree_six_sevenths (s : ℂ) (hs : 6 / 7 < s.re) : riemannZeta s ≠ 0 :=
  New.Strip34.Cover.riemannZeta_ne_zero_three_quarters_strip34 s (lt_trans (by norm_num) hs)

/-- **No Dirichlet `L`-function vanishes in `Re s > 6/7`** (`s ≠ 1` for the principal
character). -/
theorem dirichletL_ne_zero_six_sevenths :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      6 / 7 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0 :=
  fun N _ χ s hs h =>
    New.Strip34.Cover.dirichletL_ne_zero_three_quarters_strip34 N χ s (lt_trans (by norm_num) hs) h

end New.Strip
