import Strip.New.Strip.Cover.FinalMain

set_option autoImplicit false

/-!
# The zero-free strip `Re s > 5/6`, unconditionally

A corollary of the 3/4 theorems (`New.Strip34.Cover.riemannZeta_ne_zero_three_quarters_strip34`,
`New.Strip34.Cover.dirichletL_ne_zero_three_quarters_strip34`), since `3/4 < 5/6`. The
direct proof at the profile `ExponentProfile.strip56` is not needed any more.
-/

namespace New.Strip

/-- **No zeros of ζ with `Re s > 5/6`**, unconditionally and without Galois input. -/
theorem zeroFree_five_sixths (s : ℂ) (hs : 5 / 6 < s.re) : riemannZeta s ≠ 0 :=
  New.Strip34.Cover.riemannZeta_ne_zero_three_quarters_strip34 s (lt_trans (by norm_num) hs)

/-- **No Dirichlet `L`-function vanishes in `Re s > 5/6`** (`s ≠ 1` for the principal
character). -/
theorem dirichletL_ne_zero_five_sixths :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      5 / 6 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0 :=
  fun N _ χ s hs h =>
    New.Strip34.Cover.dirichletL_ne_zero_three_quarters_strip34 N χ s (lt_trans (by norm_num) hs) h

/-- **`Re s > 4/5` from `Re s > 3/4`**: ζ has no zeros there, since `3/4 < 4/5`. The direct proof
at the profile `ExponentProfile.strip45` stays (`New.Strip.zeroFree_four_fifths`). -/
theorem zeroFree_four_fifths_of_three_quarters (s : ℂ) (hs : 4 / 5 < s.re) : riemannZeta s ≠ 0 :=
  New.Strip34.Cover.riemannZeta_ne_zero_three_quarters_strip34 s (lt_trans (by norm_num) hs)

/-- **`Re s > 4/5` from `Re s > 3/4`** for Dirichlet `L`-functions (`s ≠ 1` for the principal
character). -/
theorem dirichletL_ne_zero_four_fifths_of_three_quarters :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      4 / 5 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0 :=
  fun N _ χ s hs h =>
    New.Strip34.Cover.dirichletL_ne_zero_three_quarters_strip34 N χ s (lt_trans (by norm_num) hs) h

end New.Strip
