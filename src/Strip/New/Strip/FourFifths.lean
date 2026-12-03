import Strip.New.Strip.Linear

set_option autoImplicit false

/-!
# The zero-free strip `Re s > 4/5`, unconditionally

The main inequality for data of the profile `ExponentProfile.strip45` (`m ≈ x^{1/5}`,
`r ≈ e⁵⁰ x^{4/5}`, tower `2 ^ s = m ^ 13`, `Strip.New.Strip.Linear`), by the route S1 + B1: Theorem C at
the trivial twist and one translate of the Poincaré map, whose rank comes from the near-isometry.
The main-term sieve of Theorem B, which needs `k ≳ m⁶` (`New.Filling.HasMainScale`), is not used.
Here `k ≈ m⁴`, so every row paid by `k` must be at most `n⁴`: the remaining terms are paid with the
error unit `uexp₄ = 10¹³ n⁴` (`New.Filling.pow_le_tailScale`), with the frame count bounded through
the separate honest moduli of `New.Filling.IsNear.genIndex_frameModulus_le` and the open-cell bound
through the two scales of `New.BesselSystem.exists_isOpenCellBound`.
-/

namespace New.Strip

/-- **Zero-free strip `Re s > 4/5`, Galois-free.** No Dirichlet `L`-function vanishes in
`Re s > 4/5` (`s ≠ 1` for the principal character); from the profile `ExponentProfile.strip45`. -/
theorem dirichletL_ne_zero_of_re_gt_four_fifths :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      4 / 5 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0 := by
  intro N _ χ s hs h_pole
  have h_edge : (1 : ℝ) - 1 / (ExponentProfile.strip45.mDen : ℝ) = 4 / 5 := by
    norm_num [ExponentProfile.strip45]
  exact dirichletL_ne_zero_of_one_sub_inv_lt (Or.inr (Or.inr rfl)) N χ s (h_edge ▸ hs) h_pole

/-- **ζ has no zeros in `Re s > 4/5`**, Galois-free (from the profile `ExponentProfile.strip45`). -/
theorem riemannZeta_ne_zero_of_re_gt_four_fifths (s : ℂ) (hs : 4 / 5 < s.re) :
    riemannZeta s ≠ 0 := by
  have h := dirichletL_ne_zero_of_re_gt_four_fifths 1 (1 : DirichletCharacter ℂ 1) s hs
  by_cases hs1 : s = 1
  · subst hs1; exact riemannZeta_one_ne_zero
  · simpa only [DirichletCharacter.LFunction_modOne_eq] using h (Or.inr hs1)

/-- **No zeros of ζ with `Re s > 4/5`**, unconditionally and without Galois input. -/
theorem zeroFree_four_fifths (s : ℂ) (hs : 4 / 5 < s.re) : riemannZeta s ≠ 0 :=
  riemannZeta_ne_zero_of_re_gt_four_fifths s hs

/-- **No Dirichlet `L`-function vanishes in `Re s > 4/5`** (`s ≠ 1` for the principal
character). -/
theorem dirichletL_ne_zero_four_fifths :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      4 / 5 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0 :=
  dirichletL_ne_zero_of_re_gt_four_fifths

end New.Strip
