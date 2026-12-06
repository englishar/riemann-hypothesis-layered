module

public import Strip.New.Strip.SchurKZ

set_option autoImplicit false

/-!
# Gap bookkeeping for `Λ_t(l₀)`

Every member `l = l₀ + 2ν` of `Λ_t(l₀)` (`‖ν‖₁ < t`, same strict order) loses at most `t` of the
gap of `l₀`: `New.shiftFinset_hasGap`. In particular, if `l₀` has gap `500 N³ + A + t`, every
member of `Λ_t(l₀)` has `HasLargeGap A` (`New.shiftFinset_hasLargeGap`); with `A = 10 r⁵` this is
the gap condition of the piece predicate of `κ⋆`.
-/

@[expose] public section

namespace New

variable {𝔰 : Shape} {ε : 𝔰.BesselIndex → ℤˣ}

/-- Members of `Λ_t(l₀)` keep the gap of `l₀` up to `t`. -/
theorem shiftFinset_hasGap {l₀ : HCParam ε} {h t : ℕ} (hg : l₀.HasGap (h + t)) {l : HCParam ε}
    (hl : l ∈ shiftFinset l₀ t) : l.HasGap h := by
  obtain ⟨ν, rfl, hsum, hord⟩ := mem_shiftFinset.1 hl
  have hle : ∀ i j, i ≠ j → |ν i| + |ν j| < t := fun i j hij ↦ by
    have : |ν i| + |ν j| ≤ ∑ a, |ν a| := by
      rw [← Finset.sum_pair (f := fun a ↦ |ν a|) hij]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ ↦ abs_nonneg _
    omega
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · by_contra hne
    rcases lt_or_gt_of_ne (hg.injective.ne hne) with h1 | h1
    · have := (hord i j).1 h1; rw [hij] at this; exact lt_irrefl _ this
    · have := (hord j i).1 h1; rw [hij] at this; exact lt_irrefl _ this
  · have := Int.even_iff.1 (hg.parity i)
    refine Int.even_iff.2 ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.ofNat_apply, nsmul_eq_mul, Nat.cast_ofNat]
    omega
  · have hgap := hg.gap i j hij
    have hne : i ≠ j := fun e ↦ hij (e ▸ rfl)
    have hb := hle i j hne
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.ofNat_apply, nsmul_eq_mul, Nat.cast_ofNat]
    push_cast at hgap ⊢
    rw [le_abs] at hgap ⊢
    have a1 := abs_le.1 (le_refl |ν i|)
    have a2 := abs_le.1 (le_refl |ν j|)
    omega

/-- If `l₀` has gap `500 N³ + A + t`, every member of `Λ_t(l₀)` has `HasLargeGap A`. -/
theorem shiftFinset_hasLargeGap {l₀ : HCParam ε} {A t : ℕ} (hg : l₀.HasLargeGap (A + t)) :
    ∀ l ∈ shiftFinset l₀ t, l.HasLargeGap A := fun _ hl ↦
  shiftFinset_hasGap (h := gapThreshold 𝔰.BesselIndex A)
    ⟨hg.injective, hg.parity, fun i j hij ↦ by
      have := hg.gap i j hij
      simp only [gapThreshold] at this ⊢
      push_cast at this ⊢
      linarith⟩ hl

end New
