module

import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import TauCeti.Topology.Algebra.Valued.ResidueField
public import Galois.Interface.Lib.PadicHodge.PeriodRings.CrystallineRings
public import Strip.Lib.ClassField.Places.DecompositionCompletion
import Strip.Lib.ClassField.Cohomology.KummerCyclicClasses
import Strip.Lib.ClassField.Places.LocalFields
public import Strip.Lib.ClassField.Places.TameInertia

/-! # `Galois.Proof.Lib.ClassField.Places.TameInertia`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Galois.Proof.Lib.ClassField.Places.TameInertia`, split out of it in the layered
refactor (stage 3). See `Galois.Proof.Lib.ClassField.Places.TameInertia` for the overview. -/

@[expose] public section

namespace New

open Polynomial IsSepClosed MulAction Subgroup Cohomology Set QuotientGroup Finset

variable {Γ k Ω : Type*} [Group Γ] [Field k] [Field Ω] [Algebra k Ω] [MulSemiringAction Γ Ω]
  {A : ValuationSubring Ω} {π : kˣ} (hπ : IsUniformizer A π.val) {s : Γ} (hs : s ∈ inertiaGroup Γ A)
  {n : ℕ} (hn : A.valuation n = 1) {y : Ω} (hy : y ^ n = algebraMap k Ω π)

namespace Cohomology

/-! ### Inertia and roots of order prime to the residue characteristic -/

/-- Let `s` lie in the inertia group of `A` and let `n` be a unit of `A`. If `w ^ n = u` is a unit
of `A` fixed by `s`, then `s` fixes `w`. -/
lemma inertia_fixes_root_of_unit (hs : s ∈ inertiaGroup Γ A) {n : ℕ} (hn : A.valuation n = 1)
    {w u : Ω} (hw : w ^ n = u) (hu : A.valuation u = 1) (h_fix : s • u = u) :
    s • w = w := by
  subst hw
  have w_unit : A.valuation w = 1 := by simpa [show n ≠ 0 by aesop] using hu
  have h_pow : (s • w) ^ n = w ^ n := by simpa only [smul_pow'] using h_fix
  obtain ⟨-, h_cong⟩ := hs
  exact eq_of_pow_eq_of_val_sub_lt h_pow hu (by simpa [hn] using h_cong w w_unit.le)

include hs hn hy

/-- Let `n` be a unit of `A`, that is, prime to the residue characteristic, and `y ^ n = π`
(the section hypotheses `hn`, `hy`). An element `s` of inertia (`hs`) multiplies all `n`-th roots
of `π` by the same `s • y / y`. -/
lemma smul_root_eq_ratio_mul {b : Ω} (hb : b ^ n = algebraMap k Ω π) : s • b = s • y / y * b := by
  -- `y / b` is an `n`-th root of unity, so inertia fixes it.
  have root : (y / b) ^ n = 1 := by simp [div_pow, hy, hb]
  have fixed : s • y / s • b = y / b := by
    simpa [smul_div₀'] using inertia_fixes_root_of_unit hs hn root (by simp) (by simp)
  grind [smul_ne_zero_iff_ne, ne_zero_of_tame_root hn hy, ne_zero_of_tame_root hn hb]

end Cohomology

include hπ

variable [TopologicalSpace Γ] [G : IsLocalGalois Γ k A]

/-! ### Transitivity of inertia on roots of a uniformiser -/

/-- For `y ≠ 0` whose orbit under inertia has `m` elements (the index of its stabiliser), the
valuation of `y ^ m` is an integral power of that of the uniformiser `π` (the section hypothesis
`hπ : IsUniformizer A π`). -/
lemma IsLocalGalois.exists_valuation_pow_inertia_index (hy_ne : y ≠ 0) :
    ∃ d : ℤ, A y ^ (stabilizer (inertiaGroup Γ A) y).index = valuationVia k A π ^ d := by
  -- The left side is the valuation of an element `c` of the fixed field of inertia
  -- (`exists_val_eq_pow_index`), and such an element has an integral order `d`.
  have h_decomp (g : inertiaGroup Γ A) : (g : Γ) ∈ decompGroup Γ A := g.property.left
  obtain ⟨⟨c, hc_fix⟩, hc : A c = A y ^ (stabilizer (inertiaGroup Γ A) y).index⟩ :=
    exists_val_eq_pow_index h_decomp y
  -- If `c = 0`, then `A y ^ index ≤ A 0 = 0`, so `A y = 0`, against `y ≠ 0`.
  have hc_ne : c ≠ 0 := by rintro rfl; simpa [hy_ne] using hc.ge
  obtain ⟨d, hd⟩ : ∃ d : ℤ, ordRat k A (.ofMul (.mk0 c hc_ne)) = d :=
    G.exists_ordRat_eq_intCast fun g hg ↦ DiscreteUnits.ext (hc_fix ⟨g, hg⟩)
  have h_val : A c = valuationVia k A π ^ d :=
    (hπ.valuation_eq_zpow_iff_ordRat_eq G (x := .ofMul (.mk0 c hc_ne)) d).mpr hd
  exact ⟨d, hc.symm.trans h_val⟩

/-- Eisenstein's criterion over the fixed field of inertia: if `x ^ n` has the valuation of the
uniformiser `π` (the section hypothesis `hπ`) and the inertia orbit of `x` lies in a set `T` of at
most `n` elements, then every `y` in `T` is `g • x` for some `g` in inertia. -/
lemma Cohomology.exists_inertia_smul_eq_of_orbit_subset {x y : Ω} {T : Finset Ω} {n : ℕ}
    (hT_card : #T ≤ n) (hx : valuationVia k A π = A x ^ n)
    (h_orbit : ∀ g : inertiaGroup Γ A, g.val • x ∈ T) (hy : y ∈ T) :
    ∃ g ∈ inertiaGroup Γ A, g • x = y := by
  -- `A x ^ n` is the valuation of `π`, which is below `1`; so `x ≠ 0` and `A x ≠ 1`.
  have val_lt : valuationVia k A π < 1 := hπ.valuationVia_lt_one
  -- (`n = 0` is impossible: then `π` would have valuation `1`.)
  have ⟨x_ne, val_ne⟩ : x ≠ 0 ∧ A.valuation x ≠ 1 := by
    cases n with
    | zero => aesop
    | succ n => aesop
  have orbit_sub : orbit (inertiaGroup Γ A) x ⊆ T := forall_mem_range.mpr h_orbit
  -- `A.valuation x ^ #orbit` is a power of `A.valuation π = A.valuation x ^ n`, so `n` divides the
  -- orbit size.
  have dvd : n ∣ (orbit (inertiaGroup Γ A) x).ncard := by
    obtain ⟨d, hd⟩ := G.exists_valuation_pow_inertia_index hπ x_ne
    -- `A x ^ index = A x ^ (n * d)`; as `A x` is neither `0` nor `1`, `index = n * d`.
    have h_index : ((orbit (inertiaGroup Γ A) x).ncard : ℤ) = n * d := by
      rw [← index_stabilizer]
      refine zpow_right_injective₀ (pos_iff_ne_zero.2 (by simpa using x_ne)) val_ne ?_
      simp only [zpow_natCast, hd, hx, zpow_mul]
    exact Int.ofNat_dvd.1 ⟨d, h_index⟩
  have card_le : (T : Set Ω).ncard ≤ (orbit (inertiaGroup Γ A) x).ncard :=
    mod_cast hT_card.trans <|
      n.le_of_dvd ((nonempty_orbit x).ncard_pos (T.finite_toSet.subset orbit_sub)) dvd
  have orbit_eq : orbit (inertiaGroup Γ A) x = T := eq_of_subset_of_ncard_le orbit_sub card_le
  obtain ⟨g, hg⟩ : ∃ g : inertiaGroup Γ A, g • x = y := orbit_eq.ge hy
  exact ⟨g, g.property, hg⟩

/-- Let `Γ` be the Galois group of `Ω / k`, where `Ω` is algebraically closed of characteristic 0,
`Γ` stabilises the valuation subring `A`, and `A ∩ k` is a discrete valuation ring with finite
residue field (`IsLocalGalois`), and let `π` be a uniformiser of `k` for `A`. For `n > 0`, if
`x ^ n = π` and `y ^ n = x ^ n`, then some element `g` of the inertia group of `A` satisfies
`g • x = y`, so inertia acts transitively on the `n`-th roots of `π`.

This is the surjectivity in the structure theorem for tame inertia, at each finite level `n > 0`, in
characteristic 0. -/
lemma IsLocalGalois.exists_inertia_smul_eq_of_pow_eq {x y : Ω} {n : ℕ} (hn_pos : 0 < n)
    (hx : x ^ n = algebraMap k Ω π) (hy : y ^ n = x ^ n) :
    ∃ g ∈ inertiaGroup Γ A, g • x = y := by
  classical
  -- The orbit of `x` lies in the set of the at most `n` roots of `X ^ n - x ^ n`.
  let R := (nthRoots n (x ^ n)).toFinset
  have card_le : #R ≤ n := (Multiset.toFinset_card_le _).trans (card_nthRoots n (x ^ n))
  have h_val : valuationVia k A π = A x ^ n := by simp [valuationVia, ← hx]
  have h_orbit (g : inertiaGroup Γ A) : (g : Γ) • x ∈ R := by simp [R, hn_pos, hx, ← smul_pow']
  exact exists_inertia_smul_eq_of_orbit_subset hπ card_le h_val h_orbit (by simp [R, hn_pos, hy])

end New
