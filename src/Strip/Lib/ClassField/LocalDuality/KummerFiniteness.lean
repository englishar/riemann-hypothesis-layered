module

import Mathlib.Algebra.Order.Star.Rat
import Mathlib.GroupTheory.FiniteAbelian.Duality
import TauCeti.RingTheory.DiscreteValuationRing.Basic
public import Strip.Lib.ClassField.Cohomology.KummerCyclicClasses
public import Strip.Lib.ClassField.Cohomology.TateIndexFormula
import Strip.Lib.ClassField.Places.LocalFields
import Strip.Lib.ClassField.Places.ProfiniteGalois

/-!
# Index of l-th powers in a local field and finiteness of Kummer 1-cocycles

Let `L` be a local field with ring of integers `O`. `New.IsLocalGalois Γ L A` makes `Γ` the absolute
Galois group of `L`, acting on an algebraic closure `Ω` and stabilising its valuation ring `A`; then
`O = A ∩ L` is `New.valRingBelow L A`, a discrete valuation ring with finite residue field. Absolute
values `|x|` are the multiplicative valuation `A.valuation x`. This file counts the `l`-th power
classes in `Lˣ` and deduces the number of continuous 1-cocycles `Γ → Ωˣ` killed by `n`.

## Main definitions and results

* `New.cokerKerIndex_local_units`: `#(Lˣ / Lˣ ^ l) / #μ_l(L) = l · #(O / l)`.
* `New.IsLocalGalois.card_kummer_cocycles`: there are `n² · #(O / n)` continuous 1-cocycles
  `Γ → Ωˣ` killed by `n`; `New.IsLocalGalois.card_ker_natCast_Z1_unitsModule` and
  `New.IsLocalGalois.finite_ker_natCast_Z1_unitsModule` state the count and the finiteness apart.
* `New.IsLocalGalois.finite_Z1`: a finite discrete `Γ`-module has finitely many continuous
  1-cocycles.

Notions from other files:
* `New.cokerKerIndex`: `#coker / #ker` of a linear map, a rational number that is `0` if either
  group is infinite.
* `New.DiscreteModule`: a discrete `Γ`-module over `R`: an `R`-module with the discrete topology
  and a continuous `R`-linear action of the topological group `Γ`.
* `New.Z1 ρ`: the continuous 1-cocycles of the representation `ρ`; `New.unitsModule Γ` is `Ωˣ`,
  written additively, as a discrete `Γ`-module.

## Relation to the literature

Known; see `Galois.Discharge.Lib.ClassField.LocalDuality.CrystallineDuality` for sources.
-/

@[expose] public section

/-!
## The index of l-th powers in the multiplicative group

It rests on a form of Hensel's lemma for l-th roots, proved first in the algebraic closure and then
descended by Galois invariance.
-/

section LocalPowerIndex

open Ideal Quotient Nat Polynomial Valuation IsLocalRing Function.Exact Module LinearMap

/-- Let `A` be a valuation subring of an algebraically closed field `Ω`, with absolute value
`|x| = A.valuation x`. If `r ≠ 0` and `|a - 1| ≤ |l| r`, then `a` has an `l`-th root `z` with
`|z - 1| ≤ r`. -/
lemma New.exists_root_near_one {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (A : ValuationSubring Ω)
    {l : ℕ} {a : Ω} {r : A.ValueGroup} (hr : r ≠ 0) (ha : A.valuation (a - 1) ≤ A.valuation l * r) :
    ∃ z : Ω, a = z ^ l ∧ A.valuation (z - 1) ≤ r := by
  by_contra! far
  have ha_ne : a ≠ 1 := by simpa using far 1
  -- The logarithmic derivative of `a - X ^ l` at `1` is `-l / (a - 1) = ∑ z, 1 / (1 - z)`, the sum
  -- over the roots. If all roots are far from `1`, every term has valuation `< r⁻¹`.
  let P : Polynomial Ω := C a - X ^ l
  have log_deriv : P.derivative.eval 1 / P.eval 1 = (P.roots.map fun z : Ω ↦ 1 / (1 - z)).sum :=
    (IsAlgClosed.splits P).eval_derivative_div_eval_of_ne_zero (by simp [P, sub_eq_zero, ha_ne])
  have small : P.derivative.eval 1 / P.eval 1 ∈ A.valuation.ltAddSubgroup (Units.mk0 r hr)⁻¹ := by
    rw [log_deriv]
    -- Each root `z` of `P` is far from `1`, so `|1 / (1 - z)| < r⁻¹`.
    refine AddSubgroup.multiset_sum_mem _ _ fun t ht ↦ ?_
    obtain ⟨z, hz_root, rfl⟩ := Multiset.mem_map.mp ht
    have h_far : r < A.valuation (z - 1) :=
      far z (by simpa [P, sub_eq_zero] using (mem_roots'.mp hz_root).2)
    simp [inv_strictAnti₀, map_sub_swap, pos_iff_ne_zero, h_far, hr]
  -- As `P' 1 / P 1 = -l / (a - 1)`, this says `|l| r < |a - 1|`.
  have h_lt : A.valuation (l : Ω) * r < A.valuation (a - 1) := by
    simpa [P, derivative_pow, field, ha_ne, lt_div_iff₀ (pos_iff_ne_zero.mpr hr), pos_iff,
      sub_eq_zero] using small
  exact ha.not_gt h_lt

/-- Hensel's lemma for `l`-th roots in a local field `L` with absolute Galois group `Γ`
(`New.IsLocalGalois Γ L A`), where `|x| = A.valuation x`: if `0 < r < |l|` and `|a - 1| ≤ |l| r`,
then `a = x ^ l` for some `x` in `L` with `|x - 1| ≤ r`. -/
lemma New.exists_local_root_near_one (Γ : Type*) {L Ω : Type} [Group Γ] [TopologicalSpace Γ]
    [Field L] [Field Ω] [Algebra L Ω] [MulSemiringAction Γ Ω] (A : ValuationSubring Ω)
    [hLocal : IsLocalGalois Γ L A] {l : ℕ} {a : L} {r : A.ValueGroup} (hr : r ≠ 0)
    (hr_lt : r < A.valuation l) (ha : A.valuation (algebraMap L Ω a - 1) ≤ A.valuation l * r) :
    ∃ x : L, a = x ^ l ∧ A.valuation (algebraMap L Ω x - 1) ≤ r := by
  have h_alg_closed : IsAlgClosed Ω := hLocal.toIsAlgClosed
  obtain ⟨z, hz_pow, hz⟩ := exists_root_near_one A hr ha
  have val_z : A.valuation z = 1 := by
    simpa using map_eq_of_sub_lt _ ((hz.trans_lt hr_lt).trans_le (by simp))
  -- Both roots are within `r` of `1`, so their difference has valuation less than `|l|`.
  have h_fixed : ∀ g : Γ, g • z = z := by
    intro g
    have h_smul : A.valuation (g • (z - 1)) ≤ r :=
      (decompGroup.val_smul (hLocal.mem_decompGroup g) _).trans_le hz
    have h_close : A.valuation (g • z - z) < A.valuation l := by
      simpa [smul_sub] using (map_sub_le _ h_smul hz).trans_lt hr_lt
    have h_pow : (g • z) ^ l = z ^ l := by rw [← smul_pow']; simp [← hz_pow]
    exact eq_of_pow_eq_of_val_sub_lt h_pow (by simp [val_z]) h_close
  obtain ⟨x, rfl⟩ : ∃ a : L, algebraMap L Ω a = z := hLocal.isInvariant.isInvariant z h_fixed
  exact ⟨x, (algebraMap L Ω).injective (by simp [hz_pow]), hz⟩

variable {Γ L Ω : Type} [Group Γ] [TopologicalSpace Γ] [Field L] [Field Ω] [Algebra L Ω]
  [MulSemiringAction Γ Ω] {A : ValuationSubring Ω}

/-- In a local field `L` with absolute Galois group `Γ` (`New.IsLocalGalois Γ L A`), the quotient of
the integers `O = New.valRingBelow L A` by a nonzero principal ideal is finite. -/
lemma New.IsLocalGalois.finite_quotient_span_singleton (hLocal : IsLocalGalois Γ L A)
    {x : valRingBelow L A} (hx : x ≠ 0) :
    Finite (valRingBelow L A ⧸ span {x}) := by
  have h_dvr : IsDiscreteValuationRing (valRingBelow L A) := hLocal.isDiscreteValuationRing
  have h_residue : Finite (ResidueField (valRingBelow L A)) := hLocal.finite_residue
  exact Ring.HasFiniteQuotients.finiteQuotient (span_singleton_eq_bot.ne.mpr hx)

/-- Let `A` be a valuation subring of `Ω` and `L → Ω` a field embedding. An `l`-th root of unity
`u` in `L` with `|u - 1| < |l|` (for the valuation of `A`) is `1`. -/
lemma New.eq_one_of_pow_eq_one_of_valuation_sub_lt {l : ℕ} {u : L} (h_pow : u ^ l = 1)
    (h_close : A.valuation (algebraMap L Ω u - 1) < A.valuation l) : u = 1 := by
  simpa using eq_of_pow_eq_of_val_sub_lt (x := algebraMap L Ω u)
    (by rw [← map_pow, h_pow, map_one, one_pow]) (by simp) h_close

/-- The order at the maximal ideal as an additive map. Let `L` be a local field
(`New.IsLocalGalois Γ L A`) with absolute value `|x| = A.valuation x`, `π` a uniformiser and `Y` an
additive group isomorphic to `Lˣ` (by `y`). Then some surjective `f : Y → ℤ` has
`|y a| = |π| ^ n` exactly when `f a = n`. -/
lemma New.IsLocalGalois.exists_surjective_ord (hLocal : IsLocalGalois Γ L A) {π : Lˣ}
    (hπ : IsUniformizer A π.val) {Y : Type*} [AddGroup Y]
    (y : Y ≃+ Additive Lˣ) :
    ∃ f : Y →+ ℤ, Function.Surjective f ∧ ∀ (a : Y) (n : ℤ),
      A.valuation.comap (algebraMap L Ω) (y a).toMul = A.valuation.comap (algebraMap L Ω) π ^ n ↔
        f a = n := by
  set w : Valuation L A.ValueGroup := A.valuation.comap (algebraMap L Ω)
  have h_ord_exists : ∀ a : Y, ∃ n : ℤ, w (y a).toMul = w π ^ n :=
    fun a ↦ hπ.exists_valuationVia_eq_zpow hLocal _ (y a).toMul.ne_zero
  choose ord h_ord using h_ord_exists
  have hπ_pos : 0 < w π := by simp [w, pos_iff]
  have ord_eq {a : Y} {n : ℤ} (h_val : w (y a).toMul = w π ^ n) : ord a = n :=
    zpow_right_injective₀ hπ_pos hπ.valuationVia_lt_one.ne ((h_ord a).symm.trans h_val)
  have ord_add (a b : Y) : ord (a + b) = ord a + ord b :=
    ord_eq <| by
      rw [zpow_add₀ hπ_pos.ne', ← h_ord, ← h_ord]
      simp [w]
  refine ⟨AddMonoidHom.mk' ord ord_add, fun n ↦ ?_, fun a n ↦ ⟨ord_eq, ?_⟩⟩
  · -- `f` is onto: `n` is the order of `π ^ n`.
    exact ⟨y.symm (n • .ofMul π), ord_eq (by simp)⟩
  · rintro rfl
    exact h_ord a

/-- In a field `L` over a characteristic-zero field `Ω` with valuation
`w = A.valuation.comap (algebraMap L Ω)`, `x / (l * π) ∈ valRingBelow L A` iff `w x ≤ w (l * π)`. -/
private lemma New.div_mul_mem_valRingBelow_iff [CharZero Ω] (l : ℕ) [NeZero l] (π : Lˣ)
    {x : L} :
    x / (l * π) ∈ valRingBelow L A ↔
      (A.valuation.comap (algebraMap L Ω)) x ≤
        (A.valuation.comap (algebraMap L Ω)) (l * π) := by
  simp [div_le_one₀, pos_iff, NeZero.ne]

/-- The principal unit subgroup `1 + l π O` inside the unit group `f.ker` (where `f : Y →ₗ[ℤ] ℤ`
is the valuation order map on `Y ≃+ Additive Lˣ`). -/
private noncomputable def New.localUnitSubgroup (hLocal : IsLocalGalois Γ L A) (π : Lˣ) (l : ℕ)
    [NeZero l]
    {Y : Type} [AddCommGroup Y] (y : Y ≃+ Additive Lˣ) {f : Y →ₗ[ℤ] ℤ}
    (h_val : ∀ a : f.ker, (A.valuation.comap (algebraMap L Ω)) (y a).toMul = 1) :
    Submodule ℤ f.ker := by
  have h_fields := hLocal
  obtain ⟨⟩ := h_fields
  have : CharZero L := (algebraMap L Ω).charZero
  set w : Valuation L A.ValueGroup := A.valuation.comap (algebraMap L Ω)
  have div_mem {x : L} : x / (l * π) ∈ valRingBelow L A ↔ w x ≤ w (l * π) :=
    div_mul_mem_valRingBelow_iff (A := A) l π
  exact (AddSubgroup.ofSub {a : f.ker | ((y a).toMul.val - 1) / (l * π) ∈ valRingBelow L A}
    ⟨0, by simp⟩ fun a ha b hb ↦ by
      -- As `|b| = 1`, `a / b - 1` has the absolute value of `(a - 1) - (b - 1)`.
      have hb1 : w (y b).toMul = 1 := h_val b
      simpa [hb1, div_mem, ← division_def, ← sub_div, div_sub_one] using
        sub_mem ha.out hb.out).toIntSubmodule

section LocalUnitSubgroup

variable (hLocal : New.IsLocalGalois Γ L A) {π : Lˣ} (hπ : New.IsUniformizer A (π : L)) (l : ℕ)
  [NeZero l] {Y : Type} [AddCommGroup Y] (y : Y ≃+ Additive Lˣ) {f : Y →ₗ[ℤ] ℤ}

include hπ

/-- Reduction modulo `l π` embeds the unit quotient `Oˣ / (1 + l π O)` into the finite ring
`O / l π`, so `1 + l π O` has finite index in `f.ker`. -/
private lemma New.finite_quotient_localUnitSubgroup
    (h_val : ∀ a : f.ker, (A.valuation.comap (algebraMap L Ω)) (y a).toMul = 1) :
    Finite (f.ker ⧸ localUnitSubgroup hLocal π l y h_val) := by
  have h_fields := hLocal
  obtain ⟨⟩ := h_fields
  have h_char : CharZero L := (algebraMap L Ω).charZero
  set w : Valuation L A.ValueGroup := A.valuation.comap (algebraMap L Ω)
  have div_mem {x : L} : x / (l * π) ∈ valRingBelow L A ↔ w x ≤ w (l * π) :=
    div_mul_mem_valRingBelow_iff (A := A) l π
  let V := localUnitSubgroup hLocal π l y h_val
  refine (hLocal.finite_quotient_span_singleton (x := l * ⟨π, hπ.valuationVia_lt_one.le⟩)
    (by simpa [Subtype.ext_iff] using NeZero.ne l)).of_injective
    (fun a ↦ mk _ ⟨(y a.out).toMul, (h_val a.out).le⟩) fun a b hab ↦ ?_
  -- Equal residues mod `l π` of representatives put their quotient in `V`.
  have h_quot : w (((y (a.out - b.out : f.ker)).toMul : L) - 1) ≤ w (l * π) := by
    simpa [mk_span_eq_iff_dvd_sub, dvd_iff_valuationVia_le, h_val, w, div_sub_one,
      valuationVia] using hab
  exact out_equiv_out.mp (V.quotientRel_def.mpr (div_mem.mpr h_quot))

/-- On `V = 1 + l π O`, multiplication by `l` is injective (no nontrivial `l`-th roots of unity
lie closer to `1` than `|l|`), and `a ↦ (a - 1) / (l π)` induces a surjection `V → O / l` whose
kernel is `l V` by Hensel's lemma. -/
private lemma New.exists_exact_localUnitSubgroup_quotient
    (h_ker : ∀ a : Y, (A.valuation.comap (algebraMap L Ω)) (y a).toMul = 1 ↔ f a = 0)
    (h_val : ∀ a : f.ker, (A.valuation.comap (algebraMap L Ω)) (y a).toMul = 1) :
    let V := localUnitSubgroup hLocal π l y h_val
    LinearMap.ker (l : End ℤ V) = ⊥ ∧
    ∃ red : V →ₗ[ℤ] valRingBelow L A ⧸ span {(l : valRingBelow L A)},
      Function.Surjective red ∧ Function.Exact (l : End ℤ V) red := by
  have h_fields := hLocal
  obtain ⟨⟩ := h_fields
  have h_char : CharZero L := (algebraMap L Ω).charZero
  set w : Valuation L A.ValueGroup := A.valuation.comap (algebraMap L Ω)
  have lπ_lt : w (l * π) < A.valuation l := by simp [w, hπ.valuationVia_lt_one, pos_iff, NeZero.ne]
  have div_mem {x : L} : x / (l * π) ∈ valRingBelow L A ↔ w x ≤ w (l * π) :=
    div_mul_mem_valRingBelow_iff (A := A) l π
  let V := localUnitSubgroup hLocal π l y h_val
  -- The element `1 + x` of `V`, for `x ∈ l π O`.
  let oneAdd (x : L) (hx : w x ≤ w (l * π)) : V :=
    have h_val1 : w (1 + x) = 1 := w.map_one_add_of_lt ((hx.trans_lt lπ_lt).trans_le (by simp))
    have h_ne : 1 + x ≠ 0 := fun h_zero ↦ by simp [h_zero] at h_val1
    have h_f : f (y.symm (.ofMul (.mk0 (1 + x) h_ne))) = 0 :=
      (h_ker _).mp (by simpa [w] using h_val1)
    ⟨⟨y.symm (.ofMul (.mk0 (1 + x) h_ne)), h_f⟩, div_mem.mpr (by simp_all)⟩
  -- An `l`-th root of unity closer to `1` than `|l|` is `1`.
  have ker_pow : LinearMap.ker (l : End ℤ V) = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun a ha ↦ ?_
    have h_pow : (y a).toMul.val ^ l = 1 := by
      simpa using congrArg (fun v : V ↦ ((y v).toMul : L)) ha
    have h_close : A.valuation (algebraMap L Ω (y a).toMul - 1) < A.valuation l := by
      simpa [w] using (div_mem.mp a.property).trans_lt lπ_lt
    simpa using eq_one_of_pow_eq_one_of_valuation_sub_lt h_pow h_close
  -- `red a` is the class of `(a - 1) / (l π)` in `O / l`; it is additive by `h_defect`.
  have h_defect (s t : L) : (s * t - 1) / (l * π) - ((s - 1) / (l * π) + (t - 1) / (l * π)) =
      l * ((s - 1) / (l * π) * ((t - 1) / (l * π)) * π) := by field
  let red : V →ₗ[ℤ] valRingBelow L A ⧸ span {(l : valRingBelow L A)} :=
    (AddMonoidHom.mk' (fun a : V ↦ mk (span {(l : valRingBelow L A)}) ⟨_, a.property⟩) fun a b ↦ by
      refine mk_span_eq_iff_dvd_sub.mpr
        ⟨⟨_, a.property⟩ * ⟨_, b.property⟩ * ⟨π, hπ.valuationVia_lt_one.le⟩, Subtype.ext ?_⟩
      simpa using h_defect _ _).toIntLinearMap
  have red_surj : Function.Surjective red := by
    refine Quot.ind fun x ↦ ?_
    -- `x` is the image of `1 + x l π`.
    have h_le : w ((x : L) * (l * π)) ≤ w (l * π) := div_mem.mp (by simp [NeZero.ne])
    refine ⟨oneAdd ((x : L) * (l * π)) h_le, congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_)⟩
    simp [oneAdd, NeZero.ne]
  have red_exact : Function.Exact (l : End ℤ V) red := by
    refine .of_comp_of_mem_range ?_ fun a ha ↦ ?_
    · ext
      simpa using mul_eq_zero_of_left (mk_singleton_self _) _
    · -- If `l ∣ (a - 1) / (l π)`, Hensel's lemma gives an `l`-th root of `a` in `V`.
      -- `ha`: `l` divides `(a - 1) / (l π)` in `O`, that is, `|(a - 1) / (l π)| ≤ |l|`.
      have h_near :
          A.valuation (algebraMap L Ω (y a).toMul.val - 1) ≤ A.valuation l * w (l * π) := by
        simpa [w, div_le_iff₀, NeZero.ne, valuationVia, pos_iff] using
          dvd_iff_valuationVia_le.mp ((eq_zero_iff_dvd (l : valRingBelow L A) _).mp ha)
      obtain ⟨x, hx_pow, hx⟩ :=
        exists_local_root_near_one Γ A (by simp [NeZero.ne]) lπ_lt h_near
      refine ⟨oneAdd (x - 1) (by simpa [w] using hx), Subtype.ext (Subtype.ext (y.injective ?_))⟩
      ext
      simp [oneAdd, hx_pow]
  exact ⟨ker_pow, red, red_surj, red_exact⟩

end LocalUnitSubgroup

/-- The index of `l`-th powers in a field `L`, where `Γ = Gal(Ω/L)` with `Ω` algebraically closed of
characteristic 0 and `O = New.valRingBelow L A` a discrete valuation ring with finite residue field
(`New.IsLocalGalois Γ L A`). Let `l ≠ 0` and let `Y` be an additive group isomorphic to `Lˣ` (by
`y`). For multiplication by `l` on `Y`, the index `#(Y / l Y) / #Y[l]` (a) is not `0`, that is, both
groups are finite; (b) equals `l · #(O / l O)`. -/
lemma New.cokerKerIndex_local_units (hLocal : IsLocalGalois Γ L A) (l : ℕ) [NeZero l]
    {Y : Type} [AddCommGroup Y]
    (y : Y ≃+ Additive Lˣ) :
    -- (a) both groups are finite
    cokerKerIndex (l : End ℤ Y) ≠ 0 ∧
    -- (b) the value of the index
    cokerKerIndex (l : End ℤ Y) =
      l * Nat.card (valRingBelow L A ⧸ span {(l : valRingBelow L A)}) := by
  -- The index is multiplicative in `1 → Oˣ → Lˣ → ℤ → 0`, it is `l` on `ℤ`, and `Oˣ` may be
  -- replaced by the subgroup `V = 1 + l π O` of finite index. On `V` the `l`-th power map is
  -- injective, and `a ↦ (a - 1) / (l π)` identifies its cokernel with `O / l`.
  obtain ⟨π, hπ⟩ := hLocal.exists_isUniformizer
  have h_fields := hLocal
  obtain ⟨⟩ := h_fields
  have : CharZero L := (algebraMap L Ω).charZero
  have h_finite_l : Finite (valRingBelow L A ⧸ span {(l : valRingBelow L A)}) :=
    hLocal.finite_quotient_span_singleton (by simpa using NeZero.ne l)
  -- The order `f : Y → ℤ`, whose kernel is the unit group.
  obtain ⟨f₀, f_surj, h_ord⟩ := hLocal.exists_surjective_ord hπ y
  let f := f₀.toIntLinearMap
  have h_ker (a : Y) : (A.valuation.comap (algebraMap L Ω)) (y a).toMul = 1 ↔ f a = 0 := by
    simpa [f] using h_ord a 0
  have val_ker (a : f.ker) : (A.valuation.comap (algebraMap L Ω)) (y a).toMul = 1 :=
    (h_ker a).mpr a.property
  let V := localUnitSubgroup hLocal π l y val_ker
  have h_finite_index : Finite (f.ker ⧸ V) :=
    finite_quotient_localUnitSubgroup hLocal hπ l y val_ker
  obtain ⟨ker_pow, red, red_surj, red_exact⟩ :=
    exists_exact_localUnitSubgroup_quotient hLocal hπ l y h_ker val_ker
  -- Pass from `f.ker` to `V` (the inclusion has finite kernel and cokernel), and read off the
  -- kernel and the cokernel on `V`.
  have idx_units :
      cokerKerIndex (l : End ℤ f.ker) =
        Nat.card (valRingBelow L A ⧸ span {(l : valRingBelow L A)}) := by
    rw [← cokerKerIndex_natCast_eq_of_ne_zero V.subtype (by simp [ne_of_gt, cokerKerIndex]),
      cokerKerIndex, ker_pow, card_congr (red_exact.linearEquivOfSurjective red_surj).toEquiv]
    simp
  -- Split off `ℤ`, where the index is `l`.
  rw [cokerKerIndex_mul_of_exact _ f (by simp) f.exact_subtype_ker_map f_surj
      (by simp [idx_units, ne_of_gt]),
    idx_units, cokerKerIndex_eq_pow_finrank.right]
  simp [mul_comm, NeZero.ne]

end LocalPowerIndex
