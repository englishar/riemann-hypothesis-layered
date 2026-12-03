module

import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Topology.Algebra.Ring.Compact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.NumberTheory.LocalField.PowerSubgroup.Open
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import Strip.Lib.Adelic.Adeles.IdeleModulus
public import Strip.Lib.ClassField.Cohomology.KummerCyclicClasses
public import Strip.Lib.ClassField.Places.DecompositionCompletion
import Strip.Lib.Adelic.Adeles.StrongApproximation
import Strip.Lib.ClassField.Local.InvariantMap
import Galois.Discharge.Lib.ClassField.LocalDuality.DualityInequality
import Strip.Lib.ClassField.Places.LocalFields
import Galois.Discharge.Lib.ClassField.Places.TameInertia
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
public import Galois.Glue.Lib.ClassField.Local.ArtinMap

/-! # `Strip.Lib.ClassField.Local.ArtinMap`: `Galois.Discharge` part

The `Galois.Discharge`-layer declarations of `Strip.Lib.ClassField.Local.ArtinMap`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.ClassField.Local.ArtinMap` for the overview. -/

@[expose] public section

noncomputable section

namespace New

open Filter WithZero Units Module LinearMap Subgroup Cohomology DFunLike QZChar
  IsProGalois Valued
open scoped Classical

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] {w : FinPlace K}

/-! ### Continuity of homomorphisms on `K_w^×` -/

section

variable [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
  {A : ClosurePlace} (h : IsPlaceOver A w)

namespace IsPlaceOver

include h
/-! ### The defining formula and norms -/

section Norm

variable {Γ' k : Type} [Group Γ'] [TopologicalSpace Γ'] [Field k] [EmbeddedNumberField k]
  [MulSemiringAction Γ' Ω] [IsProGalois Γ' k Ω] [Algebra k K]

/-- Norm compatibility of the local Artin maps (`New.IsNormCompatible`) at `A` over `w`, as in
`New.IsPlaceOver.isNormCompatible`; `j` is the identity of `Ω` unless given, and the two hypotheses
on `j` then default to the tactic proofs `by tauto` and `by simp`, which may fail. -/
lemma localArtin_localNorm (ψ : Γ →* Γ') (j : Ω →+* Ω := 1)
    (hψ : ∀ (g : Γ) (x : Ω), j (ψ g • x) = g • j x := by tauto)
    (hj : ∀ x : k, j (algebraMap k Ω x) = algebraMap K Ω (algebraMap k K x) := by simp) :
    IsNormCompatible (k := k) A w ψ j hψ :=
  h.isNormCompatible ψ j hψ hj

end Norm

/-! ### The image of the local Artin map -/

/-- Let `g⁻¹` stabilise `A` and act on residues as `x ↦ x ^ q`, where `q = w.q ^ n`. Then the class
of `g` is the local Artin symbol of an element of `K_wˣ` of order `n`.

This is one inclusion of the local reciprocity law's description of the image of the Artin map:
classes of Weil group elements are attained. It covers completions of number fields and one sign of
the Frobenius exponent. -/
lemma exists_localArtin_eq {q : ℕ} {g : Γ} (hg : IsFrob A q g⁻¹) (n : ℕ)
    (hq : q = w.q ^ n := by simp) :
    ∃ x : (LocField w)ˣ, v x.val = exp (-(n : ℤ)) ∧
      localArtin Γ A w x = (⟨g, inv_mem_iff.mp hg.left⟩ : decompGroup Γ A) :=
  h.exists_localArtin_eq_of_isFrob_pow (by rwa [← hq])

/-- The full local symbol determines the signed valuation: unramified characters
can take every finite-order value at Frobenius and distinguish every pair of integers. -/
lemma valuation_eq_of_localArtin_eq {x y : (LocField w)ˣ}
    (eq : localArtin Γ A w x = localArtin Γ A w y) : v x.val = v y.val := by
  obtain ⟨localGalois, q_eq, -⟩ := h.isLocalGalois_and_residueCard_eq_and_isUniformizer Γ
  obtain ⟨φ, hφ⟩ := localGalois.exists_isFrob
  have same : (v x.val).log - (v y.val).log = 0 := by
    apply QZ.eq_zero_of_forall_hom_eq_zero
    intro f
    let χ := unramifiedCharOfFrobValue hφ (f 1)
    obtain ⟨unramified, frob⟩ := unramifiedCharOfFrobValue_spec hφ (f 1)
    have read := h.abelianLift_localArtin_of_unramified χ unramified (q_eq ▸ hφ)
    have equal := (read x).symm.trans ((congrArg (abelianLift χ) eq).trans (read y))
    have e := Multiplicative.ofAdd.injective equal
    rw [show χ.val φ = f 1 from frob, ← map_zsmul, ← map_zsmul] at e
    simpa [zsmul_eq_mul] using sub_eq_zero.mpr e
  rw [← exp_log (v.ne_zero_iff.2 (Units.ne_zero x)), ← exp_log (v.ne_zero_iff.2 (Units.ne_zero y)),
    sub_eq_zero.mp same]

/-- If the local symbol of `x` is the class of `g` and `g⁻¹` acts by the `q ^ m` power map on
residues, then `x` has order `m`. -/
lemma valuation_eq_of_localArtin_frob_pow {x : (LocField w)ˣ} {g : decompGroup Γ A} {m : ℕ}
    (hg : IsFrob A (w.q ^ m) g.val⁻¹) (hx : localArtin Γ A w x = g) :
    v x.val = exp (-(m : ℤ)) := by
  obtain ⟨y, hy, art_y⟩ := h.exists_localArtin_eq_of_isFrob_pow hg
  exact (h.valuation_eq_of_localArtin_eq (hx.trans art_y.symm)).trans hy

/-- An element whose local Artin symbol is the class of an inertial element is a unit. -/
lemma valuation_eq_one_of_localArtin_inertia {x : (LocField w)ˣ} {g : decompGroup Γ A}
    (hg : g.val ∈ inertiaGroup Γ A) (hx : localArtin Γ A w x = g) : v x.val = 1 := by
  simpa using h.valuation_eq_of_localArtin_frob_pow (m := 0) (inv_mem hg) hx

/-! ### The tame symbol, the tame generator and tame inertia -/

end IsPlaceOver

end

/-- An element `γ` of the inertia group of `A` is a tame generator: for every `n` that is a unit at
`A` (prime to the residue characteristic) it multiplies an `n`-th root `y` of a uniformiser `π` of
`K` by a primitive `n`-th root of unity. -/
def IsTameGenerator [Algebra K Ω] {A : ClosurePlace} (γ : inertiaGroup Gal(Ω/K) A) : Prop :=
  ∀ n : ℕ, A.valuation n = 1 → ∃ (π : Kˣ) (y : Ω),
    IsUniformizer A π.val ∧ y ^ n = algebraMap K Ω π ∧ IsPrimitiveRoot (γ • y / y) n

namespace IsPlaceOver

open Valuation

variable {K : Type} [Field K] [NumberField K] {w : FinPlace K}
variable [Algebra K Ω] {A : ClosurePlace}
variable (h : IsPlaceOver A w)

include h

/-- For every `n` that is a unit at `A`, the tame generator multiplies some `n`-th root `y` of a
uniformiser `π` of `K` at `A` by a primitive `n`-th root of unity. -/
lemma exists_isPrimitiveRoot_tameGenerator_smul_div {n : ℕ} (hn : A.valuation n = 1) :
    ∃ (π : Kˣ) (y : Ω), IsUniformizer A π.val ∧ y ^ n = algebraMap K Ω π ∧
      IsPrimitiveRoot (h.tameGenerator • y / y) n :=
  h.exists_tameGenerator.choose_spec n hn

/-- The chosen element `New.IsPlaceOver.tameGenerator` is a tame generator of inertia at `A`. -/
lemma isTameGenerator_tameGenerator : IsTameGenerator h.tameGenerator :=
  fun _ hn ↦ h.exists_isPrimitiveRoot_tameGenerator_smul_div hn

/-- The structure of tame inertia at a place of a number field. Let `γ` be a tame generator at `A`,
and let `f` kill the elements of inertia near `1` and have `f g ^ n = 1` on inertia, with `n` prime
to `w`. For `s` in inertia, `f s` is a power of `f γ`, and conjugation by a `q`-Frobenius raises
`f s` to the power `q`. -/
lemma exists_eq_pow_and_apply_conj_eq_pow {γ : inertiaGroup Gal(Ω/K) A} (hγ : IsTameGenerator γ)
    {P : Type*} [Monoid P] (f : Gal(Ω/K) →* P)
    (hf : ∀ᶠ g : Gal(Ω/K) in nhds 1, g ∈ inertiaGroup Gal(Ω/K) A → f g = 1)
    {n : ℕ} (hn : A.valuation n = 1) (hP : ∀ g ∈ inertiaGroup Gal(Ω/K) A, f g ^ n = 1)
    (s : inertiaGroup Gal(Ω/K) A) :
    -- (a) `f s` is a power of `f γ`
    (∃ i : ℕ, f s = f γ ^ i) ∧
    -- (b) conjugation by a `q`-Frobenius raises `f s` to the power `q`
    ∀ (q : ℕ) (φ : Gal(Ω/K)), IsFrob A q φ → f (φ * s * φ⁻¹) = f s ^ q := by
  -- Apply the local theorem `IsLocalGalois.tame_inertia` to the decomposition group `D` and its
  -- fixed field, with the root `y ^ n = π` on which the tame generator is primitive.
  obtain ⟨π, y, hπ, hy, h_prim⟩ := hγ n hn
  let D := decompGroup Gal(Ω/K) A
  let f' : inertiaGroup D A →* P := (f.domRestrict D).domRestrict _
  let incl (g : inertiaGroup Gal(Ω/K) A) : inertiaGroup D A := ⟨⟨g, g.property.left⟩, g.property⟩
  have h_open : IsOpen (SetLike.coe f'.ker) := isOpen_of_mem_nhds _ <|
    mem_of_superset (continuous_subtypeVal.subtypeVal.tendsto 1 hf) fun g hg ↦ hg g.property
  obtain ⟨h_galois, -, h_unif⟩ := h.isLocalGalois_and_residueCard_eq_and_isUniformizer Gal(Ω/K)
  have h_local : ∀ s : inertiaGroup D A,
      (IsPrimitiveRoot (s • y / y) n → ∀ g : inertiaGroup D A, ∃ i : ℕ, f' g = f' s ^ i) ∧
      ∀ (q : ℕ) (φ : D), IsFrob A q φ →
        ∃ h_mem : φ * s * φ⁻¹ ∈ inertiaGroup D A, f' ⟨φ * s * φ⁻¹, h_mem⟩ = f' s ^ q :=
    (h_galois.tame_inertia (h_unif hπ) hn hy f' h_open fun g ↦ hP _ g.property).right
  exact ⟨(h_local (incl γ)).1 h_prim (incl s), fun q φ hφ ↦
    ((h_local (incl s)).2 q ⟨φ, hφ.left⟩ hφ).choose_spec⟩

/-- The structure of tame inertia for the chosen tame generator. Let `f` kill the elements of
inertia near `1` and have `f g ^ n = 1` on inertia, with `n` prime to `w`. For `s` in inertia,
`f s` is a power of the image of the tame generator, and conjugation by a `q`-Frobenius raises
`f s` to the power `q`. -/
lemma tame_inertia {P : Type*} [Monoid P] (f : Gal(Ω/K) →* P)
    (hf : ∀ᶠ g : Gal(Ω/K) in nhds 1, g ∈ inertiaGroup Gal(Ω/K) A → f g = 1)
    {n : ℕ} (hn : A.valuation n = 1) (hP : ∀ g ∈ inertiaGroup Gal(Ω/K) A, f g ^ n = 1)
    (s : inertiaGroup Gal(Ω/K) A) :
    -- (a) `f s` is a power of `f` at the tame generator
    (∃ i : ℕ, f s = f h.tameGenerator ^ i) ∧
    -- (b) conjugation by a `q`-Frobenius raises `f s` to the power `q`
    ∀ (q : ℕ) (φ : Gal(Ω/K)), IsFrob A q φ → f (φ * s * φ⁻¹) = f s ^ q :=
  h.exists_eq_pow_and_apply_conj_eq_pow h.isTameGenerator_tameGenerator f hf hn hP s

/-- For `A` over `w`: `u` in `K_wˣ` is a unit of the valuation ring whose local Artin symbol is the
tame generator and whose residue generates the units of the residue field. -/
structure IsTameUnit (u : (LocField w)ˣ) : Prop where
  /-- `u` lies in the unit group of the valuation ring. -/
  mem_unitGroup : u ∈ (LocInt w).unitGroup
  /-- The symbol of `u` is the class of the tame generator. -/
  localArtin_eq : localArtin Gal(Ω/K) A w u =
    (⟨h.tameGenerator, h.tameGenerator.property.left⟩ : decompGroup Gal(Ω/K) A)
  /-- Every unit of the residue field is a power of the residue of `u`. -/
  mem_zpowers_residue (z : (ResField w)ˣ) :
    z ∈ zpowers ((LocInt w).unitGroupToResidueFieldUnits ⟨u, mem_unitGroup⟩)

variable {h} in
/-- A tame unit has valuation one because it is a unit of the valuation ring. -/
lemma IsTameUnit.valuation_eq_one {u : (LocField w)ˣ} (hu : h.IsTameUnit u) :
    Valued.v u.val = 1 :=
  (mem_unitGroup_iff ..).mp hu.mem_unitGroup

/-- Let the valuation subring `A` of `Ω` lie over the finite place `w` of the number field `K`, with
`Ω / K` Galois. Then some unit `u` of `K_w` lies in the valuation ring, has local Artin symbol equal
to the tame generator at `A`, and has a residue that generates the multiplicative group of the
residue field (`New.IsPlaceOver.IsTameUnit`).

A consequence of local reciprocity (units correspond to inertia). Weaker than the tame symbol
formula (Serre, Local Fields, XIV), which determines the residue of such a unit; here it is only
shown to be a generator. -/
lemma exists_isTameUnit : ∃ u : (LocField w)ˣ, h.IsTameUnit u := by
  -- Take a unit `u` with symbol `γ = h.tameGenerator` and a root `y ^ (q - 1) = π`. By
  -- `valuation_sub_lt_one_iff_of_localArtin_eq`, `u ^ d ≡ 1` forces `(γ y / y) ^ d = 1`, so the
  -- residue of `u` has order at least `q - 1`.
  have hq : A.valuation (w.q - 1 : ℕ) = 1 := by
    simp [map_sub_eq_of_lt_right, h.valuation_q_lt_one]
  let γ : decompGroup Gal(Ω/K) A := ⟨h.tameGenerator, h.tameGenerator.property.left⟩
  obtain ⟨u, hu : v u.val = 1, hu_art : localArtin Gal(Ω/K) A w u = γ⟩ :=
    h.exists_localArtin_eq_of_mem_inertiaGroup h.tameGenerator.property
  obtain ⟨π, y, hπ, hy, h_prim : IsPrimitiveRoot (γ • y / y) (w.q - 1)⟩ :=
    h.exists_isPrimitiveRoot_tameGenerator_smul_div hq
  have hu_mem : u ∈ (LocInt w).unitGroup := (mem_unitGroup_iff ..).mpr hu
  let r : (ResField w)ˣ := (LocInt w).unitGroupToResidueFieldUnits ⟨u, hu_mem⟩
  let d : ℕ := orderOf r
  have u_cong : v ((u ^ d).val - algebraMap K (LocField w) 1) < 1 :=
    residue_eq_iff_valuation_sub_lt_one.mp (val_inj.mpr (pow_orderOf_eq_one r))
  have root_cong : A.valuation ((γ • y / y) ^ d - 1) < 1 := by
    rw [← inertia_pow_smul_div (s := γ) h.tameGenerator.property hq hy d,
      ← map_one (algebraMap K Ω)]
    exact (h.valuation_sub_lt_one_iff_of_localArtin_eq hπ (s := γ ^ d) (u := u ^ d)
      (by simp [hu]) (by simp [hu_art]) hy).mp u_cong
  -- Roots of unity of order dividing `q - 1` are distinct modulo the maximal ideal.
  have root_eq : (γ • y / y) ^ d = 1 := eq_of_val_sub_lt_one hq
    (by rw [pow_right_comm, h_prim.pow_eq_one, one_pow]) (one_pow _) root_cong
  have card_le : Nat.card (ResField w)ˣ ≤ Nat.card (zpowers r) := by
    rw [Nat.card_zpowers, Nat.card_units, card_ResField]
    exact Nat.le_of_dvd (orderOf_pos r) (h_prim.dvd_of_pow_eq_one d root_eq)
  exact ⟨u, hu_mem, hu_art, (eq_top_iff' _).mp (eq_top_of_le_card _ card_le)⟩

end IsPlaceOver

end New

end
