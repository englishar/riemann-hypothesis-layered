module

import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.NumberTheory.NumberField.Global.Places.PowerClasses
public import Strip.Lib.ClassField.Cohomology.TateIndexFormula
public import Strip.Lib.ClassField.Local.ArtinMap
import Strip.Lib.Adelic.Hecke.ClassSums
import Strip.Lib.ClassField.Global.AlbertBrauerHasseNoether
import Strip.Lib.ClassField.Global.ArtinMap
import Strip.Lib.ClassField.Global.ArtinReciprocity
import Strip.Lib.ClassField.Global.NormTheorems
import Strip.Lib.ClassField.Places.LocalFields
import Galois.Discharge.Lib.ClassField.Places.TameInertia
import Strip.Lib.General.Groups.IndexOfProduct
import Galois.Discharge.Lib.General.NumberTheory.SUnitsAndClassNumber
import TauCeti.RingTheory.DedekindDomain.SInteger.Power
public import Galois.Glue.Lib.ClassField.Global.ExistenceTheorem
public import Galois.Discharge.Lib.ClassField.Places.DecompositionCompletion
public import Galois.Discharge.Lib.ClassField.Places.Ideles

/-! # `Galois.Glue.Lib.ClassField.Global.ExistenceTheorem`: `Galois.Discharge` part

The `Galois.Discharge`-layer declarations of `Galois.Glue.Lib.ClassField.Global.ExistenceTheorem`, split out of it in the layered
refactor (stage 3). See `Galois.Glue.Lib.ClassField.Global.ExistenceTheorem` for the overview. -/

@[expose] public section

namespace New

open NumberField QuotientGroup Subgroup Set QZChar Cohomology Function QZ DiscreteUnits NeZero
  Module Nat Pi Fact TauCeti.GlobalNumberFields

attribute [local instance low] Fintype.ofFinite

section

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] (n : ℕ) [NeZero n]
  (S : Set (FinPlace K))
  {L M : Type*} [Field L] [NumberField L] [Algebra K L] [Field M] [NumberField M]

/-- The norm maps of finite adeles compose along a tower `K ⊆ L ⊆ M`: the norm from `M` to `L`
followed by the norm from `L` to `K` is the norm from `M` to `K`. -/
@[simp]
lemma adeleNorm_adeleNorm [Algebra K M] [Algebra L M] [IsScalarTower K L M] :
    ∀ y : 𝔸f M, adeleNorm K L (adeleNorm L M y) = adeleNorm K M y := by
  -- Both sides are continuous and agree on the dense image of `M`, by the tower law for norms.
  exact denseRange_algebraMap_finAdele.eq fun x ↦ by simp [Algebra.norm_norm]

variable {n} [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]

/-! ### Characters with prescribed local behaviour -/

/-- Let `χ` be killed by `n` and unramified at the finite place `v`, and let `x / r ^ n` be a unit
at `placeOver v` for some `r ∈ Ωˣ` fixed by inertia there. Then the local symbol of `x ∈ Kˣ` at `v`
is trivial, as `ord_v x` is a multiple of `n`. -/
private lemma abelianLift_artinAt_principalIdele_eq_one {n : ℕ} {χ : QZChar Γ}
    (hχ_tors : n • χ = 0) {x : Kˣ} {v : FinPlace K} {r : DiscreteUnits Ω}
    (h_unit : placeOver v ((ofBase Γ Ω (Additive.ofMul x)).val - n • r).toMul.val = 1)
    (hr_fixed : ∀ g ∈ inertiaGroup Γ (placeOver v), unitsRep g r = r)
    (h_unram : inertiaGroup Γ (placeOver v) ≤ ker χ) :
    abelianLift χ (artinAt Γ v (ideleAt v (principalIdele x))) = 1 := by
  have h_nχ (g : Γ) : n • χ.val g = 0 := by
    simpa using congr_arg (fun ψ : QZChar Γ ↦ ψ.val g) hχ_tors
  -- `r` has an integer order `k`, so `ord_v x = n * k`, and `n • χ = 0`.
  have hP : IsPlaceOver (placeOver v) v := v.isPlaceOver_placeOver
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ordRat K (placeOver v) r = k :=
    hP.exists_ordRat_eq_intCast hr_fixed
  obtain ⟨F, hF⟩ : ∃ F : Γ, IsFrob (placeOver v) v.q F := hP.exists_isFrob Γ
  have h_ord : -(v.valuation K x).log = n * k := by
    have h_ord_zero :
        ordRat K (placeOver v) ((ofBase Γ Ω (Additive.ofMul x)).val - n • r) = 0 :=
      hP.ordRat_eq_zero_iff.2 h_unit
    rw [map_sub, map_nsmul, hP.ordRat_ofBase, hk, sub_eq_zero, nsmul_eq_mul] at h_ord_zero
    exact_mod_cast h_ord_zero
  calc abelianLift χ (artinAt Γ v (ideleAt v (principalIdele x)))
      = Multiplicative.ofAdd (-((n * k : ℤ) • χ.val F)) := by
        rw [hP.abelianLift_artinAt_of_inertiaGroup_le_ker χ h_unram hF, ← h_ord, neg_smul,
          neg_neg]
    _ = 1 := by simp [mul_zsmul', h_nχ F]

/-- Artin's law for the symbol `(χ, x)`, read on valuations. Let `χ` be killed by `n` and kill the
Artin symbol of `x ∈ Kˣ`; let the `w j` be distinct, and `s j` a Frobenius at a place `A j` over
`w j` where `χ` is unramified. If at every other finite place `v` either (a) the local symbol of `x`
is trivial, or (b) `x / r ^ n` is a unit at `placeOver v` for some `r ∈ Ωˣ` fixed by inertia there
and `χ` is unramified at `v`, then `∑ j, ord_{w j} x • χ (s j) = 0`, where
`ord_w x = -log (w.valuation K x)`. -/
lemma sum_ord_smul_frob_eq_zero {n : ℕ} {χ : QZChar Γ} (hχ_tors : n • χ = 0) {x : Kˣ}
    (h_art : abelianLift χ (artinMap Γ (principalIdele x)) = 1)
    {J : Type*} [Fintype J] {w : J → FinPlace K} (hw : Injective w)
    {A : J → ClosurePlace} (hA : ∀ j : J, IsPlaceOver (A j) (w j))
    {s : J → Γ} (hs : ∀ j : J, IsFrob (A j) (w j).q (s j))
    (hχ_unram : ∀ j : J, inertiaGroup Γ (A j) ≤ ker χ)
    (h_rest : ∀ v ∉ range w,
      abelianLift χ (artinAt Γ v (ideleAt v (principalIdele x))) = 1 ∨
      (∃ r : DiscreteUnits Ω,
        placeOver v ((ofBase Γ Ω (Additive.ofMul x)).val - n • r).toMul.val = 1 ∧
          ∀ g ∈ inertiaGroup Γ (placeOver v), unitsRep g r = r) ∧
        inertiaGroup Γ (placeOver v) ≤ ker χ) :
    ∑ j : J, -((w j).valuation K x).log • χ.val (s j) = 0 := by
  -- In the product formula for `χ (artinMap x)` the factors off the `w j` are trivial.
  have h_off (v : FinPlace K) (hv : v ∉ range w) :
      abelianLift χ (artinAt Γ v (ideleAt v (principalIdele x))) = 1 := by
    rcases h_rest v hv with h_triv | ⟨⟨r, h_unit, hr_fixed⟩, h_unram⟩
    · exact h_triv
    · exact abelianLift_artinAt_principalIdele_eq_one hχ_tors h_unit hr_fixed h_unram
  have h_support : mulSupport (fun v ↦ abelianLift χ (artinAt Γ v (ideleAt v (principalIdele x))))
      ⊆ ↑(Finset.univ.map ⟨w, hw⟩) :=
    mulSupport_subset_iff'.2 fun v hv ↦ h_off v (by simpa using hv)
  rw [abelianLift_artinMap_eq_finprod, finprod_eq_prod_of_mulSupport_subset _ h_support] at h_art
  -- The factor at `w j` is the inverse of the `j`-th term, as `χ` is unramified there
  -- (uniformisers go to geometric Frobenii).
  have h_factor (j : J) :
      abelianLift χ (artinAt Γ (w j) (ideleAt (w j) (principalIdele x))) =
        Multiplicative.ofAdd (((w j).valuation K x).log • χ.val (s j)) :=
    (hA j).abelianLift_artinAt_of_inertiaGroup_le_ker χ (hχ_unram j) (hs j) x
  have h_prod :
      ∏ j : J, Multiplicative.ofAdd (((w j).valuation K x).log • χ.val (s j)) = 1 := by
    simpa [h_factor] using h_art
  simpa only [neg_smul, Finset.sum_neg_distrib, neg_eq_zero, ← ofAdd_sum, ofAdd_eq_one] using h_prod

end

section Kummer

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] {n : ℕ} [NeZero n]
  [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]

/-! ### Kummer theory and the existence theorem -/

/-- Let `Γ`, the Galois group of `Ω/K`, fix the `n`-th roots of unity, and let `ζ` be the root of
unity of order `n` chosen in `New.rootPowHom`. There is an additive map `κ` from the `Γ`-invariant
units of `Ω` to the characters `Γ → ℤ/n` such that (a) `ζ ^ κ x g = g a / a` whenever `a ^ n = x`,
and (b) for `K` totally complex and `S` a finite set of finite places such that `Kˣ` and the ideles
that are units outside `S` generate the finite ideles and that contains the places above `n` (the
three unnamed hypotheses, in this order), an idele whose Artin symbol is killed by `κ u` (short for
`κ (ofBase Γ Ω u)`) for every `S`-unit `u` is a principal idele times an idele that is an `n`-th
power at each place of `S` and a unit elsewhere. The map is `New.kummerChar`. -/
lemma exists_kummer_chars (h_fix : ∀ g : Γ, cyclotomicCharMod Ω n g = 1) :
    ∃ κ : (unitsRep : Representation ℤ Γ (DiscreteUnits Ω)).invariants →+
        Z1 (Representation.trivial ℤ Γ (ZMod n)),
      (∀ (x : (unitsRep : Representation ℤ Γ (DiscreteUnits Ω)).invariants) (a : DiscreteUnits Ω),
        n • a = ↑x → ∀ g : Γ, (rootPowHom Ω n).val ((κ x).val g) = unitsRep g a - a) ∧
      ∀ [IsTotallyComplex K] {S : Set (FinPlace K)}, S.Finite →
        principalIdele.range ⊔ idelesUnitOff S = ⊤ →
        (∀ v : FinPlace K, ↑n ∈ v.asIdeal → v ∈ S) →
        ∀ a : (𝔸f K)ˣ,
          (∀ u : S.unit K,
            abelianLift (ofZModCocycle n (κ (ofBase Γ Ω (Additive.ofMul u.val))))
              (artinMap Γ a) = 1) →
          a ∈ principalIdele.range ⊔ idelesPowAt S n ⊓ idelesUnitOff S :=
  ⟨kummerChar K h_fix, rootPowHom_kummerChar h_fix, mem_sup_of_kummerChar_artinMap_eq_one h_fix⟩

end Kummer

universe u_1 u_2 u_3

section ExistenceTheorem

variable (Γ : Type) {K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] {n : ℕ}
  [NeZero n] (S : Set (FinPlace K)) [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
  {C : Type u_3} [Group C] [TopologicalSpace C]

variable {Γ} in
/-- Let `Γ` be the Galois group of `Ω/K` and `S` a set of finite places of `K`. The map `x : Γ → B`
is a locally constant homomorphism to the additive group `B`, killed by `m`, and zero on the inertia
groups at the places off `S`. -/
structure OddPart.IsUnramifiedTorsionHom (m : ℕ) {B : Type*} [AddCommGroup B] (x : Γ → B) :
    Prop where
  /-- `x` is locally constant. -/
  isLocallyConstant : IsLocallyConstant x
  /-- `x` is a homomorphism to the additive group `B`. -/
  map_mul (g h : Γ) : x (g * h) = x g + x h
  /-- `m` kills the values of `x`. -/
  nsmul_eq_zero (g : Γ) : m • x g = 0
  /-- `x` vanishes on the inertia group at the chosen place `placeOver v` of `Ω` over each finite
  place `v ∉ S`. -/
  unramified : ∀ v : FinPlace K, v ∉ S → ∀ g : Γ, g ∈ inertiaGroup Γ (placeOver v) → x g = 0

/-- Let `Γ` be the Galois group of `Ω/K` and `S` a set of finite places of `K`. The image under the
Artin map of the group generated by `Kˣ` and the ideles that are `m`-th powers at the places of `S`
and units elsewhere has an index that divides the class number of `K` times the index of the ideles
that are `m`-th powers at `S`. -/
private lemma index_map_artinMap_dvd_classNumber_mul_index (m : ℕ) :
    ((principalIdele.range ⊔ idelesPowAt S m ⊓ idelesUnitOff S).map (artinMap Γ)).index ∣
      classNumber K * (idelesPowAt S m).index := by
  set N : Subgroup (𝔸f K)ˣ := idelesPowAt S m
  set A : Subgroup (𝔸f K)ˣ := principalIdele.range ⊔ N ⊓ idelesUnitOff S
  -- `A ⊔ idelesUnitOff S` contains the kernel of the map `c` to the class group, which is
  -- generated by the principal ideles and the ideles that are units everywhere.
  have h_class : (A ⊔ idelesUnitOff S).index ∣ classNumber K := by
    let c := finIdeleClassGroup (K := K)
    have h_ker_le : c.ker ≤ A ⊔ idelesUnitOff S :=
      ker_finIdeleClassGroup.trans_le
        (sup_le_sup le_sup_left (idelesUnitOff_mono (Set.empty_subset S)))
    calc (A ⊔ idelesUnitOff S).index ∣ c.ker.index := index_dvd_of_le h_ker_le
      _ = Nat.card c.range := index_ker c
      _ ∣ Nat.card (ClassGroup (𝓞 K)) := card_subgroup_dvd_card c.range
      _ = classNumber K := Nat.card_eq_fintype_card
  have h_rel : A.relIndex (idelesUnitOff S) ∣ N.relIndex (idelesUnitOff S) := by
    rw [← inf_relIndex_right N]
    exact relIndex_dvd_of_le_left _ le_sup_right
  calc (A.map (artinMap Γ)).index ∣ A.index := index_map_dvd _ (artinMap_surjective Γ)
    _ = (A ⊔ idelesUnitOff S).index * A.relIndex (idelesUnitOff S) := by
      rw [← relIndex_mul_index le_sup_left, relIndex_sup_left, mul_comm]
    _ ∣ classNumber K * N.index :=
      mul_dvd_mul h_class (h_rel.trans (relIndex_dvd_index_of_normal N _))

/-- Let `K` be totally complex, `Γ` the Galois group of `Ω/K` and `S` a set of finite places of `K`,
and let the group of finite ideles that are `m`-th powers at the places of `S` have finite index.
There are finitely many points `p i ∈ Γ` and integers `n i ≥ 2`, with `∏ n i` dividing the class
number of `K` times this index, such that every locally constant homomorphism `x` on `Γ` that is
killed by `m` and unramified off `S` (`New.OddPart.IsUnramifiedTorsionHom`) has `n i • x (p i) = 0`,
and is zero if it vanishes at all `p i`. -/
lemma OddPart.exists_detecting_points_hom [IsTotallyComplex K] (m : ℕ)
    (h_finite : (idelesPowAt S m).index ≠ 0) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → Γ) (n : ι → ℕ),
      -- (a) the orders `n i` are at least `2`
      (∀ i : ι, 2 ≤ n i) ∧
      -- (b) their product is bounded
      ∏ i : ι, n i ∣ classNumber K * (idelesPowAt S m).index ∧
      -- (c) a locally constant homomorphism `x`, killed by `m` and unramified off `S`, has
      -- `n i • x (p i) = 0` and is determined by its values at the `p i`
      ∀ {B : Type*} [AddCommGroup B] {x : Γ → B}, IsUnramifiedTorsionHom S m x →
        (∀ i : ι, n i • x (p i) = 0) ∧ ((∀ i : ι, x (p i) = 0) → x = 0) := by
  classical
  -- Let `A` be generated by the principal ideles and the ideles that are `m`-th powers at `S` and
  -- units off `S`, and `H` its image under the Artin map. The quotient of `Γ^ab` by `H` is finite,
  -- so a product of cyclic groups of orders `n i`. For every `f : B →+ ℚ/ℤ` the character `f ∘ x`
  -- factors through the quotient, and these `f` separate the points of `B`.
  set A : Subgroup (𝔸f K)ˣ := principalIdele.range ⊔ idelesPowAt S m ⊓ idelesUnitOff S
  set H : Subgroup (TopologicalAbelianization Γ) := A.map (artinMap Γ)
  have h_index : H.index ∣ classNumber K * (idelesPowAt S m).index :=
    index_map_artinMap_dvd_classNumber_mul_index Γ S m
  have hQ_fin : Finite (TopologicalAbelianization Γ ⧸ H) := finite_of_card_ne_zero
    (ne_zero_of_dvd_ne_zero (mul_ne_zero (classNumber_pos K).ne' h_finite) h_index)
  obtain ⟨ι, hι, n, hn, ⟨ε⟩⟩ : ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℕ), (∀ i : ι, 1 < n i) ∧
      Nonempty ((TopologicalAbelianization Γ ⧸ H) ≃* ((i : ι) → Multiplicative (ZMod (n i)))) :=
    CommGroup.equiv_prod_multiplicative_zmod_of_finite _
  -- `p i` is a representative in `Γ` of a representative in `Γ^ab` of the generator of factor `i`
  let p (i : ι) : Γ := (ε.symm (mulSingle i (.ofAdd 1))).out.out
  have hn_ne (i : ι) : NeZero (n i) := ⟨(Nat.zero_lt_of_lt (hn i)).ne'⟩
  have h_card : H.index = ∏ i : ι, n i :=
    calc H.index = Nat.card ((i : ι) → Multiplicative (ZMod (n i))) := Nat.card_congr ε.toEquiv
      _ = ∏ i : ι, n i := by simp
  refine ⟨ι, hι, p, n, hn, by rwa [← h_card], fun {B} hB x hx ↦ ?_⟩
  -- The character `f ∘ x` kills `H`: by Artin reciprocity, `χ ∘ artinMap` kills `A` as soon as `χ`
  -- kills complex conjugations (`K` has none), is killed by `m` and is unramified off `S`.
  let χ (f : B →+ QZ) : QZChar Γ :=
    ⟨f ∘ x, (hx.isLocallyConstant.comp f).continuous, by simp [hx.map_mul]⟩
  have h_ker (f : B →+ QZ) {a : TopologicalAbelianization Γ} (ha : ε (mk a) = 1) :
      abelianLift (χ f) a = 1 := by
    have h_conj (c : Γ) (hc : IsComplexConj c) : (χ f).val c = 0 :=
      (hc.false_of_isTotallyComplex (K := K)).elim
    have h_decomp (g : Γ) :
        m • (χ f).val g = 0 := by simp [χ, ← map_nsmul, hx.nsmul_eq_zero]
    have h_inertia (w : FinPlace K) (hw : w ∉ S) (g : Γ) (hg : g ∈ inertiaGroup Γ (placeOver w)) :
        (χ f).val g = 0 := by simp [χ, hx.unramified w hw g hg]
    have h_le : H ≤ (abelianLift (χ f)).ker := map_le_iff_le_comap.mpr
      (sup_le_ker_abelianLift_artinMap S m (χ f) h_conj (fun _ _ g _ ↦ h_decomp g) h_inertia)
    exact h_le ((QuotientGroup.eq_one_iff a).mp (ε.map_eq_one_iff.mp ha))
  refine ⟨fun i ↦ eq_zero_of_forall_hom_eq_zero fun f ↦ ?_,
    fun h_zero ↦ funext fun g ↦ eq_zero_of_forall_hom_eq_zero fun f ↦ ?_⟩
  · -- `p i ^ n i` lies in `H`
    have h_pow : ε (QuotientGroup.mk (mk (p i) ^ n i)) = 1 := by
      simp [p, ← mulSingle_pow, ← ofAdd_nsmul, ZMod.natCast_self]
    simpa [χ, ← ofAdd_nsmul, ← map_nsmul] using h_ker f h_pow
  · -- modulo `H`, `g` is a product of powers of the `p i`
    have h_prod :
        ε (QuotientGroup.mk (mk g / ∏ i, mk (p i) ^ (ε (mk g) i).toAdd.valMinAbs)) = 1 := by
      ext
      simp [p, mulSingle, update]
    simpa [χ, h_zero] using h_ker f h_prod

end ExistenceTheorem

end New
