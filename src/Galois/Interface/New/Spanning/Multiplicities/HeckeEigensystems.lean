module

import TauCeti.RepresentationTheory.AsAlgebraHom
public import Twist.Lib.Adelic.TraceFormula.LevelAlgebra
public import Strip.New.UpperBound.Objects.Rows
public import Galois.Interface.Lib.Adelic.Hecke.ClassSums
public import Galois.Interface.Lib.Weil.Unramified.SplitHecke
public import Twist.New.Spanning.Multiplicities.HeckeEigensystems

/-!
# Spherical Hecke operators away from the level, and eigensystems

The level `M` is the product of the primes `D.levelPrime 0`, `D.levelPrime 1`, and `D.chosenPlace`
runs through the chosen places above it. The spherical Hecke operators away from `M` form an algebra
that acts at once on the forms `D.principalForms V` of principal level for all hermitian spaces `V`.
It commutes with the finite group `D.chosenGL`, so it acts on the good forms `D.goodForms V`, the
image of the idempotent `D.e₀`.

## Main definitions and results

* `New.Data.sphericalAlgebra`, `New.Data.heckeAlgebra`: the spherical elements of the group algebra
  and the operators that they give; `New.Data.heckeOnGood` is the action on good forms.
* `New.Data.heckeOperator`: the operators `T_{w,i}` at the places `New.Data.IsSplitOffLevel`, as
  members of the Hecke algebra; `New.Data.principalHeckeSplit` is the operator on one space.
* `New.Data.eigenPart`: the part with a given eigensystem. The parts are independent
  (`New.Data.iSupIndep_eigenPart`), and in finite dimension they span the forms
  (`New.Data.iSup_eigenPart_eq_top`).
* `New.Data.exists_hecke_proj_eigenPart`: a Hecke operator that is `1` on one part and `0` on
  finitely many others.

Notions from other files:
* `New.Data.principalForms`: the forms on `V` of archimedean type `typeKernel D.paramW s` that are
  fixed by the principal level `J_M = D.chosenLevel` at the chosen places; `V.formRep` is the
  action of the finite adelic unitary group `G_f = Gf E n` on forms, and `K₀ = stdLevel E n` is its
  standard maximal compact subgroup.
* `New.heckeSplit`: the Hecke operator `T_{w,i}` at a split place `w`, of the double coset of
  `diag (ϖ 1_i, 1)`.
* `New.universalLevelAlgebra`: the elements of a group algebra that keep the vectors of a given
  level in every representation.
-/

@[expose] public section

noncomputable section

namespace New

open Submodule MonoidAlgebra Representation Gf Module ComplexOrder

namespace Data

variable {P : Parameters} (D : Data P) {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s)

/-- The level `M` is the product of the two primes `D.levelPrime 0` and `D.levelPrime 1`, and the
places `D.chosenPlace x` are the chosen places of `D.E` above them. The Hecke operators are read at
the finite places `w` that are split (`star w ≠ w`, where `star w` is the complex conjugate) and are
neither a chosen place nor the conjugate of one. In this file, "not above `M`" and "away from `M`"
refer to the places that are neither chosen nor conjugate to a chosen one. -/
structure IsSplitOffLevel (w : FinPlace D.E) : Prop where
  /-- The place `w` differs from its conjugate. -/
  isSplit : w.IsSplit
  /-- The place `w` is neither a chosen place nor the conjugate of one. -/
  notMem_conjClosure : w ∉ (Set.range D.chosenPlace).conjClosure

/-- If the place `w` is split and neither it nor its conjugate is a chosen place above the level
`M`, then the same holds of the conjugate `star w`. -/
protected lemma IsSplitOffLevel.star {D : Data P} {w : FinPlace D.E}
    (hw : D.IsSplitOffLevel w) : D.IsSplitOffLevel (star w) where
  isSplit h_eq := hw.isSplit (star_injective h_eq)
  notMem_conjClosure h_mem := hw.notMem_conjClosure <| by
    simpa only [Set.mem_union, Set.mem_preimage, star_star, or_comm] using h_mem

/-- If `w` is split and neither it nor its conjugate is a chosen place above the level `M`, the
embedding `ofSplitPlace` of `GL(E_w)` in the finite adelic unitary group `G_f`, at the places `w`
and `star w`, has its image in the group `G^M = D.offLevelGroup` of the elements that are `1` at
every chosen place. -/
lemma IsSplitOffLevel.ofSplitPlace_mem {D : Data P} {w : FinPlace D.E} (hw : D.IsSplitOffLevel w)
    (g : GL D.RowIndex (LocField w)) : ofSplitPlace hw.isSplit g ∈ D.offLevelGroup := by
  obtain ⟨hw_off, hw_star_off⟩ : w ∉ Set.range D.chosenPlace ∧ star w ∉ Set.range
    D.chosenPlace := by
    simpa only [Set.mem_union, Set.mem_preimage, not_or] using hw.notMem_conjClosure
  exact mem_trivialOn.2 fun u hu ↦ atPlace_ofSplitPlace_of_ne hw.isSplit g
    (ne_of_mem_of_not_mem hu hw_off) fun h_eq ↦ hw_star_off (by simpa [← h_eq] using hu)

section SplitOffLevel

variable {w : FinPlace D.E} (hw : D.IsSplitOffLevel w)
include hw

/-- If `w` is split and not above `M`, the forms of principal level are spherical at `w`, that is,
fixed by the part of `K₀` supported at `w` and its conjugate. -/
lemma principalForms_le_sphericalAt :
    D.principalForms V ≤ sphericalAt (V.formRep (typeKernel D.paramW s)) w :=
  levelSpace_anti (maxCompactAt_le_levelOf hw.notMem_conjClosure)

/-- Let `w` be a split place such that neither it nor its conjugate is a chosen place above the
level `M`. The Hecke operator `T_{w,i}` keeps the forms of principal level on `V`. -/
lemma heckeSplit_mem_principalForms (i : ℕ) {y : V.Form (typeKernel D.paramW s)}
    (hy : y ∈ D.principalForms V) :
    heckeSplit (V.formRep (typeKernel D.paramW s)) hw.isSplit i y ∈ D.principalForms V :=
  heckeSplit_mem_levelSpace hw.isSplit i (D.principalForms_le_sphericalAt V hw hy)
    levelOf_le_stdLevel hy

/-- The restriction of the Hecke operator `T_{w,i}` to the forms of principal level on `V`, at a
split place `w` such that neither it nor its conjugate is a chosen place above the level `M`. -/
def principalHeckeSplit (i : ℕ) : End ℂ (D.principalForms V) :=
  (heckeSplit (V.formRep (typeKernel D.paramW s)) hw.isSplit i).restrict
    fun _ hy ↦ D.heckeSplit_mem_principalForms V hw i hy

/-- The restriction `D.principalHeckeSplit V hw i` of `T_{w,i}` to the forms of principal level
acts on a form `y` as `T_{w,i}` does. -/
lemma coe_principalHeckeSplit_apply (i : ℕ) (y : D.principalForms V) :
    (D.principalHeckeSplit V hw i y).val =
      heckeSplit (V.formRep (typeKernel D.paramW s)) hw.isSplit i y := rfl

end SplitOffLevel

/-- Let `w` be a split place of `D.E` such that neither `w` nor its conjugate is a chosen place
above the level `M`, and let `G^M = D.offLevelGroup` be the elements of the finite adelic unitary
group `G_f` that are `1` at the chosen places. One element `a ∈ ℂ[G^M]` acts as the Hecke operator
`T_{w,i}` in every representation `ρ` of `G_f`, on any complex vector space `W`. -/
lemma exists_asAlgebraHom_eq_heckeSplit {w : FinPlace D.E} (hw : D.IsSplitOffLevel w) (i : ℕ) :
    ∃ a : ℂ[D.offLevelGroup], ∀ (W : Type) [AddCommGroup W] [Module ℂ W]
      (ρ : Representation ℂ (Gf D.E D.RowIndex) W),
      ρ.asAlgebraHom (mapDomain D.offLevelGroup.subtype a) = heckeSplit ρ hw.isSplit i := by
  -- Apply the operator of the regular representation of `G^M` to `1`.
  let ι : GL D.RowIndex (LocField w) →* D.offLevelGroup :=
    (ofSplitPlace hw.isSplit).codRestrict D.offLevelGroup hw.ofSplitPlace_mem
  refine ⟨heckeGL ((leftRegular ℂ D.offLevelGroup).comp ι) i 1,
    fun M _ _ ρ ↦ LinearMap.ext fun y ↦ ?_⟩
  rw [asAlgebraHom_mapDomain]
  -- Both sides are the sum of `ρ (ofSplitPlace g) y` over the cosets `g K_w` in the double coset.
  simp [ι, heckeSplit, heckeGL, heckeFun_eq_sum_toFinset, one_def]

/-- Let `w` be a split place of `D.E` such that neither `w` nor its conjugate is a chosen place
above the level `M`, and let `T_{w,i}` be the Hecke operator of the double coset of
`diag (ϖ 1_i, 1)` at `w`. The family of its restrictions `D.principalHeckeSplit V hw i` to the forms
of principal level, as `V` runs over the hermitian spaces, lies in `D.heckeAlgebra`: one spherical
element of the group algebra of `D.offLevelGroup` gives all of them. -/
lemma principalHeckeSplit_mem_heckeAlgebra {w : FinPlace D.E} (hw : D.IsSplitOffLevel w) (i : ℕ) :
    (fun {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s) ↦ D.principalHeckeSplit V hw i) ∈
      D.heckeAlgebra := by
  -- One element `a` of the group algebra of `G^M` acts as `T_{w,i}` in every representation.
  obtain ⟨a, ha⟩ : ∃ a : ℂ[D.offLevelGroup], ∀ (W : Type) [AddCommGroup W] [Module ℂ W]
      (ρ : Representation ℂ (Gf D.E D.RowIndex) W),
      ρ.asAlgebraHom (mapDomain D.offLevelGroup.subtype a) = heckeSplit ρ hw.isSplit i :=
    D.exists_asAlgebraHom_eq_heckeSplit hw i
  have h_sph : a ∈ D.sphericalAlgebra := by
    refine D.mem_sphericalAlgebra.2 (mem_universalLevelAlgebra.2 fun W _ _ ρ ↦
      mem_levelAlgebra.2 fun y hy ↦ ?_)
    have hy_sph : y ∈ sphericalAt ρ w :=
      levelSpace_anti (maxCompactAt_le_levelOf hw.notMem_conjClosure) hy
    rw [ha]
    exact heckeSplit_mem_levelSpace hw.isSplit i hy_sph levelOf_le_stdLevel hy
  exact D.mem_heckeAlgebra.2 ⟨a, h_sph, fun V y ↦ by rw [ha, coe_principalHeckeSplit_apply]⟩

open scoped Classical in
/-- The Hecke operator `T_{w,i}`, as a member of the Hecke algebra, for `x = (w, i)` with `w` split
and not above `M`; it is `0` at the other places. -/
def heckeOperator (x : FinPlace D.E × ℕ) : D.heckeAlgebra :=
  if hx : D.IsSplitOffLevel x.1 then
    ⟨fun V ↦ D.principalHeckeSplit V hx x.2, D.principalHeckeSplit_mem_heckeAlgebra hx x.2⟩
  else 0

/-- At a split place `w` not above `M`, `D.heckeOperator (w, i)` acts on forms as `T_{w,i}`. -/
lemma coe_heckeOperator_apply {w : FinPlace D.E} (hw : D.IsSplitOffLevel w) (i : ℕ)
    (y : D.principalForms V) :
    ((D.heckeOperator (w, i)).val V y).val =
      heckeSplit (V.formRep (typeKernel D.paramW s)) hw.isSplit i y := by
  rw [heckeOperator, dite_eq_left hw, coe_principalHeckeSplit_apply]

/-- The part of the forms of principal level on `V` for the eigensystem `p`: the forms on which
each `D.heckeOperator (w, i)` acts by the scalar `p (w, i)`. -/
def eigenPart (p : FinPlace D.E × ℕ → ℂ) : Submodule ℂ (D.principalForms V) :=
  ⨅ x : FinPlace D.E × ℕ, ((D.heckeOperator x).val V).eigenspace (p x)

/-- A form `y` of principal level on `V` lies in the part for the eigensystem `p` if and only if
`D.heckeOperator x` acts on it by the scalar `p x`, for every `x = (w, i)`. -/
lemma mem_eigenPart {p : FinPlace D.E × ℕ → ℂ} {y : D.principalForms V} :
    y ∈ D.eigenPart V p ↔ ∀ x : FinPlace D.E × ℕ, (D.heckeOperator x).val V y = p x • y := by
  simp only [eigenPart, mem_iInf, End.mem_eigenspace_iff]

/-- Let `w` be a split place such that neither it nor its conjugate is a chosen place above the
level `M`, let `q` be the norm of `w` and `r` the number of elements of `D.RowIndex`, the rank of
`V`. A form `y` of principal level with Hecke eigensystem `p` is spherical at `w`, and for each
complex `X` the operator `∑_{i ≤ r} (-X)^i q^{i(i-1)/2} T_{w,i}`, the Hecke polynomial at `X`,
multiplies it by `∑_{i ≤ r} (-X)^i q^{i(i-1)/2} p (w, i)`. -/
lemma hasHeckePolynomial_of_mem_eigenPart {p : FinPlace D.E × ℕ → ℂ} {y : D.principalForms V}
    {w : FinPlace D.E} (hy : y ∈ D.eigenPart V p) (hw : D.IsSplitOffLevel w) :
    HasHeckePolynomial (V.formRep (typeKernel D.paramW s)) hw.isSplit
      (heckePolyEval D.RowIndex w fun i : ℕ ↦ p (w, i)) y.val :=
  hasHeckePolynomial_of_heckeSplit (D.principalForms_le_sphericalAt V hw y.prop) fun i ↦ by
    rw [← D.coe_heckeOperator_apply V hw, (D.mem_eigenPart V).1 hy, coe_smul]

/-- For data `D` and distinct eigensystems `q` and `e`, there is an element `S` of
`D.heckeAlgebra` together with a scalar function `c` such that `c q = 1`, `c e = 0`, and for every
eigensystem `d` and every hermitian space `V`, the operator `S` acts on `D.eigenPart V d` by scalar
multiplication by `c d`. -/
private lemma exists_hecke_sep_eigenPart {q e : FinPlace D.E × ℕ → ℂ} (hne : q ≠ e) :
    ∃ (S : D.heckeAlgebra) (c : (FinPlace D.E × ℕ → ℂ) → ℂ),
      c q = 1 ∧ c e = 0 ∧
      ∀ (d : FinPlace D.E × ℕ → ℂ) {s : D.RowIndex → ℤˣ} {V : Space D.E D.RowIndex s},
        ∀ y ∈ D.eigenPart V d, S.val V y = c d • y := by
  -- Choose `x` with `e x ≠ q x` and form `(T_x - e x) / (q x - e x)`, which is `1` on the
  -- `q`-part and `0` on the `e`-part.
  obtain ⟨x, hx⟩ : ∃ x : FinPlace D.E × ℕ, q x ≠ e x := Function.ne_iff.1 hne
  refine ⟨(q x - e x)⁻¹ • (D.heckeOperator x - e x • 1), fun d ↦ (q x - e x)⁻¹ * (d x - e x),
    inv_mul_cancel₀ (sub_ne_zero.2 hx), by simp, fun d s V y hy ↦ ?_⟩
  simp only [SetLike.val_smul, Subalgebra.coe_sub, OneMemClass.coe_one, OperatorFamily.smul_apply,
    OperatorFamily.sub_apply, OperatorFamily.one_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    one_apply_eq_self, (D.mem_eigenPart V).1 hy x, ← sub_smul, smul_smul]

open scoped Classical in
/-- For an eigensystem `q` and a finite set `F` of eigensystems, one member `T` of the Hecke algebra
is, on all `V`, the identity on the forms with eigensystem `q` and zero on those with an eigensystem
`d ∈ F` other than `q`. -/
lemma exists_hecke_proj_eigenPart (q : FinPlace D.E × ℕ → ℂ) (F : Finset (FinPlace D.E × ℕ → ℂ)) :
    ∃ T : D.heckeAlgebra, ∀ d ∈ insert q F,
      ∀ {s : D.RowIndex → ℤˣ} {V : Space D.E D.RowIndex s}, ∀ y ∈ D.eigenPart V d,
        T.val V y = if d = q then y else 0 := by
  induction F using Finset.induction with
  | empty =>
    refine ⟨1, fun d hd s V y _ ↦ ?_⟩
    rw [insert_empty_eq, Finset.mem_singleton] at hd
    rw [hd, ite_eq_left rfl]
    rfl
  | insert e F _ ih =>
    obtain ⟨T, hT⟩ := ih
    by_cases he_eq_q : e = q
    · exact ⟨T, by rwa [he_eq_q, Finset.insert_idem]⟩
    obtain ⟨S, c, hcq, hce, hS⟩ := D.exists_hecke_sep_eigenPart (Ne.symm he_eq_q)
    refine ⟨T * S, fun d hd s V y hy ↦ ?_⟩
    rw [MulMemClass.coe_mul, OperatorFamily.mul_apply, mul_apply_eq_comp, hS d y hy, map_smul]
    obtain rfl | hd_ne_e := eq_or_ne d e
    · simp only [hce, zero_smul, he_eq_q, ↓reduceIte]
    rw [Finset.insert_comm] at hd
    rw [hT d (Finset.mem_of_mem_insert_of_ne hd hd_ne_e) y hy]
    by_cases hd_eq_q : d = q
    · simp only [hd_eq_q, ↓reduceIte, hcq, one_smul]
    · simp only [hd_eq_q, ↓reduceIte, smul_zero]

/-- The forms of principal level with eigensystem `p` are stable under the group algebra of
`D.chosenGL`. -/
lemma principalRep_mem_eigenPart {p : FinPlace D.E × ℕ → ℂ} {y : D.principalForms V}
    (hy : y ∈ D.eigenPart V p) (x : ℂ[D.chosenGL]) :
    (D.principalRep V).asAlgebraHom x y ∈ D.eigenPart V p := by
  refine (D.mem_eigenPart V).2 fun z ↦ ?_
  rw [← mul_apply_eq_comp, (D.commute_heckeAlgebra_principalRep V _ x).eq, mul_apply_eq_comp,
    (D.mem_eigenPart V).1 hy z, map_smul]

/-- The parts of the forms of principal level for the Hecke eigensystems are independent, so their
sum is direct. -/
lemma iSupIndep_eigenPart : iSupIndep (D.eigenPart V) :=
  iSupIndep.iInf _ fun x ↦ End.eigenspaces_iSupIndep ((D.heckeOperator x).val V)

/-- If the forms of principal level on `V` are finite-dimensional, only finitely many Hecke
eigensystems occur in a subspace `N`. -/
lemma finite_setOf_inf_eigenPart_ne_bot [Module.Finite ℂ (D.principalForms V)]
    (N : Submodule ℂ (D.principalForms V)) :
    {p : FinPlace D.E × ℕ → ℂ | N ⊓ D.eigenPart V p ≠ ⊥}.Finite :=
  finite_ne_bot_of_iSupIndep ((D.iSupIndep_eigenPart V).mono fun _ ↦ inf_le_right)

/-- Let `y` be a form of principal level on `V` that is an eigenvector of the Hecke operator
`T_{w,i}` for every `i` and every split place `w` away from the level `M`. Then `y` lies in
`D.eigenPart V p` for some eigensystem `p`. -/
lemma exists_mem_eigenPart_of_heckeSplit_eq_smul {y : D.principalForms V}
    (hy : ∀ (w : FinPlace D.E) (hw : D.IsSplitOffLevel w) (i : ℕ), ∃ c : ℂ,
      heckeSplit (V.formRep (typeKernel D.paramW s)) hw.isSplit i y = c • y.val) :
    ∃ p : FinPlace D.E × ℕ → ℂ, y ∈ D.eigenPart V p := by
  have h_eigen (x : FinPlace D.E × ℕ) : ∃ c : ℂ, (D.heckeOperator x).val V y = c • y := by
    obtain ⟨w, i⟩ := x
    by_cases hw : D.IsSplitOffLevel w
    · obtain ⟨c, hc⟩ := hy w hw i
      exact ⟨c, Subtype.ext (by rw [D.coe_heckeOperator_apply V hw, hc, coe_smul])⟩
    · exact ⟨0, by simp [heckeOperator, hw]⟩
  choose p hp using h_eigen
  exact ⟨p, (D.mem_eigenPart V).2 hp⟩

/-- Let `D` be admissible data with CM field `E = D.E`, and `V` a hermitian space over `E` with
signs `s` at the infinite places. An eigensystem `p` assigns a complex number `p (w, i)` to each
finite place `w` of `E` and natural number `i`, and `D.eigenPart V p` consists of the forms of
principal level on `V` on which each `D.heckeOperator (w, i)` acts by `p (w, i)`. If the forms of
principal level on `V` are finite-dimensional, they are the sum of these parts over all `p`. -/
lemma iSup_eigenPart_eq_top (D : Data P) {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s)
    [Module.Finite ℂ (D.principalForms V)] :
    ⨆ p : FinPlace D.E × ℕ → ℂ, D.eigenPart V p = ⊤ := by
  -- By the spectral theorem for the commuting normal operators `T_{w,i}`, the forms of principal
  -- level lie in the span of their joint eigenvectors.
  let ρ := V.formRep (typeKernel D.paramW s)
  let I : Type := {w : FinPlace D.E // D.IsSplitOffLevel w} × ℕ
  have h_unitary : IsUnitary ρ (innerₛₗ ℂ) := ⟨fun z hz ↦ by simp [hz], V.inner_formRep⟩
  have h_span : D.principalForms V ≤ span ℂ {z | z ∈ D.principalForms V ∧
      ∃ c : I → ℂ, ∀ x : I, heckeSplit ρ x.1.prop.isSplit x.2 z = c x • z} :=
    h_unitary.le_span_hecke_eigenvectors (fun w hw ↦ ⟨hw.isSplit, hw.star⟩)
      (fun w hw ↦ D.principalForms_le_sphericalAt V hw)
      fun w hw i z hz ↦ D.heckeSplit_mem_principalForms V hw i hz
  rw [eq_top_iff, ← map_le_map_iff_of_injective (D.principalForms V).injective_subtype,
    map_subtype_top]
  refine h_span.trans (span_le.2 ?_)
  -- Each joint eigenvector `z` lies in the part of some eigensystem.
  rintro z ⟨hz, c, hc⟩
  obtain ⟨p, hp⟩ := D.exists_mem_eigenPart_of_heckeSplit_eq_smul V (y := ⟨z, hz⟩)
    fun w hw i ↦ ⟨c (⟨w, hw⟩, i), hc (⟨w, hw⟩, i)⟩
  exact mem_map_of_mem (mem_iSup_of_mem p hp)

end Data

end New

end
