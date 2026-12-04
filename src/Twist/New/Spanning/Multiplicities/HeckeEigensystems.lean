module

public import Twist.Lib.Adelic.TraceFormula.LevelAlgebra
public import Strip.New.UpperBound.Objects.Rows
public import Twist.Lib.Adelic.Hecke.ClassSums
public import Twist.Lib.Weil.Unramified.SplitHecke
public import Twist.Lib.Adelic.Unitary.CongruenceLevels

/-! # `Galois.Interface.New.Spanning.Multiplicities.HeckeEigensystems`: `Twist` part

The `Twist`-layer declarations of `Galois.Interface.New.Spanning.Multiplicities.HeckeEigensystems`, split out of it in the layered
refactor (stage 3). See `Galois.Interface.New.Spanning.Multiplicities.HeckeEigensystems` for the overview. -/

@[expose] public section

noncomputable section

namespace New

open Submodule MonoidAlgebra Representation Gf Module ComplexOrder

section General

variable {E n : Type} [Field E] [NumberField E] [NumberField.IsCMField E] [Fintype n]
  [DecidableEq n] {S : Set (FinPlace E)}

/-- A vector has level `K` (with trivial character) if and only if every element of `K` fixes it. -/
lemma mem_levelSpace_iff_forall_apply_eq {A G M : Type*} [CommSemiring A] [Group G]
    [AddCommMonoid M] [Module A M] {ρ : Representation A G M} {K : Subgroup G} {y : M} :
    y ∈ levelSpace ρ K ↔ ∀ k ∈ K, ρ k y = y := by simp

/-- Let `G_f = Gf E n` be the finite adelic unitary group over the CM field `E` in the variables
indexed by `n`, let `S` be a set of finite places of `E`, and let `H = trivialOn n S` be the
subgroup of the elements with component `1` at the places of `S`. In every representation `ρ` of
`G_f`, an element `a` of the group algebra of `H` commutes with the action of each `k` that is
supported at the places of `S` and their conjugates. -/
lemma commute_asAlgebraHom_mapDomain_trivialOn {A W : Type*} [CommRing A] [AddCommGroup W]
    [Module A W] (ρ : Representation A (Gf E n) W) {k : Gf E n} (hk : k ∈ supportedOn n S)
    (a : A[trivialOn n S]) :
    Commute (ρ k) (ρ.asAlgebraHom (mapDomain (trivialOn n S).subtype a)) := by
  rw [asAlgebraHom_mapDomain]
  exact Representation.commute_asAlgebraHom_of_forall_commute _
    (fun g : trivialOn n S ↦ (commute_supportedOn_trivialOn hk g.prop).map ρ) a

/-- Let `G_f = Gf E n` be the finite adelic unitary group over the CM field `E` in the variables
indexed by `n`, `S` a set of finite places of `E`, and `H = trivialOn n S` the subgroup of the
elements with component `1` at the places of `S`. Let `J` be a subgroup of the maximal compact group
`K₀ = stdLevel E n` that contains `K₀ ∩ H`. If an element `a` of `A[H]` keeps the vectors fixed by
`K₀ ∩ H` in every representation of `H` over a commutative ring `A`, then its image in `A[G_f]`
keeps the vectors fixed by `J` in every representation of `G_f`. -/
lemma mapDomain_mem_universalLevelAlgebra {A : Type*} [CommRing A] {J : Subgroup (Gf E n)}
    (hJ_le : J ≤ stdLevel E n) (hJ_ge : stdLevel E n ⊓ trivialOn n S ≤ J) {a : A[trivialOn n S]}
    (ha : a ∈ universalLevelAlgebra A ((stdLevel E n).subgroupOf (trivialOn n S))) :
    mapDomain (trivialOn n S).subtype a ∈ universalLevelAlgebra A J := by
  refine mem_universalLevelAlgebra.2 fun W _ _ ρ ↦ mem_levelAlgebra.2 fun y hy ↦
    mem_levelSpace_iff_forall_apply_eq.2 fun k hk ↦ ?_
  rw [mem_levelSpace_iff_forall_apply_eq] at hy
  set T : End A W := ρ.asAlgebraHom (mapDomain (trivialOn n S).subtype a) with hT
  -- Split `k ∈ J` as `u v` with `u` at `S` and `v ∈ K₀ ∩ H`; then `v` and `u` lie in `J`.
  obtain ⟨u, hu, v, hv, rfl, h_int⟩ := exists_supportedOn_mul_trivialOn S k
  have hv_int : v ∈ stdLevel E n := (h_int (hJ_le hk)).right
  have hu_mem : u ∈ J := (J.mul_mem_cancel_right (hJ_ge ⟨hv_int, hv⟩)).1 hk
  -- The vector `y` is fixed by `K₀ ∩ H`, hence so is `T y`.
  have hTy_off : T y ∈ levelSpace (ρ.comp (trivialOn n S).subtype)
      ((stdLevel E n).subgroupOf (trivialOn n S)) := by
    rw [hT, asAlgebraHom_mapDomain]
    exact mem_levelAlgebra.1 (universalLevelAlgebra_le _ _ ha) y
      (mem_levelSpace_iff_forall_apply_eq.2 fun z hz ↦ hy z (hJ_ge ⟨hz, z.prop⟩))
  have h_comm : Commute (ρ u) T := commute_asAlgebraHom_mapDomain_trivialOn ρ hu a
  have hv_fix : ρ v (T y) = T y := mem_levelSpace_iff_forall_apply_eq.1 hTy_off ⟨v, hv⟩ hv_int
  calc ρ (u * v) (T y) = ρ u (T y) := by rw [map_mul, mul_apply_eq_comp, hv_fix]
    _ = T y := by rw [← mul_apply_eq_comp, h_comm, mul_apply_eq_comp, hy u hu_mem]

end General

namespace Data

variable {P : Parameters} (D : Data P) {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s)

/-- The group `G^M` of the elements of the finite adelic unitary group `G_f` that have component
`1` at the chosen places above `M`. -/
abbrev offLevelGroup : Subgroup (Gf D.E D.RowIndex) :=
  trivialOn D.RowIndex (Set.range D.chosenPlace)

/-- The spherical elements away from `M`: the elements of the group algebra of
`G^M = D.offLevelGroup` that keep the vectors fixed by the principal level `J_M = D.chosenLevel` in
every representation of `G_f`. -/
def sphericalAlgebra : Subalgebra ℂ ℂ[D.offLevelGroup] :=
  (universalLevelAlgebra ℂ D.chosenLevel).comap (mapDomainAlgHom ℂ ℂ D.offLevelGroup.subtype)

/-- An element `a` of the group algebra of `G^M = D.offLevelGroup` is spherical away from `M` if
and only if its image in the group algebra of `G_f` keeps the vectors fixed by `D.chosenLevel` in
every representation. -/
lemma mem_sphericalAlgebra {a : ℂ[D.offLevelGroup]} :
    a ∈ D.sphericalAlgebra ↔
      mapDomain D.offLevelGroup.subtype a ∈ universalLevelAlgebra ℂ D.chosenLevel := Iff.rfl

/-- An element `a` of the group algebra of `G^M = D.offLevelGroup`, the elements of the finite
adelic unitary group `G_f` that are `1` at the chosen places above the level `M`, is spherical away
from `M` as soon as it keeps the vectors fixed by `K₀ ∩ G^M` in every representation of `G^M`. -/
lemma mem_sphericalAlgebra_of_mem_universalLevelAlgebra {a : ℂ[D.offLevelGroup]}
    (ha : a ∈ universalLevelAlgebra ℂ ((stdLevel D.E D.RowIndex).subgroupOf D.offLevelGroup)) :
    a ∈ D.sphericalAlgebra :=
  D.mem_sphericalAlgebra.2
    (mapDomain_mem_universalLevelAlgebra levelOf_le_stdLevel inf_trivialOn_le_levelOf ha)

/-- The families `T` of operators `T V` on the forms of principal level `D.principalForms V`, one
for each hermitian space `V`, with the pointwise operations. -/
def OperatorFamily : Type :=
  ∀ {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s), End ℂ (D.principalForms V)

instance instRingOperatorFamily : Ring D.OperatorFamily := Pi.ring

instance instAlgebraComplexOperatorFamily : Algebra ℂ D.OperatorFamily := Pi.algebra _ _

namespace OperatorFamily

variable {D}

/-- The zero family of operators is `0` on each `D.principalForms V`. -/
@[simp] lemma zero_apply : (@OfNat.ofNat D.OperatorFamily 0 _) V = 0 := rfl

/-- The unit family of operators is the identity on each `D.principalForms V`. -/
@[simp] lemma one_apply : (@OfNat.ofNat D.OperatorFamily 1 _) V = 1 := rfl

/-- The sum of two families of operators acts on `V` as the sum `S V + T V`. -/
@[simp] lemma add_apply (S T : D.OperatorFamily) :
    HAdd.hAdd (α := D.OperatorFamily) @S @T V = S V + T V := rfl

/-- The product of two families of operators acts on `V` as the product `S V * T V`. -/
@[simp] lemma mul_apply (S T : D.OperatorFamily) :
    HMul.hMul (α := D.OperatorFamily) @S @T V = S V * T V := rfl

/-- The scalar multiple `c • T` of a family of operators acts on `V` as `c • T V`. -/
@[simp] lemma smul_apply (c : ℂ) (T : D.OperatorFamily) :
    HSMul.hSMul (β := D.OperatorFamily) c @T V = c • T V := rfl

/-- The difference of two families of operators acts on `V` as the difference `S V - T V`. -/
@[simp] lemma sub_apply (S T : D.OperatorFamily) :
    HSub.hSub (α := D.OperatorFamily) @S @T V = S V - T V := rfl

end OperatorFamily

/-- The spherical Hecke operators away from `M`: the families `T` of operators `T V` on the forms of
principal level of all hermitian spaces `V` that are given by one spherical element `a` of the group
algebra of `G^M = D.offLevelGroup`. -/
def heckeAlgebra : Subalgebra ℂ D.OperatorFamily where
  carrier := {T | ∃ a ∈ D.sphericalAlgebra,
    ∀ {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s) (y : D.principalForms V),
      (T V y).val = (V.formRep (typeKernel D.paramW s)).asAlgebraHom
        (mapDomain D.offLevelGroup.subtype a) y}
  mul_mem' := by
    rintro S T ⟨a, ha, hS⟩ ⟨b, hb, hT⟩
    exact ⟨a * b, mul_mem ha hb,
      fun V y ↦ by
        simp only [mapDomain_mul, map_mul, mul_apply_eq_comp, OperatorFamily.mul_apply, hS, hT]⟩
  add_mem' := by
    rintro S T ⟨a, ha, hS⟩ ⟨b, hb, hT⟩
    exact ⟨a + b, add_mem ha hb, fun V y ↦ by simp [mapDomain_add, hS, hT]⟩
  algebraMap_mem' c := ⟨c • 1, D.sphericalAlgebra.smul_mem (one_mem _) c,
    fun V y ↦ by simp [one_def, Algebra.algebraMap_eq_smul_one]⟩

/-- Let `G^M = D.offLevelGroup` be the group of the finite adelic elements that are `1` at the
chosen places above the level `M`. A family `T` of operators on the forms of principal level of all
hermitian spaces `V` lies in the Hecke algebra if and only if one spherical element acts as `T V`
for every `V`. -/
lemma mem_heckeAlgebra
    {T : ∀ {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s), End ℂ (D.principalForms V)} :
    (fun {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s) ↦ T V) ∈ D.heckeAlgebra ↔
      ∃ a ∈ D.sphericalAlgebra,
        ∀ {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s) (y : D.principalForms V),
          (T V y).val = (V.formRep (typeKernel D.paramW s)).asAlgebraHom
            (mapDomain D.offLevelGroup.subtype a) y := Iff.rfl

/-- Let `G^M = D.offLevelGroup` be the group of the elements of `G_f` that are `1` at the chosen
places, the prime divisors of `D.piM`. Let `a` be a spherical element of its group algebra. Then `a`
gives a member `T` of the Hecke algebra `D.heckeAlgebra`. On each hermitian space `V` with signs `s`
at the infinite places, `T` acts on `D.principalForms V` as `a` does through `V.formRep`. -/
lemma exists_heckeAlgebra_eq_asAlgebraHom {a : ℂ[D.offLevelGroup]} (ha : a ∈ D.sphericalAlgebra) :
    ∃ T : D.heckeAlgebra,
      ∀ {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s) (y : D.principalForms V),
        (T.val V y).val = (V.formRep (typeKernel D.paramW s)).asAlgebraHom
          (mapDomain D.offLevelGroup.subtype a) y := by
  have h_level {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s) :
      mapDomain D.offLevelGroup.subtype a ∈
        levelAlgebra (V.formRep (typeKernel D.paramW s)) D.chosenLevel :=
    universalLevelAlgebra_le _ _ (D.mem_sphericalAlgebra.1 ha)
  let T {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s) : End ℂ (D.principalForms V) :=
    ((V.formRep (typeKernel D.paramW s)).asAlgebraHom
      (mapDomain D.offLevelGroup.subtype a)).restrict (mem_levelAlgebra.1 (h_level V))
  -- By the definition of the restriction, each operator of this family acts as the element.
  exact ⟨⟨T, D.mem_heckeAlgebra.2 ⟨a, ha, fun _ _ ↦ rfl⟩⟩, fun _ _ ↦ rfl⟩

/-- An element `g` of `D.chosenGL` acts on forms of principal level through its integral lift
`liftResidue g` to `G_f`. -/
lemma coe_principalRep_apply (g : D.chosenGL) (y : D.principalForms V) :
    (D.principalRep V g y).val = V.formRep (typeKernel D.paramW s) (liftResidue g).val y := rfl

/-- The lift to the group algebra of `G_f` of an element of the group algebra of the finite group
`D.chosenGL`: each group element is replaced by an integral lift that is `1` off `M`. -/
def liftGroupAlgebra (x : ℂ[D.chosenGL]) : ℂ[Gf D.E D.RowIndex] :=
  mapDomain (fun g ↦ (liftResidue g).val) x

lemma liftGroupAlgebra_add (x x' : ℂ[D.chosenGL]) :
    D.liftGroupAlgebra (x + x') = D.liftGroupAlgebra x + D.liftGroupAlgebra x' := mapDomain_add ..

/-- An element `x` of the group algebra of `D.chosenGL` acts on forms of principal level through its
lift to the group algebra of `G_f`. -/
lemma coe_principalRep_asAlgebraHom_apply (x : ℂ[D.chosenGL]) (y : D.principalForms V) :
    ((D.principalRep V).asAlgebraHom x y).val =
      (V.formRep (typeKernel D.paramW s)).asAlgebraHom (D.liftGroupAlgebra x) y := by
  induction x using induction_linear with
  | zero => simp [liftGroupAlgebra]
  | add x x' hx hx' => simp [liftGroupAlgebra_add, hx, hx']
  | single g c => simp [liftGroupAlgebra, coe_principalRep_apply]

/-- The integral lift `liftResidue g` of `g : D.chosenGL` normalises the principal level
`D.chosenLevel`. So in every representation `ρ` of `G_f` it maps `levelSpace ρ D.chosenLevel`, the
vectors fixed by that level, into itself. -/
lemma liftResidue_apply_mem_levelSpace {M : Type} [AddCommGroup M] [Module ℂ M]
    {ρ : Representation ℂ (Gf D.E D.RowIndex) M} (g : D.chosenGL) {y : M}
    (hy : y ∈ levelSpace ρ D.chosenLevel) :
    ρ (liftResidue g).val y ∈ levelSpace ρ D.chosenLevel := by
  -- The representation `levelRep` of `D.chosenGL` on these vectors lets `g` act by
  -- `ρ (liftResidue g)`.
  let π : Representation ℂ D.chosenGL (levelSpace ρ D.chosenLevel) :=
    levelRep ρ (1 : (⊥ : Subgroup D.chosenGL) →* ℂ) (.id D.chosenGL) (by simp)
  exact (π g ⟨y, hy⟩).prop

/-- The lift to `G_f` of an element of the group algebra of `D.chosenGL` keeps the vectors fixed by
the principal level `D.chosenLevel` in every representation. -/
lemma liftGroupAlgebra_mem_universalLevelAlgebra (x : ℂ[D.chosenGL]) :
    D.liftGroupAlgebra x ∈ universalLevelAlgebra ℂ D.chosenLevel := by
  induction x using induction_linear with
  | zero => simp [liftGroupAlgebra]
  | add x x' hx hx' => simpa only [liftGroupAlgebra_add] using add_mem hx hx'
  | single g c =>
    refine mem_universalLevelAlgebra.2 fun M _ _ ρ ↦ mem_levelAlgebra.2 fun y hy ↦ ?_
    simpa [liftGroupAlgebra] using smul_mem _ c (D.liftResidue_apply_mem_levelSpace g hy)

/-- Let `D.chosenGL` be the finite group `∏ GL(𝔽_w)` over the chosen places `w` above the two primes
of the level `M`, with `𝔽_w` the residue field and rows indexed by `D.RowIndex`. The action of every
`x` of its group algebra commutes with every member `T` of `D.heckeAlgebra`, the spherical Hecke
operators away from `M`, which are given by elements of `G_f` that are `1` at the chosen places. -/
lemma commute_heckeAlgebra_principalRep (T : D.heckeAlgebra) (x : ℂ[D.chosenGL]) :
    Commute (T.val V) ((D.principalRep V).asAlgebraHom x) := by
  obtain ⟨a, -, ha⟩ := D.mem_heckeAlgebra.1 T.prop
  refine Representation.commute_asAlgebraHom_of_forall_commute _ (fun g : D.chosenGL ↦ ?_) x
  -- `T` acts as `A`, from `G^M`, and `g` as `ρ (liftResidue g).val`, whose lift `liftResidue g` is
  -- `1` off `M`; these commute.
  set ρ := V.formRep (typeKernel D.paramW s)
  let A : End ℂ (V.Form (typeKernel D.paramW s)) :=
    ρ.asAlgebraHom (mapDomain D.offLevelGroup.subtype a)
  have h_comm : Commute (ρ (liftResidue g).val) A :=
    commute_asAlgebraHom_mapDomain_trivialOn ρ (liftResidue_mem_supportedOn g) a
  ext y : 2
  calc ((T.val V * D.principalRep V g) y).val = A (ρ (liftResidue g).val y) := by
        rw [mul_apply_eq_comp, ha, D.coe_principalRep_apply]
    _ = ρ (liftResidue g).val (A y) := by rw [← mul_apply_eq_comp, ← h_comm.eq, mul_apply_eq_comp]
    _ = ((D.principalRep V g * T.val V) y).val := by
        rw [mul_apply_eq_comp, D.coe_principalRep_apply, ha]

/-- A spherical Hecke operator away from `M` preserves the good forms of `V`, the image of the
idempotent `D.e₀` in the forms of principal level. This is the resulting action of the Hecke
algebra on the good forms. -/
def heckeOnGood : D.heckeAlgebra →* End ℂ (D.goodForms V) where
  toFun T := (T.val V).restrict <| by
    -- The good forms are the range of `e₀`, which commutes with `T`.
    rintro _ ⟨y, rfl⟩
    exact ⟨T.val V y, LinearMap.congr_fun (D.commute_heckeAlgebra_principalRep V T D.e₀).eq.symm y⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- On good forms a member of the Hecke algebra acts as it does on the forms of principal level. -/
lemma coe_heckeOnGood_apply (T : D.heckeAlgebra) (y : D.goodForms V) :
    (D.heckeOnGood V T y).val = T.val V y := rfl

end Data

end New

end
