module

public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.Jacobson.Basic
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Ideal.Finsupp
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.NumberTheory.Padics.Complex.Basic
import TauCeti.RingTheory.AdicCompletion.Finite
public import Comparison.Lib.Speed
public import Comparison.Lib.General.Algebra.AdicCompletion

/-! # `Galois.Proof.Lib.General.Algebra.AdicCompletion`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Galois.Proof.Lib.General.Algebra.AdicCompletion`, split out of it in the layered
refactor (stage 3). See `Galois.Proof.Lib.General.Algebra.AdicCompletion` for the overview. -/

@[expose] public section

noncomputable section

/-!
## p-adic normed fields and divisibility by powers of π

* `New.PadicField`: normed fields over `ℚ_[p]`. `New.norm_p_eq_inv` gives the norm of `p` there,
  and `Nat.Coprime.norm_natCast_eq_one` that of natural numbers prime to `p`.
* `New.valRingCp`: the ring of integers of `ℂ_p`, a valuation ring with fraction field `ℂ_p`.
* `New.pow_dvd_of_map`, `New.eq_of_forall_pow_dvd_sub`, `New.isUnit_of_dvd_sub`: divisibility by
  powers of `π`, and its use in `π`-adically separated or complete rings.
-/

namespace New

open Ideal Padic

/-- The statement that p is prime, as a class that fixes the prime p in scope. -/
class ThePrime (p : outParam ℕ) : Prop extends Fact p.Prime

/-! ### Normed fields over `ℚ_[p]` -/

/-- For a prime ℓ, a choice of ring isomorphism ιℓ from ℂ to the algebraic closure of Q_ℓ. -/
class PadicIso (ℓ : outParam ℕ) [Fact ℓ.Prime] where
  /-- A ring isomorphism from ℂ to the algebraic closure of ℚ_ℓ. -/
  ιℓ : ℂ ≃+* PadicAlgCl ℓ

export PadicIso (ιℓ)

variable {R : Type*} (N : Type*) [CommRing R] [AddCommGroup N] [Module R N] {π x y : R}
  {p n : ℕ} [Fact p.Prime] {F : Type*} [NormedField F] [PadicField F p] {S : Type*} [CommRing S]

/-! ### Divisibility by powers and adic completeness -/

/-- In a ring that is separated for `(π)`, two elements congruent modulo every power of `π` are
equal. -/
lemma eq_of_forall_pow_dvd_sub (π : R) [IsHausdorff (span {π}) R]
    (h_dvd : ∀ n : ℕ, π ^ n ∣ x - y) : x = y :=
  IsHausdorff.eq_iff_smodEq.2 fun n ↦ (TauCeti.sModEq_span_singleton_pow_iff ..).2 (h_dvd n)

/-- In a ring that is complete for `(π)`, an element congruent to a unit modulo `π` is a unit. -/
@[stacks 05GI "(1), for a ring complete for a principal ideal"]
lemma isUnit_of_dvd_sub [IsAdicComplete (span {π}) R] (hy : IsUnit y) (h_dvd : π ∣ x - y) :
    IsUnit x := by
  -- The difference lies in the Jacobson radical, and adding such an element preserves units.
  have h_jac : x - y ∈ Ring.jacobson R :=
    IsAdicComplete.le_jacobson (span {π}) (mem_span_singleton.2 h_dvd)
  simpa using (TauCeti.Ring.isUnit_add_iff_of_mem_jacobson h_jac).2 hy

omit [Fact p.Prime] in
/-- An `S`-algebra that is `p`-adically complete as a ring is `p`-adically complete as an
`S`-module. -/
lemma isAdicComplete_over_base [Algebra S R] (h_complete : IsAdicComplete (span {(p : R)}) R) :
    IsAdicComplete (span {(p : S)}) R :=
  (IsAdicComplete.map_algebraMap_iff (S := R) (span {(p : S)}) R).1
    (by simpa [map_span] using h_complete)

/-- The valuation −log_ℓ|x| in [0, ∞], normalised by v(ℓ) = 1; it is ∞ at 0, and 0 for |x| ≥ 1. -/
def ellVal {ℓ : ℕ} [Fact ℓ.Prime] (x : PadicAlgCl ℓ) : ENNReal :=
  if ‖x‖ = 0 then ⊤ else ENNReal.ofReal (-Real.logb ℓ ‖x‖)

end New

/-! ## Ring maps to a p-adically separated ring that agree on a dense set -/

/-- Let `F` and `G` be ring maps from `A` to a `p`-adically separated ring `R`. If every element of
`A` is congruent, modulo each power of `p`, to an element on which `F` and `G` agree, then
`F = G`. -/
lemma New.Adic.ringHom_ext_of_approx {p : ℕ} {A R : Type*} [CommRing A] [CommRing R]
    [IsHausdorff (.span {(p : R)}) R] {F G : A →+* R}
    (h_approx : ∀ (a : A) (n : ℕ), ∃ b : A, F b = G b ∧ (p : A) ^ n ∣ a - b) : F = G := by
  refine F.ext fun a ↦ eq_of_forall_pow_dvd_sub p fun n ↦ ?_
  obtain ⟨b, hb, c, hc⟩ := h_approx a n
  have h_diff : F a - G a = (p : R) ^ n * (F c - G c) := by
    simp [sub_eq_iff_eq_add.mp hc, hb, mul_sub]
  exact ⟨F c - G c, h_diff⟩

namespace New

/-!
## Maps of adic completions and monoid actions by ring endomorphisms

* `New.PrincipalCompletion R π`: the `π`-adic completion of a ring `R`.
* `New.Adic.pow_dvd_iff_evalₐ_eq_zero`, `New.Adic.exists_approx`, `New.Adic.pow_dvd_iff`,
  `New.Adic.eq_zero_of_forall_pow_dvd`: the `π`-adic completion of `R` in terms of divisibility by
  powers of `π`.
* `New.actionOfHoms`, `New.extendAction`, `New.locAction`, `New.wittAction`: an action of a monoid
  `M` by ring endomorphisms, from a multiplicative family, and its extension along a ring map, to a
  localisation and to Witt vectors.
-/

section RingActions

open Ideal MulSemiringAction AdicCompletion IsLocalization Algebra algebraMap

variable (M : Type*) {R : Type*} {S : Type*} [Monoid M] [CommRing R] [MulSemiringAction M R]
  [CommRing S] {I : Ideal R} {J : Ideal S} (f : R →+* S) {π : R}

/-- For a ring homomorphism f: R → S carrying the ideal I into J, the induced ring homomorphism
from the I-adic completion of R to the J-adic completion of S. -/
@[irreducible]
def adicMap (h : I ≤ comap f J) : AdicCompletion I R →+* AdicCompletion J S :=
  -- the component in `S / J ^ n` is the image of the component in `R / I ^ n`
  liftRingHom J
    (fun n ↦ (quotientMap (J ^ n) f (by grw [← le_comap_pow, ← h])).comp (evalₐ I n).toRingHom)
    fun {m n} hmn ↦ by
      -- these components are compatible because those of `x` are
      ext x
      obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective I R x
      have h_sub : a n - a m ∈ I ^ m := by simpa using SModEq.sub_mem.1 (a.property hmn).symm
      simpa [Quotient.factorPow, Ideal.Quotient.eq] using
        le_comap_pow f m (pow_right_mono h m h_sub)

/-- For a ring map `f : R → S` carrying the ideal `I` into `J`, the component of `adicMap f h x` in
`S / J ^ n` is the image of the component of `x` in `R / I ^ n`. -/
@[simp]
lemma evalₐ_adicMap (h : I ≤ comap f J) (n : ℕ) (x : AdicCompletion I R) :
    evalₐ J n (adicMap f h x) = quotientMap (J ^ n) f (by grw [h, le_comap_pow]) (evalₐ I n x) := by
  rw [adicMap, evalₐ_liftRingHom]
  rfl

/-- For a ring map `f : R → S` carrying `I` into `J`, the induced map `adicMap f h` of adic
completions sends the image of `x : R` to the image of `f x`. -/
@[simp]
lemma adicMap_algebraMap (h : I ≤ comap f J) (x : R) :
    adicMap f h (x : AdicCompletion I R) = (f x : AdicCompletion J S) :=
  ext_evalₐ (by simp)

variable {A : Type*} {B : Type*} [CommRing A] [CommRing B] [Algebra A R]
  (i : R →+* B) (f : M → B →+* B) (m : M)

/-! ### Actions of a monoid by ring endomorphisms -/

/-- The action of a monoid M on a ring B by ring endomorphisms given by a family f(m) with f(1)
the identity and f(ab) = f(a)∘f(b). -/
abbrev actionOfHoms (h_one : f 1 = 1) (h_mul : ∀ a b : M, f (a * b) = f a * f b) :
    MulSemiringAction M B :=
  { MulSemiringAction.compHom B { toFun := f, map_one' := h_one, map_mul' := h_mul } with
    smul := fun m ↦ f m }

/-- The M-action on B given by endomorphisms f(m) compatible with the action on R along i: R →
B, when endomorphisms of B are determined on the image of i. -/
abbrev extendAction (hf : ∀ (m : M) (a : R), f m (i a) = i (m • a))
    (h_ext : ∀ {F G : B →+* B}, (∀ a : R, F (i a) = G (i a)) → F = G) :
    MulSemiringAction M B :=
  actionOfHoms M f (h_ext (by simp [hf])) fun a b ↦ h_ext (by simp [hf, mul_smul])

/-- The action of M on the localisation B of R away from x extending the action on R, given that
each m sends x to an element invertible in B. -/
abbrev locAction (x : R) [Algebra R B] [Away x B]
    (h_unit : ∀ m : M, IsUnit ((algebraMap R B).comp (toRingHom M R m) x)) :
    MulSemiringAction M B :=
  extendAction M (algebraMap R B) (fun m ↦ Away.lift x (h_unit m)) (by simp) fun h_eq ↦
    ringHom_ext (Submonoid.powers x) (RingHom.ext h_eq)

/-- A ring action of `M` on `R` induces an action of `M` on the Witt vectors `WittVector p R`. Each
element acts by mapping Witt vector coordinates through its ring endomorphism of `R`. -/
instance (priority := 50) wittAction (p : ℕ) [Fact p.Prime] :
    MulSemiringAction M (WittVector p R) :=
  actionOfHoms M (WittVector.map <| toRingHom M R ·) (by aesop) (by aesop (add simp mul_smul))

variable {M} [SMul M A]

instance instSMulDistribClass_lib : SMulDistribClass M R R := ⟨smul_mul'⟩

/-- In a tower `A → B → R` with actions of `M`, if the actions on `A` and `B` are compatible and
the map `B → R` is equivariant, then the actions on `A` and `R` are compatible. -/
lemma smulDistribClass_of_tower [Algebra A B] [Algebra B R] [IsScalarTower A B R]
    [MulSemiringAction M B] [SMulDistribClass M A B]
    (h_equiv : ∀ {m : M} (b : B), m • (b : R) = ↑(m • b)) :
    SMulDistribClass M A R where
  smul_distrib_smul m a r := by
    simp [smul_def, IsScalarTower.algebraMap_apply A B R, h_equiv]

/-- The `π`-adic completion of a ring `R`: its completion at the principal ideal `(π)`. -/
abbrev PrincipalCompletion.{u} (R : Type u) [CommRing R] (π : R) : Type u :=
  AdicCompletion (span {π}) R

namespace Adic

variable (x : PrincipalCompletion R π)

/-! ### The completion at a principal ideal -/

/-- For an element `π` of a commutative ring `R`, an element `x` of the `π`-adic completion
(`PrincipalCompletion R π`, that is `AdicCompletion (span {π}) R`) is divisible by the image of
`π ^ n` if and only if its image in `R / π ^ n` is zero. -/
@[local simp]
lemma pow_dvd_iff_evalₐ_eq_zero (n : ℕ) :
    (π : AdicCompletion (span {π}) R) ^ n ∣ x ↔ evalₐ (span {π}) n x = 0 := by
  -- Mathlib: for a finitely generated ideal `I`, the kernel of the `n`-th component is `I ^ n • ⊤`.
  have h_ker : span {π} ^ n • (⊤ : Submodule R (AdicCompletion (span {π}) R)) =
      LinearMap.ker (eval (span {π}) R n) := pow_smul_top_eq_ker_eval ⟨{π}, by simp⟩
  simpa [evalₐ, -quotientEquivAlgOfEq_coe_eq_factorₐ, span_singleton_pow, map_span,
    mem_span_singleton] using! SetLike.ext_iff.1 h_ker x

/-- Every element of the `π`-adic completion is congruent modulo `π ^ n` to an element of `R`. -/
lemma exists_approx (n : ℕ) : ∃ y : R, (π : AdicCompletion (span {π}) R) ^ n ∣ x - y :=
  ⟨(evalₐ (span {π}) n x).out, by simp⟩

variable {x} {X : Type*} [AddCommGroup X] [Module R X]

lemma isAdicComplete :
    IsAdicComplete (span {(π : PrincipalCompletion R π)}) (PrincipalCompletion R π) := by
  simpa [map_span] using isAdicComplete_self (span {π}) ⟨{π}, by simp⟩

/-- Let `X` be a module over a commutative ring `R`. If a natural number `n` acts injectively on
`X`, then it acts injectively on the `n`-adic completion of `X`. -/
lemma isSMulRegular_completion {n : ℕ} (h_reg : IsSMulRegular X n) :
    IsSMulRegular (AdicCompletion (span {(n : R)}) X) n := by
  -- Multiplication by `n` is an isomorphism `e` of `X` onto `n X`. On completions it becomes
  -- the isomorphism induced by `e` followed by the injection of the completion of `n X`.
  let J : Ideal R := span {(n : R)}
  have h_range : LinearMap.range (n : Module.End R X) = J ^ 1 • ⊤ := by
    ext
    simp [J, Submodule.ideal_span_singleton_smul, Submodule.pointwise_smul_def,
      Nat.cast_smul_eq_nsmul]
  let e : X ≃ₗ[R] ↥(J ^ 1 • (⊤ : Submodule R X)) :=
    .ofInjective (n : Module.End R X) h_reg ≪≫ₗ .ofEq _ _ h_range
  -- both sides are determined by their effect on Cauchy sequences, where they agree termwise
  have h_comp : ofPowSMul J X 1 ∘ congr J e = fun x ↦ n • x := map_ext _ fun _ ↦ rfl
  rw [IsSMulRegular, ← h_comp]
  exact (ofPowSMul_injective _ 1).comp (congr _ e).injective

end Adic

end RingActions

end New

end
