module

import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.Sheaves.Presheaf
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
public import Twist.Lib.General.LinearAlgebra.BlockEmbeddings
public import Strip.Lib.Weil.Lift
public import Strip.Lib.ClassField.HeckeL.EulerProduct
import Strip.Lib.ClassField.HeckeCharacter.SplitTameCharacters
import Strip.Lib.ClassField.HeckeL.ContinuationAtOne
import Strip.Lib.General.LinearAlgebra.HermiteForm
import Strip.Lib.Weil.DualPair.FiniteAction
public import Strip.Lib.Weil.Unramified.HeckeTransfer

/-! # `Strip.Lib.Weil.Unramified.HeckeTransfer`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.Weil.Unramified.HeckeTransfer`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Weil.Unramified.HeckeTransfer` for the overview. -/

@[expose] public section

namespace New

open Matrix Fintype WeilData AutChar HeckeChar Valued Space G CharUnramifiedAt
open Finset hiding card

section Transfer

variable {E n m W Z : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] {w : FinPlace E} [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
  {π : Representation ℂ (Gf E n) W} {a b : AutChar E} {k : ℕ}

/-! ### Hecke polynomials as sums over subspaces of the residue space -/

lemma FinPlace.coe_q_eq_sq_sqrt : (w.q : ℂ) = √w.q ^ 2 := mod_cast by simp

@[simp]
lemma HeckeChar.norm_atUniformizer (χ : HeckeChar E) (w : FinPlace E) : ‖χ.atUniformizer w‖ = 1 :=
  Circle.norm_coe _

namespace SiegelWeil

variable [WeilData E]
  {s : n → ℤˣ} {t : m → ℤˣ} {S : Space E n s} {T : Space E m t} {f : 𝒮 (S.hom T)} {p : ℂ → ℂ}

/-! ### Transfer through equivariant maps and lifts -/

/-- Hecke transfer through the transposed theta lift, which sends functions on the group of T to
functions on the group of S. Let w be split of norm q, S of rank n, T of rank m = n + k, and a, b
unramified at w̄. Let f be a vacuum at w̄, that is, fixed by the averaging operator `projOn {w̄}`
over integral vectors at w and w̄, and let y be automorphic of rapid decay on the group of T and,
for right translation `finRightRep` by the finite adelic group, K_w-fixed. Then the lift F of y is
K_w-fixed, and the lift of P_w(X) y is ∏_{l<k}(1 − q^l αX) · P_w(q^k αβ⁻¹X) F. Here
P_w(X) = ∑_{i ≤ rank} (−X)^i q^{i choose 2} T_{w,i} is `New.heckePolyOp`,
α = `a.frobValue n (star w)` and β = `b.frobValue m (star w)` (χ(ϖ_{w̄}) q^{N/2} for the Hecke
character χ attached to a, resp. b, in rank N = n, resp. m). -/
lemma lift_swap_heckePolyOp (hk : card m = card n + k) (hw : w.IsSplit)
    (ha : CharUnramifiedAt a.baseChange.finPart (star w))
    (hb : CharUnramifiedAt b.baseChange.finPart (star w))
    (hf : (S.hom T).projOn {star w} f = f) {y : G E t → ℂ} (hy_rapid : y ∈ T.rapidFunctions)
    (hy_sph : y ∈ sphericalAt (finRightRep E t) w) :
    lift (pairThetaKer S T a b).swap f y ∈ sphericalAt (finRightRep E s) w ∧
    ∀ X : ℂ,
      lift (pairThetaKer S T a b).swap f (heckePolyOp (finRightRep E t) hw X y) =
        qPochhammer w.q k (a.frobValue n (star w) * X) •
          heckePolyOp (finRightRep E s) hw
            (w.q ^ k * a.frobValue n (star w) / b.frobValue m (star w) * X)
            (lift (pairThetaKer S T a b).swap f y) := by
  -- The groups change roles. The Hecke polynomial of `T` moves from `y` to the datum `f`, from `w`
  -- to `star w`, where the identity for the vacuum turns it into the polynomial of `S` at `w`.
  set Θ : ThetaKernel (𝒮 (S.hom T)) T S := (pairThetaKer S T a b).swap
  let ρ : Representation ℂ (Gf E m) T.rapidFunctions.toSubmodule :=
    T.rapidFunctions.toRepresentation
  lift y to T.rapidFunctions.toSubmodule using hy_rapid
  -- The map `Θ.liftBilin` that sends a datum to the operator `y ↦ lift Θ f y` is equivariant.
  have h_equiv (g : Gf E n) (h : Gf E m) :
      Θ.liftBilin (pairWeil S T a b ((1, g), 1, h) f) =
        Representation.linHom 1 (finRightRep E s) g (ρ.linHom 1 h (Θ.liftBilin f)) := by
    ext ⟨v, hv_aut, hv_rapid⟩ x
    change lift Θ (Θ.ω ((1, h), (1, g)) f) v x =
      lift Θ f (fun u : G E t ↦ v (u * (1, h⁻¹))) (x * (1, g))
    rw [Θ.lift_equivariant (hv_aut.comp_mul_right (1, h⁻¹)) f (1, h) (1, g) x]
    simp [mul_assoc, Prod.mk_one_one]
  obtain ⟨h_source, h_target, h_transfer⟩ :=
    hecke_transfer_of_equivariant hk ha hb hw.star hf Θ.liftBilin
      (Representation.linHom 1 (finRightRep E s)) (ρ.linHom 1) h_equiv
  rw [sphericalAt, maxCompactAt, Gf.supportedOn_star] at h_source h_target
  have h_sph : Θ.liftBilin f y ∈ sphericalAt (finRightRep E s) w :=
    fun κ ↦ LinearMap.congr_fun (h_source κ) y
  refine ⟨h_sph, fun X ↦ ?_⟩
  set X' : ℂ := w.q ^ k * a.frobValue n (star w) / b.frobValue m (star w) * X
  have hy_sph' : y ∈ sphericalAt ρ w := fun κ ↦ Subtype.ext (hy_sph κ)
  have h_coe : heckePolyOp (finRightRep E t) hw X y = ↑(heckePolyOp ρ hw X y) :=
    (map_heckePolyOp (Submodule.subtype _) X fun _ _ ↦ rfl).symm
  -- Evaluation of an operator at a function is an invariant pairing.
  have h_adjoint : Θ.liftBilin f (heckePolyOp ρ hw X y) =
      heckePolyOp (ρ.linHom 1) hw.star X (Θ.liftBilin f) y :=
    heckePolyOp_adjoint hw .applyₗ hy_sph' h_target (by simp) X
  have h_vacuum : heckePolyOp (ρ.linHom 1) hw.star X (Θ.liftBilin f) =
      qPochhammer w.q k (a.frobValue n (star w) * X) •
        heckePolyOp (Representation.linHom 1 (finRightRep E s)) hw X' (Θ.liftBilin f) := by
    simpa [X'] using h_transfer X
  -- Evaluation at `y` commutes with the action of the group of `S` on the values.
  have h_eval : heckePolyOp (Representation.linHom 1 (finRightRep E s)) hw X' (Θ.liftBilin f) y =
      heckePolyOp (finRightRep E s) hw X' (Θ.liftBilin f y) :=
    map_heckePolyOp (.applyₗ y) X' (by simp)
  rw [h_coe]
  change Θ.liftBilin f (heckePolyOp ρ hw X y) =
    qPochhammer w.q k (a.frobValue n (star w) * X) •
      heckePolyOp (finRightRep E s) hw X' (Θ.liftBilin f y)
  rw [h_adjoint, h_vacuum, LinearMap.smul_apply, h_eval]

/-- Let S and T be hermitian spaces of ranks n and m = n + k, and let a, b be automorphic characters
whose base changes are unramified at the split place w of norm q. Let f in 𝒮(Hom(S, T)) be fixed by
`projOn {w}`, and let ω = `New.pairWeil` S T a b, (g, h) ↦ a(det h) b(det g)⁻¹ ω(x ↦ hxg⁻¹). Let B :
M × W → Z be bilinear, where M is a submodule containing f, with ω(g, h)f ∈ M and ρ(h)B(f,
v) = B(ω(g, h)f, π(g)v) for finite g, h. If v is spherical at w and each Hecke polynomial
`New.heckePolyOp`(X) acts on it by p(X), then B(f, v) is spherical at w with eigenvalue
∏_{l<k}(1 − q^l αX) · p(q^k αβ⁻¹X). Here α = `a.frobValue n w`, β = `b.frobValue m w`, and
`c.frobValue N w` = χ(ϖ_w) q^{N/2} with χ(x) = c(x/x̄) υ(x)^{−N}. -/
lemma hasHeckePolynomial_of_pairing (hk : card m = card n + k)
    (ha : CharUnramifiedAt a.baseChange.finPart w) (hb : CharUnramifiedAt b.baseChange.finPart w)
    (hw : w.IsSplit) (hf : (S.hom T).projOn {w} f = f)
    {ρ : Representation ℂ (Gf E m) Z} {M : Submodule ℂ (𝒮 (S.hom T))} (B : M →ₗ[ℂ] W →ₗ[ℂ] Z)
    (hfM : f ∈ M)
    (hB : ∀ (g : Gf E n) (h : Gf E m) (v : W), ∃ Ψ : M,
      Ψ.val = pairWeil S T a b ((1, g), 1, h) f ∧ ρ h (B ⟨f, hfM⟩ v) = B Ψ (π g v))
    {v : W} (hv : HasHeckePolynomial π hw p v) :
    HasHeckePolynomial ρ hw
      (fun X : ℂ ↦
        qPochhammer w.q k (a.frobValue n w * X) *
          p (w.q ^ k * a.frobValue n w / b.frobValue m w * X))
      (B ⟨f, hfM⟩ v) := by
  obtain ⟨hv_sph, hv_hecke⟩ := hv
  obtain ⟨h_sph, h_hecke⟩ := hecke_transfer_of_pairing hk ha hb hw hf B hfM hB hv_sph
  exact ⟨h_sph, by simpa [hv_hecke, mul_smul] using h_hecke⟩

/-- Let w be split with norm q, let S have rank n and T rank m = n + k, and let a and b be
unramified at w. Let f in 𝒮(Hom(S, T)) be fixed by P^{w} (`projOn {w}`) and be an arrow e → e'
(`New.IsArrow`) for the theta kernel `pairThetaKer S T a b`, where e, e' are functions on G_∞. If
the form y of type e is spherical at w with Hecke eigenvalue p(X), so is its lift `formLift … f y`
(the theta lift, a pairing of data and forms, equivariant for `formRep` because f is an arrow), with
eigenvalue ∏_{l<k}(1 − q^l αX)·p(q^k αβ⁻¹X), where α = `a.frobValue n w` and
β = `b.frobValue m w`. -/
lemma hasHeckePolynomial_formLift (hk : card m = card n + k)
    (ha : CharUnramifiedAt a.baseChange.finPart w) (hb : CharUnramifiedAt b.baseChange.finPart w)
    (hw : w.IsSplit) (hf : (S.hom T).projOn {w} f = f)
    {e : GInf E s → ℂ} {e' : GInf E t → ℂ} {y : S.Form e}
    (hA : IsArrow (pairThetaKer S T a b) e e' f) (hy : HasHeckePolynomial (S.formRep e) hw p y) :
    HasHeckePolynomial (T.formRep e') hw
      (fun X : ℂ ↦
        qPochhammer w.q k (a.frobValue n w * X) *
          p (w.q ^ k * a.frobValue n w / b.frobValue m w * X))
      (formLift (pairThetaKer S T a b) e e' f y) := by
  -- The theta lift is a pairing defined on all data, invariant by `IsArrow.formRep_formLift`.
  exact hasHeckePolynomial_of_pairing hk ha hb hw hf
    ((formLift (pairThetaKer S T a b) e e').domRestrict ⊤) Submodule.mem_top
    (by simp [← hA.formRep_formLift]) hy

end SiegelWeil

end Transfer

end New
