module

public import Strip.Lib.SiegelWeil.RallisInner.SharpData
public import Galois.Interface.New.Spanning.Multiplicities.HeckeEigensystems
public import Strip.Lib.Adelic.AutomorphicForms.AutomorphicAsAlgebraic
public import Galois.Interface.New.Determinant.Norms.VectorKernel
import Strip.Lib.GLn.SchurModule.SchurNorm
import Strip.Lib.General.Groups.IndexOfProduct
import Galois.Interface.New.OneLift.HeckeValues.CharacterLift
public import Twist.New.Determinant.Norms.AdjointThetaLift
public import Twist.Lib.Adelic.AutomorphicForms.PAdicGauge
public import Twist.Lib.General.Algebra.LevelModulus
public import Galois.Interface.Lib.Weil.Unramified.HeckeTransfer
public import Galois.Interface.New.UpperBound.Objects.AuxiliaryPair
public import Twist.New.UpperBound.Objects.Rows
public import Galois.Interface.Lib.Adelic.AutomorphicForms.AutomorphicAsAlgebraic
public import Galois.Interface.Lib.Weil.Lift

/-! # `Twist.New.Determinant.Norms.AdjointThetaLift`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Twist.New.Determinant.Norms.AdjointThetaLift`, split out of it in the layered
refactor (stage 3). See `Twist.New.Determinant.Norms.AdjointThetaLift` for the overview. -/

@[expose] public section

noncomputable section

namespace New

/-!
## The theta lift of a descent pair as an equivariant map of forms

* `New.DescentPair.normalizedDescent_mul_eq_normalizedDescent_formAction`: the descent θ turns the
  action `New.DescentPair.formAction` into right translation by the stabiliser of the standard
  lattice.
* `New.DescentPair.thetaLift`, `New.Data.singleLift`: the lifts, with their equivariance.
-/

section ThetaLift

open Set MulChar Space stdLevel DescentPair

variable {E r n : Type} [Field E] [CMType E] [WeilData E] [Fintype r] [DecidableEq r] [Fintype n]
  [DecidableEq n] (O : DescentPair E r n)

omit [WeilData E] in
/-- An element `s` of the finite group of the chosen places acts on a form on `V` as
`∏_w ψ_w(det s_w)` times translation by the lift of the family `diag(s_w, 1)`, whose block `s_w`
sits on the rows `O.incl`, the embedding of the indices of `W` into those of `V`. Translation is the
representation `algFormRep` on algebraic forms of weight `O.columnCount`, twisted by the power
`O.detExp` of the determinant. -/
lemma DescentPair.coe_formAction (s : O.ChosenGL r) (Ξ : O.FormV) :
    (O.formAction s Ξ).val =
      (∏ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) (s i).val.det) • algFormRep O.columnCount
        O.detExp
        (liftResidue (firstBlockHom O.toLevelPlaces O.incl s) : stdLevel E n).val Ξ.val :=
  rfl

/-- Let `y` be a form on `W` of a parameter `l` that fits the pair (`O.FitsParams l`). Let `k` lie
in the stabiliser of the standard lattice in the finite adelic group of `W`, with reduction `s` at
the chosen places. Then the lift `Θ_W` of the translate of `y` by `k` is `O.formAction s` applied to
`Θ_W y`. -/
lemma DescentPair.thetaLift_formRep [Nonempty r] {l : NumberField.InfinitePlace E → r → ℤ}
    (hfit : O.FitsParams l) (k : stdLevel E r) {s : O.ChosenGL r}
    (hk : reduceFamily O.chosenPlace k = s) (y : O.W.Form (typeKernel l O.signs)) :
    O.thetaLift hfit (O.W.formRep (typeKernel l O.signs) k y) =
      O.formAction s (O.thetaLift hfit y) := by
  -- With `k'` a lift of `diag(s, 1)` and `c = ∏ ψ_w(det s_w)`, the pair `(k, k')` scales the datum
  -- by `c⁻¹`, and `O.formAction s` is `c` times translation by `k'`.
  let k' : stdLevel E n := liftResidue (firstBlockHom O.toLevelPlaces O.incl s)
  let c : ℂ := ∏ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) (s i).val.det
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦
    apply_ne_zero_iff.2 (s i).det_ne_zero.isUnit
  have h_fin : pairWeil O.W (stdSpace E n) O.charW O.charV ((1, k.val), 1, k'.val)
      O.blockDatum.val = c⁻¹ • O.blockDatum.val := by
    simpa only [hk, map_one, mul_one] using
      O.omega_blockDatum_eq_smul k k' 1 (by simp [k', hk, reduceFamily_liftResidue])
  have h_datum : O.pairThetaKernel.ω ((1, k.val), 1, k'.val)
      (O.fockDatum (highestVector O.columnCount O.paramV)) = c⁻¹ • O.fockDatum
        (highestVector O.columnCount O.paramV) := by
    change pairWeil O.W (stdSpace E n) O.charW O.charV ((1, k.val), 1, k'.val) _ = _
    rw [pairWeil_integrated_fin, h_fin, map_smul]
  have h_coe (z : O.W.Form (typeKernel l O.signs)) :
      (O.thetaLift hfit z).val = (stdSpace E n).toAlgForm O.isHCParam_paramV
        (formLift O.pairThetaKernel (typeKernel l O.signs) (typeKernel O.paramV 1)
          (O.fockDatum (highestVector O.columnCount O.paramV)) z) :=
    rfl
  apply Subtype.ext
  rw [coe_formAction, h_coe, h_coe, ← toAlgForm_formRep,
    hfit.isArrow_fockDatum.formRep_formLift_of_eq_smul h_datum, map_smul, smul_inv_smul₀ hc]

/-- Let `w` be a split place such that neither `w` nor `w̄` is a chosen place or a place of the
twist, and let `y` be a form on `W` of a parameter `l` that fits the pair (`O.FitsParams l`). If `y`
is spherical at `w` and the Hecke polynomial at `X` acts on it by `p(X)`, then its lift `Θ_W y` is
spherical at `w` and the Hecke polynomial at `X` acts on it by
`∏_{i<t}(1 − q^i α X) · p(q^t α β⁻¹ X)`. Here `q` is the norm of `w`, `t` is the rank of `V` minus
the rank of `W`, and `α`, `β` are the values `New.AutChar.frobValue` at `w` of the characters
`O.charW` of `W` and `O.charV` of `V`, respectively. -/
lemma DescentPair.hasHeckePolynomial_thetaLift [Nonempty r]
    {l : NumberField.InfinitePlace E → r → ℤ}
    (hfit : O.FitsParams l) {w : FinPlace E} (hw : star w ≠ w)
    (hw_off : w ∉ O.places.conjClosure) {p : ℂ → ℂ} {y : O.W.Form (typeKernel l O.signs)}
    (hy : HasHeckePolynomial (O.W.formRep (typeKernel l O.signs)) hw p y) :
    HasHeckePolynomial (rightRegular ℂ (Gf E n) (WeylIndex n O.columnCount → ℂ)) hw
      (fun X : ℂ ↦
        SiegelWeil.qPochhammer w.q O.rankDiff (O.charW.frobValue r w * X) *
          p (w.q ^ O.rankDiff * O.charW.frobValue r w / O.charV.frobValue n w * X))
      ((O.thetaLift hfit y : O.FormV) : Gf E n → WeylIndex n O.columnCount → ℂ) := by
  -- At `w` both characters are unramified and the datum is the vacuum, so
  -- `SiegelWeil.hasHeckePolynomial_formLift` transfers the Hecke polynomial.
  obtain ⟨h_self_off, h_star_off⟩ : w ∉ O.places ∧ star w ∉ O.places := by
    simpa [conjClosure, not_or] using hw_off
  have hW_unram : CharUnramifiedAt O.charW.baseChange.finPart w :=
    AutChar.HasWeight.charUnramifiedAt rfl rfl
  have hV_unram : CharUnramifiedAt O.charV.baseChange.finPart w :=
    AutChar.HasWeight.charUnramifiedAt (O.tame_eq_one w h_self_off)
      (O.tame_eq_one (star w) h_star_off)
  have h_disjoint : Disjoint (O.levelModulus 2).places.conjClosure {w} := by
    simpa [Rows.places_levelModulus] using hw_off
  have h_vac : (O.W.hom (stdSpace E n)).projOn {w}
    (O.fockDatum (highestVector O.columnCount O.paramV)) =
      O.fockDatum (highestVector O.columnCount O.paramV) := by
    simp [blockDatum, projOn_schrodingerOp_vacElem _ h_disjoint]
  exact (hasHeckePolynomial_toAlgForm_iff _ O.isHCParam_paramV).mpr
    (SiegelWeil.hasHeckePolynomial_formLift (Nat.add_sub_cancel' O.rank_lt.le).symm hW_unram
      hV_unram hw h_vac
      hfit.isArrow_fockDatum hy)

end ThetaLift

/-!
## Formulas for lift and descent, and the block datum

`M` is the family `chosenPlace` of chosen places and `Q` the family `twistPlace` of the places of
the twist.

* `New.DescentPair.blockFn`: the block datum as a function modulo `π_M Q`.
* `New.DescentPair.blockDatum_eq_vacuumDatum`: `New.DescentPair.blockDatum` is the vacuum datum of
  `New.DescentPair.blockFn`.
* `New.DescentPair.isSharpFn_blockFn`, `New.DescentPair.gramFactor_div_card`: the block datum is
  sharp, and the index of the level on `V` times its mass `New.DescentPair.blockMass` is `c_Q` times
  a factor of the chosen places.
-/

section AdjointOfClassSum

open Matrix Finset Fintype SiegelWeil Rows Space DescentPair LevelPlaces Fin Function Sum AutChar

attribute [local instance low] Fintype.ofFinite

variable {E r n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
  (O : DescentPair E r n)

/-- The descent `O.normalizedDescent` is adjoint to the lift `Θ_W = O.thetaLift hfit`: for a form
`y` on `W` whose parameter fits the pair `O` and a form `Ξ` on `V`, the inner product of `Θ_W y` and
`Ξ` on `V` equals the Petersson product of `y` and `O.normalizedDescent Ξ` on `W`. -/
lemma DescentPair.inner_thetaLift [WeilData E]
    [Nonempty r] {l : NumberField.InfinitePlace E → r → ℤ}
    (hfit : O.FitsParams l) (y : O.W.Form (typeKernel l O.signs)) (Ξ : O.FormV) :
    inner ℂ (O.thetaLift hfit y) Ξ = O.W.petersson y (O.normalizedDescent Ξ) := by
  -- Pass to the Petersson product on `V` (a factor `c` = index · dimension appears), then move the
  -- lift to the other side, where it becomes the conjugate `adjointLift` of the transposed lift.
  let Φ : 𝒮 (O.W.hom (stdSpace E n)) := O.fockDatum (highestVector O.columnCount O.paramV)
  let x : (stdSpace E n).Form (typeKernel O.paramV 1) :=
    ⟨ofAlgForm O.paramV 1 Ξ.val, isForm_ofAlgForm O.isHCParam_paramV Ξ.val⟩
  let c : ℂ := stdLevelIndex O.levelGroup * card (WeylIndex n O.columnCount)
  have h_star : typeKernel l O.signs = star (star (typeKernel l O.signs)) := (star_star _).symm
  have h_swap : IsArrow O.pairThetaKernel.swap (star (typeKernel O.paramV 1))
      (star (typeKernel l O.signs)) Φ :=
    (hfit.isEdge.isArrow O.charW O.charV O.blockDatum.property).right
  let adjointLift : O.W.Form (typeKernel l O.signs) := conjForm h_star
    (formLift O.pairThetaKernel.swap (star (typeKernel O.paramV 1)) (star (typeKernel l O.signs)) Φ
      (conjForm rfl x))
  have h_adjointLift : adjointLift.val = star (lift O.pairThetaKernel.swap Φ (star x.val)) :=
    congrArg star (h_swap.coe_formLift _)
  have h_descent : c • adjointLift.val = O.normalizedDescent Ξ := by
    rw [h_adjointLift, O.normalizedDescent_eq_smul_star_lift_swap, mul_comm]
  calc inner ℂ (O.thetaLift hfit y) Ξ
      = c * (stdSpace E n).petersson (ofAlgForm O.paramV 1 (O.thetaLift hfit y).val) x :=
        LevelForm.inner_eq_petersson (stdSpace E n) O.isHCParam_paramV _ Ξ
    _ = c * inner ℂ
          (formLift O.pairThetaKernel (typeKernel l O.signs) (typeKernel O.paramV 1) Φ y) x := by
        rw [ofAlgForm_thetaLift, inner_eq_petersson]
    _ = c * inner ℂ y adjointLift := by
        rw [hfit.isArrow_fockDatum.inner_formLift_adjoint h_swap rfl h_star]
    _ = O.W.petersson y (O.normalizedDescent Ξ) := by
        rw [← inner_smul_right, inner_eq_petersson, ← h_descent]
        rfl

/-- If the parameter `l` on `W` fits the pair (`New.DescentPair.FitsParams`), the descent
`O.normalizedDescent Ξ` of a form `Ξ` on `V` is a form of parameter `l` on `W`. -/
lemma DescentPair.isForm_normalizedDescent [WeilData E]
    [Nonempty r] {l : NumberField.InfinitePlace E → r → ℤ} (hfit : O.FitsParams l) (Ξ : O.FormV) :
      O.W.IsForm (typeKernel l O.signs) (O.normalizedDescent Ξ) := by
  -- `O.normalizedDescent Ξ` is a multiple of the descent from `V` to `W` of the form of `Ξ`.
  let x : (stdSpace E n).Form (typeKernel O.paramV 1) :=
    ⟨ofAlgForm O.paramV 1 Ξ.val, isForm_ofAlgForm O.isHCParam_paramV Ξ.val⟩
  have h_descent : O.W.IsForm (typeKernel l O.signs) (star
      (lift O.pairThetaKernel.swap (O.fockDatum (highestVector O.columnCount O.paramV))
        (star x.val))) :=
    hfit.isEdge.isForm_star_lift_swap O.charW O.charV O.blockDatum.property x
  simpa [normalizedDescent_eq_smul_star_lift_swap] using
    h_descent.smul_add_smul O.W _ h_descent _ 0

/-- For a form `y` on `W` whose parameter fits the pair, the function `g ↦ y(g) θ_W(g, ·)` with
values in the forms on `V` is integrable on `[U(W)]`. Here `θ_W(g, ·) = O.vectorKernelForm g`. -/
lemma DescentPair.integrable_smul_vectorKernelForm [WeilData E] [Nonempty r]
    {l : NumberField.InfinitePlace E → r → ℤ} (hfit : O.FitsParams l)
    (y : O.W.Form (typeKernel l O.signs)) :
    MeasureTheory.Integrable (fun g : G E O.signs ↦ y g • O.vectorKernelForm g)
      O.W.quotMeasure := by
  -- A coordinate in an orthonormal basis is `y` times the conjugate of a form, and forms are
  -- square integrable.
  let b := stdOrthonormalBasis ℂ O.FormV
  have h_coord (i : Fin _) : MeasureTheory.Integrable
      (fun g : G E O.signs ↦ (y g * starRingEnd ℂ (O.normalizedDescent (b i) g)) • b i)
        O.W.quotMeasure :=
    (y.property.memLp.integrable_mul (O.isForm_normalizedDescent hfit (b i)).memLp.star).smul_const
      (b i)
  refine (MeasureTheory.integrable_finsetSum univ fun i _ ↦ h_coord i).congr
    (.of_forall fun g ↦ ?_)
  simp only [normalizedDescent_eq_inner_vectorKernelForm, inner_conj_symm, ← inner_smul_right,
    b.sum_repr']

/-- For the descent pair `O` and a point `g` of `U(W)(𝔸)`, `O.vectorKernelForm g` = `θ_W(g, ·)` is
an algebraic form on the definite space `V = stdSpace E n`, and `ofAlgForm O.paramV 1` turns it
into a function on `U(V)(𝔸)` (all signs `1`). This function is the theta kernel
`h ↦ θ(ω(g, h) φ_W)` of the pair, with the characters `O.charW` of `W` and `O.charV` of `V`, where
`φ_W` is the datum `O.fockDatum` of the highest weight vector of weight `O.columnCount`. -/
lemma DescentPair.ofAlgForm_vectorKernelForm [WeilData E] (g : G E O.signs) (h : G E (1 : n → ℤˣ)) :
    ofAlgForm O.paramV 1 (O.vectorKernelForm g).val h =
      pairTheta O.W (stdSpace E n) O.charW O.charV
        (O.fockDatum (highestVector O.columnCount O.paramV)) (g, h) := by
  -- The real part `x` of `h` moves the highest vector `ζ`, which is real, on both sides.
  obtain ⟨x, k⟩ := h
  let ζ : WeylIndex n O.columnCount → ℂ := highestVector O.columnCount O.paramV
  have h_move : pairWeil O.W (stdSpace E n) O.charW O.charV (1, x, 1) (O.fockDatum ζ) =
      O.fockDatum (star (conjWeylRep O.columnCount O.detExp x ζ)) := by
    simpa only [ζ, star_highestVector, map_one, one_smul, OneMemClass.coe_one] using
      O.omega_fockDatum_star x 1 ζ
  calc ofAlgForm O.paramV 1 (O.vectorKernelForm g).val (x, k)
      = gramForm ζ (conjWeylRep O.columnCount O.detExp x⁻¹ (O.vectorKernel g k)) := rfl
    _ = gramForm (conjWeylRep O.columnCount O.detExp x ζ) (O.vectorKernel g k) := by
        rw [← gramForm_conjWeylRep x, Representation.self_inv_apply]
    _ = pairTheta O.W (stdSpace E n) O.charW O.charV (O.fockDatum ζ) ((g, 1, k) * (1, x, 1)) := by
        rw [gramForm_vectorKernel, pairTheta_mul, h_move]
    _ = _ := by simp [ζ]

/-- Let the parameter `l` on `W` fit the descent pair `O`, and let `y` be a form on `W` of the type
`typeKernel l O.signs` of parameter `l` at the real places. Then the theta lift
`Θ_W y = O.thetaLift hfit y` is `∫ y(g) θ_W(g, ·) dg` over `[U(W)]`. Here
`θ_W(g, ·) = O.vectorKernelForm g`, the measure is that of the Petersson product, and the integral
has values in the forms on `V`. -/
lemma DescentPair.thetaLift_eq_integral [WeilData E]
    [Nonempty r] {l : NumberField.InfinitePlace E → r → ℤ}
    (hfit : O.FitsParams l) (y : O.W.Form (typeKernel l O.signs)) :
    O.thetaLift hfit y = ∫ g : G E O.signs, y g • O.vectorKernelForm g ∂O.W.quotMeasure := by
  -- Both sides have the same image under the injective map `ofAlgForm`.
  refine Subtype.ext (((stdSpace E n).toAlgForm O.isHCParam_paramV).symm.injective
    (Subtype.ext (funext fun h ↦ ?_)))
  let ev : O.FormV →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    (LinearMap.proj h ∘ₗ ofAlgForm O.paramV 1 ∘ₗ Submodule.subtype _)
  have h_kernel (g : G E O.signs) : ev (O.vectorKernelForm g) =
      pairTheta O.W (stdSpace E n) O.charW O.charV
        (O.fockDatum (highestVector O.columnCount O.paramV)) (g, h) :=
    O.ofAlgForm_vectorKernelForm g h
  change ofAlgForm O.paramV 1 (O.thetaLift hfit y).val h = ev _
  -- Evaluation of the image at `h` is continuous and linear, so it commutes with the integral.
  rw [ofAlgForm_thetaLift, hfit.isArrow_fockDatum.coe_formLift,
    ← ev.integral_comp_comm (O.integrable_smul_vectorKernelForm hfit y)]
  simp only [map_smul, h_kernel, smul_eq_mul, lift, pairTheta, mul_comm (y.val _)]

end AdjointOfClassSum

/-!
## The lift from W_j, adjoint to the descent

`Θ_{j,ξ}` with `ξ = ϑ`, or `Θ_j` for short, is the lift `D.singleLift ϑ j`, and
`J_M = levelOf D.chosenPlace ⊥` is the level of the forms `D.principalForms`.
-/

section AdjointLift

open Matrix Finset Fintype SiegelWeil Rows Space DescentPair LevelPlaces Fin Function Sum AutChar

attribute [local instance low] Fintype.ofFinite

namespace Data

variable {P : Parameters} (D : Data P)

section FixedTwist

variable (ϑ : D.TameChar)

/-- Adjointness for 1 ≤ j ≤ m: the class sum inner product of the lift `D.singleLift ϑ j y` with a
form Ξ on V_j equals the Petersson product on W_j of y with the descent θΞ, the class sum
`(D.descentPair ϑ j).normalizedDescent Ξ` for the pair (W_j, V_j). -/
theorem inner_singleLift {j : D.LiftIndex} (y : D.principalForms (D.spaceW j))
    (Ξ : (D.descentPair ϑ j).FormV) :
    inner ℂ (D.singleLift ϑ j y) Ξ = (D.spaceW j).petersson y.val
      ((D.descentPair ϑ j).normalizedDescent Ξ) := by
  simpa only [D.singleLift_apply] using!
    (D.descentPair ϑ j).inner_thetaLift (D.fitsParams_descentPair ϑ j) y.val Ξ

/-- The adjoint of the theta lift `D.singleLift ϑ j` sends a form `Ξ` on `V_j` to the form on `W_j`
whose function on the adelic group `U(W_j)(𝔸)` is `θ Ξ`: at `g` it is the sum, over the classes `h`
of `U(V_j)` at the level of `Ξ`, of the conjugate theta kernel at `(g, h)` applied to `Ξ(h)`, each
class divided by the order of its automorphism group. -/
theorem coe_adjoint_singleLift {j : D.LiftIndex} (Ξ : (D.descentPair ϑ j).FormV) :
    (((D.singleLift ϑ j).adjoint Ξ).val : New.G D.E (D.signsW j) → ℂ) =
      (D.descentPair ϑ j).normalizedDescent Ξ := by
  let O : DescentPair D.E D.RowIndex (D.RowIndex ⊕ Fin D.t) := D.descentPair ϑ j
  -- The form `θ Ξ` has level `J_M`: integral points with trivial reduction fix it.
  have h_level : HasLevel (O.normalizedDescent Ξ) (levelOf D.chosenPlace ⊥) := by
    rintro _ ⟨k, hk : stdLevel.reduceFamily O.chosenPlace k = 1, rfl⟩ g
    change O.normalizedDescent Ξ (g * (1, k.val)) = O.normalizedDescent Ξ g
    have h_fin : pairWeil O.W (stdSpace D.E _) O.charW O.charV ((1, k.val), 1, 1)
        O.blockDatum.val = O.blockDatum.val := by
      simpa [hk] using O.omega_blockDatum_eq_smul k 1 1 (by simp [hk])
    have h_datum : O.pairThetaKernel.swap.ω ((1, 1), 1, k.val)
        (O.fockDatum (highestVector O.columnCount O.paramV)) =
        O.fockDatum (highestVector O.columnCount O.paramV) := by
      change pairWeil O.W (stdSpace D.E _) O.charW O.charV ((1, k.val), 1, 1) _ = _
      rw [pairWeil_integrated_fin, h_fin]
    simp only [normalizedDescent_eq_smul_star_lift_swap, Pi.smul_apply, Pi.star_apply]
    rw [O.pairThetaKernel.swap.lift_equivariant
      (isAutomorphic_algFormCoeff Ξ.val).conj _ (1, 1), h_datum]
    simp only [Prod.mk_one_one, mul_one]
  let descentForm : D.principalForms (D.spaceW j) :=
    ⟨⟨O.normalizedDescent Ξ, O.isForm_normalizedDescent (D.fitsParams_descentPair ϑ j) Ξ⟩,
      mem_levelSpace_formRep_iff.2 h_level⟩
  have h_eq : (D.singleLift ϑ j).adjoint Ξ = descentForm := ext_inner_left ℂ fun y ↦ by
    rw [LinearMap.adjoint_inner_right, inner_singleLift, Submodule.coe_inner, inner_eq_petersson]
  rw [h_eq]

/-- The lift is integration against the kernel: the lift of a form `y` of level `J_M` on `W_j` is
the integral over `g` in `[U(W_j)]` of `y(g)` times the form `New.DescentPair.vectorKernelForm` at
`g`. -/
theorem singleLift_eq_integral {j : D.LiftIndex} (y : D.principalForms (D.spaceW j)) :
    D.singleLift ϑ j y = ∫ g : New.G D.E (D.signsW j),
      y.val g • (D.descentPair ϑ j).vectorKernelForm g ∂(D.spaceW j).quotMeasure :=
  (D.singleLift_apply ϑ j y).trans
    ((D.descentPair ϑ j).thetaLift_eq_integral (D.fitsParams_descentPair ϑ j) y.val)

/-- For `1 ≤ j ≤ m`, if a form `Ξ` on `V_j` is orthogonal to the lifts of all forms of level `J_M`
on `W_j`, then its descent `θ Ξ` vanishes. -/
theorem normalizedDescent_eq_zero_of_inner_eq_zero {j : D.LiftIndex}
    (Ξ : (D.descentPair ϑ j).FormV)
    (h : ∀ y : D.principalForms (D.spaceW j), inner ℂ (D.singleLift ϑ j y) Ξ = 0) :
    (D.descentPair ϑ j).normalizedDescent Ξ = 0 := by
  have h_adj : (D.singleLift ϑ j).adjoint Ξ = 0 :=
    ext_inner_left ℂ fun y ↦ by simpa [LinearMap.adjoint_inner_right] using h y
  rw [← D.coe_adjoint_singleLift, h_adj]
  rfl

end FixedTwist

/-- Let `ϑ` be a tame character, let `1 ≤ j ≤ m`, and let `y` be a form of level `J_M` on `W_j` in
`D.eigenPart (D.spaceW j) p`: each `D.heckeOperator (w, i)`, which is `T_{w,i}` at a split place `w`
not above `M` and `0` elsewhere, acts on `y` by `p (w, i)`. Then at each split `w` with `w`, `w̄`
off the chosen places and those of the twist, the lift `D.singleLift ϑ j y` is spherical. Its Hecke
polynomial is the q-Pochhammer polynomial of rank `t` times the rank `r` polynomial of the
eigenvalues `p (w, ·)`, both at rescaled variables. -/
theorem hasLiftHeckePolynomial_singleLift (ϑ : D.TameChar) {j : D.LiftIndex}
    {p : FinPlace D.E × ℕ → ℂ} {y : D.principalForms (D.spaceW j)}
    (hy : y ∈ D.eigenPart (D.spaceW j) p) :
    (D.descentPair ϑ j).HasLiftHeckePolynomial (D.singleLift ϑ j y) fun (w : FinPlace D.E) (i : ℕ) ↦
      p (w, i) := by
  intro w hw hw_off
  -- The chosen places are among the places of the pair.
  have h_off : w ∉ (Set.range D.chosenPlace).conjClosure := by simp_all [descentPair, levelPlaces]
  rw [D.singleLift_apply]
  exact (D.descentPair ϑ j).hasHeckePolynomial_thetaLift (D.fitsParams_descentPair ϑ j) hw hw_off
    (D.hasHeckePolynomial_of_mem_eigenPart _ hy ⟨hw, h_off⟩)

/-- Let `ϑ` be a tame character, let `1 ≤ j ≤ m`, and let `w` be a split place such that `w` and
`w̄` are neither chosen places nor places of the twist. The Hecke polynomial operator
`H_w(X) = ∑_i (−X)^i q^{i(i−1)/2} T_{w,i}` on the forms on `V_j`, at the value `X = (α q^{t−1})⁻¹`,
kills the lift `D.singleLift ϑ j y` of every form `y` of level `J_M` on `W_j`. Here `q` is the norm
of `w` and `α` is the Frobenius value at `w` of the character `(D.descentPair ϑ j).charW`, the
character of the pair on the side of `W_j`. -/
theorem heckePolyOnForms_liftHeckeRoot_singleLift_eq_zero (ϑ : D.TameChar) {j : D.LiftIndex}
    {w : FinPlace D.E} (hw : star w ≠ w) (hw_off : w ∉ (D.descentPair ϑ j).places.conjClosure)
    (y : D.principalForms (D.spaceW j)) :
    (D.descentPair ϑ j).heckePolyOnForms hw hw_off ((D.descentPair ϑ j).liftHeckeRoot w)
      (D.singleLift ϑ j y) = 0 := by
  -- The forms with an eigensystem span, and the lift of such a form is killed.
  let heckeCompLift : D.principalForms (D.spaceW j) →ₗ[ℂ] (D.descentPair ϑ j).FormV :=
    (D.descentPair ϑ j).heckePolyOnForms hw hw_off ((D.descentPair ϑ j).liftHeckeRoot w) ∘ₗ
      D.singleLift ϑ j
  have h_eigen (p : FinPlace D.E × ℕ → ℂ) :
      D.eigenPart (D.spaceW j) p ≤ LinearMap.ker heckeCompLift :=
    fun x hx ↦ heckePolyOnForms_liftHeckeRoot_eq_zero hw hw_off
      (D.hasLiftHeckePolynomial_singleLift ϑ hx)
  exact (D.iSup_eigenPart_eq_top (D.spaceW j)).ge.trans (iSup_le h_eigen) Submodule.mem_top

/-- The lift `D.singleLift ϑ j` commutes with the finite group `D.chosenGL = ∏ GL_r(k_w)` of the
chosen places, which acts on the forms on `W_j` by `New.Data.principalRep` and on the forms on `V_j`
by `New.DescentPair.formAction`. -/
theorem singleLift_principalRep (ϑ : D.TameChar) {j : D.LiftIndex} (s : D.chosenGL)
    (y : D.principalForms (D.spaceW j)) :
    D.singleLift ϑ j (D.principalRep (D.spaceW j) s y) =
      (D.descentPair ϑ j).formAction s (D.singleLift ϑ j y) := by
  simpa only [D.singleLift_apply] using!
    (D.descentPair ϑ j).thetaLift_formRep (D.fitsParams_descentPair ϑ j) _
    (reduceFamily_liftResidue (w := D.chosenPlace) s) y.val

/-- The theta lift `D.singleLift ϑ j`, for a tame character `ϑ` and `1 ≤ j ≤ m`, commutes with the
group algebra of `D.chosenGL`, the product of the groups `GL_r` over the residue fields of the
chosen places. An element `x` acts through `principalRep` on `principalForms`, the forms on the
hermitian space `W_j = D.spaceW j` fixed by the principal level at the chosen places. It acts by
the group algebra action of `formAction` on the forms on the larger space of `D.descentPair ϑ j`,
the datum of the lift. -/
lemma singleLift_asAlgebraHom {ϑ : D.TameChar} {j : D.LiftIndex} {x : MonoidAlgebra ℂ D.chosenGL}
    (y : D.principalForms (D.spaceW j)) :
    D.singleLift ϑ j ((D.principalRep (D.spaceW j)).asAlgebraHom x y) =
      (D.descentPair ϑ j).formAction.asAlgebraHom x (D.singleLift ϑ j y) := by
  -- Both sides are sums over the group, and `singleLift` commutes with each group element.
  have h_sum : (D.descentPair ϑ j).formAction.asAlgebraHom x (D.singleLift ϑ j y) =
      ∑ g : D.chosenGL, x.coeff g • (D.descentPair ϑ j).formAction g (D.singleLift ϑ j y) :=
    -- A term, as `rw` does not see that `D.chosenGL` is the group acting on the forms.
    (LinearMap.congr_fun
      (Representation.asAlgebraHom_eq_sum (D.descentPair ϑ j).formAction _) _).trans
      (LinearMap.sum_apply ..)
  rw [h_sum, Representation.asAlgebraHom_eq_sum]
  simp [singleLift_principalRep]

end Data

end AdjointLift

end New

end
