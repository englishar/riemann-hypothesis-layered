module

import Mathlib.MeasureTheory.Integral.CompactlySupported
import TauCeti.MeasureTheory.Integral.Bochner.PointwiseOperator
public import Strip.Lib.Weil.DualPair.KernelLaws
public import Strip.Lib.Weil.Lift
import Strip.Lib.Adelic.AutomorphicForms.Cuspidality
import Strip.Lib.DiscreteSeries.FlenstedJensen.PsiKTypes
import Strip.Lib.DiscreteSeries.Theta.FockJointHarmonics

/-! # `Twist.Lib.Weil.Seesaw`: `Strip` part

The `Strip`-layer declarations of `Twist.Lib.Weil.Seesaw`, split out of it in the layered
refactor (stage 3). See `Twist.Lib.Weil.Seesaw` for the overview. -/

@[expose] public section

noncomputable section

namespace New.Exchange

open NumberField CompactlySupported Space Fock

variable {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n']
  (l : InfinitePlace E → n → ℤ) (s : n → ℤˣ) {s' : n' → ℤˣ}

/-- The pair of kernels `New.typeKernel` (products of discrete series kernels over the infinite
places): the one of the parameter `l` at `false` and the one of `-l` at `true`
(see `New.negIf`). -/
def kernelPair (d : Bool) : GInf E s → ℂ := typeKernel (negIf d l) s

variable {l} {l' : InfinitePlace E → n' → ℤ} {s} (S : Space E n s) (T : Space E n' s')
  (a : ∀ (n : Type) [Fintype n], AutChar E)
  {𝔪 : Modulus E} (P : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)

/-- The theta lift of forms of type e on S to type e′ on T, for the characters `a n`, `a n'` and the
datum of the polynomial P and Ψ mod 𝔪. It is a chosen linear map (`formLift`) that equals the lift
integral whenever the lifts are forms of type e′. -/
abbrev modLift (e : GInf E s → ℂ) (e' : GInf E s' → ℂ) : S.Form e →ₗ[ℂ] T.Form e' :=
  formLift (pairThetaKer S T (a n) (a n')) e e'
    (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P))

/-- The transposed lift of forms of type e′ on T to forms of type e on S, for the same kernel and
datum as `New.Exchange.modLift`. No complex conjugation enters. -/
abbrev modTransposedLift (e' : GInf E s' → ℂ) (e : GInf E s → ℂ) : T.Form e' →ₗ[ℂ] S.Form e :=
  formLift (pairThetaKer S T (a n) (a n')).swap e' e
    (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P))

variable {S T P Ψ} {I : Type*} (a : I → ∀ (n : Type) [Fintype n], AutChar E)
  (k : Bool → GInf E s → ℂ) (k' : Bool → GInf E s' → ℂ)

/-- Let k, k' be integral finite points of the two unitary groups and x = k'⁻¹yk modulo 𝔪, where
`𝔪.reductionGL` is the reduction modulo 𝔪 (if the proof `hx` of this equation is omitted, it is
sought by `simp; rfl`). Let v be a real Fock vector and vac the vacuum outside 𝔪. For characters a,
b the representation `pairWeil` at (k, k') sends the datum v ⊗ 1_x ⊗ vac to a(det k') b(det k)⁻¹
(the value of `pairChar`) times the datum v ⊗ 1_y ⊗ vac. -/
theorem pairWeil_modDatum_single {a b : AutChar E} {x y : Matrix n' n 𝔪.ResidueRing}
    {v : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E (homSigns s s')))}
      (k : stdLevel E n)
    (k' : stdLevel E n') (hx : x = (𝔪.reductionGL k')⁻¹.val * y * (𝔪.reductionGL k).val := by
      simp
      rfl) :
    let g := ((1, k.val), 1, k'.val)
    pairWeil S T a b g (modDatum S T 𝔪 (Pi.single x 1) v) =
      pairChar a b g • modDatum S T 𝔪 (Pi.single y 1) v := by
  -- By `pairWeil_modDatum_stdLevel` the indicator of `x` is precomposed with `m ↦ k'⁻¹ * m * k`
  -- modulo `𝔪`.
  have h_single : (fun m : Matrix n' n 𝔪.ResidueRing ↦ (Pi.single x 1 : _ → ℂ)
      ((𝔪.reductionGL k')⁻¹.val * m * (𝔪.reductionGL k).val)) = Pi.single y 1 := by
    ext m
    simp only [hx, Pi.single_apply, Matrix.mul_left_inj_of_invertible,
      Matrix.mul_right_inj_of_invertible]
  intro g
  rw [pairWeil_modDatum_stdLevel, h_single]
  simp [g]

/-- The two functions k(false), k(true) on G_∞ are complex conjugates of each other, and each
satisfies `New.IsCuspKernel` of order 0. -/
def IsConjKernelPair : Prop := ∀ d : Bool, IsCuspKernel 0 (k d) ∧ k (!d) = star (k d)

/-- A family of characters `a i` over one real edge. (a) `k` and `k'` are pairs of conjugate
cuspidal types (`New.Exchange.IsConjKernelPair`); (b) all `a i n` have one weight `γ` and all
`a i n'` one weight `γ'`, and for each `i` both have the same tame part `ψ i`, which may vary with
`i`; (c) for the real Weil representation of weights `γ`, `γ'`, the types `k d`, `k' d` and the Fock
vector of the polynomial `Φ` form an edge in the sense of `New.IsEdge`. -/
def IsEdgeFamily (d : Bool) (Φ : MvPolynomial (InfinitePlace E × n' × n) ℂ) : Prop :=
  IsConjKernelPair k ∧ IsConjKernelPair k' ∧
  ∃ (γ γ' : InfinitePlace E → ℤ) (ψ : I → (w : FinPlace E) → MulChar (ResField w) ℂ),
    (∀ i : I, (a i n).HasWeight γ (ψ i)) ∧ (∀ i : I, (a i n').HasWeight γ' (ψ i)) ∧
    New.IsEdge (realPairWeil γ γ') (k d) (k' d) (polyVector (realSigns E (homSigns s s')) Φ)

omit [WeilData E] in
/-- Let `n` be nonempty and `l` an integer parameter at each infinite place. If the Harish-Chandra
parameter `toHCParam s` of `negIf d l` (which is `-l` if `d` is true and `l` otherwise) has a large
gap (`HasLargeGap 0`) at every infinite place, the kernels of `l` and `-l` are cuspidal and
conjugate to each other. -/
theorem isConjKernelPair_kernelPair {d : Bool} [Nonempty n]
    (h_gap_d : ∀ w : InfinitePlace E, (toHCParam s (negIf d l w)).HasLargeGap 0) :
    IsConjKernelPair (kernelPair l s) := by
  -- Both `l` and `-l` have the gap that makes the type cuspidal; by `conj_dsKernel_neg` their
  -- kernels are conjugate.
  have h_gap (w : InfinitePlace E) : (toHCParam s (l w)).HasLargeGap 0 := by
    cases d
    · exact h_gap_d w
    · simpa [HCParam.HasLargeGap] using (h_gap_d w).neg
  have h_conj : typeKernel l s = star (typeKernel (-l) s) :=
    funext fun x ↦ by simp [typeKernel, ← conj_dsKernel_neg (h_gap _)]
  rintro (_ | _)
  · exact ⟨isCuspKernel_typeKernel h_gap, eq_star_of_eq_star h_conj⟩
  · exact ⟨isCuspKernel_typeKernel fun w ↦ (h_gap w).neg, h_conj⟩

/-- Suppose the parameters `negIf d l`, `negIf d l'` (that is `±l`, `±l'`, with the sign `-` for
`d = true`) correspond for the weights `γ`, `γ'` (`New.ParamsCorrespond`). Suppose the characters
`a i n` have the weight `γ`, the characters `a i n'` have the weight `γ'`, and both have the tame
part `ψ i`. Then the `a i` form an edge family: the types are the kernels of `±l`, `±l'`, and the
polynomial is the product over the infinite places of chosen joint harmonics. -/
theorem isEdgeFamily_of_paramsCorrespond [Nonempty n] [Nonempty n'] {γ γ' : InfinitePlace E → ℤ}
    {ψ : I → (w : FinPlace E) → MulChar (ResField w) ℂ} (d : Bool)
    (hγ : ∀ i : I, (a i n).HasWeight γ (ψ i)) (hγ' : ∀ i : I, (a i n').HasWeight γ' (ψ i))
    (h_corr : ParamsCorrespond γ γ' (negIf d l) (negIf d l') s s') :
    IsEdgeFamily a (kernelPair l s) (kernelPair l' s') d
      (jointHarmonic γ γ' (negIf d l) (negIf d l') s s') := by
  have h_gap (w : InfinitePlace E) : (toHCParam s (negIf d l w)).HasLargeGap 0 := by
    -- matching gives the gap for the negative of this parameter
    simpa [HCParam.HasLargeGap] using ((h_corr.isMatch w).swap.hasLargeGap (Nat.zero_le _)).neg
  have h_gap' (w : InfinitePlace E) : (toHCParam s' (negIf d l' w)).HasLargeGap 0 :=
    (h_corr.isMatch w).hasLargeGap (Nat.zero_le _)
  exact ⟨isConjKernelPair_kernelPair h_gap, isConjKernelPair_kernelPair h_gap', γ, γ', ψ, hγ, hγ',
    h_corr.isEdge_jointHarmonic⟩

/-! ### Pairs with two separately given characters -/

section Pair

/-- The theta lift of forms of type `e` on `S` to forms of type `e'` on `T`, for characters
`a`, `b` (entering as a(det h) b(det g)⁻¹ for g on `S`, h on `T`) and the datum of the polynomial
`P` and the function `Ψ` modulo `𝔪`.
It is a chosen linear map (`formLift`) that equals the lift integral along an edge
(`New.Exchange.IsPairEdge.isArrow_lift`). -/
abbrev pairLift (S : Space E n s) (T : Space E n' s') (a b : AutChar E)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)
    (e : GInf E s → ℂ) (e' : GInf E s' → ℂ) : S.Form e →ₗ[ℂ] T.Form e' :=
  formLift (pairThetaKer S T a b) e e'
    (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P))

/-- The transposed lift of forms of type `e'` on `T` to forms of type `e` on `S`, for the kernel
and the datum of `New.Exchange.pairLift`. No complex conjugation enters. It equals the integral
along an edge between the conjugate types (`New.Exchange.IsPairEdge.isArrow_swap`). -/
abbrev pairTransposedLift (S : Space E n s) (T : Space E n' s') (a b : AutChar E)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)
    (e' : GInf E s' → ℂ) (e : GInf E s → ℂ) : T.Form e' →ₗ[ℂ] S.Form e :=
  formLift (pairThetaKer S T a b).swap e' e
    (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P))

/-- Characters `a i`, `b i` over one real edge: each `a i` has weight `γ` and each `b i` has weight
`γ'`, with some tame parts that may depend on `i`, and the types `e`, `e'` with the Fock vector of
`P` form an edge (`New.IsEdge`) for the weights `γ`, `γ'`. -/
def IsPairEdge (a b : I → AutChar E) (e : GInf E s → ℂ) (e' : GInf E s' → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) : Prop :=
  ∃ γ γ' : InfinitePlace E → ℤ,
    (∀ i : I, ∃ ψ : (w : FinPlace E) → MulChar (ResField w) ℂ, (a i).HasWeight γ ψ) ∧
    (∀ i : I, ∃ ψ : (w : FinPlace E) → MulChar (ResField w) ℂ, (b i).HasWeight γ' ψ) ∧
    IsEdge (realPairWeil γ γ') e e' (polyVector (realSigns E (homSigns s s')) P)

variable {a b : I → AutChar E} {e : GInf E s → ℂ} {e' : GInf E s' → ℂ}

/-- An edge family (`New.Exchange.IsEdgeFamily`) of characters `c` with polynomial `P` is an edge
(`New.Exchange.IsPairEdge`) between `k d` and `k' d` for the characters that `c` attaches to the
index types `n`, `n'`. -/
lemma IsEdgeFamily.isPairEdge {c : I → ∀ (m : Type) [Fintype m], AutChar E}
    {k : Bool → GInf E s → ℂ} {k' : Bool → GInf E s' → ℂ} {d : Bool}
    (hP : IsEdgeFamily c k k' d P) :
    IsPairEdge (fun i : I ↦ c i n) (fun i : I ↦ c i n') (k d) (k' d) P :=
  have ⟨_, _, γ, γ', ψ, hγ, hγ', h_edge⟩ := hP
  ⟨γ, γ', fun i ↦ ⟨ψ i, hγ i⟩, fun i ↦ ⟨ψ i, hγ' i⟩, h_edge⟩

/-- An edge family of characters `c` with polynomial `P` is an edge between `star (k !d)` and
`star (k' !d)`, the conjugates of the opposite types, which equal `k d` and `k' d`. -/
lemma IsEdgeFamily.isPairEdge_star {c : I → ∀ (m : Type) [Fintype m], AutChar E}
    {k : Bool → GInf E s → ℂ} {k' : Bool → GInf E s' → ℂ} {d : Bool}
    (hP : IsEdgeFamily c k k' d P) :
    IsPairEdge (fun i : I ↦ c i n) (fun i : I ↦ c i n') (star (k !d)) (star (k' !d)) P := by
  have ⟨hk, hk', _⟩ := hP
  simpa only [(hk d).right, (hk' d).right, star_star] using hP.isPairEdge

namespace IsPairEdge

/-- The source type `e` of an edge is a cusp kernel of order 0. -/
lemma isCuspKernel (hP : IsPairEdge a b e e' P) : IsCuspKernel 0 e :=
  have ⟨_, _, _, _, h_edge⟩ := hP
  h_edge.isCuspKernel_source

/-- The conjugate of the target type `e'` of an edge is a cusp kernel of order 0. -/
lemma isCuspKernel_star (hP : IsPairEdge a b e e' P) : IsCuspKernel 0 (star e') :=
  have ⟨_, _, _, _, h_edge⟩ := hP
  h_edge.swapped.isCuspKernel_source

/-- Along an edge, the datum of `P` and `Ψ` lifts forms of type `e` to forms of type `e'`, and its
transposed lift takes forms of the conjugate type of `e'` to the conjugate type of `e`. -/
lemma isArrow (hP : IsPairEdge a b e e' P) (i : I) :
    IsArrow (pairThetaKer S T (a i) (b i)) e e'
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) ∧
    IsArrow (pairThetaKer S T (a i) (b i)).swap (star e') (star e)
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) := by
  obtain ⟨γ, γ', ha, hb, h_edge⟩ := hP
  -- the weights of `a i` and `b i` are used as instances
  obtain ⟨ψ, hψ⟩ := ha i
  obtain ⟨ψ', hψ'⟩ := hb i
  exact h_edge.isArrow (a i) (b i) (schrodingerOp_mem_finitePart _ _)

/-- Along an edge, the datum of `P` and `Ψ` lifts forms of type `e` on `S` to forms of type `e'`
on `T`. -/
lemma isArrow_lift (hP : IsPairEdge a b e e' P) (S : Space E n s) (T : Space E n' s')
    (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) (i : I) :
    IsArrow (pairThetaKer S T (a i) (b i)) e e'
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) :=
  (hP.isArrow i).left

/-- Along an edge from `e` to `e'`, the transposed lift by the datum of `P` and `Ψ` takes forms of
the conjugate type of `e'` on `T` to forms of the conjugate type of `e` on `S`. -/
lemma isArrow_swap_star (hP : IsPairEdge a b e e' P) (S : Space E n s)
    (T : Space E n' s') (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) (i : I) :
    IsArrow (pairThetaKer S T (a i) (b i)).swap (star e') (star e)
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) :=
  (hP.isArrow i).right

/-- Suppose the characters `a i`, `b i`, the conjugate types `star e`, `star e'` and the polynomial
`P` form an edge (`New.Exchange.IsPairEdge`). Let v_P be the Fock vector of `P`. Then for each `i`,
the datum v_P ⊗ Ψ ⊗ vac on Hom(S, T) (real part v_P, the lift of Ψ : matrices mod 𝔪 → ℂ at the
places dividing 𝔪, vacuum elsewhere) is an arrow e' → e for the swapped theta kernel of `S`, `T`,
`a i`, `b i`. That is, forms of type `e'` on the group of `T` are rapid, and their transposed lifts
are forms of type `e` on the group of `S`. -/
lemma isArrow_swap (hP : IsPairEdge a b (star e) (star e') P) (i : I) :
    IsArrow (pairThetaKer S T (a i) (b i)).swap e' e
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) := by
  simpa only [star_star] using hP.isArrow_swap_star S T Ψ i

/-- For an edge with polynomial `P` and any polynomial `Q` there is one continuous function `α` of
compact support on the real points of the target such that, for all finite data, the lift formed
with `Q` is the right convolution by `α` of the lift formed with `P`. -/
lemma exists_lift_eq_realConv (hP : IsPairEdge a b e e' P)
    (Q : MvPolynomial (InfinitePlace E × n' × n) ℂ) :
    ∃ α : C_c(GInf E s', ℂ), ∀ (i : I) (S : Space E n s) (T : Space E n' s') (𝔪 : Modulus E)
      (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) (y : S.Form e),
      lift (pairThetaKer S T (a i) (b i))
          (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) Q)) y =
        realConv α (pairLift S T (a i) (b i) P Ψ e e' y) := by
  -- The same `α` serves for every theta kernel with real part `realPairWeil γ γ'`, so for all data.
  let ⟨γ, γ', ha, hb, h_edge⟩ := hP
  obtain ⟨α, hα⟩ := h_edge.exists_lift_eq_realConv _ ⟨Q, rfl⟩
  refine ⟨α, fun i S T 𝔪 Ψ y ↦ ?_⟩
  -- the weights of `a i` and `b i` are used as instances
  obtain ⟨ψ, hψ⟩ := ha i
  obtain ⟨ψ', hψ'⟩ := hb i
  rw [(hP.isArrow_lift S T Ψ i).coe_formLift]
  exact hα _ (pairWeil_integrated S T (a i) (b i)) y.prop

end IsPairEdge

variable (T) in
omit [WeilData E] in
/-- Real averages against `α` and `β` multiply the pairing of forms of conjugate cuspidal types by
one number. -/
lemma exists_integral_realConv_mul_realConv (he' : IsCuspKernel 0 (star e'))
    (α β : C_c(GInf E s', ℂ)) :
    ∃ r : ℂ, ∀ (y : T.Form e') (y' : T.Form (star e')),
      ∫ g : G E s', realConv α y g * realConv β y' g ∂T.quotMeasure =
        r * ∫ g : G E s', y g * y' g ∂T.quotMeasure := by
  refine ⟨∫ x, ∫ z, α x * β z * (e' (x⁻¹ * z) / star (e' 1)), fun y y' ↦ ?_⟩
  -- The left side is the Petersson product of the averages of the conjugate of `y` and of `y'`.
  simpa [petersson, realConv, ← integral_conj] using (conjForm rfl y).prop
    |>.petersson_realConv_realConv he' y'.prop (star α).integrable β.integrable

end Pair

/-! ### Lifts along an edge family -/

variable {a k k'} {d : Bool}

namespace IsEdgeFamily

/-- Along an edge, the datum with the Fock vector of `P` at infinity and any finite part `Ψ` modulo
`𝔪` lifts forms of type `k d` on `S` to forms of type `k' d` on `T` (see `New.IsArrow`). -/
theorem isArrow_lift (hP : IsEdgeFamily a k k' d P) (S : Space E n s)
    (T : Space E n' s') (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) (i : I) :
    IsArrow (pairThetaKer S T (a i n) (a i n')) (k d) (k' d)
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) :=
  hP.isPairEdge.isArrow_lift S T Ψ i

/-- Along an edge, the transposed lift by the datum of `P` and `Ψ` takes forms of the conjugate type
`k' (!d)` on `T` to forms of type `k (!d)` on `S` (see `New.IsArrow`). -/
theorem isArrow_swap (hP : IsEdgeFamily a k k' d P) (S : Space E n s)
    (T : Space E n' s') (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) (i : I) :
    IsArrow (pairThetaKer S T (a i n) (a i n')).swap (k' !d) (k !d)
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) := by
  have ⟨hk, hk', _⟩ := hP
  -- The types `k (!d)` and `k' (!d)` are the conjugates of `k d` and `k' d`.
  simpa only [(hk d).right, (hk' d).right] using hP.isPairEdge.isArrow_swap_star S T Ψ i

/-- Let `a` be an edge family (`IsEdgeFamily a k k' d P`: characters `a i` over one real edge with
cuspidal types `k`, `k'`) and let `Q` be any polynomial. Then there is one `κ` that works for all
`i`, spaces `S`, `T`, modulus `𝔪`, functions `x` on residue matrices, and forms `y : S.Form (k !d)`,
`z : T.Form (k' !d)`. Take the Petersson product on `T` of `z` with the conjugate of the theta lift
of `star y`, whose kernel is `pairThetaKer` for `a i` and whose datum is `modDatum` of `x` and the
Fock vector of `Q`. It equals `κ` times the inner product of `modTransposedLift` of `z` (formed with
`P`, `x`) with `y`. -/
theorem petersson_lift_eq_mul_inner_modTransposedLift (h : IsEdgeFamily a k k' d P)
    (Q : MvPolynomial (InfinitePlace E × n' × n) ℂ) :
    ∃ κ : ℂ, ∀ (i : I) (S : Space E n s) (T : Space E n' s') (𝔪 : Modulus E)
      (x : Matrix n' n 𝔪.ResidueRing → ℂ) (y : S.Form (k !d)) (z : T.Form (k' !d)),
      T.petersson z.val (star (lift (pairThetaKer S T (a i n) (a i n'))
          (modDatum S T 𝔪 x (polyVector (realSigns E (homSigns s s')) Q)) (star y.val))) =
        κ * inner ℂ (modTransposedLift S T (a i) P x (k' !d) (k !d) z) y := by
  -- Conjugate the identity of `IsEdge.exists_petersson_lift_eq_mul` for the conjugate forms, and
  -- pass from the lift with `P` to its adjoint.
  let ⟨hk, hk', γ, γ', ψ, hγ, hγ', h_edge⟩ := h
  obtain ⟨κ, hκ⟩ := h_edge.exists_petersson_lift_eq_mul
  refine ⟨star (κ Q), fun i S T 𝔪 x y z ↦ ?_⟩
  have ⟨hk_star, hk'_star⟩ : k (!d) = star (k d) ∧ k' (!d) = star (k' d) :=
    ⟨(hk d).right, (hk' d).right⟩
  let y' : S.Form (k d) := conjForm (eq_star_of_eq_star hk_star) y
  let z' : T.Form (k' d) := conjForm (eq_star_of_eq_star hk'_star) z
  let w : T.Form (k' !d) := conjForm hk'_star (modLift S T (a i) P x (k d) (k' d) y')
  let liftBy (R : MvPolynomial (InfinitePlace E × n' × n) ℂ) : G E s' → ℂ :=
    lift (pairThetaKer S T (a i n) (a i n'))
      (modDatum S T 𝔪 x (polyVector (realSigns E (homSigns s s')) R)) y'
  have h_adj : inner ℂ (modTransposedLift S T (a i) P x (k' !d) (k !d) z) y = T.petersson z w :=
    (h.isArrow_swap S T x i).inner_formLift_adjoint (h.isArrow_lift S T x i)
      (eq_star_of_eq_star hk_star) hk'_star y z
  have h_conj (F : G E s' → ℂ) : T.petersson z.val (star F) = star (T.petersson z' F) := by
    rw [petersson, petersson, RCLike.star_def, ← integral_conj]
    refine MeasureTheory.integral_congr_ae (.of_forall fun g ↦ ?_)
    dsimp only
    rw [map_mul, starRingEnd_self_apply]
    rfl
  have h_w : w.val = star (liftBy P) := congrArg star ((h.isArrow_lift S T x i).coe_formLift y')
  have h_scale : T.petersson z' (liftBy Q) = κ Q * T.petersson z' (liftBy P) :=
    (hκ (a i n) (a i n') (schrodingerOp_mem_finitePart _ _) Q y' z').1
  change T.petersson z.val (star (liftBy Q)) = _
  rw [h_adj, h_w, h_conj, h_conj, h_scale, star_mul']

end IsEdgeFamily

end New.Exchange

end
