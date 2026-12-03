module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Aesop.BuiltinRules
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import TauCeti.LinearAlgebra.PolynomialFamily
public import Strip.Lib.Adelic.Hecke.ClassSums
public import Strip.Lib.Adelic.Unitary.Defs
import Strip.Lib.Adelic.Adeles.StrongApproximation
import Strip.Lib.Weil.Unramified.HeckeGL
import Strip.Lib.General.LinearAlgebra.Eigenvalues

/-!
# Hecke operators and Hecke polynomials at split places; spherical eigenvectors

Let `w` be a split finite place (`star w ≠ w`) with residue field of order `q`. Through
`New.ofSplitPlace`, the spherical Hecke operators of `GL_n(E_w)` act on representations of the
finite adelic unitary group `New.Gf`. A vector is spherical at `w` when it lies in
`New.sphericalAt`, that is, when it is fixed by the integral elements `New.maxCompactAt` supported
at `w` and `w̄`.

## Main definitions and results

* `New.exists_inf_trivialOn_le`: an open subgroup contains the integral points trivial at some
  finite set `S`, which avoids each `w, w̄` for which the subgroup contains `maxCompactAt n w`.
* `New.heckeSplit`: the operator `T_{w,j}` of the double coset `New.basicDoubleCoset` of
  `diag (ϖ 1_j, 1)`.
* `New.heckeSplit_star`: on vectors spherical at `w`, `T_{w̄,j}` is the action at `w` of the inverse
  double coset. Hence `New.heckeSplit_dual` (`ϖ T_{w̄,i} = T_{w,n-i}` on such vectors) and
  `New.heckeSplit_adjoint` (`T_{w̄,j}` is adjoint to `T_{w,j}` on spherical vectors, for a
  `G_f`-invariant pairing).
* `New.heckeSplit_comm`: the operators at two split places commute on vectors spherical at both.
* `New.IsUnitary.le_span_joint_eigenvectors`: in a representation unitary for a form `B`
  (`B y y > 0` for `y ≠ 0`, `B (π g x) (π g y) = B x y`), a finite-dimensional stable space of
  spherical vectors is spanned by joint eigenvectors. `New.IsUnitary.le_span_hecke_eigenvectors` is
  the form for places given by a predicate.
* `New.heckePolyEval`, `New.heckePolyOp`: the Hecke polynomial `∑ (-X)^i q^(i choose 2) T_{w,i}`,
  where `i` runs from `0` to `n`, `q` is the order of the residue field at `w`, and
  `New.heckePolyOp` takes the `T_{w,i}` to be the operators `New.heckeSplit`, while
  `New.heckePolyEval` allows any coefficients `t i`.
* `New.HasHeckePolynomial`: vectors spherical at `w` (`New.sphericalAt`) on which this polynomial
  acts by given scalars.

Notions from other files:
* `New.levelSpace`: For a representation π of G, a subgroup K and a character χ of K, the submodule
  of vectors v with π(k)v = χ(k)v for all k in K.
* `New.heckeFun`: For a function f on G, the operator ∑ f(g)π(g), summed over representatives g of
  G/K.
* `New.stdLevel`: The subgroup K₀ = G_f ∩ GL_n(Ô) of the finite adelic unitary group.
* `New.Gf.supportedOn`: The subgroup of G_f of elements supported on S ∪ S̄, that is, with component
  1 at every place outside S ∪ S̄; `New.Gf.trivialOn`: those with component 1 at every place in S.
* `New.localIntGL`: For a finite place w of E, the subgroup GL_n(O_w) of GL_n(E_w) of matrices that,
  with their inverses, have entries in the local integers.

## Relation to the literature

Known; see `Strip.Lib.General.LinearAlgebra.IntegralLattices` for sources.
-/

@[expose] public section

namespace New

section SplitHecke

open Matrix NumberField Gf Set RingHom

variable {n A W W' E : Type*} [Fintype n] [DecidableEq n] [Field E] [NumberField E] [IsCMField E]
  [CommRing A] [AddCommGroup W] [Module A W] [AddCommGroup W'] [Module A W']
  {w u : FinPlace E} (π : Representation A (Gf E n) W) {π' : Representation A (Gf E n) W'} {v : W}

variable (n w) in
/-- The subgroup of K₀ of elements whose components away from w and w̄ are 1. -/
noncomputable abbrev maxCompactAt : Subgroup (Gf E n) := stdLevel E n ⊓ supportedOn n {w}

/-- At a split place the standard compact subgroup supported there is the image of
`GL_n(O_w)`. -/
lemma map_localIntGL_ofSplitPlace (hw : w.IsSplit) :
    (localIntGL n w).map (ofSplitPlace hw) = maxCompactAt n w := by
  have h_comap : (stdLevel E n).comap (ofSplitPlace hw) = localIntGL n w := by
    ext x
    exact ofSplitPlace_mem_stdLevel hw x
  rw [← h_comap, Subgroup.map_comap_eq, range_ofSplitPlace, inf_comm]

/-- The Hecke operator `T_{w,j}` at a split place `w`: the operator of the double coset of
`diag (ϖ 1_j, 1)` in `GL_n(E_w)`, acting through the embedding `ofSplitPlace hw` of `GL_n(E_w)` in
the finite adelic unitary group. -/
noncomputable def heckeSplit (hw : w.IsSplit) (j : ℕ) : Module.End A W :=
  heckeGL (π.comp (ofSplitPlace hw)) j

/-- `T_{w,j}` is the operator `New.heckeFun` of the indicator function of the double coset. -/
lemma heckeSplit_eq_heckeFun (hw : w.IsSplit) (j : ℕ) :
    heckeSplit π hw j =
      heckeFun (π.comp (ofSplitPlace hw)) (localIntGL n w) ((basicDoubleCoset n w j).indicator 1) :=
        rfl

/-- For a representation π of G_f, the vectors spherical at w: those fixed by all elements of K₀
whose components away from w and w̄ are 1. -/
noncomputable abbrev sphericalAt (w : FinPlace E) : Submodule A W := levelSpace π (maxCompactAt n w)

variable {π} {σ : A →+* A}

/-- The conjugate of a split place is split. -/
lemma FinPlace.IsSplit.star (hw : w.IsSplit) : (Star.star w).IsSplit := star_injective.ne hw

/-- The elements supported at `w, w̄` do not depend on which of the two places is named. -/
lemma Gf.supportedOn_star : supportedOn n {star w} = supportedOn n {w} := by aesop

section SplitPlace

variable (hw : w.IsSplit)

/-- At a split place, spherical means fixed by `GL_n(O_w)` acting through `New.ofSplitPlace`. -/
lemma mem_sphericalAt_iff :
    v ∈ sphericalAt π w ↔ v ∈ levelSpace (π.comp (ofSplitPlace hw)) (localIntGL n w) := by
  simp [sphericalAt, ← map_localIntGL_ofSplitPlace hw, Subgroup.mem_map]

/-- A semilinear map `L` that intertwines, on `v`, the actions of the elements supported at
`w, w̄` intertwines the Hecke operators `T_{w,j}` on `v`. -/
lemma map_heckeSplit (j : ℕ) (L : W →ₛₗ[σ] W')
    (hL : ∀ g ∈ supportedOn n {w}, L (π g v) = π' g (L v) := by tauto) :
    L (heckeSplit π hw j v) = heckeSplit π' hw j (L v) := by
  -- The operator is a finite sum, with coefficients `0` or `1`, of elements supported at `w, w̄`.
  simp [heckeSplit, heckeGL, heckeFun_eq_sum_toFinset, map_indicator, hL]

/-- An element with component 1 at `w` (hence at `w̄`) commutes with `T_{w,j}` on every vector. -/
lemma heckeSplit_comm_of_trivialOn (j : ℕ) {g : Gf E n} (hg : g ∈ trivialOn n {w}) :
    π g (heckeSplit π hw j v) = heckeSplit π hw j (π g v) := by
  -- An element trivial at `w, w̄` commutes with every element supported there.
  refine map_heckeSplit hw j (π g) fun k hk ↦ ?_
  have h_comm : Commute k g := commute_supportedOn_trivialOn hk hg
  calc π g (π k v) = π (g * k) v := by rw [map_mul, mul_apply_eq_comp]
    _ = π (k * g) v := by rw [h_comm.eq]
    _ = π k (π g v) := by rw [map_mul, mul_apply_eq_comp]

/-! ### The operators on spherical vectors -/

/-- For `w` split and `v` spherical at `w`, the vector `T_{w̄,j} v` is the action on `v`, through
`GL_n(E_w)`, of the indicator function of the inverse of the double coset of `diag (ϖ 1_j, 1)`. -/
lemma heckeSplit_star (j : ℕ) (hv : v ∈ sphericalAt π w) :
    heckeSplit π hw.star j v =
      heckeFun (π.comp (ofSplitPlace hw)) (localIntGL n w)
        (fun g : GL n (LocField w) ↦ (basicDoubleCoset n w j).indicator 1 g⁻¹) v := by
  -- Transport the operator along `φ : GL_n(E_w̄) → G_f → GL_n(E_w)`, which by `atPlace_star` is
  -- the conjugate transpose inverse; `heckeFun_comp` asks for the facts below.
  let φ : GL n (LocField (star w)) →* GL n (LocField w) :=
    (atPlace w).comp (ofSplitPlace (n := n) hw.star)
  have h_right_inv := indicator_basicDoubleCoset_mul_inv (A := A) (n := n) (w := w) j
  have h_finite : HasFiniteCosets (localIntGL n (star w))
    ((basicDoubleCoset n (star w) j).indicator (1 : GL n (LocField (star w)) → A)) := by simp
  -- `φ` is onto: the groups embedded at `w` and at `w̄` have the same image.
  have h_surj : Function.Surjective φ := by
    intro g
    obtain ⟨a, ha⟩ := (range_ofSplitPlace hw.star).ge
      (supportedOn_star.ge (ofSplitPlace_mem_supportedOn (n := n) hw g))
    exact ⟨a, by simp [φ, ha]⟩
  -- `φ` matches the maximal compact subgroups.
  have h_level (g : GL n (LocField (star w))) :
    φ g ∈ localIntGL n w ↔ g ∈ localIntGL n (star w) := by
    simp [φ, ← atPlace_star_mem_iff]
  -- The two actions agree: both elements are supported at `w, w̄` with the same `w`-component.
  have h_act (g : GL n (LocField (star w))) :
      π (ofSplitPlace hw.star g) v = π (ofSplitPlace hw (φ g)) v := by
    have h_eq : ofSplitPlace hw.star g = ofSplitPlace hw (φ g) :=
      eq_of_supportedOn (supportedOn_star.le (ofSplitPlace_mem_supportedOn hw.star g))
        (ofSplitPlace_mem_supportedOn hw (φ g)) (by simp [φ])
    rw [h_eq]
  -- The conditions defining `basicDoubleCoset` are stable under the conjugate transpose.
  have h_fun (g : GL n (LocField (star w))) :
      (basicDoubleCoset n (star w) j).indicator (1 : GL n (LocField (star w)) → A) g =
        (basicDoubleCoset n w j).indicator 1 (φ g)⁻¹ := by
    -- `(φ g)⁻¹` is the conjugate transpose of `g`, which keeps the three conditions.
    -- (`-coe_units_inv`: the inverse must stay on the unit for `map_inv` to move it inside.)
    have h_mem : (φ g)⁻¹ ∈ basicDoubleCoset n w j ↔ g ∈ basicDoubleCoset n (star w) j := by
      simp [φ, basicDoubleCoset, ← map_inv, atPlace_star (star_star _), -coe_units_inv,
        ← mapMatrix_apply, ← map_det]
      aesop
    exact Set.indicator_eq_indicator h_mem.symm rfl
  rw [heckeSplit_eq_heckeFun]
  exact heckeFun_comp φ h_right_inv ((mem_sphericalAt_iff hw).mp hv) h_finite h_surj h_level h_act
    h_fun

/-- On a spherical vector, `T_{w,j}` commutes with every element that is integral at `w`. -/
lemma heckeSplit_comm_of_atPlace_mem (j : ℕ) (hv : v ∈ sphericalAt π w) {g : Gf E n}
    (hg : g.atPlace w ∈ localIntGL n w) :
    heckeSplit π hw j (π g v) = π g (heckeSplit π hw j v) := by
  -- Write `g = g / k * k` with `k = ofSplitPlace hw (g.atPlace w)`, so that `g / k` is trivial at
  -- `w`. Then `k` fixes both `v` and `heckeSplit π hw j v`, and `g / k` commutes with the operator.
  set k : Gf E n := ofSplitPlace hw (g.atPlace w) with hk
  have h_sph : v ∈ levelSpace (π.comp (ofSplitPlace hw)) (localIntGL n w) :=
    (mem_sphericalAt_iff hw).mp hv
  have h_off : g / k ∈ trivialOn n {w} := by simp [trivialOn, hk]
  have h_fix : π k v = v := by simpa using mem_levelSpace.mp h_sph ⟨_, hg⟩
  have h_T_sph : heckeSplit π hw j v ∈ levelSpace (π.comp (ofSplitPlace hw)) (localIntGL n w) := by
    rw [heckeSplit_eq_heckeFun]
    exact (isHeckeFunction_basicDoubleCoset j).heckeFun_mem h_sph
  have h_fix_T : π k (heckeSplit π hw j v) = heckeSplit π hw j v := by
    simpa using mem_levelSpace.mp h_T_sph ⟨g.atPlace w, hg⟩
  have h_g (x : W) : π g x = π (g / k) (π k x) := by
    rw [← mul_apply_eq_comp (π (g / k)) (π k), ← map_mul, div_mul_cancel]
  calc heckeSplit π hw j (π g v) = heckeSplit π hw j (π (g / k) v) := by rw [h_g, h_fix]
    _ = π (g / k) (heckeSplit π hw j v) := (heckeSplit_comm_of_trivialOn hw j h_off).symm
    _ = π g (heckeSplit π hw j v) := by rw [h_g, h_fix_T]

/-- The adjoint of `T_{w,j}` is `T_{w̄,j}`. Let `w` be split, let `v` and `v'` be spherical at `w`
for `π` and `π'`, and let `B` be an invariant pairing of `π` with `π'`, `σ`-semilinear in the first
variable. Then `B (T_{w,j} v) v' = B v (T_{w̄,j} v')`. -/
lemma heckeSplit_adjoint (j : ℕ) {Z : Type*} [AddCommMonoid Z] [Module A Z]
    (B : W →ₛₗ[σ] W' →ₗ[A] Z) {v' : W'} (hv : v ∈ sphericalAt π w) (hv' : v' ∈ sphericalAt π' w)
    (hB : ∀ (g : Gf E n) (x : W) (y : W'), B (π g x) (π' g y) = B x y) :
    B (heckeSplit π hw j v) v' = B v (heckeSplit π' hw.star j v') := by
  -- The adjoint is the action at `w` of the inverse double coset, which is `T_{w̄,j}` by
  -- `heckeSplit_star`.
  have h_adj : B (heckeSplit π hw j v) v' = B v (heckeFun (π'.comp (ofSplitPlace hw))
    (localIntGL n w) (fun g ↦ σ ((basicDoubleCoset n w j).indicator 1 g⁻¹)) v') :=
    ((isHeckeFunction_basicDoubleCoset j).heckeFun_adjoint B ((mem_sphericalAt_iff hw).mp hv)
      (fun g ↦ hB (ofSplitPlace hw g)) ((mem_sphericalAt_iff hw).mp hv')).right
  -- `σ` fixes the values `0` and `1` of the indicator function.
  have h_sigma : (fun g : GL n (LocField w) ↦ σ ((basicDoubleCoset n w j).indicator 1 g⁻¹)) =
      fun g ↦ (basicDoubleCoset n w j).indicator 1 g⁻¹ := funext fun g ↦ by simp [indicator]
  rw [h_adj, h_sigma, heckeSplit_star hw j hv']

/-- Let w be split, K a subgroup of K₀ and χ a character of K. If v is spherical at w and of
level (K, χ), then T_{w,j} v is of level (K, χ). -/
lemma heckeSplit_mem_levelSpace (j : ℕ) (hv : v ∈ sphericalAt π w) {K : Subgroup (Gf E n)}
    {χ : K →* A} (hK : K ≤ stdLevel E n) (hv_eigen : v ∈ levelSpace π K χ) :
    heckeSplit π hw j v ∈ levelSpace π K χ := by
  -- Elements of `K` are integral at `w`, so on `v` they commute with the operator.
  refine mem_levelSpace.mpr fun k ↦ ?_
  have hk_int : (k : Gf E n).atPlace w ∈ localIntGL n w := mem_stdLevel_iff.mp (hK k.prop) w
  calc π k (heckeSplit π hw j v) = heckeSplit π hw j (π k v) :=
        (heckeSplit_comm_of_atPlace_mem hw j hv hk_int).symm
    _ = χ k • heckeSplit π hw j v := by rw [mem_levelSpace.mp hv_eigen k, map_smul]

end SplitPlace

end SplitHecke

/-! ## The Hecke polynomial at a split place -/

section HeckePolynomial

variable (n : Type*)
  {W E : Type*} [Fintype n] [DecidableEq n] [AddCommGroup W] [Module ℂ W] [Field E] [NumberField E]
  [NumberField.IsCMField E] (π : Representation ℂ (Gf E n) W) (w : FinPlace E)

/-- For a sequence t_i in a complex vector space and X ∈ ℂ, the sum ∑_{i=0}^{n} (−X)^i
q^{binom(i,2)} t_i, with q the order of the residue field at w and n the number of elements of the
index type `n`. -/
noncomputable def heckePolyEval (t : ℕ → W) (X : ℂ) : W :=
  ∑ i ∈ Finset.range (Fintype.card n + 1), ((-X) ^ i * w.q ^ i.choose 2) • t i

variable {n w} (hw : star w ≠ w)

/-- The Hecke polynomial at `w` as a family of operators on `π`: the function sending `X : ℂ` to
`∑ i ≤ n, (-X)^i q^(i choose 2) T_{w,i}`, with `n` the rank and `q` the order of the residue
field at `w`. Here `hw` is a proof that `star w ≠ w`. -/
noncomputable def heckePolyOp : ℂ → Module.End ℂ W := heckePolyEval n w (heckeSplit π hw)

/-- The vector y is spherical at w (`New.sphericalAt`), that is, fixed by the elements of the
maximal compact subgroup whose components away from w and w̄ are 1. Moreover, the Hecke polynomial
`New.heckePolyOp` at each T ∈ ℂ acts on y by p(T). -/
def HasHeckePolynomial (p : ℂ → ℂ) (y : W) : Prop :=
  y ∈ sphericalAt π w ∧ ∀ T : ℂ, heckePolyOp π hw T y = p T • y

end HeckePolynomial

/-!
## Spherical eigenvectors and adjoints of the Hecke polynomial

Eigenvectors of the `T_{w,i}` and of the Hecke polynomial, equivariant maps and adjoints.
-/

section SphericalHecke

open Finset PowerSeries Polynomial NumberField

variable {E n W W' : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {π : Representation ℂ (Gf E n) W} {w : FinPlace E} {p : ℂ → ℂ} {y : W}
  {π' : Representation ℂ (Gf E n) W'} {hw : star w ≠ w} {σ : ℂ →+* ℂ} (L : W →ₛₗ[σ] W')

/-- A `σ`-semilinear map that is equivariant on `y` for the elements supported above `w` and
`star w` carries the Hecke polynomial at `T` to the Hecke polynomial at `σ T`. -/
theorem map_heckePolyOp (T : ℂ)
    (hL : ∀ g ∈ Gf.supportedOn n {w}, L (π g y) = π' g (L y)) :
    L (heckePolyOp π hw T y) = heckePolyOp π' hw (σ T) (L y) := by
  -- termwise: `L` commutes with each `T_{w,i}` (`map_heckeSplit`)
  simp [heckePolyOp, heckePolyEval, fun i : ℕ ↦ map_heckeSplit hw i L hL]

/-- Let w be split and B a G_f-invariant pairing of π and π', σ-semilinear in the first
variable. On vectors spherical at w, the adjoint of the Hecke polynomial H_w(X) is
H_{w̄}(σX): B(H_w(X)y, z) = B(y, H_{w̄}(σX)z). -/
theorem heckePolyOp_adjoint (hw : w.IsSplit) {Z : Type*} [AddCommGroup Z] [Module ℂ Z] {z : W'}
    (B : W →ₛₗ[σ] W' →ₗ[ℂ] Z) (hy : y ∈ sphericalAt π w) (hz : z ∈ sphericalAt π' w)
    (hB : ∀ (g : Gf E n) (x : W) (y' : W'), B (π g x) (π' g y') = B x y') (X : ℂ) :
    B (heckePolyOp π hw X y) z = B y (heckePolyOp π' hw.star (σ X) z) := by
  -- termwise: the adjoint of `T_{w,i}` is `T_{w̄,i}` (`heckeSplit_adjoint`)
  simp [heckePolyOp, heckePolyEval, ← heckeSplit_adjoint hw _ B hy hz hB]

/-- If `∑_{i ∈ t} U ^ i • b i = Q(U) • ∑_{i ∈ s} U ^ i • a i` for all complex `U`, with `Q(0) = 1`,
then for each `r ∈ s`, `a r` is the coefficient of `X ^ r` in the power series
`Q⁻¹ * ∑_{i ∈ t} X ^ i • b i`. -/
lemma sum_coeff_invOfUnit_smul_eq {R V : Type*} [CommRing R] [Algebra R ℂ] [AddCommGroup V]
    [Module ℂ V] {a b : ℕ → V} {s t : Finset ℕ} {r : ℕ} {Q : R[X]} (hQ : Q.coeff 0 = 1) (hr : r ∈ s)
    (h_rel : ∀ U : ℂ, ∑ i ∈ t, U ^ i • b i = Q.aeval U • ∑ i ∈ s, U ^ i • a i) :
    ∑ i ∈ t,
      algebraMap R ℂ (PowerSeries.coeff r (invOfUnit Q 1 * PowerSeries.X ^ i)) • b i = a r := by
  -- Test with a linear form `f`: the relation becomes an identity of complex polynomials.
  refine Module.eval_apply_injective ℂ (LinearMap.ext fun f ↦ ?_)
  have h_poly : (∑ i ∈ t, f (b i) • .X ^ i : Polynomial ℂ) =
      Q.map (algebraMap R ℂ) * ∑ i ∈ s, f (a i) • .X ^ i := Polynomial.funext fun U ↦ by
    simpa [Polynomial.eval_finsetSum, mul_comm] using congrArg f (h_rel U)
  -- Multiply by the inverse of `Q` as a power series and read the coefficient of `X ^ r`.
  have h_inv : map (algebraMap R ℂ) (invOfUnit Q 1) * map (algebraMap R ℂ) (Q : R⟦X⟧) = 1 := by
    rw [← map_mul, invOfUnit_mul (Q : R⟦X⟧) 1 (hQ), map_one]
  -- The coefficient of `X ^ r` in `Q⁻¹ * X ^ i`, summed against `f (b i)`, is `f (a r)`.
  have h_eq : ∑ i ∈ t,
      algebraMap R ℂ (PowerSeries.coeff r (invOfUnit Q 1 * PowerSeries.X ^ i)) * f (b i) =
        f (a r) :=
    calc _ = PowerSeries.coeff r (map (algebraMap R ℂ) (invOfUnit Q 1) *
          coeToPowerSeries.ringHom (∑ i ∈ t, f (b i) • .X ^ i : Polynomial ℂ)) := by
          simp [mul_sum, mul_comm (f _), ← PowerSeries.coeff_map]
      _ = PowerSeries.coeff r (map (algebraMap R ℂ) (invOfUnit Q 1) *
          coeToPowerSeries.ringHom (Q.map (algebraMap R ℂ) * ∑ i ∈ s, f (a i) • .X ^ i)) := by
          rw [h_poly]
      _ = f (a r) := by simp [← mul_assoc, h_inv, hr]
  simpa [Algebra.smul_def] using h_eq

end SphericalHecke

end New
