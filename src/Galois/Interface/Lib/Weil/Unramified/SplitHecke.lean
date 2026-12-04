module

public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import TauCeti.LinearAlgebra.PolynomialFamily
public import Strip.Lib.Adelic.Hecke.ClassSums
public import Strip.Lib.Adelic.Unitary.Defs
import Strip.Lib.Adelic.Adeles.StrongApproximation
import Strip.Lib.Weil.Unramified.HeckeGL
public import Twist.Lib.Weil.Unramified.SplitHecke
public import Galois.Interface.Lib.Adelic.Hecke.ClassSums
public import Twist.Lib.General.LinearAlgebra.Eigenvalues
public import Galois.Interface.Lib.General.LinearAlgebra.IntegralLattices

/-! # `Strip.Lib.Weil.Unramified.SplitHecke`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.Weil.Unramified.SplitHecke`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Weil.Unramified.SplitHecke` for the overview. -/

@[expose] public section

namespace New

section SplitHecke

open Matrix NumberField Gf Set RingHom

variable {n A W W' E : Type*} [Fintype n] [DecidableEq n] [Field E] [NumberField E] [IsCMField E]
  [CommRing A] [AddCommGroup W] [Module A W] [AddCommGroup W'] [Module A W']
  {w u : FinPlace E} (π : Representation A (Gf E n) W) {π' : Representation A (Gf E n) W'} {v : W}

variable {π} {σ : A →+* A}

/-! ### The operators on spherical vectors -/

omit [IsCMField E] in
/-- The function `g ↦ 1_D(g⁻¹)`, for `D` the double coset `New.basicDoubleCoset n w j`, is
bi-invariant under `GL_n(O_w)` and lives on finitely many cosets. -/
private lemma isHeckeFunction_basicDoubleCoset_inv (w : FinPlace E) (j : ℕ) :
    IsHeckeFunction (A := A) (localIntGL n w)
      (fun g : GL n (LocField w) ↦ (basicDoubleCoset n w j).indicator 1 g⁻¹) := by
  -- Part (a) of `IsHeckeFunction.heckeFun_adjoint` holds for any pairing: take the zero pairing
  -- on the trivial representation and the vector `0`.
  have h_zero : (0 : A) ∈ levelSpace (Representation.trivial A (GL n (LocField w)) A)
    (localIntGL n w) := zero_mem _
  exact ((isHeckeFunction_basicDoubleCoset j).heckeFun_adjoint (σ := RingHom.id A) (Z := A) 0
    h_zero (by simp) h_zero).left

/-- Hecke operators at split places `w` and `u` commute on a vector `v` spherical at both:
`T_{w,i} T_{u,j} v = T_{u,j} T_{w,i} v`. A case of the commutativity of the spherical Hecke
algebra. -/
lemma heckeSplit_comm (hw : w.IsSplit) (hu : u.IsSplit) (i j : ℕ) (hv : v ∈ sphericalAt π w)
    (hv' : v ∈ sphericalAt π u) :
    heckeSplit π hw i (heckeSplit π hu j v) = heckeSplit π hu j (heckeSplit π hw i v) := by
  have h_sph : v ∈ levelSpace (π.comp (ofSplitPlace hw)) (localIntGL n w) :=
    (mem_sphericalAt_iff hw).mp hv
  rcases em (w = u ∨ star w = u) with (rfl | rfl) | h_ne
  · -- same place: Gelfand's trick (`IsHeckeFunction.heckeFun_comm`: bi-invariant functions commute)
    rw [heckeSplit_eq_heckeFun π hw i, heckeSplit_eq_heckeFun π hu j]
    exact (isHeckeFunction_basicDoubleCoset i).heckeFun_comm (isHeckeFunction_basicDoubleCoset j)
      h_sph
  · -- conjugate places: on vectors spherical at `w`, `T_{w̄,j}` is the action at `w` of the inverse
    -- double coset (`heckeSplit_star`), which is again bi-invariant, so Gelfand's trick applies
    have h_Tv_sph : heckeSplit π hw i v ∈ sphericalAt π w :=
      heckeSplit_mem_levelSpace hw i hv inf_le_left hv
    rw [heckeSplit_star hw j h_Tv_sph, heckeSplit_star hw j hv, heckeSplit_eq_heckeFun π hw i]
    exact (isHeckeFunction_basicDoubleCoset i).heckeFun_comm
      (isHeckeFunction_basicDoubleCoset_inv w j)
      h_sph
  · -- different pairs of places: elements supported at `u, ū` are trivial at `w`, so commute with
    -- `T_{w,i}` (`heckeSplit_comm_of_trivialOn`)
    refine map_heckeSplit hu j (heckeSplit π hw i) fun g hg ↦ ?_
    have h_triv : g ∈ trivialOn n {w} := by simp_all [trivialOn]
    exact (heckeSplit_comm_of_trivialOn hw i h_triv).symm

/-! ### Joint eigenvectors in a unitary representation -/

/-- Let `B` be a sesquilinear form with `B y y ≠ 0` for `y ≠ 0`, and let `T'` be adjoint to `T`
and commute with it. If a power of `T' - c` kills `x`, then `T x = star c • x`. -/
lemma eigenvector_of_pow_adjoint {V : Type*} [AddCommGroup V] [Module ℂ V] {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
    {T T' : Module.End ℂ V} {c : ℂ} (hB : ∀ y : V, B y y = 0 → y = 0)
    (h_adj : ∀ y z : V, B (T y) z = B y (T' z)) (h_comm : ∀ y : V, T (T' y) = T' (T y)) (k : ℕ)
    (x : V) (hx : ((T' - c • 1) ^ k) x = 0) :
    T x = star c • x := by
  induction k generalizing x with
  | zero => simp_all
  | succ k ih =>
    -- `y = (T - c̄) x` is killed by `T' - c`, as `T - c̄` kills `(T' - c) x` by induction.
    -- Moving `T - c̄` across `B` turns it into `T' - c`, so `B y y = 0`.
    set y : V := T x - star c • x with hy
    have h_ih : T (T' x - c • x) = star c • (T' x - c • x) := ih _ (by simpa [pow_succ] using hx)
    have h_kill : T' y - c • y = 0 := by
      simpa [hy, h_comm, smul_sub, smul_comm c, sub_sub_sub_comm] using sub_eq_zero.mpr h_ih
    refine sub_eq_zero.mp (hB y ?_)
    calc B y y = B (T x) y - c * B x y := by simp [hy]
      _ = B x (T' y - c • y) := by simp [h_adj]
      _ = 0 := by simp [h_kill]

open ComplexOrder in
/-- Spectral theorem for spherical Hecke operators. Let `π` be a unitary representation of the
finite adelic unitary group and `S` a set of split places stable under conjugation. Let `U` be a
finite-dimensional subspace, spherical at every `w ∈ S` and stable under every `T_{w,j}` with
`w ∈ S`. Then `U` lies in the span of its vectors `x` that are eigenvectors of all these `T_{w,j}`
at once; `c w j` is the eigenvalue. -/
lemma IsUnitary.le_span_joint_eigenvectors [Module ℂ W] {π : Representation ℂ (Gf E n) W}
    {B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ} (hB : IsUnitary π B) {S : Set (FinPlace E)}
    (h_split : ∀ w ∈ S, w.IsSplit) (h_star : ∀ w ∈ S, star w ∈ S)
    {U : Submodule ℂ W} [Module.Finite ℂ U] (hU : ∀ w ∈ S, U ≤ sphericalAt π w)
    (h_stable : ∀ w (hw : w ∈ S) (j : ℕ), ∀ x ∈ U, heckeSplit π (h_split w hw) j x ∈ U) :
    U ≤ Submodule.span ℂ {x ∈ U | ∃ c : FinPlace E → ℕ → ℂ,
      ∀ w (hw : w ∈ S) (j : ℕ), heckeSplit π (h_split w hw) j x = c w j • x} := by
  -- If the span were proper, the commuting operators `T_{w̄,i}` on `U` would have a joint
  -- generalised eigenspace not contained in it. But `T_{w̄,i}` is adjoint to `T_{w,i}` and commutes
  -- with it, so each vector of that space is a joint eigenvector of the `T_{w,i}`.
  classical
  let T' (w : S) (i : ℕ) : Module.End ℂ W := heckeSplit π (h_split w w.property).star i
  have h_stable' (w : S) (i : ℕ) : ∀ x ∈ U, T' w i x ∈ U := h_stable _ (h_star w w.property) i
  have h_comm' (w u : S) (i j : ℕ) : ∀ x ∈ U, T' w i (T' u j x) = T' u j (T' w i x) := fun x hx ↦
    heckeSplit_comm _ _ i j (hU _ (h_star w w.property) hx) (hU _ (h_star u u.property) hx)
  rw [← U.comap_subtype_eq_top]
  by_contra h_ne
  obtain ⟨c, h_not_le, -⟩ := exists_eigenvector_of_commute (fun a : S × ℕ ↦ T' a.1 a.2)
    (fun a ↦ h_stable' a.1 a.2) (fun a b ↦ h_comm' a.1 b.1 a.2 b.2) h_ne
  refine h_not_le fun x hx ↦ Submodule.subset_span ⟨x.property,
    fun w i ↦ if hwS : w ∈ S then star (c (⟨w, hwS⟩, i)) else 0, fun w hwS i ↦ ?_⟩
  -- A power of `T_{w̄,i} - c (w, i)` kills `x`: apply `eigenvector_of_pow_adjoint` on `U`.
  have hw : w.IsSplit := h_split w hwS
  let T_U : Module.End ℂ U := (heckeSplit π hw i).restrict (h_stable w hwS i)
  let T'_U : Module.End ℂ U := (T' ⟨w, hwS⟩ i).restrict (h_stable' ⟨w, hwS⟩ i)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ((T'_U - c (⟨w, hwS⟩, i) • 1) ^ k) x = 0 :=
    (Module.End.mem_maxGenEigenspace ..).1 ((Submodule.mem_iInf _).1 hx (⟨w, hwS⟩, i))
  have h_def : ∀ y : U, B.domRestrict₁₂ U U y y = 0 → y = 0 := fun y hy ↦
    by_contra fun hy_ne ↦ (hB.pos y (by simpa using hy_ne)).ne' hy
  -- `T_{w̄,i}` is adjoint to `T_{w,i}`
  have h_adj : ∀ y z : U, B.domRestrict₁₂ U U (T_U y) z = B.domRestrict₁₂ U U y (T'_U z) :=
    fun y z ↦ heckeSplit_adjoint hw i B (hU w hwS y.property) (hU w hwS z.property) hB.map_map_eq
  -- the two operators commute
  have h_comm : ∀ y : U, T_U (T'_U y) = T'_U (T_U y) := fun y ↦
    Subtype.ext <| heckeSplit_comm hw _ i i (hU w hwS y.property) (hU _ (h_star w hwS) y.property)
  simpa [T_U, hwS, Subtype.ext_iff] using eigenvector_of_pow_adjoint h_def h_adj h_comm k x hk

/-- For a complex representation `π` of `Gf E n` that is unitary for the form `B`, let `p` be a set
of split finite places closed under conjugation `star`. Let `U` be a finite-dimensional subspace
that is spherical at every place in `p` and stable under every Hecke operator `heckeSplit π _ j` at
those places. Then `U` is spanned by its vectors that are simultaneous eigenvectors of all these
operators, with eigenvalues indexed by pairs of a place satisfying `p` and a degree `j` (a version
of `IsUnitary.le_span_joint_eigenvectors`). -/
lemma IsUnitary.le_span_hecke_eigenvectors [Module ℂ W] {π : Representation ℂ (Gf E n) W}
    {B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ} (hB : IsUnitary π B) {p : FinPlace E → Prop}
    (hp : ∀ w : FinPlace E, p w → w.IsSplit ∧ p (star w))
    {U : Submodule ℂ W} [Module.Finite ℂ U] (hU : ∀ w : FinPlace E, p w → U ≤ sphericalAt π w)
    (h_stable : ∀ (w : FinPlace E) (hw : p w) (j : ℕ),
      ∀ x ∈ U, heckeSplit π (hp w hw).left j x ∈ U) :
    U ≤ Submodule.span ℂ {x ∈ U | ∃ c : Subtype p × ℕ → ℂ,
      ∀ i : Subtype p × ℕ, heckeSplit π (hp i.fst i.fst.property).left i.snd x = c i • x} := by
  refine (hB.le_span_joint_eigenvectors (S := {w | p w}) (fun w hw ↦ (hp w hw).left)
    (fun w hw ↦ (hp w hw).right) hU h_stable).trans (Submodule.span_mono ?_)
  rintro x ⟨hx, c, hc⟩
  exact ⟨hx, fun (w, j) ↦ c w j, fun (w, j) ↦ hc w w.property j⟩

end SplitHecke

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

/-- A spherical vector on which each `T_i` acts by `t i` is an eigenvector of the Hecke polynomial,
with eigenvalue the polynomial made from the `t i`. -/
theorem hasHeckePolynomial_of_heckeSplit (hy : y ∈ sphericalAt π w) {t : ℕ → ℂ}
    (h : ∀ i : ℕ, heckeSplit π hw i y = t i • y) :
    HasHeckePolynomial π hw (heckePolyEval n w t) y := by
  change y ∈ sphericalAt π w ∧ ∀ T : ℂ, heckePolyOp π hw T y = heckePolyEval n w t T • y
  refine ⟨hy, fun T ↦ ?_⟩
  -- termwise, `T_i` acts on `y` by `t i`
  calc heckePolyOp π hw T y
      = ∑ i ∈ range (Fintype.card n + 1), ((-T) ^ i * w.q ^ i.choose 2) • heckeSplit π hw i y := by
        simp [heckePolyOp, heckePolyEval]
    _ = heckePolyEval n w t T • y := by simp [heckePolyEval, h, sum_smul, mul_smul]

end SphericalHecke

end New
