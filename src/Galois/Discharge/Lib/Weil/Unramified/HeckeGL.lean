module

public import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SubspaceOrbit
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.TotallySplit
public import Strip.Lib.Adelic.Unitary.CongruenceLevels
public import Strip.Lib.Adelic.Hecke.ClassSums
public import Strip.Lib.Adelic.Unitary.ComponentsAndBlockSums
import Strip.Lib.Adelic.Adeles.IdeleModulus
import Strip.Lib.Adelic.Adeles.StrongApproximation
import Strip.Lib.General.LinearAlgebra.HermiteForm
import Galois.Discharge.Lib.LocalGL.Iwahori.ParahoricStructure
public import Twist.Lib.Weil.Unramified.HeckeGL

/-! # `Strip.Lib.Weil.Unramified.HeckeGL`: `Galois.Discharge` part

The `Galois.Discharge`-layer declarations of `Strip.Lib.Weil.Unramified.HeckeGL`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Weil.Unramified.HeckeGL` for the overview. -/

@[expose] public section

noncomputable section

/-!
## Basic double cosets of GL_n at a place, indexed by subspaces

For g in `New.basicDoubleCoset` n w j, the coset K g is determined by the kernel of g mod w
(`New.residueKer`), a subspace of k_w^n of dimension j. Every such subspace occurs.

Valuations are multiplicative: `v x ≤ 1` means integral and `v ϖ = exp (-1)`.
-/

section HeckeGL

open Matrix IsLocalRing Module Valued DoubleCoset Set Finset WithZero

namespace New

section

variable (n : Type*)
  {A W E : Type*} [Fintype n] [DecidableEq n] [Field E] [NumberField E]
  (w : FinPlace E) [CommRing A] [AddCommGroup W] [Module A W]

/-- The ring of integers O_w of the local field E_w is compact. -/
instance instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt : CompactSpace 𝒪[LocField w] := compactSpace_LocInt w

end

variable {n : Type*} {A W E : Type*} [Fintype n] [DecidableEq n] [Field E] [NumberField E]
  {w : FinPlace E} [CommRing A] [AddCommGroup W] [Module A W]
  {π : Representation A (GL n (LocField w)) W} {j : ℕ} {g : GL n (LocField w)} {i : ℕ}
  {g' : GL n (LocField w)} {m : Type*} {ϖ : (LocField w)ˣ} {z : Matrix m n (LocField w)}
  (U : Submodule (ResField w) (n → ResField w))

attribute [-simp] WithZero.inv_exp
attribute [local simp] WithZero.exp_neg

/-! ### The Hecke operators on vectors fixed by GL_n(O_w) -/

/-- The indicator of `basicDoubleCoset n w j` is invariant under right multiplication by
`GL_n(O_w)`. -/
lemma indicator_basicDoubleCoset_mul (j : ℕ) (g : GL n (LocField w)) (k : localIntGL n w) :
    (basicDoubleCoset n w j).indicator (1 : GL n (LocField w) → A) (g * k) =
      (basicDoubleCoset n w j).indicator 1 g :=
  ((isHeckeFunction_basicDoubleCoset (A := A) j).2 g k k.property).1

/-- Let ϖ be a uniformiser of E_w and n = i + j. Then ϖ x lies in `New.basicDoubleCoset` n w j
exactly when x⁻¹ lies in `New.basicDoubleCoset` n w i: the two integrality conditions are
exchanged, and det (ϖ x) has order n = i + j plus that of det x. -/
lemma scalar_mul_mem_basicDoubleCoset_iff (hϖ : Valued.v ϖ.val = exp (-1))
    (hn : Fintype.card n = i + j) (x : GL n (LocField w)) :
    GeneralLinearGroup.scalar n ϖ * x ∈ basicDoubleCoset n w j ↔
      x⁻¹ ∈ basicDoubleCoset n w i := by
  -- The two integrality conditions trade places: `v (ϖ y) = exp (-1) * v y`. And
  -- `det (ϖ x) = ϖ ^ n * det x`.
  refine Iff.trans ?_ and_left_comm
  have h_entry (y : LocField w) : (exp 1)⁻¹ * Valued.v y ≤ 1 ↔ Valued.v y ≤ exp 1 := by
    simp [field]
  have h_det : (exp (j : ℤ))⁻¹ * (exp (i : ℤ))⁻¹ * Valued.v x.val.det = (exp (j : ℤ))⁻¹ ↔
      Valued.v x⁻¹.val.det = (exp (i : ℤ))⁻¹ := by
    simp [field]
  -- `coe_units_inv` is left out so that `(ϖ x)⁻¹` stays a unit, whose determinant `← map_inv`
  -- reads.
  simp [basicDoubleCoset, -coe_units_inv, ← map_inv, hϖ, hn, h_entry, h_det]

/-- Let ϖ be a uniformiser of E_w, n = i + j, and x fixed by GL_n(O_w). Acting on x by the
indicator of the inverse of the double coset of T_i and then by the scalar matrix ϖ gives
T_j x. -/
lemma heckeGL_dual {x : W} (hx : x ∈ levelSpace (A := A) π (localIntGL n w))
    (hϖ : v ϖ.val = exp (-1)) (hn : Fintype.card n = i + j) :
    π (GeneralLinearGroup.scalar n ϖ)
        (heckeFun π (localIntGL n w) (fun g : GL n (LocField w) ↦
          (basicDoubleCoset n w i).indicator 1 g⁻¹)
          x) =
      heckeGL π j x := by
  classical
  -- Acting by `ϖ⁻¹` on `T_j x` translates the indicator function of `New.basicDoubleCoset` n w j
  -- by `ϖ`, which turns it into `g ↦ 1_D(g⁻¹)`, D = `New.basicDoubleCoset` n w i.
  have h_right_inv := indicator_basicDoubleCoset_mul (A := A) (n := n) (w := w) j
  have h_indicator :
      (fun g : GL n (LocField w) ↦
        (basicDoubleCoset n w j).indicator (1 : GL n (LocField w) → A) ((.scalar n ϖ)⁻¹⁻¹ * g)) =
        fun g ↦ (basicDoubleCoset n w i).indicator 1 g⁻¹ := by
    simp [indicator_apply, scalar_mul_mem_basicDoubleCoset_iff hϖ hn]
  have h_shift :
      heckeFun π (localIntGL n w) (fun g ↦ (basicDoubleCoset n w i).indicator 1 g⁻¹) x =
        π (.scalar n ϖ)⁻¹ (heckeGL π j x) := by
    rw [← h_indicator, heckeGL]
    exact heckeFun_comp_inv_mul (isHeckeFunction_basicDoubleCoset j).left h_right_inv hx
      (.scalar n ϖ)⁻¹
  rw [eq_comm, ← π.inv_apply_eq_iff]
  exact h_shift.symm

/-- On a GL_n(O_w)-fixed vector x, the Hecke operator T_0 = `New.heckeGL` π 0 acts as the
identity. -/
lemma heckeGL_zero {x : W} (hx : x ∈ levelSpace (A := A) π (localIntGL n w)) :
    heckeGL π 0 x = x := by
  -- The sum has the single term `U = ⊥`, whose representative `γ` lies in `localIntGL` and so fixes
  -- `x`.
  set γ : GL n (LocField w) :=
    transposeGL (basicCosetRep (⊥ : Submodule (ResField w) (n → ResField w))) with hγ
  obtain ⟨h_int, -, h_det⟩ : γ ∈ basicDoubleCoset n w 0 := by
    simpa using transposeGL_mem_basicDoubleCoset.mpr (basicCosetRep_mem_basicDoubleCoset ⊥)
  have h_Kw : γ ∈ localIntGL n w := mem_intGL_iff_det.mpr ⟨h_int, by simpa using h_det⟩
  simp [heckeGL_eq_sum hx, filter_eq', ← hγ, mem_levelSpace.mp hx ⟨_, h_Kw⟩]

end New

end HeckeGL

end
