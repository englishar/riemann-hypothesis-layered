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
import Mathlib.LinearAlgebra.Matrix.Permutation
import Twist.Lib.Adelic.Hecke.ClassSums
public import Strip.Lib.Weil.Unramified.HeckeGL

/-! # `Strip.Lib.Weil.Unramified.HeckeGL`: `Twist` part

The `Twist`-layer declarations of `Strip.Lib.Weil.Unramified.HeckeGL`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Weil.Unramified.HeckeGL` for the overview. -/

@[expose] public section

noncomputable section

section HeckeGL

open Matrix IsLocalRing Module Valued DoubleCoset Set Finset WithZero

namespace New

variable {n : Type*} {A W E : Type*} [Fintype n] [DecidableEq n] [Field E] [NumberField E]
  {w : FinPlace E} [CommRing A] [AddCommGroup W] [Module A W]
  {π : Representation A (GL n (LocField w)) W} {j : ℕ} {g : GL n (LocField w)} {i : ℕ}
  {g' : GL n (LocField w)} {m : Type*} {ϖ : (LocField w)ˣ} {z : Matrix m n (LocField w)}
  (U : Submodule (ResField w) (n → ResField w))

attribute [-simp] WithZero.inv_exp
attribute [local simp] WithZero.exp_neg

/-- The congruence subgroups `New.localCongruence` n w m are open in GL_n(E_w). -/
lemma isOpen_localCongruence {m : ℕ} : (localCongruence n w m).IsOpen := by
  refine isOpen_congruenceGL (isOpen_integer _) ?_
  -- The level is the closed ball of radius `v (ϖ ^ (m + 1))`, which is open.
  have h_ball : ((v (R := LocField w)).leSubmodule (exp (-(m.succ : ℤ))) : Set (LocField w)) =
      {x | v.restrict x ≤ v.restrict ((uniformizer w ^ m.succ : (LocField w)ˣ) : LocField w)} := by
    ext x
    rw [SetLike.mem_coe, Set.mem_ofPred_eq, v.restrict_le_iff]
    simp [v_uniformizer]
  rw [h_ball]
  exact isOpen_closedBall _ ((uniformizer w ^ m.succ).isUnit.map v.restrict).ne_zero

/-! ### Reduction of matrices and the kernel of the reduction -/

/-- The matrix `g` has entries in `O_w`, and `0` is a simple root of its characteristic polynomial
modulo `w`. -/
def HasSimpleZero (g : GL n (LocField w)) : Prop :=
  (∀ i j : n, Valued.v (g i j) ≤ 1) ∧ (g.val.map residueOrZero).charpoly.rootMultiplicity 0 = 1

end New

end HeckeGL

end
