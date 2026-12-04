module

public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Topology.Algebra.ProperConstSMul
import Mathlib.Topology.Separation.Connected
import TauCeti.Algebra.Module.ZLattice.Covolume
public import Strip.Lib.Adelic.Unitary.ComponentsAndBlockSums
public import Strip.Lib.General.NumberTheory.EmbeddingsAndDifferent
import Strip.Lib.Adelic.Adeles.StrongApproximation
import Strip.Lib.Adelic.Unitary.GramMatrix
import Strip.Lib.Adelic.Unitary.RationalPoints
import Strip.Lib.Base
import Strip.Lib.General.Measure.HaarModulus
import Mathlib.NumberTheory.NumberField.ClassNumber
import Strip.Lib.General.NumberTheory.ImaginaryQuadraticField
public import Strip.Lib.Adelic.Reduction.FirstMinimumShortBases

/-! # `Strip.Lib.Adelic.Reduction.FirstMinimumShortBases`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.Adelic.Reduction.FirstMinimumShortBases`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Adelic.Reduction.FirstMinimumShortBases` for the overview. -/

@[expose] public section

noncomputable section

/-!
## The first minimum: bounds, positivity, orthogonality of short vectors

A space `V` (`New.Space`) with point `x` gives a lattice `New.Space.baseLattice` in `E ^ n` and a
length `‖V.archCoords y‖` (`New.Space.archCoords`), from the finite and the infinite part of the
coordinates `x⁻¹ y` (`New.Space.vecAtPoint`) respectively.

* `New.Space.form_eq_zero_of_norm_mul_lt_one`: lattice vectors with product of lengths below `1` are
  orthogonal, as the value of the form is an algebraic integer (`New.Space.isIntegral_form`) that
  is small at every infinite place (`New.Space.norm_form_le_norm_archCoords_mul`).
-/

section FirstMinimum

open EuclideanSpace Matrix Finset ComplexOrder Norms.L2Operator Prod

namespace New.Space

variable {E : Type*} [Field E] [CMType E] {n : Type _} [Fintype n] [DecidableEq n]
variable {s : n → ℤˣ} {V : Space E n s}
variable {m : Type*} [Fintype m]

/-- For a rational isometry `γ` of `V` and `g` in `G`, the coordinates of `γ y` at `γ g` are the
coordinates of `y` at `g`. Here `γ` enters `G` as x⁻¹γx, with x the point of `V`
(`New.Space.ratEmbed`), and the coordinates at `g` are those in the moved space `V.move g`. -/
lemma move_ratEmbed_mul_vecAtPoint_mulVec (γ : U V.J) (g : G E s) (y : n → E) :
    (V.move (V.ratEmbed γ * g)).vecAtPoint ((γ : Matrix n n E) *ᵥ y) =
      (V.move g).vecAtPoint y :=
  calc (V.move (V.ratEmbed γ * g)).vecAtPoint ((γ : Matrix n n E) *ᵥ y)
    _ = (V.ratEmbed γ * g)⁻¹.adeleMatrix *ᵥ (V.ratEmbed γ).adeleMatrix *ᵥ V.vecAtPoint y := by
      rw [vecAtPoint_move, ratEmbed_mulVec_vecAtPoint]
    _ = g⁻¹.adeleMatrix *ᵥ V.vecAtPoint y := by
      rw [mulVec_mulVec, ← G.adeleMatrix_mul, _root_.mul_inv_rev, inv_mul_cancel_right]
    _ = (V.move g).vecAtPoint y := (vecAtPoint_move g y).symm

/-- For a space `V` = (J, x), a rational isometry `γ` of J (an element of `U V.J`), and `g` in the
adelic unitary group `G E s` of the standard form (diag(s) at the infinite places, 1 at the finite
places), we have L_{γg} = γ L_g. Here L_g = E^n ∩ x_f g_f Ô^n is the base lattice of the moved space
`V.move g`, and `γ` enters `G E s` as x⁻¹γx (`New.Space.ratEmbed`). -/
lemma baseLattice_move_ratEmbed_mul (γ : U V.J) (g : G E s) :
    ((V.move (V.ratEmbed γ * g)).baseLattice : Set (n → E)) =
      (fun y : n → E ↦ (γ : Matrix n n E) *ᵥ y) '' (V.move g).baseLattice := by
  -- Membership of `γ y` on the left and of `y` on the right read the same coordinates.
  have h_mem_iff (y : n → E) :
      (γ : Matrix n n E) *ᵥ y ∈ (V.move (V.ratEmbed γ * g)).baseLattice ↔
        y ∈ (V.move g).baseLattice := by
    simp [baseLattice, move_ratEmbed_mul_vecAtPoint_mulVec]
  ext z
  refine ⟨fun hz ↦ ⟨((γ⁻¹ : U V.J) : Matrix n n E) *ᵥ z, ?_, by simp [mulVec_mulVec]⟩, ?_⟩
  · exact (h_mem_iff _).1 (by simpa [mulVec_mulVec] using hz)
  · rintro ⟨y, hy, rfl⟩
    exact (h_mem_iff y).2 hy

/-- For a space `V` = (J, x), a rational isometry `γ` of J (an element of `U V.J`), `g` in the
adelic unitary group `G E s` of the standard form (diag(s) at the infinite places, 1 at the finite
places), and `y` in E^n, we have ‖γy‖_{γg} = ‖y‖_g. Here ‖y‖_g is the norm of the archimedean
coordinates of `y` in the moved space `V.move g`, and `γ` enters `G E s` as x⁻¹γx
(`New.Space.ratEmbed`), since x carries the form J to the standard one. -/
lemma norm_archCoords_move_ratEmbed_mul_mulVec (γ : U V.J) (g : G E s) (y : n → E) :
    ‖(V.move (V.ratEmbed γ * g)).archCoords ((γ : Matrix n n E) *ᵥ y)‖ =
      ‖(V.move g).archCoords y‖ := by
  simp [archCoords, move_ratEmbed_mul_vecAtPoint_mulVec]

end New.Space

end FirstMinimum

end
