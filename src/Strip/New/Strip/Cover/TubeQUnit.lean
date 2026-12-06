module

public import Strip.New.Strip.Cover.TubeSFibre
public import Strip.New.Strip.Cover.CellInputPQ
public import Strip.New.Strip.Cover.CellPinv

set_option autoImplicit false

/-! # (owed input): `Qk` is invertible

`QᴴQ = C_EᴴC_E = P_Λ` is positive definite (`Pk_posDef`), so `det Q ≠ 0`. This is the
`IsUnit Q.det` input of `skewChartL_injective` and `volume_sFibre_mul`.
-/

@[expose] public section

noncomputable section
open Matrix MeasureTheory Matrix.Norms.L2Operator
open scoped ComplexOrder MatrixOrder

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar New.ShearPartition

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁}

theorem isUnit_det_Qk (b : SliceBase D γ) (x : Coord (n D)) : IsUnit (Qk b x).det := by
  have hP : IsUnit ((Qk b x)ᴴ * Qk b x).det := by
    rw [Qk_gram]
    exact isUnit_iff_ne_zero.2 (Pk_posDef b x).det_pos.ne'
  rw [det_mul] at hP
  exact isUnit_of_mul_isUnit_right hP

end New.Strip34.Cover
