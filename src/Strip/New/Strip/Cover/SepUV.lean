module

public import Strip.New.Strip.Cover.SepBlockAhat
public import Strip.New.Strip.Cover.TubeSplitK

set_option autoImplicit false

/-! # The `E_V`-component of the node point in block coordinates

With `C = C_E(Λ)`, `A = A_Λ`, `X_j(z, Λ) = x_j^{-1/2}·frobL(Λ⁻¹𝒜̂(z))`:

* `inner_frobL`: `⟪frobL M, frobL N⟫ = Re Σ conj(M)·N`;
* `inner_frobL_colK_mulC_eq_zero`: `frobL(C W | 0) ⊥ frobL N` whenever `Cᴴ·kCols N = 0`;
* **`projV_X`**: `P_{E_V} X_j(z, Λ) = x_j^{-1/2}·frobL(C(𝒴(k₀z) + A) | 0)`, i.e. the `E_V`-coordinate
  of the node point is the canonical coordinate `𝒴(k₀z)` of the chart point, shifted by `A_Λ`
  (the first block of `blockIso (EV C) (EP C)`); the rest `X − P_V X` is `⊥ E_V`.
-/

@[expose] public section

noncomputable section
open Matrix Module

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar New.ShearPartition

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁}

end New.Strip34.Cover
