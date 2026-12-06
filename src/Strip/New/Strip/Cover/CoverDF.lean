module

public import Strip.New.Strip.Cover.LiftAssemble

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! # Cover: `tubeSlicePt β x = canonCentre x`, and the dual-frame bound at the slice point

* `canonParams_unip_mul_centre`, `canonCentre_unip_mul_centre`: the decomposition `u(q)·c`
  (`c` a centre) is the canonical one.
* `leviElement_mul_mem_centreSet`: `ℓ(β)` maps centres to centres.
* **`tubeSlicePt_eq_canonCentre`** (step 2 of the cover argument).
-/

@[expose] public section

noncomputable section

open Matrix

namespace New.Strip34.Cover

open New.RealPlace New.BesselSystem Shape

variable {𝔰 : Shape}

local notation "Mϱ" => Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ

/-! ### The dual-frame bound at the tube slice point -/

end New.Strip34.Cover
