module

public import Strip.New.Strip.Cover.LiftSplitNetInputs
public import Strip.New.Strip.Cover.SliceBaseBounds

set_option autoImplicit false

/-! # The canonical base and transport of class lifts

`‖γ‖` and `‖k₀‖` are not bounded on `SliceBase` (fixer invariance). We therefore build the lift at
the canonical base `γ_Z = gramSection Z` (`s₀ = k₀ = 1`) and transport it:

* **`SliceBase.canonical`**: the base `γ_Z = s₀·γ_Z·k₀` with `s₀ = k₀ = 1`, the same `Z`, `T`.
* **`ClassLiftK.transport`**: a lift at `γ_c` for `Ω'` gives a lift at `γ = s₀ γ_c k₀` for every
  `Ω` with `z ∈ Ω ↔ k₀ z ∈ Ω'`, provided `realFrameGram γ_c = realFrameGram γ` (all the bounds
  `Rmax`, `TubeMassBound`, `LiftBound` see `γ` only through `realFrameGram γ`).
-/

@[expose] public section

noncomputable section

