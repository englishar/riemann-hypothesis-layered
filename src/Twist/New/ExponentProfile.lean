module

public import Mathlib.Data.Nat.Basic
public import Strip.New.ExponentProfile

/-! # `Strip.New.ExponentProfile`: `Twist` part

The `Twist`-layer declarations of `Strip.New.ExponentProfile`, split out of it in the layered
refactor (stage 3). See `Strip.New.ExponentProfile` for the overview. -/

@[expose] public section

noncomputable section

namespace New

namespace ExponentProfile

lemma isStandard_rh : rh.IsStandard := .inl rfl

lemma rh_ne_strip56 : rh ≠ strip56 := by simp [rh, strip56]

lemma rh_ne_strip45 : rh ≠ strip45 := by simp [rh, strip45]

end ExponentProfile

end New

end
