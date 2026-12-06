module

public import Strip.New.Strip.KZDerivedActionDual

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Theorem OS as a named conclusion (track A′ interface for KZ-G and KZ-B)

`New.KZ.OS.OSConclusion hg` is, word for word, the conclusion of `New.KZ.OS.theoremOS hg`
(`V ⊗ M(l)` realised in `(L²)ⁿ` by `daMap`, `π = piRep rightRegularL2`, `B = piInner`):
`z : regSet l → V ⊗ M(l)` with, for every `c`,

* `z c ≠ 0`;
* `z c` is `K`-highest of weight `Λ(l_c)` (`l_c = shift l c = l + 2 e_c`);
* `Ω (z c) = κ(l_c) • z c`;
* `π(e_{l_c}) (ι (z c)) = ι (z c)`;
* the generated modules `U(𝔤) z_c` are pairwise `B`-orthogonal, with `⨆ = ⊤`;
* a `gl n`-map `M(l_c) → U(𝔤) z_c`, `c_{l_c} ↦ z_c`, `B`-isometric up to `B(ι z_c, ι z_c)` (GNS).

`New.KZ.OS.OSDualConclusion` is the same for `V* ⊗ M(l)` (`Reg⁻`, `l - 2 e_c`) for a given unitary
realisation `(π, B, ι)` (the conclusion of `theoremOSDual`); `osDualConclusion'` gives it for the
`L²` realisation `daMapDual` (Lemma DA\*) with no hypotheses.

All are theorems here (`osConclusion`, `osDualConclusion`, `osDualConclusion'`): Theorems OS and
OS\* are proved on `spike/strip34-interface` (a8b2966bb, 7c0033d98); no OS direction is a hypothesis. The names are kept so that statements written against the
interface (KZ-G, KZ-B) do not depend on the shape of the proof.
-/

@[expose] public section

noncomputable section

namespace New.KZ.OS

open Finset Module

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] {ε : n → ℤˣ} {l : HCParam ε}

/-- **Theorem OS for `V ⊗ M(l)`, as a statement** (the conclusion of `theoremOS`). -/
def OSConclusion (hg : OSGap l) : Prop :=
  ∃ z : regSet l → (n → l.DsModule),
    (∀ c : regSet l, z c ≠ 0) ∧
    (∀ c : regSet l, (shift l c).IsKHighest (stdTensor l.dsAction) (shift l c).lowestKType (z c)) ∧
    (∀ c : regSet l,
      (stdTensor l.dsAction).casimirK 1 (z c) = ((shift l c).casimirValue : ℂ) • z c) ∧
    (∀ c : regSet l, integratedRep (piRep rightRegularL2) (shift l c).dsKernel
        (daMap hg.hasLargeGap (z c)) = daMap hg.hasLargeGap (z c)) ∧
    (∀ c c' : regSet l, c ≠ c' → ∀ x ∈ (stdTensor l.dsAction).filtration 1 (z c) 0,
      ∀ y ∈ (stdTensor l.dsAction).filtration 1 (z c') 0,
        piInner (κ := n) (H := MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure (USign ε)))
          (daMap hg.hasLargeGap x) (daMap hg.hasLargeGap y) = 0) ∧
    (⨆ c : regSet l, (stdTensor l.dsAction).filtration 1 (z c) 0) = ⊤ ∧
    (∀ c : regSet l, ∃ φ : (shift l c).DsModule →ₗ[ℂ] (n → l.DsModule),
      φ (shift l c).dsGenerator = z c ∧
      (∀ (a b : n) (v : (shift l c).DsModule),
        φ ((shift l c).dsAction.E a b v) = (stdTensor l.dsAction).E a b (φ v)) ∧
      ∀ u v : (shift l c).DsModule,
        piInner (κ := n) (H := MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure (USign ε)))
          (daMap hg.hasLargeGap (φ u)) (daMap hg.hasLargeGap (φ v)) =
        piInner (κ := n) (H := MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure (USign ε)))
          (daMap hg.hasLargeGap (z c)) (daMap hg.hasLargeGap (z c)) *
          (haveI := hg.hasLargeGap_shift c.2; inner ℂ u v))

/-- **Theorem OS\* for `V* ⊗ M(l)`, as a statement**, for a unitary realisation `(π, B, ι)`
(the conclusion of `theoremOSDual`). -/
def OSDualConclusion (hg : OSGap l) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (π : USign ε →* X →L[ℂ] X) (B : X →L⋆[ℂ] X →L[ℂ] ℂ)
    (ι : (n → l.DsModule) →ₗ[ℂ] X) : Prop :=
  ∃ z : regSetNeg l → (n → l.DsModule),
    (∀ c : regSetNeg l, z c ≠ 0) ∧
    (∀ c : regSetNeg l,
      (shiftNeg l c).IsKHighest (dualTensor l.dsAction) (shiftNeg l c).lowestKType (z c)) ∧
    (∀ c : regSetNeg l,
      (dualTensor l.dsAction).casimirK 1 (z c) = ((shiftNeg l c).casimirValue : ℂ) • z c) ∧
    (∀ c : regSetNeg l, integratedRep π (shiftNeg l c).dsKernel (ι (z c)) = ι (z c)) ∧
    (∀ c c' : regSetNeg l, c ≠ c' → ∀ x ∈ (dualTensor l.dsAction).filtration 1 (z c) 0,
      ∀ y ∈ (dualTensor l.dsAction).filtration 1 (z c') 0, B (ι x) (ι y) = 0) ∧
    (⨆ c : regSetNeg l, (dualTensor l.dsAction).filtration 1 (z c) 0) = ⊤ ∧
    (∀ c : regSetNeg l, ∃ φ : (shiftNeg l c).DsModule →ₗ[ℂ] (n → l.DsModule),
      φ (shiftNeg l c).dsGenerator = z c ∧
      (∀ (a b : n) (v : (shiftNeg l c).DsModule),
        φ ((shiftNeg l c).dsAction.E a b v) = (dualTensor l.dsAction).E a b (φ v)) ∧
      ∀ u v : (shiftNeg l c).DsModule, B (ι (φ u)) (ι (φ v)) =
        B (ι (z c)) (ι (z c)) * (haveI := hg.hasLargeGap_shiftNeg c.2; inner ℂ u v))

/-- `OSConclusion` holds (Theorem OS). -/
theorem osConclusion (hg : OSGap l) : OSConclusion hg := theoremOS hg

/-- `OSDualConclusion` for the `L²` realisation `daMapDual` (Theorem OS\* with Lemma DA\*),
unconditionally. -/
theorem osDualConclusion' (hg : OSGap l) :
    OSDualConclusion hg (piRep (κ := n) (rightRegularL2 (ε := ε))) piInner
      (daMapDual hg.hasLargeGap) :=
  theoremOSDual' hg

end New.KZ.OS
