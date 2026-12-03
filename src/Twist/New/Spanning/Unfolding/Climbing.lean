module

import Std.Tactic.BVDecide.Normalize.Bool
public import Strip.New.Spanning.Unfolding.Terms
import Strip.Lib.Adelic.Adeles.StrongApproximation
import Strip.Lib.Adelic.QuotientMeasure.UnfoldingInStages
import Strip.Lib.Adelic.Unitary.CongruenceLevels
import Strip.Lib.Base
import Strip.New.Spanning.RemainingTerms.BorderedDeterminant
import Strip.New.Spanning.Unfolding.AmplitudeSums
import Strip.New.Spanning.Unfolding.CutoffIntegral
import Strip.New.Spanning.Unfolding.Packing
public import Strip.New.Spanning.Unfolding.Climbing

/-! # `Strip.New.Spanning.Unfolding.Climbing`: `Twist` part

The `Twist`-layer declarations of `Strip.New.Spanning.Unfolding.Climbing`, split out of it in the layered
refactor (stage 3). See `Strip.New.Spanning.Unfolding.Climbing` for the overview. -/

@[expose] public section

noncomputable section

/-! ## Residues, meeting places, fixed vectors and open elements -/

namespace New.Filling

open Function Matrix Finset
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

/-- A nonzero vector of the span of the frame modulo the chosen place `w` (first component `false`)
or modulo its conjugate (`true`), given by its coordinates in the frame. -/
abbrev FrameVector {i : Fin 2} (w : S.chosenPlaces i) : Type :=
  Bool × {v : Fin (𝔰.ϱ + 1) → ResField (w : FinPlace E) // v ≠ 0}

/-- For `d = (ε, v)`, the subgroup of the `s` that fix the vector of the span of the frame with
coordinates `v`; the columns of `inclMatrix _ 𝔰.besselFrame` are the frame vectors. If `ε` is false,
`s` acts modulo `w` by its component at `w`; if `ε` is true, it acts modulo the conjugate of `w` by
the inverse adjoint of that component (`S.idOrInvAdjoint ε` makes this choice). See
`mem_vectorFixer`, `mem_vectorFixer_false` and `mem_vectorFixer_true`. -/
def vectorFixer {i : Fin 2} (w : S.chosenPlaces i) (d : S.FrameVector w) : Subgroup S.ResidueGL :=
  (MulAction.stabilizer (GL 𝔰.BesselIndex (ResField (w : FinPlace E)))
      (inclMatrix (ResField (w : FinPlace E)) 𝔰.besselFrame *ᵥ d.2.val)).comap
    (MonoidHom.mk' (fun s : S.ResidueGL ↦ S.idOrInvAdjoint d.1 (s i w)) (by simp))

/-- For `d = (ε, v)`, an element `s` lies in `vectorFixer w d` iff its action modulo the place
`(w, ε)` fixes the combination of the frame vectors with coordinates `v`. -/
lemma mem_vectorFixer {i : Fin 2} {w : S.chosenPlaces i} {d : S.FrameVector w} {s : S.ResidueGL} :
    s ∈ S.vectorFixer w d ↔
      S.actionAt s (⟨i, w⟩, d.1) *ᵥ frameImage 1 *ᵥ d.2.val = frameImage 1 *ᵥ d.2.val :=
  .rfl

/-- To fix a vector modulo the chosen place `w` is to fix it by the component at `w`. -/
lemma mem_vectorFixer_false {i : Fin 2} {w : S.chosenPlaces i}
    {v : {v : Fin (𝔰.ϱ + 1) → ResField (w : FinPlace E) // v ≠ 0}} {s : S.ResidueGL} :
    s ∈ S.vectorFixer w (false, v) ↔
      (s i w).val *ᵥ frameImage 1 *ᵥ v.val = frameImage 1 *ᵥ v.val :=
  .rfl

/-- To fix a vector modulo the conjugate of `w` is to fix, by the inverse transpose of the component
at `w`, the linear form that the vector defines through the Gram matrix of the lattice basis. -/
lemma mem_vectorFixer_true {i : Fin 2} {w : S.chosenPlaces i}
    {v : {v : Fin (𝔰.ϱ + 1) → ResField (w : FinPlace E) // v ≠ 0}} {s : S.ResidueGL} :
    s ∈ S.vectorFixer w (true, v) ↔
      invTransposeGL (s i w) •
          (S.latticeMiddle (ResField (w : FinPlace E))).splitGram *ᵥ frameImage 1 *ᵥ v.val =
        (S.latticeMiddle (ResField (w : FinPlace E))).splitGram *ᵥ frameImage 1 *ᵥ v.val := by
  let : StarRing (ResField (w : FinPlace E)) := starRingOfComm
  let J : GL 𝔰.BesselIndex (ResField (w : FinPlace E)) :=
    (Floors.IsHermitianUnit.isUnit (J := (S.latticeMiddle
      (ResField (w : FinPlace E))).splitGram)).unit
  set x : 𝔰.BesselIndex → ResField (w : FinPlace E) := frameImage 1 *ᵥ v.val
  -- The inverse adjoint is the conjugate of the inverse transpose by `J⁻¹`.
  change (J⁻¹ * invTransposeGL (s i w) * J⁻¹⁻¹) • x = x ↔ invTransposeGL (s i w) • J • x = J • x
  rw [inv_inv, mul_smul, mul_smul, inv_smul_eq_iff]

/-- An element that fixes a nonzero vector of the span of the frame modulo a place meets there. -/
lemma meetsAt_of_mem_vectorFixer {i : Fin 2} {w : S.chosenPlaces i} {d : S.FrameVector w}
    {s : S.ResidueGL} (hs : s ∈ S.vectorFixer w d) : S.MeetsAt s (⟨i, w⟩, d.1) := by
  rw [mem_vectorFixer, ← frameImage_mulVec] at hs
  exact ⟨d.2.val, d.2.val, d.2.property, hs.symm⟩

/-- The subgroup of the elements that fix the given vector modulo `w` or its conjugate, for every
`w` in a set of chosen places above the first level prime. The vectors at other places are
ignored. -/
def fixer (places : Finset (S.chosenPlaces 0))
    (vectors : ∀ w : S.chosenPlaces 0, S.FrameVector w) : Subgroup S.ResidueGL :=
  ⨅ w ∈ places, S.vectorFixer w (vectors w)

/-- An element lies in `fixer places vectors` iff it fixes `vectors w` for every `w` in
`places`. -/
lemma mem_fixer {places : Finset (S.chosenPlaces 0)}
    {vectors : ∀ w : S.chosenPlaces 0, S.FrameVector w} {s : S.ResidueGL} :
    s ∈ S.fixer places vectors ↔ ∀ w ∈ places, s ∈ S.vectorFixer w (vectors w) := by
  simp [fixer, Subgroup.mem_iInf]

open scoped Classical in
/-- For `w` not in `places`, `s` lies in `S.fixer` for `insert w places` and `update vectors w d`
iff `s` lies in `S.fixer places vectors` and in `S.vectorFixer w d`, the subgroup fixing the vector
`d` at `w`. -/
lemma mem_fixer_insert {places : Finset (S.chosenPlaces 0)} {w : S.chosenPlaces 0} (hw : w ∉ places)
    {vectors : ∀ w : S.chosenPlaces 0, S.FrameVector w} {d : S.FrameVector w} {s : S.ResidueGL} :
    s ∈ S.fixer (insert w places) (update vectors w d) ↔
      s ∈ S.fixer places vectors ∧ s ∈ S.vectorFixer w d := by
  rw [mem_fixer, mem_fixer, forall_mem_insert, update_self, and_comm]
  exact and_congr_left' (forall₂_congr fun v hv ↦ by rw [update_of_ne (ne_of_mem_of_not_mem hv hw)])

/-- The element `s` is open: at some chosen place `w` above the first level prime, the leading
principal minors of order less than `𝔰.n = ϱ + 1` of the matrix `(h(f_j, s f_l))` are all nonzero.
Here `f` is the frame, which has `𝔰.n` vectors, `h` is the form in the lattice basis modulo `w`
(its middle block is `S.latticeMiddle`), and `frameGram` is this matrix of products. -/
def IsOpenElement (s : S.ResidueGL) : Prop :=
  ∃ w : S.chosenPlaces 0, ∀ l : Fin 𝔰.n,
    leadingMinor ((S.latticeMiddle (ResField (w : FinPlace E))).frameGram (s 0 w).val) l.castSucc ≠
      0

end New.Filling

end
