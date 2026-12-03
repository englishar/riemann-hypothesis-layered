module

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Topology.Separation.CompletelyRegular
public import TauCeti.MeasureTheory.Measure.FiberMeasure
public import Strip.Lib.DiscreteSeries.Haar.GramPolar
import Strip.Lib.Adelic.Adeles.AdditiveCharacter
public import Strip.Lib.DiscreteSeries.Haar.GramFibre
public import Twist.Lib.DiscreteSeries.Haar.GramCoordinates

/-! # `Strip.Lib.DiscreteSeries.Haar.GramFibre`: `Twist` part

The `Twist`-layer declarations of `Strip.Lib.DiscreteSeries.Haar.GramFibre`, split out of it in the layered
refactor (stage 5: the local bounds move up). See `Strip.Lib.DiscreteSeries.Haar.GramFibre` for the overview. -/

@[expose] public section

noncomputable section

namespace New

open Matrix MeasureTheory Measure Complex Fintype ENNReal Norms.L2Operator Filter Topology TauCeti

variable {ι n n₁ n₂ : Type} [Fintype ι] [Fintype n] [Fintype n₁] [Fintype n₂]
  [DecidableEq ι] [DecidableEq n] [DecidableEq n₁] [DecidableEq n₂]
  {J : Matrix ι ι ℂ} [IsHermitianInvolution J]

/-! ### Choosing vectors in turn -/

/-- Choosing one more vector `v`: the case of `New.LeGramFiber.append` in which the second tuple
has one member. Suppose that the law of `g E` under `m` is at most the fibre measure of the Gram
map, that `m'` is carried by the elements that fix `E`, and that the law of `g v` under `m'` is at
most the fibre measure of the map that sends `y` to the vector `Eᴴ J y` and the number `y* J y`.
Then the law of `g (E, v)` under `m ∗ m'` is at most the fibre measure of the Gram map, `(E, v)`
having its columns in the places given by `e`. -/
theorem LeGramFiber.append_vector {E : Matrix ι n₁ ℂ} {v : ι → ℂ} (e : n₁ ⊕ Unit ≃ n)
    {m m' : Measure (U J)} [SFinite m] [SFinite m'] (h_first : LeGramFiber J E m)
    (h_next : IsLeFiberMeasure volume volume
      (fun y : ι → ℂ ↦ (Eᴴ *ᵥ J *ᵥ y, (star y ⬝ᵥ J *ᵥ y).re)) (Eᴴ *ᵥ J *ᵥ v, (star v ⬝ᵥ J *ᵥ v).re)
      (m'.map fun g : U J ↦ g.val.val *ᵥ v))
    (h_fix : ∀ᵐ g : U J ∂m', g.val.val * E = E) :
    LeGramFiber J (joinCol e (E, v)) (m ∗ₘ m') := by
  -- Carry `h_next` from vectors to matrices with one column (`toCol`), and from pairs of a vector
  -- and a number to the two blocks of the Gram matrix (`toCorner`).
  have h_col (A : Matrix ι ι ℂ) (y : ι → ℂ) : A * toCol ι ℂ y = toCol ι ℂ (A *ᵥ y) := rfl
  have h_comm (y : ι → ℂ) : toCorner n₁ (Eᴴ *ᵥ J *ᵥ y, (star y ⬝ᵥ J *ᵥ y).re) =
      (Eᴴ * J * toCol ι ℂ y, gramCoords J (toCol ι ℂ y)) := by
    have h_real : (star y ⬝ᵥ J *ᵥ y).im = 0 :=
      IsHermitianInvolution.isHermitian.im_star_dotProduct_mulVec_self y
    have h_norm : ((toCol ι ℂ y)ᴴ * J * toCol ι ℂ y) () () = star y ⬝ᵥ J *ᵥ y := by
      exact congrArg (fun A : Matrix Unit Unit ℂ ↦ A () ()) (gram_replicateCol J y y)
    rw [toCorner_apply, mulVec_mulVec]
    refine Prod.ext rfl (Matrix.ext fun _ _ ↦ ?_)
    simp [gramCoords, skewCoords, h_norm, h_real]
  have h_moved : IsLeFiberMeasure volume volume
      ((fun y ↦ (Eᴴ * J * y, gramCoords J y)) ∘ toCol ι ℂ)
      (Eᴴ * J * toCol ι ℂ v, gramCoords J (toCol ι ℂ v)) (m'.map fun g ↦ g.val.val *ᵥ v) := by
    rw [← h_comm]
    exact (h_next.comp_homeomorph _ measurePreserving_toCorner).congr (.of_forall h_comm)
  refine h_first.append (E₂ := toCol ι ℂ v) e rfl ?_ h_fix
  simpa (disch := fun_prop) only [(measurePreserving_toCol ι ℂ).map_eq, Measure.map_map, h_col,
    Function.comp_def] using h_moved.map (by fun_prop) (by fun_prop) (by fun_prop)

omit [IsHermitianInvolution J] in
/-- For the empty tuple `E`, the law of `g E` under the unit mass at the identity of `U(J)` is at
most the fibre measure of the Gram map. -/
theorem leGramFiber_dirac [IsEmpty n] (E : Matrix ι n ℂ) : LeGramFiber J E (dirac 1) := by
  have h_vol : MeasurePreserving (fun _ : Matrix n n ℝ × Unit ↦ E) (volume.prod (dirac ())) :=
    ⟨measurable_const,
      by simp [volume_eq_dirac_of_isEmpty E, volume_eq_dirac_of_isEmpty (gramCoords J E)]⟩
  have h_fibre : IsLeFiberMeasure volume volume (gramCoords J) (gramCoords J E)
      ((dirac () : Measure Unit).map fun _ ↦ E) :=
    h_vol.isLeFiberMeasure (by fun_prop) (volume.finiteAt_nhds _)
      (fun _ ↦ .of_forall fun _ ↦ Subsingleton.elim _ _) (.of_forall fun _ ↦ continuousAt_const)
  simpa [LeGramFiber] using h_fibre

/-- The bijection from `p` and one more point onto `q = p ∪ {j}`, for `j` outside `p`: the point
goes to `j`. -/
def subtypeInsertEquiv {α : Type} {p q : α → Prop} {j : α} (hj : ¬p j)
    (hq : ∀ i : α, q i ↔ p i ∨ i = j) : Subtype p ⊕ Unit ≃ Subtype q :=
  .ofBijective (Sum.elim (fun i ↦ ⟨i, (hq i).2 (.inl i.2)⟩) fun _ ↦ ⟨j, (hq j).2 (.inr rfl)⟩) <| by
    simp only [Function.Bijective, Function.Injective, Function.Surjective, Sum.forall,
      Sum.exists, Subtype.forall, Subtype.exists, Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq]
    grind

/-- Choosing one more basis vector, `inclMatrix ℂ Subtype.val` being the matrix with the columns
`e_i` for the `i` in a set of indices. Let `p` be a set of indices, `j` an index outside it and
`q = p ∪ {j}`. Let the law of `g (e_i)_{i ∈ p}` under `m` be at most the fibre measure of the Gram
map. Let `m'` be carried by the elements that fix these `e_i`, and let the law of `g e_j` under
`m'` be at most the fibre measure of the `J`-products of a vector `y` with them and with itself.
Then the law of `g (e_i)_{i ∈ q}` under `m ∗ m'` is at most the fibre measure of the Gram map. -/
theorem LeGramFiber.insert {p q : ι → Prop} [DecidablePred p] [DecidablePred q] {j : ι}
    (hj : ¬p j) (hq : ∀ i : ι, q i ↔ p i ∨ i = j) {m m' : Measure (U J)} [SFinite m] [SFinite m']
    (h_first : LeGramFiber J (inclMatrix ℂ (Subtype.val : Subtype p → ι)) m)
    (h_next : IsLeFiberMeasure volume volume
      (fun y : ι → ℂ ↦ (fun i : Subtype p ↦ (J *ᵥ y) i, (star y ⬝ᵥ J *ᵥ y).re))
      (fun i : Subtype p ↦ J i j, (J j j).re) (m'.map fun g : U J ↦ g.val.val *ᵥ Pi.single j 1))
    (h_fix : ∀ᵐ g : U J ∂m', ∀ i k : ι, p k → g.val.val i k = (1 : Matrix ι ι ℂ) i k) :
    LeGramFiber J (inclMatrix ℂ (Subtype.val : Subtype q → ι)) (m ∗ₘ m') := by
  set E : Matrix ι (Subtype p) ℂ := inclMatrix ℂ Subtype.val
  have h_join :
      joinCol (subtypeInsertEquiv hj hq) (E, Pi.single j 1) = inclMatrix ℂ Subtype.val := by
    ext i k
    obtain ⟨k | ⟨⟩, rfl⟩ := (subtypeInsertEquiv hj hq).surjective k
    · exact joinCol_inl ..
    · exact (joinCol_inr ..).trans (Pi.single_apply j 1 i)
  have h_products (y : ι → ℂ) : Eᴴ *ᵥ y = fun i : Subtype p ↦ y i :=
    funext fun i ↦ by simp [E, inclMatrix, mulVec, dotProduct, Matrix.one_apply]
  rw [← h_join]
  refine h_first.append_vector _ ?_ (h_fix.mono fun g hg ↦
    (mul_inclMatrix g.val.val _).trans (Matrix.ext fun i k ↦ hg i k k.property))
  -- `mulVec_mulVec` would merge `Eᴴ` and `J` before `h_products` applies.
  simpa [h_products, -mulVec_mulVec] using h_next

end New

end
