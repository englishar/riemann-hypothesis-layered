module

import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.RingTheory.PicardGroup
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import Strip.Lib.Weil.DualPair.Defs
public import Strip.Lib.Weil.Unramified.HeckeGL
import Strip.Lib.DiscreteSeries.Haar.CayleyChart

/-! # `Twist.Lib.General.LinearAlgebra.BlockEmbeddings`: `Strip` part

The `Strip`-layer declarations of `Twist.Lib.General.LinearAlgebra.BlockEmbeddings`, split out of it in the layered
refactor (stage 3). See `Twist.Lib.General.LinearAlgebra.BlockEmbeddings` for the overview. -/

@[expose] public section

noncomputable section

/-!
## The embedding diag(g, 1), the opposite parabolic and residue data

Here `u : r → n` is a map of index sets, mostly an embedding.
-/

namespace New

open Matrix Set

variable {r n n' R S ι : Type*} [CommRing R] [CommRing S]

lemma map_inclMatrix (f : R →+* S) (u : r → n) [DecidableEq n] :
    (inclMatrix R u).map f = inclMatrix S u := by
  rw [inclMatrix, ← submatrix_map, Matrix.map_one f f.map_zero f.map_one, inclMatrix]

variable {E : Type*} [Field E] [NumberField E]
  {T : Matrix n n' R} [Fintype n] [DecidableEq n]

/-- For an embedding u of index sets, multiplying T on the left by the transpose of
`inclMatrix R u` selects the rows of T indexed by u. -/
lemma inclMatrix_transpose_mul (u : r ↪ n) :
    (inclMatrix R u)ᵀ * T = T.submatrix u id := by
  ext i j
  simp [inclMatrix, Matrix.mul_apply, Matrix.one_apply]

@[simp]
lemma inclMatrix_transpose_mul_self [DecidableEq r] (u : r ↪ n) :
    (inclMatrix R u)ᵀ * inclMatrix R u = 1 := by
  rw [inclMatrix_transpose_mul, inclMatrix, submatrix_submatrix]
  exact submatrix_one_embedding u

variable [Fintype r]

open scoped Classical in
/-- For a family of places `w i` of E, the function on finite adelic matrices x
(given as vectors on index pairs) equal to f of the family of the reductions of x at the places
`w i` if x is integral at all of them, and 0 otherwise. -/
def residueDatum (w : ι → FinPlace E) (f : ((i : ι) → Matrix n' n (ResField (w i))) → ℂ)
    (x : n' × n → 𝔸f E) : ℂ :=
  if ∀ (i : ι) (p : n' × n), x p (w i) ∈ LocInt (w i) then
    f fun i ↦ (vecToMatrix x : Matrix n' n (𝔸f E)).map (residueOrZero ∘ evalAt (w i))
  else 0

/-- The block of diag(g, 1) with rows and columns in the image of u is g. -/
lemma submatrix_extendGL [DecidableEq r] (u : r ↪ n) (g : GL r R) :
    (u.extendGL _ g).val.submatrix u u = g.val := by
  ext i j
  exact u.coe_extendGL_apply_apply g i j

omit [Fintype n] in
/-- A matrix T is the extension by zero of its rows indexed by u exactly when its other rows
vanish. -/
lemma eq_inclMatrix_mul_iff [DecidableEq r] (u : r ↪ n) :
    T = inclMatrix R u * T.submatrix u id ↔ ∀ i ∉ range u, ∀ j : n', T i j = 0 := by
  -- row `i` of the product is row `i` of `T` if `i` is in the image of `u`, and zero otherwise
  rw [← ext_iff]
  refine forall_congr' fun i ↦ ?_
  by_cases hi : i ∈ range u
  · obtain ⟨k, rfl⟩ := hi
    simp [inclMatrix, Matrix.mul_apply, Matrix.one_apply]
  · have h_ne (k : r) : i ≠ u k := fun h ↦ hi ⟨k, h.symm⟩
    simp [inclMatrix, Matrix.mul_apply, hi, h_ne]

end New

end
