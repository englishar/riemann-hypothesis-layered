module

import Mathlib.Algebra.Ring.IsFormallyReal
public import Strip.Lib.Adelic.Unitary.ComponentsAndBlockSums
public import Strip.Lib.General.Analysis.FiniteFourier
public import Strip.Lib.General.LinearAlgebra.PartnerAlgebra
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Strip.Lib.General.Algebra.AbsIntegrallyClosed
import Strip.New.Determinant.Exchange.MatchingPartners
public import Strip.New.Determinant.Chain.SquareLaw

/-! # `Strip.New.Determinant.Chain.SquareLaw`: `Twist` part

The `Twist`-layer declarations of `Strip.New.Determinant.Chain.SquareLaw`, split out of it in the layered
refactor (stage 3). See `Strip.New.Determinant.Chain.SquareLaw` for the overview. -/

@[expose] public section

noncomputable section

section SquareLaw

open Matrix Finset Fintype Equiv Function MulChar

namespace New.Exchange

variable {R : Type} [Fintype R]
  {a b N n : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype N]
  [DecidableEq N] [Fintype n] [DecidableEq n]

variable [CommRing R]

/-! ### The matched function of a function, and blocks of invertible matrices -/

/-- The embedding `g ↦ g ⊕ 1` of `GL b R` in `GL n R`, in the order of the basis given by `e`. -/
abbrev blockInlGL (e : b ⊕ a ≃ n) : GL b R →* GL n R :=
  (reindexGL e).toMonoidHom.comp (blockGL (R := R).comp (MonoidHom.inl (GL b R) (GL a R)))

omit [Fintype R] in
lemma blockInlGL_sumEmpty (g : GL b R) : blockInlGL (sumEmpty b Empty) g = g := by
  simp [Units.ext_iff, ← ext_iff]

/-- The function on `a × n` matrices that is `0` off the matrices `invLastRows e γ` (the rows `a`
of `γ⁻¹`) and has the value `χ (det γ) Ψ (firstCols e γ)` at `invLastRows e γ`, for a chosen `γ`.
The choice is immaterial if `Ψ` transforms by `χ⁻¹ ∘ det` on the right. -/
def matchOf (χ : MulChar R ℂ) (e : b ⊕ a ≃ n) (Ψ : Matrix n b R → ℂ) : Matrix a n R → ℂ :=
  extend (invLastRows e) (fun γ : GL n R ↦ χ γ.val.det * Ψ (firstCols e γ)) 0

variable {χ : MulChar R ℂ} {e : b ⊕ a ≃ n} {Φ Φ' : Matrix a n R → ℂ} {Ψ : Matrix n b R → ℂ}

omit [DecidableEq a] [Fintype R] in
/-- If `Ψ` vanishes off the matrices `firstCols e γ` (the columns `b` of an invertible `γ`) and
satisfies `χ (det h) Ψ (y h) = Ψ y` for invertible `b × b` matrices `h`, then `Φ = matchOf χ e Ψ` is
matched with `Ψ`: it vanishes off the matrices `invLastRows e γ` (the rows `a` of `γ⁻¹`) and has
there the value `χ (det γ) Ψ (firstCols e γ)`. -/
lemma areMatched_matchOf
    (h_supp : ∀ y : Matrix n b R, Ψ y ≠ 0 → ∃ γ : GL n R, y = firstCols e γ)
    (h_right_mul : ∀ (y : Matrix n b R) (h : GL b R), χ h.val.det * Ψ (y * h.val) = Ψ y) :
    AreMatched ⊤ e χ (matchOf χ e Ψ) Ψ := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_, fun γ _ ↦ ?_⟩
  · by_contra h_off
    exact hx (extend_apply' _ _ x fun ⟨γ, hγ⟩ ↦ h_off ⟨γ, by simp [mem_intGL], hγ.symm⟩)
  · simpa [mem_intGL] using h_supp y hy
  · have h_fact : FactorsThrough (fun γ : GL n R ↦ χ γ.val.det * Ψ (firstCols e γ))
        (invLastRows e) := fun γ γ' h_eq ↦ by
      obtain ⟨h, h_cols, h_det⟩ := exists_firstCols_eq_mul_of_invLastRows_eq h_eq
      calc _ = χ γ.val.det * (χ h.val.det * Ψ (firstCols e γ * h.val)) := by rw [h_right_mul]
        _ = χ γ'.val.det * Ψ (firstCols e γ') := by rw [h_cols, h_det, map_mul, mul_assoc]
    exact h_fact.extend_apply _ γ

omit [DecidableEq a] [Fintype b] [DecidableEq b] in
/-- If `Φ` and `Φ'` are both matched with `Ψ` (`AreMatched ⊤ e χ`), then `Φ = Φ'`. Both vanish off
the matrices `invLastRows e γ` (the rows `a` of `γ⁻¹`), for invertible `γ`. There both take the
value `χ (det γ) * Ψ (firstCols e γ)`. -/
lemma _root_.New.AreMatched.unique [DecidableEq R]
    (hΦ : AreMatched ⊤ e χ Φ Ψ) (hΦ' : AreMatched ⊤ e χ Φ' Ψ) :
    Φ = Φ' := by
  funext x
  by_cases hx : ∃ γ ∈ intGL n ⊤, x = invLastRows e γ
  · obtain ⟨γ, hγ, rfl⟩ := hx
    rw [hΦ.apply_eq γ hγ, hΦ'.apply_eq γ hγ]
  · rw [of_not_not (mt (hΦ.supp_left x) hx), of_not_not (mt (hΦ'.supp_left x) hx)]

omit [Fintype R] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] in
/-- Let `e : b ⊕ a ≃ n` split the index set `n` into `b` and `a`, let `Φ` be a function on `a × n`
matrices and `Ψ` one on `n × b` matrices over `R`, and let `g` be invertible. Suppose that they are
matched over all of `R` (the `⊤`): they vanish off the rows `a` of `γ⁻¹`, resp. the columns `b` of
`γ`, for invertible `γ`, and there `Φ` is `χ (det γ)` times `Ψ`. Then `x ↦ c χ (det g) Φ (x g)` and
`y ↦ c Ψ (g⁻¹ y)` are matched functions. -/
lemma _root_.New.AreMatched.translate
    (h_matched : AreMatched (⊤ : Subring R) e χ Φ Ψ) (c : ℂ) (g : GL n R) :
    AreMatched (⊤ : Subring R) e χ (fun x : Matrix a n R ↦ c * χ g.val.det * Φ (x * g.val))
      fun y : Matrix n b R ↦ c * Ψ (g⁻¹.val * y) := by
  have h_mem_top (γ : GL n R) : γ ∈ intGL n (⊤ : Subring R) := by simp [mem_intGL]
  refine ⟨fun x h_ne ↦ ?_, fun y h_ne ↦ ?_, fun γ _ ↦ ?_⟩
  · obtain ⟨γ, -, hγ⟩ := h_matched.supp_left (x * g.val) (right_ne_zero_of_mul h_ne)
    exact ⟨g * γ, h_mem_top _, by simpa [← hγ] using invLastRows_mul e g⁻¹ γ⟩
  · obtain ⟨γ, -, hγ⟩ := h_matched.supp_right (g⁻¹.val * y) (right_ne_zero_of_mul h_ne)
    exact ⟨g * γ, h_mem_top _, by simp [← mul_firstCols, ← hγ]⟩
  · have h_det : γ.val.det = g.val.det * (g⁻¹ * γ).val.det := by simp [← det_mul]
    rw [invLastRows_mul, mul_firstCols, h_matched.apply_eq _ (h_mem_top _), h_det, map_mul]
    ring

omit [Fintype N] [DecidableEq a] in
/-- Let `k` be invertible. If `firstCols e k` has a left inverse `s` whose columns indexed by an
injection `f` vanish, then the columns indexed by `f` of `invLastRows e k` form a matrix with a left
inverse. -/
lemma hasLeftInv_submatrix_invLastRows (k : GL n R) {s : Matrix b n R}
    (hs : s * firstCols e k = 1) {f : N → n} (hf : Injective f) (h_zero : s.submatrix id f = 0) :
    HasLeftInv ((invLastRows e k).submatrix id f) := by
  -- The square matrix `P` with rows `s`, `invLastRows e k` has determinant inverse to `det k`. In
  -- `P⁻¹ P = 1`, read at the columns `f`, the rows `s` of `P` contribute nothing.
  let P : Matrix n n R := (fromRows s (invLastRows e k)).submatrix e.symm id
  have h_det : P.det * k.val.det = 1 := by rw [det_fromRows_invLastRows, hs, det_one]
  have h_inv : P⁻¹ * P = 1 := nonsing_inv_mul P (.of_mul_eq_one k.val.det h_det)
  have h_entry (t : b) (j : N) : s t (f j) = 0 := ext_iff.2 h_zero t j
  refine ⟨P⁻¹.submatrix f (e ∘ .inr), Matrix.ext fun i j ↦ ?_⟩
  simpa [P, Matrix.mul_apply, ← e.sum_comp, h_entry, Matrix.one_apply, hf.eq_iff]
    using ext_iff.2 h_inv (f i) (f j)

omit [DecidableEq a] in
/-- Let `e` split the index set `N ⊕ n` into `b` and `a` and let `k` be invertible. Consider the
columns `b` of `k` (`firstCols e k`) and the rows `a` of `k⁻¹` (`invLastRows e k`). If the rows `N`
of the former have a left inverse, so have the columns `n` of the latter, and likewise with `N` and
`n` exchanged. -/
lemma hasLeftInv_toCols_of_hasLeftInv_toRows (e : b ⊕ a ≃ N ⊕ n) (k : GL (N ⊕ n) R) :
    (HasLeftInv (firstCols e k).toRows₁ → HasLeftInv (invLastRows e k).toCols₂) ∧
    (HasLeftInv (firstCols e k).toRows₂ → HasLeftInv (invLastRows e k).toCols₁) := by
  -- Extend the given left inverse `L` by zero to a left inverse `s` of `firstCols e k`. Stacking
  -- `s` on `invLastRows e k` gives an invertible matrix with a zero block in the rows `s`, so the
  -- columns of `invLastRows e k` under this block have a left inverse
  -- (`hasLeftInv_submatrix_invLastRows`).
  refine ⟨fun ⟨L, hL⟩ ↦ ?_, fun ⟨L, hL⟩ ↦ ?_⟩
  · have h_ext : fromCols L (0 : Matrix b n R) * firstCols e k = 1 := by
      rw [← fromRows_toRows (firstCols e k), fromCols_mul_fromRows, Matrix.zero_mul, add_zero, hL]
    have h_zero : (fromCols L (0 : Matrix b n R)).submatrix id Sum.inr = 0 := toCols₂_fromCols L 0
    exact hasLeftInv_submatrix_invLastRows k h_ext Sum.inr_injective h_zero
  · have h_ext : fromCols (0 : Matrix b N R) L * firstCols e k = 1 := by
      rw [← fromRows_toRows (firstCols e k), fromCols_mul_fromRows, Matrix.zero_mul, zero_add, hL]
    have h_zero : (fromCols (0 : Matrix b N R) L).submatrix id Sum.inl = 0 := toCols₁_fromCols 0 L
    exact hasLeftInv_submatrix_invLastRows k h_ext Sum.inl_injective h_zero

omit [Fintype R] [DecidableEq a] in
/-- Let any two elements `r`, `s` of `R` be multiples of `(1 - ε) r + ε s` for some idempotent `ε`
(the hypothesis `hR`), and let `e` split the index set `N ⊕ n` into `b` and `a`. If the rows `N` or
the rows `n` of an `(N ⊕ n) × b` matrix `y` have a left inverse, then `y` is the block
`firstCols e γ` of the columns `b` of an invertible matrix `γ`. -/
lemma exists_eq_firstCols (hR : IsValuationPair (⊤ : Subring R)) (e : b ⊕ a ≃ N ⊕ n)
    {y : Matrix (N ⊕ n) b R} (h_leftInv : HasLeftInv y.toRows₁ ∨ HasLeftInv y.toRows₂) :
    ∃ γ : GL (N ⊕ n) R, y = firstCols e γ := by
  obtain ⟨M, hM⟩ : HasLeftInv y := by
    obtain ⟨M, hM⟩ | ⟨M, hM⟩ := h_leftInv
    · exact ⟨fromCols M 0, by simpa [← ext_iff, Matrix.mul_apply] using hM⟩
    · exact ⟨fromCols 0 M, by simpa [← ext_iff, Matrix.mul_apply] using hM⟩
  have h_prim : IsPrimitiveMatrix ⊤ y := ⟨fun _ _ ↦ trivial, M, fun _ _ ↦ trivial, hM⟩
  simpa [mem_intGL] using (hR.exists_firstCols_iff e).2 h_prim

end New.Exchange

end SquareLaw

end
