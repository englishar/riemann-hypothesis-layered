module

import Mathlib.Algebra.Ring.Divisibility.Lemmas
import Mathlib.RingTheory.PiTensorProduct
public import Galois.Discharge.Lib.GaloisRep.BaseChange.Defs
import Strip.Lib.General.Descent.TameActions
import Strip.Lib.General.LinearAlgebra.MatrixPolynomials
public import Strip.Lib.General.Descent.UnitaryGroups
public import Galois.Discharge.Lib.General.Groups.CongruenceSubgroups

/-! # `Strip.Lib.General.Descent.UnitaryGroups`: `Galois.Discharge` part

The `Galois.Discharge`-layer declarations of `Strip.Lib.General.Descent.UnitaryGroups`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.General.Descent.UnitaryGroups` for the overview. -/

@[expose] public section

open IsDedekindDomain (FiniteAdeleRing)

/-!
## Hilbert 90 for unitary groups over profinite rings
-/

section UnitaryHilbert90

open Matrix Polynomial AdjoinRoot Finset Ideal New.U RingHom

namespace New

variable {O n : Type*} [CommRing O] [Fintype n] [DecidableEq n] [StarRing O] {τ : O →+* O} {p : ℕ}

/-- Hilbert 90 for the unitary group `U 1` (matrices with `gᴴ g = 1`) at level `m`. Let `O` be
profinite, let `τ` be tame at level `0` and at level `m`, commute with `star` and fix `c`, with
`c - star c` a unit, and let `star m = m`. Tame at level `m` means: `τ m = m`, `τ ^ p = 1`, `0 < p`,
some `e` has `∑ i < p, τ^i e ≡ 1` mod `m`, and every prime modulo which some `τ^i` with `0 < i < p`
is the identity contains `m`. If the unitary `s` is `1 + m Y` and its twisted norm
`s · τ s ⋯ τ^{p-1} s` is `1` (`mapEnd hτ` applies `τ` to the entries), then `s · τ g = g`, that is
`s = g · (τ g)⁻¹`, for a unitary `g = 1 + m W`. -/
lemma unitary_hilbert90_at_level (hO : IsProfiniteRing O) {m c : O}
    (h_tame_zero : IsTameAtLevel τ p 0) (hc : τ c = c) (hc_unit : IsUnit (c - star c))
    (hτ : ∀ x : O, τ (star x) = star (τ x)) (s : U (1 : Matrix n n O)) {Y : Matrix n n O}
    (hm_star : star m = m) (h_tame : IsTameAtLevel τ p m) (hs : (s : Matrix n n O) = 1 + m • Y)
    (hs_norm : ((twistedNorm (mapEnd hτ) p s : U (1 : Matrix n n O)) : Matrix n n O) = 1) :
    ∃ (g : U (1 : Matrix n n O)) (W : Matrix n n O),
      s * mapEnd hτ g = g ∧ (g : Matrix n n O) = 1 + m • W := by
  -- Split `s` in `GL n O` by some `k ≡ 1 mod m`, then correct `k` to a unitary `k * g` by a
  -- `τ`-fixed orthonormal frame `g` of the hermitian matrix `kᴴ * k`.
  have h_norm : twistedNorm (GeneralLinearGroup.map τ) p (s : GL n O) = 1 :=
    (map_twistedNorm (U 1).subtype (fun g ↦ rfl) p s).symm.trans (Units.ext hs_norm)
  obtain ⟨k, W, hk_cob, hk⟩ := h_tame.hilbert90_gl (.inr hO) (s : GL n O) hs h_norm
  -- `kᴴ * k` is fixed by `τ` because `sᴴ * s = 1`.
  have h_prod : ((s : Matrix n n O) * k.val.map τ)ᴴ * ((s : Matrix n n O) * k.val.map τ) =
      k.valᴴ * k.val := by rw [hk_cob]
  have h_fix : (k.valᴴ * k.val).map τ = k.valᴴ * k.val := by
    simpa [conjTranspose_map _ hτ, ← inv_val_eq_conjTranspose, mul_assoc] using h_prod
  have hkk_unit : IsUnit (k.valᴴ * k.val) := (star k * k).isUnit
  obtain ⟨g, V, hg, hg_fix, hg_frame⟩ :=
    exists_fixed_orthonormal_frame hO h_tame_zero hc hc_unit hτ hkk_unit (by simp) h_fix
  have h_lev : k.valᴴ * k.val - 1 = m • (W + Wᴴ * k.val) := by
    simp [hk, hm_star, mul_add, add_mul, smul_add, smul_smul, add_left_comm, add_assoc,
      sub_eq_iff_eq_add']
  refine ⟨U.of isUnit_one (k.val * g)
      (by simpa [conjTranspose_mul, Matrix.mul_assoc] using hg_frame),
    W + k.val * V * (W + Wᴴ * k.val), ?_, ?_⟩
  · -- on matrices, `s * τ (k g) = (s * τ k) * τ g = k * g`
    simp [Units.ext_iff, U.map, ← mul_assoc, hk_cob, hg_fix, Subtype.ext_iff]
  · calc k.val * g = k.val + m • (k.val * V * (W + Wᴴ * k.val)) := by
          simp [hg, h_lev, mul_add, mul_assoc]
      _ = 1 + m • (W + k.val * V * (W + Wᴴ * k.val)) := by rw [smul_add, ← add_assoc, ← hk]

end New

end UnitaryHilbert90
