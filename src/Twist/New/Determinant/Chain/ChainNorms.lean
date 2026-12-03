module

import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Ring.IsFormallyReal
import Std.Tactic.BVDecide.Normalize.Bool
public import Strip.New.Determinant.Chain.Moduli
public import Strip.New.Determinant.Chain.TriangleLifts
public import Twist.New.Determinant.Chain.TriangleNorms
import Strip.Lib.General.Groups.IndexOfProduct
import Strip.New.Determinant.Exchange.OneSquare
public import Strip.New.Determinant.Chain.ChainNorms
public import Twist.New.Determinant.Norms.AdjointThetaLift

/-! # `Strip.New.Determinant.Chain.ChainNorms`: `Twist` part

The `Twist`-layer declarations of `Strip.New.Determinant.Chain.ChainNorms`, split out of it in the layered
refactor (stage 3). See `Strip.New.Determinant.Chain.ChainNorms` for the overview. -/

@[expose] public section

noncomputable section

namespace New.Data

open Finset Fintype Exchange Subgroup LevelPlaces TauCeti.ArrowTriangle

variable {P : Parameters} (D : Data P)

/-- The index set `D.Y 1` has two blocks: `blockNumber 1` is `0` on `RowIndex` and `1` on `Fin D.t`.
In `GL (D.Y 1)` over a commutative ring, the group of block upper triangular matrices (`parabolic`)
has the same index as the opposite parabolic `rangeParabolic` of the first block. -/
lemma index_rangeParabolic_inl_eq (R : Type) [CommRing R] :
    (rangeParabolic (R := R) (.inl : D.RowIndex ↪ D.Y 1)).index =
      (parabolic (R := R) (blockNumber (R := D.RowIndex) (T := Fin D.t) 1)).index := by
  rw [index_rangeParabolic]
  congr 1
  -- both groups consist of the matrices with the same vanishing block
  exact ext fun _ ↦ forall₂_congr fun a b ↦
    imp_congr_left (by cases a <;> cases b <;> simp! [lt_iff_le_and_ne])

/-- The index of the level `New.Data.lastLevel` ϑ in K₀ is the product of the orders of the full
`GL (D.Y D.m)` over the residue fields at the chosen places and of the indices of the block upper
triangular groups over the residue fields at the places of ϑ. -/
lemma stdLevelIndex_lastLevel_eq_prod (ϑ : D.MFoldTwist) :
    stdLevelIndex (D.lastLevel ϑ) =
      (∏ i : (D.levelPlaces ϑ).ChosenIndex,
          Nat.card (GL (D.Y D.m) (ResField ((D.levelPlaces ϑ).chosenPlace i)))) *
        ∏ w : (D.levelPlaces ϑ).TwistIndex,
          (parabolic (R := ResField ((D.levelPlaces ϑ).twistPlace w))
            (blockNumber (R := D.RowIndex) (T := Fin D.t) D.m)).index := by
  simp +instances [lastResidueLevel, relIndex_levelOf, Seesaw.index_pi_univ, placeAt,
    -Nat.card_eq_fintype_card]

/-- The weight `triangleGLCard false ϑ n` is the product of the orders of the general linear group
of the node `(0, n)` over the residue fields at the chosen places and at the places of ϑ. -/
lemma triangleGLCard_false_eq_prod (ϑ : D.MFoldTwist) (n : ℕ) :
    D.triangleGLCard false ϑ n =
      (∏ i : (D.levelPlaces ϑ).ChosenIndex,
          Nat.card (GL (D.GridIndex false 0 n) (ResField ((D.levelPlaces ϑ).chosenPlace i)))) *
        ∏ w : (D.levelPlaces ϑ).TwistIndex,
          Nat.card (GL (D.GridIndex false 0 n) (ResField ((D.levelPlaces ϑ).twistPlace w))) := by
  simp +instances [triangleGLCard, triangleModulus, LevelPlaces.card_GL_levelModulus,
    relIndex_levelOf, Nat.card_pi, placeAt, -Nat.card_eq_fintype_card,
    -Bool.cond_eq_ite]

/-- Let m = `D.m` be the number of lifts of the data `D`. There are a constant C and an integer k
such that [K₀ : J] = C·N(Q)^k·δ(ϑ)^m·N_m / (N₀·N₁^m) for every twist ϑ whose tame part has
non-trivial powers up to m at all places of its set Q (`MFoldTwist`). Here N(Q) is the number of
elements of the residue ring of `twistModulus ϑ 0`, the product of the places in Q. The group
K₀ = `New.stdLevel` consists of the integral points, J = `lastLevel ϑ`, and
N_n = `triangleGLCard false ϑ n` is the order of a general linear group over a finite ring, so the
denominator is not zero. The number δ(ϑ) is the `gramFactor` of `descentPair ϑ 1`, a pair of spaces
W and V of ranks r and r + t: the index in K₀ of the level `DescentPair.levelGroup` on V, times
|GL_r| modulo Q and N(Q)^(tr), over |GL_r| modulo the prime divisors `chosenPlace` of `D.piM`. -/
lemma exists_stdLevelIndex_lastLevel_eq :
    ∃ (C : ℂ) (k : ℤ), ∀ ϑ : D.MFoldTwist,
      (stdLevelIndex (D.lastLevel ϑ) : ℂ) =
        C * Fintype.card (D.twistModulus ϑ 0).ResidueRing ^ k * (D.descentPair ϑ 1).gramFactor ^ D.m
          *
            D.triangleGLCard false ϑ D.m /
          (D.triangleGLCard false ϑ 0 * D.triangleGLCard false ϑ 1 ^ D.m) := by
  -- Every quantity is a product over the chosen places times a product over `TwistIndex`. The
  -- former factors do not depend on `ϑ`; the constant (values at the trivial twist) absorbs
  -- them. At `w ∈ TwistIndex`, counting the flag groups leaves a fixed power of the number of
  -- elements of the residue field at `w`.
  choose k card_parab using exists_card_parabolic_blockNumber_eq D.RowIndex (Fin D.t)
  refine ⟨D.triangleGLCard false 1 0 *
      (D.triangleGLCard false 1 1 / (D.descentPair .one 1).gramFactor) ^ D.m,
    (k 1 - D.t * card D.RowIndex) * D.m - k D.m, fun ϑ ↦ ?_⟩
  let κ (w : (D.levelPlaces ϑ).TwistIndex) : Type := ResField ((D.levelPlaces ϑ).twistPlace w)
  -- Lagrange's theorem for the flag group in `GL (D.GridIndex false 0 n)` over the residue field at
  -- `w ∈ TwistIndex`.
  have card_GL_eq (n : ℕ) (w : (D.levelPlaces ϑ).TwistIndex) :
      (parabolic (R := κ w) (blockNumber (R := D.RowIndex) (T := Fin D.t) n)).index *
          (Nat.card (GL D.RowIndex (κ w)) * Nat.card (GL (Fin D.t) (κ w)) ^ n *
            Nat.card (κ w) ^ k n) =
        Nat.card (GL (D.GridIndex false 0 n) (κ w)) := by
    rw [← card_parab]
    exact index_mul_card _
  -- The trivial twist has empty `TwistIndex`.
  have no_places : (univ : Finset (D.levelPlaces .one).TwistIndex) = ∅ :=
    univ_eq_empty_iff.2 ⟨nofun⟩
  simp only [D.stdLevelIndex_lastLevel_eq_prod ϑ, D.triangleGLCard_false_eq_prod]
  -- Write both sides as products over the places, replace the orders of
  -- `GL (D.GridIndex false 0 1)` and `GL (D.GridIndex false 0 D.m)` at `w ∈ TwistIndex` by the flag
  -- count, and clear denominators. The index that enters `DescentPair.gramFactor` is that of the
  -- flag group of `D.GridIndex false 0 1`.
  simp +instances [κ, index_rangeParabolic_inl_eq, no_places, ← card_GL_eq 1, ← card_GL_eq D.m,
    DescentPair.gramFactor, descentPair, DescentPair.rankDiff, descentResidueLevel,
    card_levelModulus_residueRing, card_ResField, relIndex_levelOf, Nat.card_pi,
      Seesaw.index_pi_univ,
    div_pow, prod_eq_zero_iff, zpow_sub₀, zpow_add₀, zpow_mul, prod_pow,
    -Nat.card_eq_fintype_card, prod_mul_distrib, IsDedekindDomain.HeightOneSpectrum.ne_bot]
  field_simp [prod_eq_zero_iff, NeZero.ne, index_ne_zero_of_finite,
    IsDedekindDomain.HeightOneSpectrum.ne_bot]
  -- The factors at the chosen places for `ϑ` and for the trivial twist agree by definition.
  ring!

end New.Data

end
