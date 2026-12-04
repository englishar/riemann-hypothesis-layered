module

public import Strip.Lib.SiegelWeil.Tower.FiniteTateIntegral
public import Strip.Lib.General.LinearAlgebra.Eigenvalues
public import Strip.New.OneLift.HeckeValues.CharacterLift
public import Strip.New.Determinant.Twist.FitTwists

/-! # `Galois.Interface.New.OneLift.HeckeValues.TwistedRatio`: `Strip` part

The `Strip`-layer declarations of `Galois.Interface.New.OneLift.HeckeValues.TwistedRatio`, split out of it in the layered
refactor (stage 3). See `Galois.Interface.New.OneLift.HeckeValues.TwistedRatio` for the overview. -/

@[expose] public section

/-!
## The algebraic part as a multiple of a Hecke L-value

Fix an index set `n` with `2 z` elements, where `z ≥ 2` (`New.Data.CriticalPair.HasLiftRank`).
`TameChar.one` is the trivial character, with `Q = ∅`.
-/

namespace New.Data.CriticalPair

open Fintype

variable {P : Parameters} {D : Data P} {p : D.CriticalPair} {n : Type} [Fintype n] [DecidableEq n]
  (ϑ : D.TameChar)

variable (p) in
/-- For a critical pair `p : D.CriticalPair`, `(1 : ℝ) ≤ p.z`. -/
lemma one_le_cast_z : (1 : ℝ) ≤ p.z := mod_cast p.z_mem.left

variable (p) in
/-- The weight `-c` of the character `ν` of a pair `p = (ν, z)`, that is, the function
`v ↦ -(p.negWeight v)` on `D.Φ` with `c = p.negWeight`, is not zero, as `1 ≤ z ≤ c(v)` for every
`v`. -/
lemma neg_negWeight_ne_zero : (fun v : D.Φ ↦ -(p.negWeight v : ℤ)) ≠ 0 := by
  refine Function.ne_iff.2 ⟨1, ?_⟩
  simpa [Nat.one_le_iff_ne_zero] using p.z_mem.left.trans (p.le_negWeight 1)

variable (p) in
/-- Let `p = (ν, z)` be a pair, `ϑ` a tame character and `s` an integer. The `L`-function of
`(ν ϑ ^ s)⁻¹`, without the Euler factors at the chosen places, the modulus `ϑ.Q` and their
conjugates, is not zero at `z`. -/
lemma L_mul_zpow_inv_ne_zero (s : ℤ) :
    (p.character * ϑ.toAutChar ^ s)⁻¹.L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) p.z ≠ 0 := by
  -- As `ϑ` has weight zero, `(ν ϑ ^ s)⁻¹` has weight `c ≠ 0`.
  refine (p.hasWeight.mul (ϑ.hasWeight.zpow s)).inv.L_ne_zero
    (D.finite_isChosen.union ϑ.Q.finite_toSet) ?_ p.one_le_cast_z
  simpa using p.neg_negWeight_ne_zero

variable (p) in
/-- For a pair `p = (ν, z)`, a tame character `ϑ` and a sign `s = ±1`, the ratio `p.ratio ϑ s` of
the absolute values of the `L`-values at `z` of `(ν ϑ ^ s)⁻¹` and of `ν⁻¹` is nonzero. -/
lemma ratio_ne_zero (s : ℤˣ) : p.ratio ϑ s ≠ 0 := by
  have h_den : p.character⁻¹.L {w | D.IsChosen w} p.z ≠ 0 := by
    simpa [toAutChar_one_and_toTwist_one_and_Q_one] using p.L_mul_zpow_inv_ne_zero .one 0
  simpa [ratio, -mul_inv_rev] using ⟨p.L_mul_zpow_inv_ne_zero ϑ s, h_den⟩

end New.Data.CriticalPair

/-!
## Products of squared L-values of a twist

The section opens with `New.Data.IsRegularFamily.heightLe_of_eq_zpow_mul`: for a family of twists
with `IsRegularFamily`, a bound on the height of a family of numbers survives multiplication by
powers of the norms of the moduli, such as the power in
`New.Data.CriticalPair.lValueProd_eq_mul_prod_ratio_sq`.
-/

namespace New.Data

open Finset Exchange

variable {P : Parameters} {D : Data P}

/-- The pair with the same character as `p` and the point `max 1 (min z p.z)`; for `1 ≤ z ≤ p.z`
this is `z`. Clamping makes the definition total. -/
def CriticalPair.lowerPoint (p : D.CriticalPair) (z : ℕ) : CriticalPair D :=
  { p with
    z := 1 ⊔ z ⊓ p.z
    z_mem :=
      ⟨le_sup_left,
        sup_le (p.z_mem.left.trans p.z_mem.right) (inf_le_right.trans p.z_mem.right)⟩
    le_negWeight := fun v ↦ sup_le (p.z_mem.left.trans (p.le_negWeight v))
      (inf_le_right.trans (p.le_negWeight v)) }

/-- No place of the modulus `Q` of a tame character `ϑ` is a chosen place. -/
lemma TameChar.disjoint_isChosen_Q (ϑ : D.TameChar) :
    Disjoint {w : FinPlace D.E | D.IsChosen w} (ϑ.Q : Set (FinPlace D.E)) := by
  refine Set.disjoint_right.2 fun w hw ↦ ?_
  exact (D.normQ_mem_and_notMem_of_mem_Q ϑ (Or.inl hw)).right.left

namespace CriticalPair

variable (p : D.CriticalPair) (s : ℤˣ) (ϑ : D.TameChar)

/-- For `1 ≤ z ≤ p.z`, the ratio of the pair `p.lowerPoint z = (ν, z)` at a tame character `ϑ` and
a sign `s` is the quotient of the absolute values of the `L`-values at `z` of `(ν ϑ ^ s)⁻¹` and of
`ν⁻¹`. -/
lemma ratio_lowerPoint {z : ℕ} (hz : z ∈ Icc 1 p.z) :
    (p.lowerPoint z).ratio ϑ s =
      ‖(p.character * ϑ.toAutChar ^ (s : ℤ))⁻¹.L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) z‖ /
        ‖p.character⁻¹.L {w : FinPlace D.E | D.IsChosen w} z‖ := by
  simp only [ratio, lowerPoint, inf_of_le_left (mem_Icc.1 hz).right,
    sup_of_le_right (mem_Icc.1 hz).left]

/-- Let `p` be a pair with character `ν`, let `ϑ` be a tame character of modulus `Q` and `s` a sign.
Recall `lValueProd S χ e = ∏_{w ∈ S} q_w ^ e ^ 2 * ∏_{1 ≤ z ≤ e} |L^S(z, χ)| ^ 2`. This product up
to `p.z` for `(ν ϑ ^ s)⁻¹`, away from the chosen places and `Q`, equals a product of three factors.
The first is `ϑ.normQ ^ p.z ^ 2`. The second is the product for `ν⁻¹`, away from the chosen places.
The third is the product of the squares of the ratios `|L(z, (ν ϑ ^ s)⁻¹)| / |L(z, ν⁻¹)|` of the
pairs `p.lowerPoint z = (ν, z)` for `1 ≤ z ≤ p.z`. -/
lemma lValueProd_eq_mul_prod_ratio_sq :
    lValueProd ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) (p.character * ϑ.toAutChar ^ (s : ℤ))⁻¹ p.z
      =
      ϑ.normQ ^ p.z ^ 2 *
        (lValueProd {w : FinPlace D.E | D.IsChosen w} p.character⁻¹ p.z *
          ∏ z ∈ Icc 1 p.z, (p.lowerPoint z).ratio ϑ s ^ 2) := by
  have h_norm : ∏ᶠ w ∈ {w | D.IsChosen w} ∪ (ϑ.Q : Set (FinPlace D.E)), FinPlace.q w =
      (∏ᶠ w ∈ {w | D.IsChosen w}, FinPlace.q w) * ϑ.normQ := by
    rw [finprod_mem_union ϑ.disjoint_isChosen_Q D.finite_isChosen ϑ.Q.finite_toSet,
      finprod_mem_coe_finset]
  have h_factor (z : ℕ) (hz : z ∈ Icc 1 p.z) :
      (‖(p.character * ϑ.toAutChar ^ (s : ℤ))⁻¹.L ({w | D.IsChosen w} ∪ ϑ.Q) z‖ : ℂ) ^ 2 =
        ‖p.character⁻¹.L {w | D.IsChosen w} z‖ ^ 2 * (p.lowerPoint z).ratio ϑ s ^ 2 := by
    -- As the ratio is not zero, neither is its denominator.
    have h_ratio : (p.lowerPoint z).ratio ϑ s ≠ 0 := (p.lowerPoint z).ratio_ne_zero ϑ s
    rw [p.ratio_lowerPoint s ϑ hz] at h_ratio ⊢
    rw [← mul_pow, mul_div_cancel₀ _ (div_ne_zero_iff.1 h_ratio).right]
  rw [lValueProd, lValueProd, h_norm]
  push_cast [prod_congr rfl h_factor, prod_mul_distrib]
  ring

end CriticalPair

end New.Data
