module

public import Galois.Discharge.Lib.LocalGL.Green.LabelCharacters
public import Strip.New.Reduction.Data.LevelAndTwists
import Strip.Lib.General.NumberTheory.FrobeniusOrbits
public import Galois.Glue.New.UpperBound.Objects.LabelsAndIndexTypes

/-! # `Strip.New.UpperBound.Objects.LabelsAndIndexTypes`: `Galois.Discharge` part

The `Galois.Discharge`-layer declarations of `Strip.New.UpperBound.Objects.LabelsAndIndexTypes`, split out of it in the layered
refactor (stage 3). See `Strip.New.UpperBound.Objects.LabelsAndIndexTypes` for the overview. -/

@[expose] public section

noncomputable section

/-! ## Primitive polynomials and good tuples at one prime -/

namespace New

open Polynomial Finset Nat

variable {k : Type*} [Field k] [Finite k] {c : k[X]} {r : ℕ}

/-- If there is a primitive polynomial of degree `r` over `k`, then `|k| ^ r ≥ 2`. -/
lemma IsPrimitivePolynomial.two_le_card_pow (hc : IsPrimitivePolynomial r c) :
    2 ≤ Nat.card k ^ r := by
  obtain ⟨⟨-, -, h_deg, h_coeff⟩, h_irr, ξ, h_root, -⟩ := hc
  obtain ⟨-, h_two_le⟩ := root_pow_card_pow_pred_eq_one h_irr h_coeff h_root
  rwa [h_deg] at h_two_le

/-- Let `k` be a finite field and `c : k[X]` a primitive polynomial of degree `r`: a monic
irreducible polynomial of degree `r` with `c(0) ≠ 0` that has a root of order `|k| ^ r - 1` in the
algebraic closure of `k`. If `M ^ 2` divides `|k| - 1` and `a` is an `M`-th root of unity of `k`,
then `c.scaleRoots a`, whose roots are those of `c` multiplied by `a`, is again a primitive
polynomial of degree `r`. -/
lemma IsPrimitivePolynomial.scaleRoots {c : k[X]} (a : kˣ) {r M : ℕ} (ha : (a : k) ^ M = 1)
    (hM : M ^ 2 ∣ Nat.card k - 1) (hc : IsPrimitivePolynomial r c) :
    IsPrimitivePolynomial r (c.scaleRoots a) := by
  have h_two_le : 2 ≤ Nat.card k ^ r := hc.two_le_card_pow
  obtain ⟨h_label, h_irr, ξ, h_root, h_prim⟩ := hc
  set b : AlgebraicClosure k := algebraMap k (AlgebraicClosure k) a with hb
  refine ⟨h_label.scaleRoots a, h_irr.map (scaleRootsEquiv a),
    b * ξ, scaleRoots_aeval_eq_zero h_root, ?_⟩
  -- It remains to see that the root `a ξ` has the order `|k| ^ r - 1` of `ξ`.
  rw [h_prim.eq_orderOf, IsPrimitiveRoot.iff_orderOf]
  refine (Commute.all _ ξ).orderOf_mul_eq_right_of_forall_prime_mul_dvd
    (h_prim.isOfFinOrder (Nat.sub_ne_zero_of_lt h_two_le)) fun p _ hp ↦ ?_
  -- A prime `p` dividing `ord a` has `p * ord a ∣ (ord a) ^ 2 ∣ M ^ 2 ∣ |k| - 1 ∣ ord ξ`.
  calc p * orderOf b ∣ orderOf b ^ 2 := by simpa [sq] using mul_dvd_mul_right hp (orderOf b)
    _ ∣ M ^ 2 := pow_dvd_pow_of_dvd (orderOf_dvd_of_pow_eq_one (by simp [hb, ← map_pow, ha])) 2
    _ ∣ Nat.card k - 1 := hM
    _ ∣ Nat.card k ^ r - 1 := Nat.sub_one_dvd_pow_sub_one _ _
    _ = orderOf ξ := h_prim.eq_orderOf

/-- With `q = |k|`, the product of the roots of a primitive polynomial of degree `r` is
`ξ ^ (1 + q + ⋯ + q ^ (r - 1))` for each root `ξ`. -/
lemma IsPrimitivePolynomial.pow_geom_sum_eq_prod_aroots (hc : IsPrimitivePolynomial r c)
    {ξ : AlgebraicClosure k} (hξ : c.aeval ξ = 0) :
    ξ ^ ∑ i ∈ range r, Nat.card k ^ i = (c.aroots (AlgebraicClosure k)).prod := by
  -- The roots of `c` are the conjugates `ξ ^ q ^ i` for `i < r`.
  obtain ⟨⟨-, -, h_deg, -⟩, h_irr, -⟩ := hc
  rw [aroots_eq_frobenius_orbit h_irr hξ, h_deg, ← prod_pow_eq_pow_sum, prod_eq_multiset_prod,
    range_val]

/-- The norm of a generator is a generator: the product of the roots of a primitive polynomial has
order `|k| - 1`. -/
lemma IsPrimitivePolynomial.isPrimitiveRoot_prod_aroots (hc : IsPrimitivePolynomial r c) :
    IsPrimitiveRoot (c.aroots (AlgebraicClosure k)).prod (Nat.card k - 1) := by
  -- With `q = |k|`, the product is `ξ ^ e` for a root `ξ` of order `q ^ r - 1` and the
  -- geometric sum `e`, and `e * (q - 1) = q ^ r - 1`.
  obtain ⟨-, -, ξ, hξ, h_prim⟩ := id hc
  rw [← hc.pow_geom_sum_eq_prod_aroots hξ]
  exact h_prim.pow (Nat.sub_pos_of_lt hc.two_le_card_pow)
    (geom_sum_mul_of_one_le Nat.card_pos r).symm

/-- The product of the roots of a primitive polynomial has order `|k| - 1`, and it is one and the
same power of every root. This power is the norm from the field with `|k| ^ r` elements to `k`; see
`New.IsPrimitivePolynomial.pow_geom_sum_eq_prod_aroots` for the exponent. -/
lemma IsPrimitivePolynomial.isPrimitiveRoot_prod_aroots_and_exists_pow_eq
    (hc : IsPrimitivePolynomial r c) :
    IsPrimitiveRoot (c.aroots (AlgebraicClosure k)).prod (Nat.card k - 1) ∧
    ∃ e : ℕ, ∀ ξ ∈ c.aroots (AlgebraicClosure k), ξ ^ e = (c.aroots (AlgebraicClosure k)).prod :=
  ⟨hc.isPrimitiveRoot_prod_aroots, ∑ i ∈ range r, Nat.card k ^ i,
    fun _ hξ ↦ hc.pow_geom_sum_eq_prod_aroots (mem_aroots.1 hξ).2⟩

end New

end
