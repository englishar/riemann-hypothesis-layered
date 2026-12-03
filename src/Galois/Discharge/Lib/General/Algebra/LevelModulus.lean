module

import Mathlib.LinearAlgebra.PiTensorProduct.Finite
public import Strip.Lib.Adelic.AutomorphicForms.PAdicGauge
public import Twist.Lib.General.LinearAlgebra.BlockEmbeddings
public import Strip.Lib.Weil.DualPair.KernelDecay
public import Strip.Lib.Weil.DualPair.KernelLaws
public import Galois.Glue.Lib.General.Algebra.LevelModulus

/-! # `Strip.Lib.General.Algebra.LevelModulus`: `Galois.Discharge` part

The `Galois.Discharge`-layer declarations of `Strip.Lib.General.Algebra.LevelModulus`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.General.Algebra.LevelModulus` for the overview. -/

@[expose] public section

/-!
## Relations for S T^k in positive degree give the relation for S
-/

section PositiveDegreeDescent

open Polynomial Finset Ideal Quotient PiTensorProduct

/-- A unit in a finite commutative algebra satisfies a polynomial relation with constant
coefficient `1`: reverse a monic relation for its inverse. -/
lemma New.exists_annihilating_polynomial_of_isUnit {K B : Type*} [CommRing K] [CommRing B]
    [Algebra K B] [Module.Finite K B] (y : B) (hy : IsUnit y) :
    ∃ p : K[X], p.coeff 0 = 1 ∧ aeval y p = 0 := by
  obtain ⟨u, rfl⟩ := hy
  obtain ⟨p, hp, hzero⟩ := Algebra.IsIntegral.isIntegral (R := K) (↑u⁻¹ : B)
  refine ⟨p.reverse, by simpa using hp.leadingCoeff, ?_⟩
  let : Invertible (↑u⁻¹ : B) := u⁻¹.invertible
  simpa only [invOf_units, Units.val_inv_eq_inv_val, inv_inv, aeval_def] using
    (Polynomial.eval₂_reverse_eq_zero_iff (algebraMap K B) (↑u⁻¹ : B) p).2 hzero

/-- Let `K` be a commutative ring, let `S`, `T` lie in a `K`-algebra `Z`, and let `α i`, `a i`
be scalars with each `a i` invertible. If `∏ (T - a i) = 0`, and
`∏ (S T ^ k - α i * a i ^ k) = 0` for all `k > 0`, then `∏ (S - α i) = 0`. -/
lemma New.GaloisRep.aeval_prod_eq_zero_of_mul_pow {K Z : Type*} {n : ℕ} [CommRing K] [Ring Z]
    [Algebra K Z] {α a : Fin n → K} (S T : Z) (hT : aeval T (∏ i : Fin n, (X - C (a i))) = 0)
    (ha : ∀ i : Fin n, IsUnit (a i))
    (hST : ∀ k > (0 : ℕ), aeval (S * T ^ k) (∏ i : Fin n, (X - C (α i * a i ^ k))) = 0) :
    aeval S (∏ i : Fin n, (X - C (α i))) = 0 := by
  -- Work in the `n`-th tensor power of `R = K[X] / (q)`, one factor for each index `i`.
  set q : K[X] := ∏ i, (X - C (a i))
  let R : Type _ := K[X] ⧸ span {q}
  have : Module.Finite K R := (monic_prod_X_sub_C a univ).finite_quotient
  -- The class `ξ` of `X` is a unit of `R`, as it divides `q - q(0)` and `q(0)` is a unit.
  let ξ : R := Ideal.Quotient.mk (span {q}) X
  have hX : IsUnit ξ := by
    refine isUnit_of_dvd_unit (map_dvd _ q.X_dvd_sub_C) ?_
    have hq0 : IsUnit (q.coeff 0) := by
      simpa [q, coeff_zero_prod] using (IsUnit.prod_univ_iff.mpr fun i : Fin n ↦ (ha i).neg)
    have hq : Ideal.Quotient.mk (span {q}) q = 0 := Ideal.Quotient.mk_singleton_self q
    rw [map_sub, hq, zero_sub]
    exact ((hq0.map C).map (Ideal.Quotient.mk (span {q}))).neg
  -- So `y = X ⊗ ⋯ ⊗ X` is a unit of a finite algebra: `p(y) = 0` for some `p` with `p(0) = 1`.
  let y : PiTensorProduct K fun _ : Fin n ↦ R := tprodMonoidHom K (Pi.constRingHom (Fin n) R ξ)
  have hy : IsUnit y := (hX.map (Pi.constRingHom (Fin n) R)).map (tprodMonoidHom K)
  obtain ⟨p, hp0, hp⟩ : ∃ p : K[X], p.coeff 0 = 1 ∧ aeval y p = 0 :=
    New.exists_annihilating_polynomial_of_isUnit y hy
  -- `ev i` sends `X` to `(T, a i)`; it is well defined on `R` as `q(T) = 0` and `q(a i) = 0`.
  have h_vanish (i : Fin n) (r : K[X]) (hr : r ∈ span {q}) : aeval (T, a i) r = 0 :=
    aeval_eq_zero_of_dvd_aeval_eq_zero (mem_span_singleton.1 hr) <| by
      simp [aeval_prod_apply, hT, q, prod_eq_zero (mem_univ i)]
  let ev (i : Fin n) : R →ₐ[K] Z × K := liftₐ (span {q}) (aeval (T, a i)) (h_vanish i)
  have hev (i : Fin n) : ev i ξ = (T, a i) := aeval_X (T, a i)
  -- `L i` multiplies `ev i r` by `(S, -α i)` and adds the two components in `Z`.
  let L (i : Fin n) : R →ₗ[K] Z :=
    LinearMap.coprod LinearMap.id (Algebra.linearMap K Z) ∘ₗ
      LinearMap.mulLeft K (S, -α i) ∘ₗ (ev i).toLinearMap
  have hL (i : Fin n) (k : ℕ) : L i (ξ ^ k) = S * T ^ k - algebraMap K Z (α i * a i ^ k) := by
    simp [L, hev, sub_eq_add_neg]
  -- The product of the `L i` sends `y ^ k` to `∏ (S * T ^ k - α i * a i ^ k)`, which is zero for
  -- `k > 0`; in the image of `p(y) = 0` only `p(0) • ∏ (S - α i)` is left.
  have h_image (k : ℕ) :
      PiTensorProduct.lift (MultilinearMap.mkPiAlgebraFin K n Z) (PiTensorProduct.map L (y ^ k)) =
      aeval (S * T ^ k) (∏ i : Fin n, (X - C (α i * a i ^ k))) := by
    simp_rw [y, ← map_pow]
    simp [hL, ← List.prod_ofFn, map_list_prod, Function.comp_def]
  have h_smul : p.coeff 0 • aeval S (∏ i : Fin n, (X - C (α i))) = 0 := calc
    _ = PiTensorProduct.lift (MultilinearMap.mkPiAlgebraFin K n Z)
          (PiTensorProduct.map L (aeval y p)) := by
      rw [aeval_eq_sum_range (p := p) y, sum_range_succ']
      simp only [map_add, map_sum, map_smul, h_image, hST _ (Nat.succ_pos _)]
      simp
    _ = 0 := by simp [hp]
  simpa [hp0] using h_smul

/-- Let `g : K →+* A` be a ring map from a commutative ring `K`, let `S`, `T` in `A` commute
with the image of `g`, and let `α i`, `a i` in `K` with each `a i` invertible. If
`∏ (T - g (a i)) = 0`, and `∏ (S T ^ k - g (α i * a i ^ k)) = 0` for all `k > 0`, then
`∏ (S - g (α i)) = 0`. -/
lemma New.GaloisRep.eval₂_prod_eq_zero_of_mul_pow {K A : Type*} {n : ℕ} [CommRing K] [Ring A]
    {g : K →+* A} {α a : Fin n → K} {S T : A} (hS_comm : ∀ c : K, Commute (g c) S)
    (hT_comm : ∀ c : K, Commute (g c) T) (hT : (∏ i : Fin n, (X - C (a i))).eval₂ g T = 0)
    (ha : ∀ i : Fin n, IsUnit (a i))
    (hST : ∀ k > (0 : ℕ), (∏ i : Fin n, (X - C (α i * a i ^ k))).eval₂ g (S * T ^ k) = 0) :
    (∏ i : Fin n, (X - C (α i))).eval₂ g S = 0 := by
  -- The centralizer `Z` of the image of `g` contains `S` and `T`. It is a `K`-algebra, in which
  -- `eval₂ g` is `aeval`.
  let Z : Subring A := Subring.centralizer (Set.range g)
  let S' : Z := ⟨S, Subring.mem_centralizer_iff.2 (Set.forall_mem_range.2 hS_comm)⟩
  let T' : Z := ⟨T, Subring.mem_centralizer_iff.2 (Set.forall_mem_range.2 hT_comm)⟩
  have h_mem (x : K) : g x ∈ Z := by
    simp +contextual [Z, Subring.mem_centralizer_iff, ← map_mul, mul_comm]
  let : Algebra K Z := (g.codRestrict Z h_mem).toAlgebra' fun c x ↦
    Subtype.ext (Subring.mem_centralizer_iff.1 x.property (g c) (Set.mem_range_self c))
  have h_eval (P : K[X]) (x : Z) : eval₂ g x P = 0 ↔ aeval x P = 0 := by
    have h_coe : (aeval x P : A) = eval₂ g x P := hom_eval₂ P _ Z.subtype x
    rw [← h_coe, ZeroMemClass.coe_eq_zero]
  exact (h_eval _ S').2 <| aeval_prod_eq_zero_of_mul_pow S' T' ((h_eval _ T').1 hT) ha
    fun k hk ↦ (h_eval _ (S' * T' ^ k)).1 (hST k hk)

end PositiveDegreeDescent
