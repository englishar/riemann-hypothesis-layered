module

public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.IsGaloisGroup.Defs
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.RingTheory.Valuation.ValuationSubring
public import Comparison.Lib.Speed
public import Galois.Interface.Lib.ClassField.Places.GaloisDefs

/-! # `Strip.Lib.ClassField.Places.GaloisDefs`: `Galois.Proof` part

The `Galois.Proof`-layer declarations of `Strip.Lib.ClassField.Places.GaloisDefs`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.ClassField.Places.GaloisDefs` for the overview. -/

@[expose] public section

noncomputable section

open NumberField Pointwise MulAction Units MulSemiringAction ValuationSubring SetLike

namespace New

variable (O : Type*) {Γ : Type*} {K Ω : outParam Type*} [Group Γ] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ Ω] (l : ℕ) [Fact l.Prime] [CommRing O] [Algebra ℤ_[l] O]
  {A : ValuationSubring Ω} {q : ℕ} {σ τ g : Γ}
  {Γ' Ω' : Type*} [Group Γ'] [Field Ω'] [MulSemiringAction Γ' Ω']
  {φ : Γ' → Γ} {j : Ω →+* Ω'} {A' : ValuationSubring Ω'} {q' : ℕ}

lemma conj_mem_decompGroup_smul (hσ : σ ∈ decompGroup Γ A) :
    g * σ * g⁻¹ ∈ decompGroup Γ (g • A) := by
  simp [mem_stabilizer_iff, mul_smul, mem_stabilizer_iff.mp hσ]

/-! ### The calculus of Frobenius elements -/

open IsLocalRing Polynomial in
/-- On an infinite residue field, a Frobenius element determines its exponent. The two power maps
agree on every residue, so their monomials have equal degree. -/
lemma IsFrob.exponent_eq [Infinite (ResidueField A)] (h : IsFrob A q σ) (h' : IsFrob A q' σ) :
    q = q' := by
  have power {n : ℕ} (hn : IsFrob A n σ) (x : A) :
      residue A ⟨σ • (x : Ω), (mem_decompGroup_iff.mp hn.1 _).2 x.2⟩ = residue A x ^ n := by
    rw [← map_pow]
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 <| (A.valuation_lt_one_iff _).2 <|
      hn.valuation_sub_pow_lt_one ((A.valuation_le_one_iff _).2 x.2)
  have eq : (X : (ResidueField A)[X]) ^ q = X ^ q' := by
    apply Polynomial.funext
    intro z
    obtain ⟨x, rfl⟩ := residue_surjective z
    simpa only [eval_pow, eval_X] using (power h x).symm.trans (power h' x)
  simpa only [natDegree_X_pow] using congrArg natDegree eq

/-- If `σ` is a Frobenius element for `q` at `A`, then `g * σ * g⁻¹` is one at `g • A`. -/
lemma IsFrob.conj (h : IsFrob A q σ) (g : Γ) : IsFrob (g • A) q (g * σ * g⁻¹) := by
  refine ⟨conj_mem_decompGroup_smul h.mem_decompGroup, fun x hx ↦ ?_⟩
  -- Put `y = g⁻¹ • x`: it lies in `A`, and `(g σ g⁻¹) • x - x ^ q = g • (σ • y - y ^ q)`.
  have hy : A.valuation (g⁻¹ • x) ≤ 1 := by
    rwa [valuation_le_one_iff, mem_pointwise_smul_iff_inv_smul_mem, ← valuation_le_one_iff] at hx
  have h_eq : (g * σ * g⁻¹) • x - x ^ q = g • (σ • (g⁻¹ • x) - (g⁻¹ • x) ^ q) := by
    simp [smul_sub, smul_pow', mul_smul]
  rw [h_eq]
  exact (smul_apply_smul_lt_one_iff g).mpr (h.valuation_sub_pow_lt_one hy)

/-- An element that stabilises the place conjugates its inertia group into itself. -/
lemma conj_mem_inertiaGroup_of_mem_decompGroup (hg : g ∈ decompGroup Γ A)
    (hσ : σ ∈ inertiaGroup Γ A) : g * σ * g⁻¹ ∈ inertiaGroup Γ A := by
  have h := hσ.conj g
  rwa [MulAction.mem_stabilizer_iff.mp hg] at h

end New

end
