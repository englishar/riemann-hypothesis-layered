module

public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Valuation.Algebraic
import Mathlib.NumberTheory.Multiplicity
import TauCeti.NumberTheory.Cyclotomic.Surjectivity
import TauCeti.RingTheory.RootsOfUnity.Basic
public import Galois.Discharge.Lib.General.Topology
public import Strip.Lib.ClassField.Places.ProfiniteGalois
import TauCeti.NumberTheory.Cyclotomic.FixingSubgroup
public import Galois.Glue.Lib.ClassField.Places.DecompositionCyclotomic
public import Galois.Glue.Lib.ClassField.Places.GaloisDefs

/-! # `Strip.Lib.ClassField.Places.DecompositionCyclotomic`: `Galois.Discharge` part

The `Galois.Discharge`-layer declarations of `Strip.Lib.ClassField.Places.DecompositionCyclotomic`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.ClassField.Places.DecompositionCyclotomic` for the overview. -/

@[expose] public section

noncomputable section

namespace New

open Function NeZero ZMod HasEnoughRootsOfUnity PadicInt Units rootsOfUnity

variable {Γ Ω : Type*} [Group Γ] [Field Ω] [MulSemiringAction Γ Ω]
  {N q : ℕ} {σ g : Γ} {A : ValuationSubring Ω} (h_frob : IsFrob A q σ) (hN : A N = 1) {ζ : Ω}

variable [IsAlgClosed Ω] [CharZero Ω] [NeZero N] {a M : ℕ} [NeZero M]

/-! ### The character modulo `N` -/

/-- If `M ∣ N`, a value of the character modulo `N` is also its value modulo `M`. -/
lemma cyclotomicCharMod_eq_of_dvd (h_dvd : M ∣ N) (h_val : (cyclotomicCharMod Ω N g).val = a) :
    (cyclotomicCharMod Ω M g).val = a := by
  obtain ⟨c, rfl⟩ := h_dvd
  rw [cyclotomicCharMod_eq_iff] at h_val ⊢
  -- an `M`-th root of unity is also an `(M * c)`-th root of unity
  exact fun ζ hζ ↦ h_val ζ (by rw [pow_mul, hζ, one_pow])

/-- If `M ∣ N`, the kernel of the character modulo `N` lies in that of the character modulo `M`. -/
lemma cyclotomicCharMod_eq_one_of_dvd (h_dvd : M ∣ N) (h_one : cyclotomicCharMod Ω N g = 1) :
    cyclotomicCharMod Ω M g = 1 := by
  simpa using cyclotomicCharMod_eq_of_dvd (a := 1) h_dvd (by simp [h_one])

variable {l : ℕ} [Fact (Nat.Prime l)] {K : Type*} [Field K] [Algebra K Ω]

/-! ### The `l`-adic character -/

/-- The character modulo `l ^ r` is the reduction of the `l`-adic character. -/
lemma cyclotomicCharMod_prime_pow_eq (r : ℕ) :
    cyclotomicCharMod (Γ := Γ) Ω (l ^ r) =
      (map (toZModPow r).toMonoidHom).comp (cyclotomicChar Ω l) := by
  ext
  exact (cyclotomicCharacter.toZModPow ..).symm

/-- `l ^ r` divides `χ_l(σ) - q` in `ℤ_l` if and only if the character modulo `l ^ r` takes the
value `q` at `σ`; here `χ_l` is the `l`-adic cyclotomic character `New.cyclotomicChar Ω l`. -/
lemma pow_dvd_cyclotomicChar_sub_iff (r : ℕ) :
    l.cast ^ r ∣ (cyclotomicChar Ω l σ).val - q ↔ (cyclotomicCharMod Ω (l ^ r) σ).val = q := by
  simp [← Ideal.mem_span_singleton, ← ker_toZModPow, cyclotomicCharMod_prime_pow_eq, sub_eq_zero]

/-- If the cyclotomic character modulo `N` takes the value `a` at `g`, then every divisor `m`
of `N` divides `χ_l(g) - a` in `ℤ_[l]`. -/
lemma dvd_cyclotomicChar_sub_of_mod_eq {m : ℕ} (hm : m ∣ N)
    (h_mod : (cyclotomicCharMod Ω N g).val = a) :
    (m : ℤ_[l]) ∣ (cyclotomicChar Ω l g).val - a := by
  -- Up to a unit, `m` is a power of `l` in `ℤ_[l]`, and modulo that power the `l`-adic cyclotomic
  -- character of `g` is `a`.
  have hm_ne : (m : ℤ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr (ne_zero_of_dvd_ne_zero (NeZero.ne N) hm)
  have h_pow_dvd : (l : ℤ_[l]) ^ multiplicity l m ∣ (cyclotomicChar Ω l g).val - a :=
    (pow_dvd_cyclotomicChar_sub_iff _).mpr
      (cyclotomicCharMod_eq_of_dvd ((pow_multiplicity_dvd l m).trans hm) h_mod)
  exact (PadicInt.unitCoeff_spec hm_ne).dvd.trans (by simpa [PadicInt.valuation] using h_pow_dvd)

/-- Let `Ω` be algebraically closed of characteristic `0`, let `A` be a `ℤ_l`-module (here not the
valuation subring) and `f : A → B` additive with image killed by `l ^ r` (`h_kill`). Then
`f (χ_l(σ) • x) = χ_{l^r}(σ) • f x`, where `χ_l` is the `l`-adic and `χ_{l^r}` the mod `l ^ r`
cyclotomic character. -/
lemma map_cyclotomicChar_smul {A B : Type*} [AddCommGroup A] [Module ℤ_[l] A] [AddCommGroup B]
    (f : A →+ B) (r : ℕ) (h_kill : ∀ x : A, l ^ r • f x = 0) (x : A) :
    f ((cyclotomicChar Ω l σ).val • x) =
      (cyclotomicCharMod Ω (l ^ r) σ : ZMod (l ^ r)).val • f x := by
  -- Write the value of `cyclotomicChar` as its residue plus a multiple of `l ^ r`, which `f` kills.
  obtain ⟨c, hc⟩ : (l : ℤ_[l]) ^ r ∣
      (cyclotomicChar Ω l σ).val - (cyclotomicCharMod Ω (l ^ r) σ : ZMod (l ^ r)).val :=
    (pow_dvd_cyclotomicChar_sub_iff r).mpr (ZMod.natCast_zmod_val _).symm
  rw [eq_add_of_sub_eq hc, add_smul, mul_smul]
  norm_cast
  simp [h_kill]

variable (l)

/-- Let `Γ` act on the algebraically closed field `Ω` of characteristic `0`, let `σ ∈ Γ` be a
Frobenius for the natural number `q` at the valuation subring `A` of `Ω`, and let the prime `l` be
a unit of `A`. Then the `l`-adic cyclotomic character takes the value `q` at `σ`. -/
lemma IsFrob.cyclotomicChar_eq (h_frob : IsFrob A q σ) (hl : A l = 1) :
    (cyclotomicChar Ω l σ).val = q := by
  -- an `l`-adic integer is determined by its residues modulo the powers of `l`, and each residue is
  -- the value at `σ` of the character modulo `l ^ r`
  have h_res (r : ℕ) : (cyclotomicCharMod Ω (l ^ r) σ).val = q :=
    h_frob.cyclotomicCharMod_eq (by simp [hl])
  simpa [← ext_of_toZModPow, cyclotomicCharMod_prime_pow_eq] using h_res

/-- An element of the inertia group of `A` lies in the kernel of the `l`-adic cyclotomic character
when the prime `l` is a unit of `A`. -/
lemma cyclotomicChar_eq_one_of_mem_inertiaGroup (hσ : σ ∈ inertiaGroup Γ A) (hl : A l = 1) :
    cyclotomicChar Ω l σ = 1 :=
  ext (hσ.cyclotomicChar_eq l hl)

variable {Γ' Ω' : Type*} [Group Γ'] [Field Ω'] [MulSemiringAction Γ' Ω'] [IsAlgClosed Ω']
  [CharZero Ω'] {j : Ω →+* Ω'} {g' : Γ'}

/-- Let `Γ`, `Γ'` act on algebraically closed fields `Ω`, `Ω'` of characteristic `0`, and let
`j : Ω → Ω'` be a ring homomorphism with `j (g • x) = g' • j x` for all `x` (`h_comm`). Then the
`l`-adic cyclotomic characters at `g` and `g'` agree, for the prime `l`. -/
lemma cyclotomicChar_eq_of_equivariant (h_comm : ∀ x : Ω, j (g • x) = g' • j x) :
    cyclotomicChar Ω l g = cyclotomicChar Ω' l g' := by
  -- An `l`-adic integer is determined by its residues modulo all `l ^ r`.
  simpa [cyclotomicCharMod_prime_pow_eq, ext_of_toZModPow, ← val_inj] using fun r : ℕ ↦
    cyclotomicCharMod_eq_of_equivariant h_comm (N := l ^ r)

variable [TopologicalSpace Γ] [G : IsProGalois Γ K Ω]

include G in
omit [IsAlgClosed Ω] [CharZero Ω] in
/-- For the Galois group `Γ` of `Ω / K`, with `l` a prime natural number, the `l`-adic cyclotomic
character is continuous. -/
lemma continuous_cyclotomicChar : Continuous (cyclotomicChar (Γ := Γ) Ω l) :=
  -- `(… :)`: elaborated first without the expected type, which `Continuous.comp` would otherwise
  -- try to unify by unfolding `cyclotomicCharacter`.
  ((cyclotomicCharacter.continuous l K Ω).comp
    (continuous_of_equivariant_emb (φ := MulSemiringAction.toAlgAut Γ K Ω) 1 fun _ _ ↦ rfl) :)

open IntermediateField Subgroup MonoidHom IsCyclotomicExtension

variable (Ω N)

/-! ### Roots of unity and the cyclotomic field -/

/-- For a natural number `N ≠ 0` and the Galois group of `New.Ω` (ℚ̄, an algebraically closed field
of characteristic `0`) over `ℚ`, the character modulo `N` is surjective. -/
lemma cyclotomicCharMod_surjective :
    Surjective (cyclotomicCharMod (Γ := Gal(New.Ω/ℚ)) New.Ω N) :=
  TauCeti.modularCyclotomicCharacter_surjective_of_irreducible
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity New.Ω N)
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos N))

end New

end
