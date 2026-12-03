module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.RingTheory.PicardGroup
public import Strip.Lib.Adelic.Unitary.ComponentsAndBlockSums
public import Strip.Lib.ClassField.Places.Ideles
public import Galois.Discharge.Lib.GaloisRep.BaseChange.Defs
import Strip.Lib.Adelic.Adeles.StrongApproximation
import Strip.Lib.Adelic.Unitary.GramMatrix
import Strip.Lib.ClassField.Global.CMSplittingCharacters
import Strip.Lib.ClassField.Global.NormTheorems
import Strip.Lib.General.Descent.TameActions
import Strip.Lib.General.Descent.UnitaryGroups
import Strip.Lib.General.LinearAlgebra.MatrixPolynomials
public import Strip.Lib.Adelic.Landherr
public import Twist.Lib.Adelic.Adeles.Basic
public import Galois.Discharge.Lib.General.LinearAlgebra.MatrixPolynomials
public import Galois.Discharge.Lib.General.Groups.CongruenceSubgroups

/-! # `Strip.Lib.Adelic.Landherr`: `Galois.Discharge` part

The `Galois.Discharge`-layer declarations of `Strip.Lib.Adelic.Landherr`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Adelic.Landherr` for the overview. -/

@[expose] public section

/-!
## Galois descent and the Hasse principle for unitary cocycles

`New.twistedNorm τ p δ` is the twisted norm `δ · τ δ ⋯ τ^(p-1) δ`; `New.U.mapEnd` and `New.galoisGf`
are the entrywise actions of `σ` on rational and finite adelic unitary matrices.
-/

section UnitaryHassePrinciple

open NumberField Matrix Polynomial UniqueFactorizationMonoid ComplexOrder ComplexEmbedding
  Module Function IsGalois

namespace New

variable {E E' n : Type} [Field E] [NumberField E] [Field E'] [NumberField E']
  [Algebra E E'] [IsGalois E E'] [Fintype n] [DecidableEq n] {σ : Gal(E'/E)}

open scoped Classical in
/-- A normal matrix over a CM field (one commuting with its conjugate transpose) is killed by
the radical of its characteristic polynomial. -/
@[simp]
lemma aeval_radical_charpoly [IsCMField E] {M : Matrix n n E} [IsStarNormal M] :
    aeval M (radical M.charpoly) = 0 := by
  -- The value `N` of the radical at `M` is nilpotent (Cayley–Hamilton) and commutes with `Nᴴ`, so
  -- the trace of `Nᴴ * N` is nilpotent, hence zero; under a complex embedding it is the sum of the
  -- squared norms of the entries of `N`.
  set N : Matrix n n E := aeval M (radical M.charpoly)
  obtain ⟨k, hk⟩ := exists_dvd_radical_self_pow M.charpoly_monic.ne_zero
  have h_nil : IsNilpotent N := ⟨k, by simpa [aeval_self_charpoly] using map_dvd (aeval M) hk⟩
  have h_trace : (Nᴴ * N).trace = 0 := (isNilpotent_trace_of_isNilpotent
    ((commute_conjTranspose_aeval M).isNilpotent_mul_left h_nil)).eq_zero
  simpa [AddMonoidHom.map_trace, conjTranspose_map _ (map_star_complex _), ← ext_iff,
    trace_conjTranspose_mul_self_eq_zero_iff] using congrArg (Φ Classical.ofNonempty) h_trace

/-- For E'/E a Galois extension of number fields of prime degree and σ ≠ 1 in its Galois group,
every element of E' fixed by σ lies in E. -/
lemma mem_range_algebraMap_of_fixed_of_prime (hσ : σ ≠ 1) [Fact (finrank E E').Prime] ⦃x : E'⦄
    (hx : σ x = x) :
    x ∈ (algebraMap E E').range := by
  -- The group has prime order, so every element is a power of `σ`.
  rw [RingHom.mem_range, ← Set.mem_range, mem_range_algebraMap_iff_fixed,
    (bijective_pow_of_ne_one_of_prime_finrank hσ).surjective.forall]
  simp [iterate_fixed hx]

/-- For E'/E a Galois extension of number fields of prime degree and σ ≠ 1 in its Galois group,
every finite adele of E' fixed by σ comes from a finite adele of E. Here `adeleMap σ` is the action
of σ on the finite adeles `𝔸f E'` and `finAdeleIncl E E'` includes the finite adeles of E in
these. -/
lemma mem_range_finAdeleIncl_of_adeleMap_eq (hσ : σ ≠ 1) [Fact (finrank E E').Prime] ⦃x : 𝔸f E'⦄
    (hx : adeleMap σ x = x) : x ∈ (finAdeleIncl E E').range := by
  rw [mem_range_finAdeleIncl_iff, (bijective_pow_of_ne_one_of_prime_finrank hσ).surjective.forall]
  simp [← adeleMap_gal_pow, iterate_fixed hx]

/-- Hasse principle for `H¹(⟨σ⟩, U(n))`, with `U(n) = {g | gᴴ g = 1}`, where `E' / E` is a Galois
extension of CM fields of prime degree `p` and `σ ≠ 1` is in its Galois group. Let `s` be a point
over `E'` such that `s = u σ(u)⁻¹` for a point `u` over the finite adeles of `E'` and the twisted
norm `s σ(s) ⋯ σ^(p-1)(s)` is `1`. Then `s = g σ(g)⁻¹` for a point `g` over `E'`, written as
`σ(g) = s⁻¹ g`. Here `Gf E' n` is the unitary group over the finite adeles, `map` takes `s` into it,
and `U.mapEnd` and `galoisGf` apply `σ` to each entry, `map_star_CM` saying that `σ` commutes with
complex conjugation. Landherr's theorem needs that `E` has a CM type and a primitive root of unity
of order `5040` (`CMType`, `New.HasPrimitiveRoot5040`). -/
lemma U.hasse_principle_coboundary [IsCMField E']
    {E : Type} [Field E] [CMType E] [Algebra E E'] [IsGalois E E']
    {σ : Gal(E'/E)} (hσ : σ ≠ 1) [Fact (finrank E E').Prime]
    [HasPrimitiveRoot5040 E] {s : U (1 : Matrix n n E')} (u : Gf E' n)
    (hs : map (algebraMap E' (𝔸f E')) (fun x : E' ↦ (star_algebraMap_finAdele x).symm)
      (one_map_ringHom (algebraMap E' (𝔸f E'))) s = u * (galoisGf σ u)⁻¹)
    (hs_norm : twistedNorm (mapEnd (map_star_CM σ)) (finrank E E') s = 1) :
    ∃ g : U (1 : Matrix n n E'), mapEnd (map_star_CM σ) g = s⁻¹ * g := by
  -- Hilbert 90 for `GL n` gives `s = g σ(g)⁻¹`. The form `gᴴ g` descends to a matrix `J` over `E`
  -- that is everywhere locally isometric to the standard form, hence globally (Landherr):
  -- `lᴴ J l = 1`. Then `g l` is unitary and still splits `s`.
  let a : E' →+* 𝔸f E' := algebraMap E' (𝔸f E')
  have h_norm : twistedNorm (GeneralLinearGroup.map (σ : E' →+* E')) (orderOf σ) s.val = 1 := by
    rw [orderOf_eq_prime (p := finrank E E') (by simp [← card_aut_eq_finrank]) hσ,
      ← map_one (U (1 : Matrix n n E')).subtype, ← hs_norm]
    exact (map_twistedNorm (U (1 : Matrix n n E')).subtype (fun _ ↦ rfl) _ s).symm
  -- Hilbert 90 at level `1`, where the congruence condition always holds
  obtain ⟨g, -, hg : s.val.val * g.val.map (σ : E' →+* E') = g.val, -⟩ :=
    (isTameAtLevel_gal σ).hilbert90_gl (Y := s.val.val - 1) (.inl inferInstance) s.val
      (by simp) h_norm
  -- `u⁻¹ g` is fixed by `σ`, since `s` is split by both `u` and `g`; so it comes from `E`.
  have hs_mat : s.1.1.map a = (u * (galoisGf σ u)⁻¹).1.1 := congrArg (fun x : Gf E' n ↦ x.1.1) hs
  have h_fixed_adelic : (u.val⁻¹ * g.map a).map (adeleMap σ) = u.val⁻¹ * g.map a := by
    have hg_adelic : (u⁻¹).val.val * (s.val.val * g.val.map (σ : E' →+* E')).map a =
        (u⁻¹).val.val * g.val.map a := by rw [hg]
    -- `using!` identifies the inverse in `Gf E' n` with that in `GL n (𝔸f E')`.
    exact Units.ext <| by simpa [a, hs_mat, comp_def, mul_assoc] using! hg_adelic
  obtain ⟨y, hy⟩ : ∃ y : GL n (𝔸f E), y.map (adeleMap (algebraMap E E')) = u.val⁻¹ * g.map a :=
    exists_gl_map_eq_of_fixed (adeleMap_injective _) (mem_range_finAdeleIncl_of_adeleMap_eq hσ)
      h_fixed_adelic
  -- `gᴴ g` is fixed by `σ`, since `s` is unitary; so it comes from `E` too.
  have h_fixed_form : (star g * 1 * g).map (σ : E' →+* E') = star g * 1 * g := by
    refine Units.ext ?_
    simpa [star, conjTranspose_map _ (map_star_CM _), ← inv_val_eq_conjTranspose, mul_assoc,
      -RingHom.coe_coe] using congrArg (fun M : Matrix n n E' ↦ Mᴴ * M) hg
  obtain ⟨J, hJ⟩ : ∃ J : GL n E, J.map (algebraMap E E') = star g * 1 * g :=
    exists_gl_map_eq_of_fixed (RingHom.injective _) (mem_range_algebraMap_of_fixed_of_prime hσ)
      h_fixed_form
  have hJ_mat : g.valᴴ * 1 * g.val = J.val.map (algebraMap E E') := congrArg Units.val hJ.symm
  -- Local isometries: `g` at the infinite places, `y` at the finite places.
  have h_infinite (w : InfinitePlace E) :
      (g.map (lift E' (Φ w))).valᴴ * signMatrix (1 : n → ℤˣ) * (g.map (lift E' (Φ w))).val =
        J.val.map (Φ w) := by
    simpa [← ext_iff, Matrix.mul_apply] using congrArg (Matrix.map · (lift E' (Φ w))) hJ_mat
  have h_adelic : (g.map a).valᴴ * 1 * (g.map a).val = J.val.map (a ∘ algebraMap E E') := by
    simpa [← ext_iff, Matrix.mul_apply, a] using congrArg (Matrix.map · a) hJ_mat
  have h_finite : y.valᴴ * 1 * y.val = J.val.map (algebraMap E (𝔸f E)) := by
    apply map_injective (adeleMap_injective (algebraMap E E'))
    -- `y` becomes `u⁻¹ g` over `E'`, and `u⁻¹` is unitary.
    simpa [← hy, comp_def, ↓map_conjTranspose_mul_mul, adeleMap_star] using!
      gram_mul_of_gram_eq (mem_unitaryGroupOf_iff.1 u⁻¹.property) h_adelic
  -- Landherr's theorem compares the space of `J` with the standard space `stdSpace E n`.
  let V : Space E n 1 := ⟨J, _, gram_mkAdelicGL (fun w ↦ gram_inv_of_gram_eq (h_infinite w))
    (gram_inv_of_gram_eq h_finite)⟩
  obtain ⟨l, hl : l.valᴴ * J.val * l.val = (stdSpace E n).J⟩ := V.landherr (stdSpace E n)
  refine ⟨⟨g * l.map (algebraMap E E'), mem_unitaryGroupOf_iff.2 (gram_mul_of_gram_eq hJ_mat ?_)⟩,
     eq_inv_mul_of_mul_eq ?_⟩
  · simp [← map_conjTranspose_mul_mul, map_star_CM, hl, stdSpace]
  · -- `σ` fixes `l`, so `s σ(g l) = s σ(g) l = g l`.
    ext
    simp only [RingHom.coe_coe] at hg
    simp [U.map, ← mul_assoc, comp_def, hg]

end New

end UnitaryHassePrinciple
