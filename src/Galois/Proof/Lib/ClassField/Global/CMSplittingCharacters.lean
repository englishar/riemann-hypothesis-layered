module

import Mathlib.Algebra.Order.Star.Real
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.NumberTheory.NumberField.Units.Signature.Integer
public import Galois.Interface.Lib.GaloisRep.Main.SelmerModules
public import Strip.Lib.Weil.Construction.WeilData
import Strip.Lib.Adelic.Adeles.LocalFactors
import Strip.Lib.Adelic.Adeles.StrongApproximation
import Strip.Lib.ClassField.Global.ArtinMap
import Strip.Lib.ClassField.Global.ArtinReciprocity
import Strip.Lib.ClassField.Global.NormTheorems
public import Strip.Lib.ClassField.Global.CMSplittingCharacters
public import Galois.Interface.Lib.ClassField.Local.ArtinMap
public import Galois.Interface.Lib.ClassField.Global.ArtinMap
public import Galois.Proof.Lib.ClassField.Places.DecompositionCyclotomic
public import Galois.Interface.Lib.ClassField.Places.GaloisDefs
public import Galois.Interface.Lib.ClassField.Places.ValuationSubrings

/-! # `Strip.Lib.ClassField.Global.CMSplittingCharacters`: `Galois.Proof` part

The `Galois.Proof`-layer declarations of `Strip.Lib.ClassField.Global.CMSplittingCharacters`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.ClassField.Global.CMSplittingCharacters` for the overview. -/

@[expose] public section

/-! ## Complex conjugation on the Galois group, places and Artin map; characters from U(1) -/

namespace New

variable {ℓ : ℕ} [ThePrime ℓ]
  {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {A : ClosurePlace} {v : FinPlace E} (b : Bool) (g : Gal(Ω/E))

@[simp, grind =]
lemma star_mem_placesDividing {T : ℕ} : star v ∈ placesDividing E T ↔ v ∈ placesDividing E T := by
  simp [placesDividing]

/-! ### Conjugation on the Galois group and on places -/

/-- The element `g` if `b` is true, and `(conjGal g)⁻¹ = (c g c)⁻¹` if `b` is false. -/
noncomputable def idOrConjInv (b : Bool) (g : Gal(Ω/E)) : Gal(Ω/E) := cond b g (conjGal g)⁻¹

@[simp]
lemma conjGal_conjGal : conjGal (conjGal g) = g := by
  ext
  simp [conjGal]

/-- The chosen complex conjugation `c` intertwines `g^c = c g c` with `g`: `c (g^c x) = g (c x)`. -/
lemma cmConj_conjGal_smul (x : Ω) : cmConj.toRingHom (conjGal g • x) = g • cmConj.toRingHom x :=
  -- by definition `conjGal g • x = c (g (c x))`, and `c (c z) = z`
  cmConj_cmConj _

@[fun_prop]
lemma continuous_conjGal : Continuous (conjGal (E := E)) :=
  continuous_of_equivariant_emb _ cmConj_conjGal_smul

@[simp]
lemma cyclotomicChar_conjGal : cyclotomicChar Ω ℓ (conjGal g) = cyclotomicChar Ω ℓ g :=
  cyclotomicChar_eq_of_equivariant ℓ (cmConj_conjGal_smul g)

/-- The global Artin map of a CM field `E` is compatible with complex conjugation: if the Artin
symbol of the finite idele `x` is the class of `g ∈ Gal(Ω/E)`, then that of the conjugate idele `x̄`
is the class of `conjGal g = c g c`, where `c` is the chosen complex conjugation of `Ω`. -/
lemma artinMap_star {x : (𝔸f E)ˣ} (h : artinMap Gal(Ω/E) x = g) :
    artinMap Gal(Ω/E) (star x) = conjGal g := by
  exact artinMap_map_equiv (starRingAut : E ≃+* E) h _ cmConj_algebraMap (cmConj_conjGal_smul g)

/-- The conjugate place: the preimage of the valuation subring A of Ω under the chosen complex
conjugation. -/
noncomputable def conjPlace (A : ClosurePlace) : ValuationSubring Ω := A.comap cmConj.toRingHom

variable {g}

@[simp]
lemma conjPlace_conjPlace : conjPlace (conjPlace A) = A := by
  ext
  simp [conjPlace]

/-- Let E be a CM field. If the valuation subring A of Ω lies over the finite place v of E, then
the conjugate place of A under the chosen complex conjugation lies over the conjugate prime
v̄. -/
lemma IsPlaceOver.conjPlace_star (h : IsPlaceOver A v) : IsPlaceOver (conjPlace A) (star v) := by
  intro x
  have h_conj : cmConj.toRingHom (algebraMap E Ω (x : E)) = algebraMap E Ω (star (x : E)) :=
    cmConj_algebraMap (x : E)
  rw [conjPlace, comap_apply_lt_one_iff, h_conj, mem_star_place]
  exact h (star x)

/-- Conjugation maps a Frobenius element of exponent `q` at the place `A` to one at the conjugate
place. -/
lemma IsFrob.conjPlace_conjGal {q : ℕ} (hg : IsFrob A q g) :
    IsFrob (conjPlace A) q (conjGal g) :=
  map cmConj_conjGal_smul hg

/-- Let E be a CM field, g in Gal(Ω/E) and c the chosen complex conjugation. Then g^c = cgc lies
in the inertia group of the conjugate place of A if and only if g lies in the inertia group
of A. -/
@[simp]
lemma conjGal_mem_inertiaGroup_iff :
    conjGal g ∈ inertiaGroup Gal(Ω/E) (conjPlace A) ↔ g ∈ inertiaGroup Gal(Ω/E) A := by
  -- inertia is the case `q = 1` of `IsFrob.conjPlace_conjGal`; both conjugations are involutions
  refine ⟨fun hg ↦ ?_, IsFrob.conjPlace_conjGal⟩
  have h_frob : IsFrob (conjPlace (conjPlace A)) 1 (conjGal (conjGal g)) :=
    IsFrob.conjPlace_conjGal hg
  rwa [conjPlace_conjPlace, conjGal_conjGal] at h_frob

omit [NumberField.IsCMField E] in
/-- The `ℓ`-adic cyclotomic character is unramified outside `ℓ`: it is `1` at every `g` that lies
in the inertia group of a place of `Ω` above a finite place of `E` not dividing `ℓ`. -/
lemma Selmer.cyclotomicChar_eq_one_of_mem_inertiaAbove
    (hg_inertia : g ∈ inertiaAbove (placesDividing E ℓ)ᶜ) : cyclotomicChar Ω ℓ g = 1 := by
  -- `g` is in the inertia group of a place `B` above a place `u` that does not divide `ℓ`
  obtain ⟨u, hu_not_dvd, B, hB, hg⟩ := hg_inertia
  exact cyclotomicChar_eq_one_of_mem_inertiaGroup ℓ hg
    (hB.valuation_natCast_eq_one_iff.mpr hu_not_dvd)

/-! ### Characters that come from U(1) -/

variable {C : Type*} [CommMonoid C] {S I : Set (FinPlace E)} {χ : Gal(Ω/E) →* C}

/-- Let `χ : Gal(Ω/E) →* C` come from the norm-one torus in the sense of `IsFromU1 S I χ`:
`χ(Art x) = η(x / x̄)` for an idele class character `η` of modulus `I` that is trivial on the local
components at the places of `S` and their conjugates. Then `χ(idOrConjInv b g) = χ(g)` for both
values of the boolean `b`, and in particular `χ((c g c)⁻¹) = χ(g)`. -/
lemma IsFromU1.apply_idOrConjInv (h : IsFromU1 S I χ) (g : Gal(Ω/E)) :
    χ (idOrConjInv b g) = χ g := by
  cases b
  · -- If `g = Art x` then `idOrConjInv false g = Art x̄⁻¹`, and both ideles have the same `x / x̄`.
    obtain ⟨η, -, -, hη⟩ := h.exists_ideleChar
    obtain ⟨x, hx⟩ := artinMap_surjective Gal(Ω/E) g
    have hx_conj : artinMap Gal(Ω/E) (star x)⁻¹ = idOrConjInv false g := by
      simp [idOrConjInv, artinMap_star g hx]
    simp [hη x g hx, hη _ _ hx_conj, inv_mul_eq_div]
  · rfl

private lemma ideleAt_locIdele_div_star_eq_one (a : (LocField v)ˣ)
    (a' : (LocField (star v))ˣ) {w : FinPlace E} (hw : w ≠ v) (hw' : w ≠ star v) :
    ideleAt w (locIdele v a / locIdele (star v) a') = 1 := by
  rw [map_div, ideleAt_locIdele_of_ne hw, ideleAt_locIdele_of_ne hw', div_one]

/-- Let `S` and `I` be sets of finite places of the CM field `E`, and let `χ` be a character of
`Gal(Ω/E)` with `IsFromU1 S I χ`. This means `χ(Art x) = η(x / x̄)` for an idele class character `η`
of modulus `I` that is trivial on the local components at `S ∪ S̄`. Then `χ` kills the decomposition
groups above `S`: if the place `A` of `Ω` lies over a place `v ∈ S` of `E` and `g` is in the
decomposition group of `A`, then `χ g = 1`. -/
lemma IsFromU1.eq_one_of_mem_decompGroup (h : IsFromU1 S I χ) (hv : v ∈ S)
    (hA : IsPlaceOver A v) (hg : g ∈ decompGroup Gal(Ω/E) A) :
    χ g = 1 := by
  obtain ⟨η, -, hη_one, hχ⟩ := h.exists_ideleChar
  -- Match the character value at `g` by a local Artin symbol.
  obtain ⟨x, s, hx, hs⟩ := hA.exists_localArtin_eq_of_isLocallyConstant h.isLocallyConstant hg
  have h_art : artinMap Gal(Ω/E) (locIdele v x) = (s : Gal(Ω/E)) := by
    simp [hA.artinAt_eq_of_localArtin_eq hx]
  rw [← hs, hχ _ _ h_art, star_locIdele]
  -- `η` kills the idele `x / x̄`: its components off `v` and `star v`, which both lie in
  -- `S.conjClosure`, are `1`
  have hv_mem : v ∈ S.conjClosure := Or.inl hv
  have h_star_v_mem : star v ∈ S.conjClosure := Or.inr (by simpa using hv)
  have h_at_one (a : (LocField v)ˣ) (a' : (LocField (star v))ˣ) (w : FinPlace E)
      (hw : w ∉ S.conjClosure) : ideleAt w (locIdele v a / locIdele (star v) a') = 1 := by
    exact ideleAt_locIdele_div_star_eq_one a a'
      (ne_of_mem_of_not_mem hv_mem hw).symm (ne_of_mem_of_not_mem h_star_v_mem hw).symm
  apply hη_one
  · simp +contextual [idelesUnitOff, h_at_one]
  · intro w hw
    simp [h_at_one _ _ w (Set.notMem_of_mem_sdiff hw)]

/-- If `IsFromU1 S I χ`, then `χ` is trivial on decomposition groups over `S`. A place at which
`χ` is ramified therefore lies outside `S`. -/
lemma IsFromU1.notMem_of_ramified (h : IsFromU1 S I χ)
    (h_ram : ∃ g ∈ inertiaAbove {v}, χ g ≠ 1) : v ∉ S := by
  intro hv
  obtain ⟨g, ⟨w, rfl, B, hB, hg⟩, h_ne⟩ := h_ram
  exact h_ne (h.eq_one_of_mem_decompGroup hv hB hg.1)

/-- Let `S` and `I` be sets of finite places of the CM field `E`, and let `χ` be a character of
`Gal(Ω/E)` with `IsFromU1 S I χ`. This means `χ(Art x) = η(x / x̄)` for an idele class character `η`
of modulus `I` that is trivial on the local components at `S ∪ S̄`. Then `χ` kills inertia outside
`I` and its conjugates: `χ g = 1` for `g` in the inertia group of a place of `Ω` above a place of
`E` not in `I ∪ Ī`. -/
lemma IsFromU1.eq_one_of_mem_inertiaAbove (h : IsFromU1 S I χ) (g : Gal(Ω/E))
    (hg_inertia : g ∈ inertiaAbove I.conjClosureᶜ) : χ g = 1 := by
  obtain ⟨v, hv_not_mem, A, hA, hg⟩ := hg_inertia
  obtain ⟨η, -, hη_one, hχ⟩ := h.exists_ideleChar
  -- the class of an inertia element is the local Artin symbol of a unit `x`
  obtain ⟨x, hx_unit, hx⟩ := hA.exists_localArtin_eq_of_mem_inertiaGroup hg
  have h_art : artinMap Gal(Ω/E) (locIdele v x) = g := by simp [hA.artinAt_eq_of_localArtin_eq hx]
  rw [hχ _ _ h_art, star_locIdele]
  -- `η` kills `x / x̄`: it is a unit everywhere, and `1` at the places of `I`, because
  -- `v ∉ I.conjClosure`
  apply hη_one
  · have hx_val : Valued.v (x : LocField v) = 1 := by simpa using hx_unit
    exact div_mem (locIdele_mem_idelesUnitOff hx_val)
      (locIdele_mem_idelesUnitOff (by simpa using hx_val))
  · rintro w ⟨hw_I, -⟩
    have hw_ne_v : w ≠ v := ne_of_mem_of_not_mem hw_I fun hv_I ↦ hv_not_mem (Or.inl hv_I)
    have hw_ne_star_v : w ≠ star v := ne_of_mem_of_not_mem hw_I fun hv_I ↦ hv_not_mem (Or.inr hv_I)
    simp [ideleAt_locIdele_div_star_eq_one _ _ hw_ne_v hw_ne_star_v]

end New
