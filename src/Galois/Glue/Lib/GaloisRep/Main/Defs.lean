module

public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.TotallySplit
public import Strip.Lib.Weil.Unramified.SplitHecke
public import Strip.Lib.Adelic.Unitary.CongruenceLevels
public import Strip.Lib.ClassField.Places.DecompositionCompletion
import Strip.Lib.Weil.Unramified.HeckeGL
public import Strip.Lib.Adelic.AutomorphicForms.Weight

/-! # `Galois.Discharge.Lib.GaloisRep.Main.Defs`: `Galois.Glue` part

The `Galois.Glue`-layer declarations of `Galois.Discharge.Lib.GaloisRep.Main.Defs`, split out of it in the layered
refactor (stage 3). See `Galois.Discharge.Lib.GaloisRep.Main.Defs` for the overview. -/

@[expose] public section

noncomputable section

/-!
## Weights, Hecke polynomials and eigenforms on the definite unitary group

Besides the notions of the file head, this section defines `New.HasLabel`, a condition on the action
of `GL n` of the residue field at `w`.
-/

section FormDefs

open NumberField Polynomial Function

namespace New

variable {E n M : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  (f : Gf E n → M → ℂ) {w : FinPlace E} (hw : star w ≠ w)

/-- For natural numbers q, N and a sequence t in a ring, the polynomial Σ_{j=0}^{N}
(−1)^j q^{j(j−1)/2} t_j X^{N−j}. -/
def heckePoly {R : Type*} [Ring R] (q N : ℕ) (t : ℕ → R) : R[X] :=
  ∑ j ∈ Finset.range (N + 1), C ((-1) ^ j * q ^ j.choose 2 * t j) * X ^ (N - j)

/-- `f` is spherical at the split place `w` with Hecke polynomial `P`: the maximal compact subgroup
`maxCompactAt n w` at `w` and `star w` fixes `f`, the `j`-th Hecke operator at `w` (`heckeSplit`)
acts on `f` by a scalar `t j`, and `P = heckePoly q (Fintype.card n) t`, that is
`P = Σ_j (−1)^j q^{j(j−1)/2} t_j X^{n−j}`, with `q` the order of the residue field at `w`. -/
def HasHeckePolyAt (w : FinPlace E) (hw : star w ≠ w) (P : ℂ[X]) : Prop :=
  f ∈ levelSpace (rightRegular ℂ (Gf E n) (M → ℂ)) (maxCompactAt n w) ∧
  ∃ t : ℕ → ℂ,
    P = heckePoly w.q (Fintype.card n) t ∧
      ∀ j : ℕ, heckeSplit (rightRegular ℂ (Gf E n) (M → ℂ)) hw j f = t j • f

/-- `f` is an eigenform for the system `P` of polynomials: `f ≠ 0`, and for all but finitely many
places `w`, if the norm of `w` is prime then `w` is split (`star w ≠ w`) and `f` is spherical
at `w` with Hecke polynomial `P w` (`New.HasHeckePolyAt`). Splitting is part of the assertion. -/
def IsEigenform (P : FinPlace E → ℂ[X]) : Prop :=
  f ≠ 0 ∧
  ∀ᶠ w : FinPlace E in Filter.cofinite, w.q.Prime → ∃ hw : star w ≠ w, HasHeckePolyAt f w hw (P w)

end New

end FormDefs

/-!
## The filter of most Frobenii and density by Chebotarev

A filter that expresses that a property holds for most Frobenius elements.
-/

section FrobeniusFilter

open Filter Topology

namespace New

variable (E : Type) [Field E] [EmbeddedNumberField E]

/-- A finite place w = `place` of E of prime norm, a valuation subring A = `valuationSubring` of Ω
(a term of `ClosurePlace`) above w in the sense of `IsPlaceOver`, and a geometric Frobenius
s = `frob` in Gal(Ω/E) at A. -/
structure FrobeniusDatum where
  /-- The finite place of `E`. -/
  place : FinPlace E
  /-- The valuation subring of `Ω`. -/
  valuationSubring : ClosurePlace
  /-- The element of the Galois group of `Ω` over `E`. -/
  frob : Gal(Ω/E)
  /-- The norm of the place is a prime number. -/
  prime_q : place.q.Prime
  /-- The valuation subring lies over the place. -/
  isPlaceOver : IsPlaceOver valuationSubring place
  /-- The inverse of the element is an arithmetic Frobenius at the valuation subring. -/
  isFrob_inv : IsFrob valuationSubring place.q frob⁻¹

/-- The filter 'most Frobenii' on `New.FrobeniusDatum E`. A set `X` of data `(w, A, s)` belongs to
it if each nonempty open `V ⊆ Gal(Ω/E)` has a nonempty open part `O` such that, for almost all `w`,
`X` contains every datum `(w, A, s)` with `s ∈ O`. -/
def mostFrobenii : Filter (FrobeniusDatum E) where
  sets :=
    {X : Set (FrobeniusDatum E) |
      ∀ V : Set Gal(Ω/E), IsOpen V → V.Nonempty → ∃ O ⊆ V,
        IsOpen O ∧ O.Nonempty ∧
        ∀ᶠ w : FinPlace E in cofinite,
          ∀ (A : ClosurePlace) (s : Gal(Ω/E)) (hp : w.q.Prime) (hA : IsPlaceOver A w)
            (hs : IsFrob A w.q s⁻¹),
          s ∈ O →
          ⟨w, A, s, hp, hA, hs⟩ ∈ X}
  univ_sets V hV hV_ne := ⟨V, subset_rfl, hV, hV_ne, by simp⟩
  sets_of_superset hX hXY V hV hV_ne := by
    obtain ⟨O, hOV, hO, hO_ne, h_ev⟩ := hX V hV hV_ne
    exact ⟨O, hOV, hO, hO_ne, h_ev.mono fun w hw A s hp hA hs hsO ↦ hXY (hw A s hp hA hs hsO)⟩
  inter_sets hX hY V hV hV_ne := by
    -- shrink `V` twice: to `O` for the first set, then to `O'` inside `O` for the second
    obtain ⟨O, hOV, hO, hO_ne, hX_ev⟩ := hX V hV hV_ne
    obtain ⟨O', hO'O, hO', hO'_ne, hY_ev⟩ := hY O hO hO_ne
    refine ⟨O', hO'O.trans hOV, hO', hO'_ne, ?_⟩
    filter_upwards [hX_ev, hY_ev] with w hwX hwY A s hp hA hs hsO'
    exact ⟨hwX A s hp hA hs (hO'O hsO'), hwY A s hp hA hs hsO'⟩

end New

end FrobeniusFilter

end
