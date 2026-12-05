module

import TauCeti.RingTheory.AdicCompletion.Pi
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.Jacobson.Basic
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Ideal.Finsupp
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.NumberTheory.Padics.Complex.Basic
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module
import TauCeti.RingTheory.AdicCompletion.Finite
public import Comparison.Lib.Speed
public import Galois.Interface.Lib.General.Algebra.AdicCompletion

/-!
# Adic completeness: p-adic tools, extension by continuity, topological bases

This file collects tools on adic completeness over a commutative ring. It covers normed fields over
`ℚ_[p]`, divisibility by powers of an element `π`, maps of adic completions, monoid actions by ring
endomorphisms, extension of linear maps by adic continuity, and topological bases. In the results on
topological bases, `I` is an ideal of `S`, often `I = (p, z)`, and `M` is an `S`-module. For
`c : New.Lift.AdicBasis I M`, the `c.b i` are its vectors and the `c.coord i` its coordinate forms.

## Main definitions and results

* `New.shiftDiff`: the operator `(x_j) ↦ (x_j - π x_{j+1})` on sequences. By
  `New.isPrecomplete_of_shiftDiff_surjective`, if it is onto for `π = x` and for `π = y`, then
  `(x, y)`-adic Cauchy sequences converge.
* `New.Adic.ringHom_ext_of_approx`: two ring maps `F`, `G` from `A` to a `p`-adically separated ring
  are equal if every element of `A` is congruent, modulo each power of `p`, to an element on which
  they agree.
* `New.adicMap`: a ring map that carries `I` into `J` induces a map of adic completions.
* `New.exists_adic_extension`: a linear map `g` into an `I`-adically complete module extends along a
  map `β` with dense image, if `β f ∈ I ^ (n + n) • ⊤` implies `g f ∈ I ^ n • ⊤` for all `n`.
* `New.Lift.exists_adicBasis`: an `I`-adic topological basis of `M` over `S` exists when
  `I = (p, z)` is maximal, `S` is `I`-adically complete, `p` is zero or injective on `M`, and `z` is
  injective on `M / p M`. It may be taken to contain given vectors independent modulo `I M`.
* `New.free_finite_of_rank_le`: over a ring `S` that is complete for a maximal ideal `(p, z)`, a
  separated module of finite rank on which `p, z` behave as a regular sequence (or `p = 0` and `z`
  is regular) is finite and free. The proof uses the topological basis of
  `New.Lift.exists_adicBasis`.

Notions of this file:
* `New.Lift.AdicBasis`: a topological basis of `M` over `S` for the `I`-adic topology: vectors `b i`
  whose finite combinations are dense, with linear forms `coord i` on `M` that read off the
  coefficients of a finite combination.

## Relation to the literature

Known; see `Galois.Proof.Lib.PadicComparison.Completion` for sources.
-/

@[expose] public section

noncomputable section

namespace New

open Ideal Padic

/-! ### Normed fields over `ℚ_[p]` -/

variable {R : Type*} (N : Type*) [CommRing R] [AddCommGroup N] [Module R N] {π x y : R}
  {p n : ℕ} [Fact p.Prime] {F : Type*} [NormedField F] [PadicField F p] {S : Type*} [CommRing S]

instance instFlatSubtypePadicComplexMemSubringValRingCp : Module.Flat (valRingCp p) ℂ_[p] :=
  IsLocalization.flat ℂ_[p] (nonZeroDivisors (valRingCp p))

/-! ### Divisibility by powers and adic completeness -/

/-- Let T map a commutative ring R to a commutative ring S with T(πa) = ϖT(a) for all a. Let ϖ be a
non-zero-divisor, and let ϖ ∣ T(a) imply π ∣ a for all a. Then ϖ^n ∣ T(x) implies π^n ∣ x. -/
lemma pow_dvd_of_map {ϖ : S} {T : R → S} (hT : ∀ a : R, T (π * a) = ϖ * T a)
    (hϖ : ϖ ∈ nonZeroDivisors S) (h_one : ∀ a : R, ϖ ∣ T a → π ∣ a) (h_pow : ϖ ^ n ∣ T x) :
    π ^ n ∣ x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    -- `x = π * b`, and `ϖ` cancels in `ϖ ^ (n + 1) ∣ T x = ϖ * T b`
    obtain ⟨b, rfl⟩ : π ∣ x := h_one x ((dvd_pow_self ϖ n.succ_ne_zero).trans h_pow)
    rw [hT, pow_succ', dvd_cancel_left_mem_nonZeroDivisors hϖ] at h_pow
    simpa [pow_succ'] using mul_dvd_mul_left π (ih h_pow)

/-- The operator `(x_j) ↦ (x_j - π x_{j+1})` on sequences in an `R`-module `N`. -/
def shiftDiff (π : R) (x : ℕ → N) (j : ℕ) : N := x j - π • x (j + 1)

/-- Applying the shift difference operator yields `u j - π • u (j + 1)`. -/
lemma shiftDiff_apply (π : R) (u : ℕ → N) (j : ℕ) : shiftDiff N π u j = u j - π • u (j + 1) := rfl

/-- Let R be a commutative ring with elements x and y. Write `shiftDiff R π` for the operator
(a_j) ↦ (a_j − π a_{j+1}) on sequences in R. If it is surjective for π = x and for π = y, then R
is precomplete for the ideal (x, y): every (x, y)-adic Cauchy sequence has a limit. -/
lemma isPrecomplete_of_shiftDiff_surjective (hx : (shiftDiff R x).Surjective)
    (hy : (shiftDiff R y).Surjective) : IsPrecomplete (span {x, y}) R := by
  -- For a Cauchy sequence `f`, write `f (2n) - f (2n+2) = u n * x ^ n + v n * y ^ n` and solve
  -- `shiftDiff x U = u`, `shiftDiff y V = v`. Then `f (2n) - U n * x ^ n - V n * y ^ n` does not
  -- depend on `n`, and this constant is the limit.
  refine ⟨fun f hf ↦ ?_⟩
  simp only [SModEq.sub_mem, smul_eq_mul, mul_top] at hf ⊢
  -- `(x, y) ^ (n + n)` is contained in `(x ^ n, y ^ n)`
  have h_step (n : ℕ) : ∃ u v : R, u * x ^ n + v * y ^ n = f (n + n) - f (n + n + 2) := by
    have h_mem : f (n + n) - f (n + n + 2) ∈ (span {x} ⊔ span {y}) ^ (n + n) := by
      simp [← span_insert, hf]
    simpa [span_singleton_pow, ← span_insert, mem_span_pair] using sup_pow_add_le_pow_sup_pow h_mem
  choose u v huv using h_step
  obtain ⟨U, hU⟩ : ∃ U : ℕ → R, shiftDiff R x U = u := hx u
  obtain ⟨V, hV⟩ : ∃ V : ℕ → R, shiftDiff R y V = v := hy v
  have h_const (n : ℕ) : f 0 - U 0 - V 0 = f (n + n) - U n * x ^ n - V n * y ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      -- the sums telescope: `u n * x ^ n = U n * x ^ n - U (n + 1) * x ^ (n + 1)`, and likewise
      -- for `y`
      have hu : u n = U n - x * U (n + 1) := by simp [← hU, shiftDiff_apply]
      have hv : v n = V n - y * V (n + 1) := by simp [← hV, shiftDiff_apply]
      grind
  refine ⟨f 0 - U 0 - V 0, fun n ↦ ?_⟩
  rw [show f n - (f 0 - U 0 - V 0) = f n - f (n + n) + U n * x ^ n + V n * y ^ n by grind]
  have h_mem {a b : R} (ha : a ∈ ({x, y} : Set R)) : b * a ^ n ∈ span {x, y} ^ n :=
    mul_mem_left _ _ (pow_mem_pow (subset_span ha) n)
  exact add_mem (add_mem (hf (by simp)) (h_mem (by simp))) (h_mem (by simp))

end New

namespace New

section RingActions

open Ideal MulSemiringAction AdicCompletion IsLocalization Algebra algebraMap

variable (M : Type*) {R : Type*} {S : Type*} [Monoid M] [CommRing R] [MulSemiringAction M R]
  [CommRing S] {I : Ideal R} {J : Ideal S} (f : R →+* S) {π : R}

variable {A : Type*} {B : Type*} [CommRing A] [CommRing B] [Algebra A R]
  (i : R →+* B) (f : M → B →+* B) (m : M)

/-! ### Actions of a monoid by ring endomorphisms -/

@[simp]
lemma smul_natCast' (n : ℕ) : m • (n : R) = n := smul_algebraMap m n

variable {M} [SMul M A]

namespace Adic

variable (x : PrincipalCompletion R π)

/-! ### The completion at a principal ideal -/

attribute [local simp] New.Adic.pow_dvd_iff_evalₐ_eq_zero

variable {x} {X : Type*} [AddCommGroup X] [Module R X]

/-- For elements `π` and `y` of a commutative ring `R`, the image of `y` in the `π`-adic completion
`PrincipalCompletion R π` is divisible by the image of `π ^ n` if and only if `π ^ n ∣ y` in
`R`. -/
lemma pow_dvd_iff {n : ℕ} {y : R} :
    (π : PrincipalCompletion R π) ^ n ∣ (y : PrincipalCompletion R π) ↔ π ^ n ∣ y := by
  simp [Quotient.eq_zero_iff_mem, span_singleton_pow, mem_span_singleton]

/-- An element `x` of the `π`-adic completion of `R` that is divisible by every power
`π ^ n` is zero. -/
lemma eq_zero_of_forall_pow_dvd (h_dvd : ∀ n : ℕ, (π : AdicCompletion (span {π}) R) ^ n ∣ x) :
    x = 0 :=
  ext_evalₐ fun n ↦ by simpa using (pow_dvd_iff_evalₐ_eq_zero x n).1 (h_dvd n)

end Adic

end RingActions

/-!
## Extension by adic continuity and topological bases over a (p, z)-adic ring

The basis of `New.Lift.exists_adicBasis` lifts a basis of `M / I M`. By
`New.comap_span_pow_smul_le`, used twice, a combination that lies in `(p ^ n, z ^ n) M` has its
coefficients in `(p ^ n, z ^ n)`. This gives continuity.
-/

section AdicExtension

open Quot Ideal Submodule Finsupp AdicCompletion SModEq Function Module

variable {S F M : Type*} [CommRing S] [AddCommGroup F] [Module S F] [AddCommGroup M] [Module S M]
  {C : Type*} [AddCommGroup C] [Module S C] (I : Ideal S) [IsAdicComplete I C] (β : F →ₗ[S] M)
instance instIsPrecompleteOfFinite_lib [IsPrecomplete I S] [Module.Finite S M] : IsPrecomplete I M := IsPrecomplete.of_finite I M

/-- Let C be I-adically complete, β: F → M have I-adically dense image, and g: F → C satisfy
g(f) ∈ I^n C whenever β(f) ∈ I^{2n} M. Then g = G ∘ β for some S-linear G: M → C. -/
lemma exists_adic_extension (I : Ideal S) [IsAdicComplete I C] (β : F →ₗ[S] M)
    (g : F →ₗ[S] C) (h_dense : Surjective (mkQ (I • ⊤) ∘ₗ β))
    (h_cont : ∀ n : ℕ, Submodule.comap β (I ^ (n + n) • ⊤) ≤ Submodule.comap g (I ^ n • ⊤)) :
    ∃ G : M →ₗ[S] C, ∀ f : F, G (β f) = g f := by
  -- Pass to completions: `β` becomes onto, its kernel is killed by the completed `g`, and the
  -- completion of `C` is `C`.
  have hsurj : Surjective (AdicCompletion.map I β) := map_surjective_of_mkQ_comp_surjective h_dense
  have hker : LinearMap.ker (AdicCompletion.map I β) ≤ LinearMap.ker (AdicCompletion.map I g) := by
    refine (mk_surjective I F).forall.2 fun a ha ↦ ext fun n ↦ ?_
    have hβ : β (a (n + n)) ∈ I ^ (n + n) • (⊤ : Submodule S M) :=
      (Submodule.Quotient.mk_eq_zero _).1 (congrArg (·.val (n + n)) ha)
    exact calc
      g (a n) ≡ g (a (n + n)) [SMOD I ^ n • ⊤] := (a.map I g).property le_add_self
      _ ≡ 0 [SMOD I ^ n • ⊤] := zero.2 (mem_comap.1 (h_cont n hβ))
  -- `e` identifies the completion of `M` with a quotient of that of `F`; `G` is the induced map.
  let e : (AdicCompletion I F ⧸ LinearMap.ker (AdicCompletion.map I β)) ≃ₗ[AdicCompletion I S]
      AdicCompletion I M := LinearMap.quotKerEquivOfSurjective _ hsurj
  let G : AdicCompletion I M →ₗ[AdicCompletion I S] AdicCompletion I C :=
    liftQ _ (AdicCompletion.map I g) hker ∘ₗ e.symm.toLinearMap
  exact ⟨(ofLinearEquiv I C).symm.toLinearMap ∘ₗ G.restrictScalars S ∘ₗ of I M, fun f ↦ by
    simp [G, e, ← map_of, LinearEquiv.symm_apply_eq]⟩

/-- An element lies in `(a, b) M` if and only if it has the form `a • u + b • v`. -/
lemma mem_span_pair_smul_top {a b : S} {x : M} :
    x ∈ (Ideal.span {a, b} : Ideal S) • (⊤ : Submodule S M) ↔ ∃ u v : M, a • u + b • v = x := by
  simp [mem_singleton_set_smul, Ideal.span_insert, sup_smul, span_smul_eq, mem_sup]

/-- Let `β : F → M` be linear. Suppose that `β x ∈ (a, t) M` implies `x ∈ (a, t) F`, and that
`t • y ∈ a M` implies `y ∈ a M` or `t = 0`. Then `β x ∈ (t ^ n, a) M` implies
`x ∈ (t ^ n, a) F`. -/
lemma comap_span_pow_smul_le (β : F →ₗ[S] M) {a : S} (t : S)
    (h_one : Submodule.comap β (Ideal.span {a, t} • ⊤) ≤ Ideal.span {a, t} • ⊤)
    (h_div : ∀ y w : M, a • w = t • y → t = 0 ∨ ∃ c : M, a • c = y) (n : ℕ) :
    Submodule.comap β (Ideal.span {t ^ n, a} • ⊤) ≤ Ideal.span {t ^ n, a} • ⊤ := by
  simp only [IsConcreteLE.le_iff, Submodule.mem_comap, mem_span_pair_smul_top] at h_one ⊢
  induction n with
  | zero => exact fun x _ ↦ ⟨x, 0, by simp⟩
  | succ n ih =>
    rintro x ⟨v, u, hx⟩
    -- From `β x = t ^ (n + 1) • v + a • u` the case of the first power gives `x = a • u' + t • c`.
    obtain ⟨u', c, rfl⟩ :=
      h_one (x := x) ⟨u, t ^ n • v, by simp [← hx, add_comm, pow_succ', mul_smul]⟩
    have hrel : a • (u - β u') = t • (β c - t ^ n • v) := by
      grind [smul_sub, map_smul, pow_succ', mul_smul]
    -- By `h_div`, either `t = 0`, and `x = a • u'`, or `β c - t ^ n • v` is a multiple of `a`.
    obtain rfl | ⟨w, hw⟩ := h_div _ _ hrel
    · exact ⟨0, u', by simp⟩
    -- Now `β c = t ^ n • v + a • w`, so `c = t ^ n • m + a • m'` by induction.
    obtain ⟨m, m', rfl⟩ := ih (x := c) ⟨v, w, by simp [hw]⟩
    exact ⟨m, u' + t • m', by module⟩

/-- Suppose that `z • a ∈ p M` implies `a ∈ p M`, and that `p` is zero or acts injectively on `M`.
If `p • y ∈ z ^ n M`, then `p = 0` or `y ∈ z ^ n M`. -/
lemma eq_zero_or_exists_pow_smul_eq {p z : S}
    (hz : ∀ a b : M, z • a = p • b → ∃ c : M, a = p • c)
    (hp : ∀ a : M, p • a = 0 → p = 0 ∨ a = 0) (n : ℕ) (y w : M) (h_eq : z ^ n • w = p • y) :
    p = 0 ∨ ∃ c : M, z ^ n • c = y := by
  induction n generalizing y w with
  | zero => simp
  | succ n ih =>
    -- `z • z ^ n • w = p • y` gives `z ^ n • w = p • c`, then `p • (y - z • c) = 0`;
    -- now use `hp`, and `ih` for `c`.
    rw [pow_succ', mul_smul] at h_eq
    obtain ⟨c, hc⟩ : ∃ c : M, z ^ n • w = p • c := hz _ _ h_eq
    have h_zero : p • (y - z • c) = 0 := by rw [smul_sub, ← h_eq, hc, smul_comm, sub_self]
    obtain h | h := hp _ h_zero
    · exact .inl h
    exact (ih c w hc).imp_right fun ⟨c', hc'⟩ ↦ ⟨c', by grind [sub_eq_zero, pow_succ', mul_smul]⟩

/-- A topological basis of `M` over `S` for the `I`-adic topology: vectors `b i` whose finite
combinations are dense, with linear forms `coord i` on `M` that read off the coefficients of a
finite combination. -/
structure Lift.AdicBasis.{u} (M : Type u) [AddCommGroup M] [Module S M] where
  /-- The index set of the basis. -/
  (Index : Type u)
  /-- The basis vectors in `M`. -/
  (b : Index → M)
  /-- The coordinate forms. -/
  (coord : Index → M →ₗ[S] S)
  /-- Finite combinations of the vectors `b i` are dense for the `I`-adic topology. -/
  dense : Surjective (mkQ (I • ⊤) ∘ₗ linearCombination S b)
  /-- The `i`-th coordinate form reads off the `i`-th coefficient of a finite combination. -/
  dual (i : Index) (f : Index →₀ S) : coord i (linearCombination S b f) = f i

/-- Let `S` be `I`-adically complete for a maximal ideal `I = (p, z)`. Suppose that `z` is regular
on `M / p M` and that `p` is zero or regular on `M`. Then every set `t ⊆ M` whose elements have
linearly independent images in the `S / I`-vector space `M / I M` lies in the range of an `I`-adic
basis `c` of `M`. Such a basis is a family `c.b` whose finite `S`-combinations are `I`-adically
dense in `M`, with linear forms `c.coord i` on `M` that read off the coefficients of any finite
combination. -/
lemma Lift.exists_adicBasis {I : Ideal S} {p z : S} (hI : I = Ideal.span {p, z}) [I.IsMaximal]
    [IsAdicComplete I S] (hz : ∀ a b : M, z • a = p • b → ∃ c : M, a = p • c) (t : Set M)
    (ht : LinearIndepOn (S ⧸ I) (I • ⊤ : Submodule S M).mkQ t)
    (hp : ∀ a : M, p • a = 0 → p = 0 ∨ a = 0) :
    ∃ c : AdicBasis I M, t ⊆ Set.range c.b := by
  -- Extend `t` to a set `s` that lifts a basis of `M / I M`. Finite combinations of `s` map onto
  -- `M / I M`, and a combination in `I ^ (n + n) M` has coefficients in `I ^ n`, so the coordinates
  -- extend.
  let : Field (S ⧸ I) := Quotient.field I
  obtain ⟨s, -, hts, h_span, h_indep⟩ := exists_linearIndepOn_extension ht le_top
  let β : (s →₀ S) →ₗ[S] M := linearCombination S (↑)
  have dense : Surjective (mkQ (I • ⊤) ∘ₗ β) := ind fun y ↦ by
    -- A span over `S ⧸ I` is the span over `S`, as `S → S ⧸ I` is onto.
    have h_mem : mkQ (I • ⊤) y ∈ span S ((I • ⊤ : Submodule S M).mkQ '' s) :=
      (restrictScalars_span S _ mk_surjective _).le
        (h_span (Set.mem_image_of_mem _ (Set.mem_univ y)))
    simpa [mem_span_iff_linearCombination] using! h_mem
  -- Coefficients of a combination in `(p, z) M`, then `(z ^ n, p) M`, then `(p ^ n, z ^ n) M`.
  have coef₁ : comap β (span {p, z} • ⊤) ≤ span {p, z} • ⊤ := by
    -- This is the linear independence of `s` modulo `I M`.
    rw [← hI]
    intro x hx
    have h_sum : ∑ i ∈ x.support, mkQ (I • ⊤ : Submodule S M) (x i • (i : M)) = 0 :=
      (map_sum (mkQ _) _ _).symm.trans (zero.2 hx)
    have h_coef : ∀ i : s, Ideal.Quotient.mk I (x i) = 0 :=
      linearIndependent_iff''.1 h_indep _ (x ·) (by simp_all) h_sum
    simpa [← submodule_top, ← submodule_smul, Quotient.eq_zero_iff_mem] using h_coef
  have coef₂ (n : ℕ) : comap β (span {z ^ n, p} • ⊤) ≤ span {z ^ n, p} • ⊤ :=
    comap_span_pow_smul_le β z coef₁ (by grind) n
  -- The hypothesis of `comap_span_pow_smul_le` for the pair `z ^ n`, `p`, from `hp` and `hz`.
  have regular (n : ℕ) : ∀ y w : M, z ^ n • w = p • y → p = 0 ∨ ∃ c : M, z ^ n • c = y :=
    eq_zero_or_exists_pow_smul_eq hz hp n
  have coef₃ (n : ℕ) : comap β (span {p ^ n, z ^ n} • ⊤) ≤ span {p ^ n, z ^ n} • ⊤ :=
    comap_span_pow_smul_le β p (coef₂ n) (regular n) n
  have cont (i : s) (n : ℕ) :
      comap β (I ^ (n + n) • ⊤) ≤ Submodule.comap (lapply i) (I ^ n • (⊤ : Submodule S S)) := by
    intro f hf
    have le₁ : I ^ (n + n) ≤ span {p ^ n, z ^ n} := by
      simp [hI, ← span_singleton_pow, sup_pow_add_le_pow_sup_pow, Ideal.span_insert]
    have le₂ : span {p ^ n, z ^ n} ≤ I ^ n := by
      simp [hI, ← span_singleton_pow, pow_right_mono, Ideal.span_insert]
    have hf_coef : f ∈ I ^ n • (⊤ : Submodule S (s →₀ S)) :=
      smul_mono_left le₂ (coef₃ n (smul_mono_left le₁ hf))
    exact smul_top_le_comap_smul_top _ _ hf_coef
  choose coord h_coord using fun i : s ↦ exists_adic_extension I β (lapply i) dense (cont i)
  exact ⟨⟨s, (↑), coord, dense, h_coord⟩, by simpa⟩

end AdicExtension

end New

/-! ## Finite freeness from a bound on the rank -/

/-- Let `S` be complete for the maximal ideal `I = (p, z)`, and let `M` be an `I`-adically separated
`S`-module of finite rank. Suppose that `p` is zero or acts injectively on `M` (`hp`), and that `z`
acts injectively on `M / p M` (`hz`). Then `M` is free and finitely generated. -/
lemma New.free_finite_of_rank_le {S M : Type} [CommRing S] [Nontrivial S] [AddCommGroup M]
    [Module S M] {I : Ideal S} {p z : S} (hI : I = Ideal.span {p, z}) [I.IsMaximal]
    [IsAdicComplete I S] (h_sep : IsHausdorff I M)
    (hz : ∀ x y : M, z • x = p • y → ∃ w : M, x = p • w) (d : ℕ) (h_rank : Module.rank S M ≤ d)
    (hp : ∀ x : M, p • x = 0 → p = 0 ∨ x = 0) :
    Module.Free S M ∧ Module.Finite S M := by
  -- `M` has a topological basis `c.b` with coordinate forms dual to it (`c.dual`). It is linearly
  -- independent, so finite by the bound on the rank; it spans `M` modulo `I` (`c.dense`), so it
  -- spans `M` (`S` is complete and `M` is separated).
  obtain ⟨c : Lift.AdicBasis I M, -⟩ := Lift.exists_adicBasis hI hz ∅ (by simp) hp
  have h_indep : LinearIndependent S c.b :=
    linearIndependent_iff.2 fun f hf ↦ f.ext fun i ↦ by simp [← c.dual i f, hf]
  have : Finite c.Index :=
    Cardinal.mk_lt_aleph0_iff.1 ((h_indep.cardinal_le_rank.trans h_rank).trans_lt (by simp))
  let e : (c.Index →₀ S) ≃ₗ[S] M :=
    .ofBijective _ ⟨h_indep, surjective_of_mkQ_comp_surjective c.dense⟩
  exact ⟨.of_equiv e, .equiv e⟩

/-!
## The subgroup nX of multiples and the p-adic filtration

`New.Period.nsmulRange n X` is the subgroup `n X` of an abelian group `X`.
-/

namespace New.Period

open Ideal Submodule

/-- The subgroup nX of an abelian group X, for a natural number n. -/
abbrev nsmulRange (n : ℕ) (X : Type*) [AddCommGroup X] : AddSubgroup X :=
  (nsmulAddMonoidHom (α := X) n).range

variable {X Y S : Type*} [AddCommGroup X] [AddCommGroup Y] [CommSemiring S] [Module S X]
  [Module S Y] {p : ℕ}

/-- A linear map carries the subgroup `n X` of multiples into `n Y`. -/
lemma nsmulRange.map_mem (f : X →ₗ[S] Y) {n : ℕ} {x : X} :
    x ∈ nsmulRange n X → f x ∈ nsmulRange n Y := by
  rintro ⟨a, rfl⟩
  exact ⟨f a, (map_nsmul f n a).symm⟩

/-- For a module X over a commutative semiring S and natural numbers p and k, the submodule
(p)^k · X is the subgroup p^k X of multiples. -/
lemma nsmulRange.mem_span_pow_smul_top_iff {k : ℕ} {x : X} :
    x ∈ Ideal.span {(p : S)} ^ k • (⊤ : Submodule S X) ↔ x ∈ nsmulRange (p ^ k) X := by
  simp [span_singleton_pow, span_smul_eq, mem_singleton_set_smul, ← Nat.cast_smul_eq_nsmul S,
    eq_comm]

end New.Period

/-!
## Approximation and membership through the coordinates of a basis

* `New.Lift.AdicBasis.mem_of_coord`, `New.Lift.AdicBasis.eq_zero_of_coord`: a submodule
  containing `I ^ n A` contains `y` if it contains every `c.coord i y • c.b i`. If `A` is
  `I`-adically separated, an element with all coordinates zero is zero.
-/

namespace New.Lift.AdicBasis

open Finsupp Submodule AdicCompletion

variable {S A : Type*} [CommRing S] [AddCommGroup A] [Module S A] {I : Ideal S} (c : AdicBasis I A)

/-- For a topological basis `c` of `A` (vectors `c.b i` with coordinate forms `c.coord i`): if
`y - ∑ f_j • c.b j` lies in `I ^ n A` for a finitely supported `f`, then `c.coord i y - f i` lies
in `I ^ n` for every `i`. -/
lemma coord_sub_mem_pow {n : ℕ} {y : A} {f : c.Index →₀ S}
    (h : y - linearCombination S c.b f ∈ I ^ n • (⊤ : Submodule S A)) (i : c.Index) :
    c.coord i y - f i ∈ I ^ n := by
  simpa [dual] using smul_top_le_comap_smul_top _ (c.coord i) h

/-- For a topological basis `c` of `A`, every `y` in `A`, every `n`, and every large enough finite
set `F` of indices, `y - ∑_{i ∈ F} c.coord i y • c.b i` lies in `I ^ n A`. -/
lemma eventually_sub_sum_mem (y : A) (n : ℕ) :
    ∀ᶠ F : Finset c.Index in Filter.atTop,
      y - ∑ i ∈ F, c.coord i y • c.b i ∈ I ^ n • (⊤ : Submodule S A) := by
  -- Finite combinations of the `c.b i` span `A / I A`, so they are dense in the `I`-adic topology.
  obtain ⟨a, ha⟩ : ∃ a : AdicCauchySequence I (c.Index →₀ S),
      AdicCompletion.map I (linearCombination S c.b) (AdicCompletion.mk I _ a) = of I A y :=
    (map_surjective_of_mkQ_comp_surjective c.dense).comp (mk_surjective I _) (of I A y)
  -- the `n`-th term `a n` of such a sequence approximates `y`
  have hf : y - linearCombination S c.b (a n) ∈ I ^ n • (⊤ : Submodule S A) :=
    (Submodule.Quotient.eq _).1 (congrArg (fun z : AdicCompletion I A ↦ z.val n) ha).symm
  set f : c.Index →₀ S := a n
  -- every `F` that contains the support of the approximation `f` will do
  refine Filter.mem_atTop_sets.2 ⟨f.support, fun F hF ↦ (sub_mem_iff_right _ hf).1 ?_⟩
  -- the two approximations differ by `∑ (c.coord i y - f i) • c.b i`, with coefficients in `I ^ n`
  have h_diff : (y - linearCombination S c.b f) - (y - ∑ i ∈ F, c.coord i y • c.b i) =
      ∑ i ∈ F, (c.coord i y - f i) • c.b i := by
    simp [linearCombination_apply_of_mem_supported _ hF, sub_smul]
  rw [h_diff]
  exact sum_mem fun i _ ↦ smul_mem_smul (c.coord_sub_mem_pow hf i) mem_top

/-- For a topological basis `c` of `A`, a submodule `P ⊇ I ^ n A` contains `y` if it contains every
`c.coord i y • c.b i`. -/
lemma mem_of_coord {P : Submodule S A} {n : ℕ} {y : A} (hP : I ^ n • ⊤ ≤ P)
    (h : ∀ i : c.Index, c.coord i y • c.b i ∈ P) :
    y ∈ P := by
  -- `y` differs from a finite sum of the `c.coord i y • c.b i` by an element of `I ^ n • ⊤ ≤ P`
  obtain ⟨F, hF⟩ := (c.eventually_sub_sum_mem y n).exists
  exact (sub_mem_iff_left P (sum_mem fun i _ ↦ h i)).1 (hP hF)

/-- If `A` is `I`-adically separated, an element whose coordinates in a topological basis `c` are
all zero is zero. -/
lemma eq_zero_of_coord [H : IsHausdorff I A] {y : A} (h : ∀ i : c.Index, c.coord i y = 0) :
    y = 0 :=
  H.haus y fun n ↦ SModEq.zero.2 (c.mem_of_coord le_rfl fun i ↦ by simp [h])

end New.Lift.AdicBasis

/-!
## Successive approximation in complete modules

* Two instances: `New.shiftDiff π` is injective on a `π`-adically separated module and surjective on
  a `π`-adically complete one.
* `New.exists_eq_pow_mul_of_not_forall_dvd`: an element that is not divisible by all powers of `π`
  is `π ^ n * c` with `c` not divisible by `π`.
-/

namespace New

open IsHausdorff Submodule

variable {R R' N M : Type*} [CommRing R] [CommRing R'] [AddCommGroup N] [Module R N]
  [AddCommGroup M] [Module R' M] {π : R} {π' : R'}

/-- On a `π`-adically separated module, `(x_j) ↦ (x_j - π • x_{j+1})` is injective. -/
instance instFactInjectiveForallNatShiftDiffOfIsHausdorffSpanSingletonSet [IsHausdorff (Ideal.span {π}) N] : Fact (shiftDiff N π).Injective := by
  -- Iterating `step` puts `x m - y m` in `π ^ k N` for every `k`, and `N` is Hausdorff.
  refine ⟨fun x y h ↦ IsHausdorff.funext (.span {π}) fun k m ↦ (Submodule.Quotient.eq _).mpr ?_⟩
  have step (j : ℕ) : x j - y j = π • (x (j + 1) - y (j + 1)) := by
    simpa [shiftDiff, smul_sub, sub_eq_sub_iff_sub_eq_sub] using congrFun h j
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [step m, pow_succ', mul_smul]
    exact smul_mem_smul (mem_span_singleton_self π) (ih (m + 1))

/-- On a `π`-adically complete module, `(x_j) ↦ (x_j - π • x_{j+1})` is surjective. -/
instance instFactSurjectiveForallNatShiftDiffOfIsAdicCompleteSpanSingletonSet [IsAdicComplete (Ideal.span {π}) N] : Fact (shiftDiff N π).Surjective := by
  have h_complete : TauCeti.IsDerivedComplete (Ideal.span {π}) N :=
    TauCeti.IsDerivedComplete.of_isAdicComplete
  have h_shift : shiftDiff N π = ⇑(TauCeti.telescope N π) := by
    funext x j
    rw [shiftDiff_apply, TauCeti.telescope_apply]
  rw [h_shift]
  exact ⟨(h_complete.bijective (mem_span_singleton_self π)).surjective⟩

/-- Successive approximation: let `New.shiftDiff`, the operator `(x_j) ↦ (x_j - π • x_{j+1})` on
sequences, be surjective for `π` on `N` and injective for `π'` on `M`. Let `f : N → M` be additive
with `f (π • n) = π' • f n`. If every `g x` has the form `f n + π' • g y`, then every `g x` lies in
the range of `f`. -/
lemma mem_range_of_approx [s : Fact (shiftDiff N π).Surjective]
    [i : Fact (shiftDiff M π').Injective] (f : N →+ M) (hf : ∀ n : N, f (π • n) = π' • f n)
    {X : Type*} (g : X → M) (h : ∀ x : X, ∃ (n : N) (y : X), g x = f n + π' • g y) (x : X) :
    ∃ n : N, f n = g x := by
  -- Iterating `h` along `x, y x, y (y x), …` gives terms `n (y^[j] x)`; surjectivity of
  -- `shiftDiff N π` sums them to a sequence `u`, and injectivity of `shiftDiff M π'` identifies
  -- `f (u j)` with `g (y^[j] x)`.
  choose n y hstep using h
  obtain ⟨u, hu⟩ : ∃ u : ℕ → N, shiftDiff N π u = fun j ↦ n (y^[j] x) := s.out _
  have key : shiftDiff M π' (f ∘ u) = shiftDiff M π' fun j ↦ g (y^[j] x) := by
    ext j
    calc
      shiftDiff M π' (f ∘ u) j = f (u j - π • u (j + 1)) := by simp [shiftDiff, hf]
      _ = f (n (y^[j] x)) := congrArg f (congrFun hu j)
      _ = g (y^[j] x) - π' • g (y^[j + 1] x) := by
        simp [Function.iterate_succ_apply', hstep (y^[j] x)]
  exact ⟨u 0, by simpa using congrFun (i.out key) 0⟩

/-- An element that is not divisible by every power of `π` is `π ^ n * c` for some `n` and some
`c` not divisible by `π`. -/
lemma exists_eq_pow_mul_of_not_forall_dvd (π x : R) (h : ¬∀ n : ℕ, π ^ n ∣ x) :
    ∃ (n : ℕ) (c : R), x = π ^ n * c ∧ ¬π ∣ c :=
  have h_fin : FiniteMultiplicity π x := FiniteMultiplicity.not_iff_forall.not_right.mpr h
  ⟨multiplicity π x, h_fin.exists_eq_pow_mul_and_not_dvd⟩

end New

end
