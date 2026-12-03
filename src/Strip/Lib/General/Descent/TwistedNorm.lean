module

public import Strip.Lib.Adelic.Unitary.Defs

/-! # `Galois.Discharge.Lib.GaloisRep.BaseChange.Defs`: `Strip` part

The `Strip`-layer declarations of `Galois.Discharge.Lib.GaloisRep.BaseChange.Defs`, split out of it in the layered
refactor (stage 3). See `Galois.Discharge.Lib.GaloisRep.BaseChange.Defs` for the overview. -/

@[expose] public section

namespace New

/-! ## Twisted norms, tame actions and profinite rings -/

section TwistedNorm

variable {G R n M Γ : Type*} [Group G] [Monoid M] [Monoid Γ] [CommRing R] [Fintype n]
  [DecidableEq n] (τ : M →* M) (σ : R →+* R) (p : ℕ) [StarRing R]

/-- The twisted norm `δ · τ(δ) ⋯ τ^{p−1}(δ)` of `δ` in a monoid `M`: the product, in order, of the
first `p` iterates `τ^[i] δ`. Here `τ : M → M` is any map. -/
@[local simp]
def twistedNorm (τ : M → M) (p : ℕ) (δ : M) : M := ((List.range p).map fun i ↦ τ^[i] δ).prod

/-- The ring endomorphism `σ` acts tamely at level `m`: (a) `σ m = m`; (b) some `e` has trace
`∑ i < p, (σ ^ i) e` congruent to `1` modulo `m`; (c) `σ ^ p = 1`; (d) `0 < p`; (e) for `0 < i < p`,
every prime ideal `P` modulo which `σ ^ i` is the identity contains `m`, so there is no inertia at
the primes that do not contain `m`. -/
def IsTameAtLevel (m : R) : Prop :=
  σ m = m ∧
  (∃ e : R, m ∣ ∑ i ∈ Finset.range p, (σ ^ i) e - 1) ∧
  σ ^ p = 1 ∧ 0 < p ∧
  ∀ i ∈ Set.Ioo 0 p, ∀ (P : Ideal R) [Ideal.IsPrime P], (∀ x : R, (σ ^ i) x - x ∈ P) → m ∈ P

/-- A form of profiniteness that allows passing to the limit. Every sequence `x` has exactly one `L`
such that, for each natural number `M ≠ 0`, `M` divides `x N - L` for all `N` in a set of the
hyperfilter (a fixed ultrafilter on `ℕ` that contains the cofinite sets). For the topology given by
the ideals `(M)`, existence of `L` is a form of compactness and uniqueness says that only `0` is
divisible by every `M ≠ 0`. -/
def IsProfiniteRing (R : Type*) [Ring R] : Prop :=
  ∀ x : ℕ → R, ∃! L : R, ∀ M ≠ (0 : ℕ), ∀ᶠ N : ℕ in Filter.hyperfilter ℕ, Nat.cast M ∣ x N - L

/-- A monoid homomorphism `e` that intertwines `τ` on `Γ` with `σ` on `M` (`e (τ δ) = σ (e δ)`)
carries twisted norms for `τ` to twisted norms for `σ`. -/
lemma map_twistedNorm {σ : M → M} {τ : Γ → Γ} (e : Γ →* M)
    (h_comm : ∀ δ : Γ, e (τ δ) = σ (e δ)) (p : ℕ) :
    ∀ δ : Γ, e (twistedNorm τ p δ) = twistedNorm σ p (e δ) := by
  intro δ
  -- `e` intertwines every iterate of the two maps, hence each factor of the product.
  have h_iterate (i : ℕ) : e (τ^[i] δ) = σ^[i] (e δ) := Function.Semiconj.iterate_right h_comm i δ
  simp only [twistedNorm, map_list_prod, List.map_map, Function.comp_def, h_iterate]

/-- Splitting off the first factor of the twisted norm, for the monoid endomorphism `τ`. -/
lemma twistedNorm_succ' (δ : M) : twistedNorm τ (p + 1) δ = δ * τ (twistedNorm τ p δ) := by
  -- The factors after `δ` form the twisted norm of `τ δ`, which is `τ` of the twisted norm of `δ`.
  have h_tail : twistedNorm τ (p + 1) δ = δ * twistedNorm τ p (τ δ) := by
    simp [twistedNorm, List.range_succ_eq_map, Function.comp_def, Function.iterate_succ_apply]
  rw [h_tail, map_twistedNorm τ (fun x : M ↦ rfl) p δ]

end TwistedNorm

section TwistedNormEval

open Matrix Polynomial GeneralLinearGroup Finset

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- The `i`-th power of `Polynomial.mapRingHom f` maps the coefficients by `f ^ i`. -/
theorem _root_.Polynomial.mapRingHom_pow_apply {R : Type*} [Semiring R] (f : R →+* R) (i : ℕ)
    (p : R[X]) : (mapRingHom f ^ i) p = p.map (f ^ i) :=
  let F : (R →+* R) →* R[X] →+* R[X] :=
    ⟨⟨mapRingHom, mapRingHom_id⟩, fun f g ↦ (mapRingHom_comp f g).symm⟩
  DFunLike.congr_fun (map_pow F f i).symm p

/-- The twisted norm `z · σ(z) ⋯ σ^(p-1)(z)` of a polynomial `z`, with `σ` acting on coefficients,
is the product of the polynomials `z.map (σ ^ i)` for `i < p`. -/
lemma twistedNorm_map_eq_prod {σ : R →+* R} (p : ℕ) (z : R[X]) :
    twistedNorm (Polynomial.map σ) p z = ∏ i ∈ range p, z.map (σ ^ i) := by
  rw [twistedNorm, ← List.prod_toFinset _ List.nodup_range, List.toFinset_range]
  exact Finset.prod_congr rfl fun i _ ↦ Polynomial.mapRingHom_pow_apply σ i z

/-- Let `δ = diagGL d` be the invertible diagonal matrix with unit entries `d i`. Its twisted norm
`δ · σ(δ) ⋯ σ^(p-1)(δ)`, with `σ` acting on entries, is diagonal with entries
`∏ l ∈ range p, (σ ^ l) (d i)`. -/
@[simp]
lemma twistedNorm_diagGL {σ : R →+* R} (d : n → Rˣ) (p : ℕ) :
    ((twistedNorm (GeneralLinearGroup.map σ) p (diagGL d) : GL n R) : Matrix n n R) =
      diagonal fun i : n ↦ ∏ l ∈ range p, (σ ^ l) (d i : R) := by
  induction p with
  | zero => simp [twistedNorm]
  | succ p ih =>
    have h_prod (a : R) : ∏ l ∈ range (p + 1), (σ ^ l) a = a * σ (∏ l ∈ range p, (σ ^ l) a) := by
      simp [prod_range_succ', Function.iterate_succ_apply', mul_comm]
    rw [twistedNorm_succ', Units.val_mul, GeneralLinearGroup.val_map_apply, ih, coe_diagGL,
      diagonal_map (map_zero σ), diagonal_mul_diagonal]
    simp only [h_prod]

end TwistedNormEval

end New
