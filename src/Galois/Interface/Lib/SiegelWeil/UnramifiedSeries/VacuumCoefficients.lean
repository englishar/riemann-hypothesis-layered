module

public import Strip.Lib.Weil.DualPair.Defs
import Strip.Lib.Adelic.AutomorphicForms.PAdicGauge
import Strip.Lib.ClassField.HeckeCharacter.SplitTameCharacters
public import Strip.Lib.SiegelWeil.UnramifiedSeries.VacuumCoefficients
public import Twist.Lib.Adelic.Unitary.ComponentsAndBlockSums
public import Galois.Interface.Lib.ClassField.HeckeCharacter.SplitTameCharacters

/-! # `Strip.Lib.SiegelWeil.UnramifiedSeries.VacuumCoefficients`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.SiegelWeil.UnramifiedSeries.VacuumCoefficients`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.SiegelWeil.UnramifiedSeries.VacuumCoefficients` for the overview. -/

@[expose] public section

noncomputable section

namespace New.SiegelWeil

open Matrix MeasureTheory Fintype Space Gf G WeilData NumberField Rows

variable {E n m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype m]
  {s : n → ℤˣ} {b : AutChar E} {A : Set (FinPlace E)} {y : G E s → ℂ}

/-! ### Vacuum coefficients and coset representatives -/

/-- The multiplier of a product of two finite points of which, at each place, one has component
`1` is the product of their multipliers. -/
lemma finMultiplier_mul_of_forall_atPlace_eq_one_or {g g' : Gf E n}
    (h_atPlace : ∀ w : FinPlace E, g.atPlace w = 1 ∨ g'.atPlace w = 1) :
    finMultiplier (g * g') = finMultiplier g * finMultiplier g' :=
  glMultiplier_mul_of_map_evalAt_eq_one h_atPlace

omit [WeilData E] in
/-- If `b` has weight `γ` at the infinite places and a tame part `ψ` (the characters of the residue
fields through which `b` acts on integral units) that is trivial at `A` and its conjugate, then
`b ∘ det` is trivial on the integral finite points supported there. -/
lemma _root_.New.AutChar.HasWeight.isUnramifiedOn {γ : InfinitePlace E → ℤ}
    {ψ : ∀ w : FinPlace E, MulChar (ResField w) ℂ} (hb : b.HasWeight γ ψ)
    (hψ : ∀ w ∈ A.conjClosure, ψ w = 1) : IsUnramifiedOn b n A :=
  fun _k hk ↦ hb.apply_det_eq_one_of_supportedOn hψ hk

section UnramifiedVacuum

variable (hb : IsUnramifiedOn b n A) (M : ℕ)
include hb

/-- Let `b ∘ det` be trivial on the integral finite points whose component is `1` outside `A` and
its conjugate (`IsUnramifiedOn`). Then for every `M : ℕ`, the coefficient of the vacuum `vacuumCoeff
M b k = (b(det k) · finMultiplier k ^ M)⁻¹` equals `1` at each such point `k`. -/
lemma vacuumCoeff_eq_one_of_mem {k : Gf E n}
    (hk : k ∈ stdLevel E n ⊓ supportedOn n A) : vacuumCoeff M b k = 1 := by
  simp [vacuumCoeff, hb _ hk, finMultiplier_eq_one_of_mem hk.1]

end UnramifiedVacuum

/-- The coefficient of the vacuum is multiplicative on two finite points of which, at each place,
one has component `1`. -/
lemma vacuumCoeff_mul_of_atPlace (M : ℕ) (b : AutChar E) {g g' : Gf E n}
    (h_atPlace : ∀ w : FinPlace E, g.atPlace w = 1 ∨ g'.atPlace w = 1) :
    vacuumCoeff M b (g * g') = vacuumCoeff M b g * vacuumCoeff M b g' := by
  have h_det : detFin 1 (g * g') = detFin 1 g * detFin 1 g' := by simp [← map_mul]
  rw [vacuumCoeff, vacuumCoeff, vacuumCoeff, h_det,
    finMultiplier_mul_of_forall_atPlace_eq_one_or h_atPlace,
    map_mul, Circle.coe_mul]
  ring

/-! ### Two sets of places with disjoint supports -/

section Union

variable {A₁ A₂ : Set (FinPlace E)}

omit [WeilData E] in
/-- If `A₂` is disjoint from `A₁` and its conjugate, the points supported on `A₁` and its conjugate
are trivial at `A₂`. -/
lemma supportedOn_le_trivialOn_right (h_disj : Disjoint A₁.conjClosure A₂) :
    supportedOn n A₁ ≤ trivialOn n A₂ :=
  Gf.supportedOn_le_trivialOn_of_disjoint h_disj.conjClosure_right

omit [WeilData E] in
/-- If `A₂` is disjoint from `A₁` and its conjugate, the points supported on `A₂` and its conjugate
are trivial at `A₁`. -/
lemma supportedOn_le_trivialOn_left (h_disj : Disjoint A₁.conjClosure A₂) :
    supportedOn n A₂ ≤ trivialOn n A₁ :=
  Gf.supportedOn_le_trivialOn_of_disjoint h_disj.conjClosure_right.symm

omit [WeilData E] in
/-- Let `A₂` be disjoint from `A₁` and its conjugate, and let `u₁`, `u₂` be supported on `A₁`, `A₂`
and their conjugates. Then `u₁ * u₂` represents the coset of `g` at `A₁ ∪ A₂` exactly when `u₁`
represents it at `A₁` and `u₂` represents it at `A₂`. -/
lemma mk_mul_eq_mk_iff (h_disj : Disjoint A₁.conjClosure A₂) {u₁ u₂ : Gf E n}
    (hu₁ : u₁ ∈ supportedOn n A₁) (hu₂ : u₂ ∈ supportedOn n A₂) (g : Gf E n) :
    ((u₁ * u₂ : Gf E n) : Gf E n ⧸ localLevel n (A₁ ∪ A₂)) = g ↔
      (u₁ : Gf E n ⧸ localLevel n A₁) = g ∧ (u₂ : Gf E n ⧸ localLevel n A₂) = g := by
  have h_left : ∀ w ∈ A₁, u₂.atPlace w = 1 :=
    mem_trivialOn.1 (supportedOn_le_trivialOn_left h_disj hu₂)
  have h_right : ∀ w ∈ A₂, u₁.atPlace w = 1 :=
    mem_trivialOn.1 (supportedOn_le_trivialOn_right h_disj hu₁)
  have h_at₁ : ∀ w ∈ A₁, ((u₁ * u₂)⁻¹ * g).atPlace w = (u₁⁻¹ * g).atPlace w :=
    fun w hw ↦ by simp [h_left w hw]
  have h_at₂ : ∀ w ∈ A₂, ((u₁ * u₂)⁻¹ * g).atPlace w = (u₂⁻¹ * g).atPlace w :=
    fun w hw ↦ by simp [h_right w hw]
  simp +contextual only [QuotientGroup.eq, mem_localLevel, Set.mem_union, or_imp, forall_and,
    h_at₁, h_at₂]

omit [WeilData E] in
/-- Let `A₂` be disjoint from `A₁` and its conjugate. The cosets at `A₁ ∪ A₂` are the products of a
coset at `A₁` and a coset at `A₂`. The inverse is the pair of natural quotient maps. -/
@[simps]
def localLevelUnionEquiv (h_disj : Disjoint A₁.conjClosure A₂) :
    (Gf E n ⧸ localLevel n A₁) × (Gf E n ⧸ localLevel n A₂) ≃
      Gf E n ⧸ localLevel n (A₁ ∪ A₂) where
  toFun p := ↑((cosetRep p.1).val * (cosetRep p.2).val)
  invFun q :=
    (Subgroup.quotientMapOfLE (s := localLevel n (A₁ ∪ A₂)) (fun _ h w hw ↦ h w (Or.inl hw)) q,
      Subgroup.quotientMapOfLE (s := localLevel n (A₁ ∪ A₂)) (fun _ h w hw ↦ h w (Or.inr hw)) q)
  left_inv p := by
    have h_pair := (mk_mul_eq_mk_iff h_disj (cosetRep p.1).property (cosetRep p.2).property
      ((cosetRep p.1).val * (cosetRep p.2).val)).1 rfl
    exact Prod.ext (h_pair.1.symm.trans (mk_cosetRep p.1))
      (h_pair.2.symm.trans (mk_cosetRep p.2))
  right_inv q := by
    induction q using QuotientGroup.induction_on with
    | H g =>
      exact (mk_mul_eq_mk_iff h_disj (cosetRep _).property (cosetRep _).property g).2
        ⟨mk_cosetRep _, mk_cosetRep _⟩

/-- For `M : ℕ` and a character `b`, `vacuumCoeff M b g = (b(det g) · finMultiplier g ^ M)⁻¹` is the
factor by which a finite point `g` changes the matrix coefficient of a vacuum when `M` is the rank
of the second hermitian space. If `A₂` is disjoint from `A₁` and its conjugate, then `vacuumCoeff M
b (u₁ * u₂) = vacuumCoeff M b u₁ * vacuumCoeff M b u₂`. This holds whenever `u₁` is a finite point
supported on `A₁` and its conjugate, and `u₂` is one supported on `A₂` and its conjugate; supported
means having component `1` at every other place. -/
lemma vacuumCoeff_mul_of_disjoint (h_disj : Disjoint A₁.conjClosure A₂) (M : ℕ) (b : AutChar E)
    {u₁ u₂ : Gf E n} (hu₁ : u₁ ∈ supportedOn n A₁) (hu₂ : u₂ ∈ supportedOn n A₂) :
    vacuumCoeff M b (u₁ * u₂) = vacuumCoeff M b u₁ * vacuumCoeff M b u₂ :=
  vacuumCoeff_mul_of_atPlace M b
    (atPlace_eq_one_or hu₁ (supportedOn_le_trivialOn_left h_disj hu₂))

end Union

end New.SiegelWeil

end
