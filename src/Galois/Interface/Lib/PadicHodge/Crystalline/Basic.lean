module

public import Galois.Interface.Lib.PadicHodge.PeriodRings.CrystallineRings
public import Strip.Lib.ClassField.Places.DecompositionCompletion
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Smooth.AdicCompletion
public import Galois.Interface.Lib.ClassField.Cohomology.ContinuousCocycles

/-! # `Galois.Proof.Lib.PadicHodge.Crystalline.Basic`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Galois.Proof.Lib.PadicHodge.Crystalline.Basic`, split out of it in the layered
refactor (stage 3). See `Galois.Proof.Lib.PadicHodge.Crystalline.Basic` for the overview. -/

@[expose] public section

noncomputable section

namespace New.Period

/-! ## Crystalline representations, Hodge–Tate weights and linear Frobenius -/

section Defs

open TensorProduct Module DistribSMul RingHomClass

/-- A group `Γ` together with a homomorphism `j` from `Γ` to `Gp p` = Gal(Q̄_p/Q_p) whose image
is open. -/
class OverGp (Γ : Type*) (p : outParam ℕ) [Fact p.Prime] [Group Γ] where
  /-- The homomorphism from the group to `New.Gp p`. -/
  toGp : Γ →* Gp p
  /-- The image of the homomorphism is open in `New.Gp p`. -/
  isOpen_range : Fact (IsOpen (SetLike.coe toGp.range))

attribute [instance] OverGp.isOpen_range

export OverGp (toGp)

variable {p : ℕ} [ThePrime p]
  {Γ R T : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R]
  [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [𝒥 : OverGp Γ p]
  (ρ : Representation R Γ T) (B : Type*) [CommRing B] [Algebra ℤ_[p] B] (u : ℤ)

/-! ### Periods and crystalline cocycles -/

/-- For an element `m` of a monoid `M` acting on the `ℤ_p`-algebra `B` and an endomorphism `f` of
`T`, the `ℤ_p`-linear endomorphism `b ⊗ x ↦ (m • b) ⊗ f x` of `B ⊗ T`, the tensor product taken over
`ℤ_p`. -/
def tensorAction {M : Type*} [Monoid M] [MulSemiringAction M B] [SMulCommClass M ℤ_[p] B] (m : M)
    (f : End R T) : End ℤ_[p] (B ⊗[ℤ_[p]] T) :=
  map (toLinearMap ℤ_[p] B m) f

/-- For a `ℤ_p`-algebra `B` with an action of `Gp p` and a filter `F` on `Γ`, the set of elements of
`B ⊗ T` (over `ℤ_p`) fixed by `j(g) ⊗ ρ(g)` for `F`-almost all `g`, where `j` is `toGp`. -/
def fixedPeriods [MulSemiringAction (Gp p) B] [SMulCommClass (Gp p) ℤ_[p] B] (F : Filter Γ) :
    Set (B ⊗[ℤ_[p]] T) :=
  {x : B ⊗[ℤ_[p]] T | ∀ᶠ g : Γ in F, tensorAction B (toGp g) (ρ g) x = x}

/-- For a representation `ρ` of `Γ` on `T` and a filter `F` on `Γ`: the elements of `Bmax ⊗ T`
fixed by `j(g) ⊗ ρ(g)` for `F`-almost all `g` span `Bmax ⊗ T` over `Bmax`. -/
def IsAdmissible (F : Filter Γ) : Prop := Submodule.span Bmax (fixedPeriods ρ Bmax F) = ⊤

/-- `ρ` is crystalline: the elements of `Bmax ⊗ T` fixed by `j(g) ⊗ ρ(g)` for all `g` in `Γ` span
`Bmax ⊗ T` over `Bmax`. -/
abbrev IsCrystalline : Prop := IsAdmissible ρ ⊤

/-- The `R`-submodule of functions `c : Γ → T` that become coboundaries in `Bmax ⊗ T`: some `y` in
`Bmax ⊗ T` satisfies `1 ⊗ c g = (j(g) ⊗ ρ(g)) y - y` for all `g` in `Γ`. -/
def crysCocycles : Submodule R (Γ → T) where
  carrier := {c : Γ → T |
    ∃ y : Bmax ⊗[ℤ_[p]] T, ∀ g : Γ, 1 ⊗ₜ c g = tensorAction Bmax (toGp g) (ρ g) y - y}
  add_mem' := by
    rintro c d ⟨y, hy⟩ ⟨z, hz⟩
    refine ⟨y + z, fun g ↦ ?_⟩
    rw [Pi.add_apply, tmul_add, hy, hz, map_add, sub_add_sub_comm]
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro a c ⟨y, hy⟩
    -- Apply `A = 1 ⊗ a`, which commutes with `tensorAction` because `ρ g` is `R`-linear.
    let A : End ℤ_[p] (Bmax ⊗[ℤ_[p]] T) := map 1 (a • LinearMap.id)
    refine ⟨A y, fun g ↦ ?_⟩
    have h_comm :
        A (tensorAction Bmax (toGp g) (ρ g) y) = tensorAction Bmax (toGp g) (ρ g) (A y) := by
      simp [A, tensorAction, map_map, LinearMap.comp]
    have h_tmul : A (1 ⊗ₜ c g) = 1 ⊗ₜ (a • c) g := by simp [A]
    rw [← h_tmul, hy, map_sub, h_comm]

/-! ### Weil pairs and potentially crystalline representations -/

/-- The p-adic cyclotomic character of `Γ`: the cyclotomic character of `Gp p` composed with `j`. -/
abbrev χ : Γ →* ℤ_[p]ˣ := cyclotomicGp.comp 𝒥.toGp

variable (Γ) in
/-- The filter 'near 1' on `Γ`: the pull-back along `j : Γ → Gp p` of the filter of
neighbourhoods of the identity. -/
def nearOne : Filter Γ := (nhds 1).comap 𝒥.toGp

variable (Γ) in
/-- An element of Q̄_p is fixed by `toGp g` for `g` near `1`, as its stabiliser is open. -/
lemma eventually_nearOne_apply_eq (c : PadicAlgCl p) : ∀ᶠ g : Γ in nearOne Γ, toGp g c = c := by
  -- The stabiliser of `c` in `Gp p` is open, as `σ ↦ σ • c` is locally constant.
  have h_stab_nhds : {σ : Gp p | σ • c = c} ∈ nhds (1 : Gp p) :=
    (isLocallyConstant_smul c {c}).mem_nhds (one_smul (Gp p) c)
  filter_upwards [Filter.preimage_mem_comap h_stab_nhds] with g hg using hg

/-- `ρ` is potentially crystalline: the elements of `Bmax ⊗ T` fixed by `j(g) ⊗ ρ(g)` for all `g`
with `j(g)` near `1` span `Bmax ⊗ T` over `Bmax`. -/
abbrev IsPotentiallyCrystalline : Prop := IsAdmissible ρ (nearOne Γ)

/-- For a homomorphism `r` from `Γ` to `GL n R`, the representation on `n → R` in which `g` acts
by multiplying column vectors by `r g`. -/
abbrev matrixRep {n : Type _} [Fintype n] [DecidableEq n] (r : Γ →* GL n R) :
    Representation R Γ (n → R) :=
  actionRep R (n → R) ((Units.coeHom (Matrix n n R)).comp r)

end Defs

/-! ### Hodge–Tate jumps and the linear Frobenius -/

section Frobenius

open TensorProduct Module DistribSMul RingHomClass

variable {p : ℕ} [ThePrime p]
  {Γ R T : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R]
  [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [𝒥 : OverGp Γ p]
  (ρ : Representation R Γ T) (γ : R →ₐ[ℤ_[p]] ℂ_[p]) (u : ℤ)

/-- For `γ : R → ℂ_p` and an integer `u`, the Q̄_p-space of `γ`-semilinear maps `f : T → ℂ_p` with,
for each `x`, `f (ρ g x) = χ(g) ^ (-u) • j(g) • f x` for `g` near `1`, where `χ` is the cyclotomic
character. -/
def hodgeTateMaps : Submodule (PadicAlgCl p) (T →ₛₗ[toRingHom γ] ℂ_[p]) where
  carrier := {f : T →ₛₗ[toRingHom γ] ℂ_[p] |
    ∀ x : T, ∀ᶠ g : Γ in nearOne Γ, f (ρ g x) = ((χ g ^ (-u) : ℤ_[p]ˣ) : ℤ_[p]) • toGp g • f x}
  add_mem' hf hf' x := by
    filter_upwards [hf x, hf' x] with g hg hg'
    simp [hg, hg']
  zero_mem' := by simp
  smul_mem' c f hf x := by
    -- the algebraic scalar `c` is fixed by `toGp g` for `g` near 1
    filter_upwards [hf x, eventually_nearOne_apply_eq Γ c] with g hg h_fix
    simp [hg, h_fix, Algebra.smul_def c, ← PadicComplex.coe_eq]

/-- The multiplicity of the Hodge–Tate jump `u` at `γ`: the dimension over Q̄_p (zero if infinite)
of the space `New.Period.hodgeTateMaps ρ γ u`. -/
def jump : ℕ := finrank (PadicAlgCl p) (hodgeTateMaps ρ γ u)

end Frobenius

end New.Period

end
