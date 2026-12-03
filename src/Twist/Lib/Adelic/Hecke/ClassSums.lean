module

import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.GroupTheory.DoubleCoset.Map
import TauCeti.GroupTheory.DoubleCoset.Mass
public import Strip.Lib.Adelic.Hecke.Basic
public import Strip.Lib.Adelic.QuotientMeasure.Basic
public import Strip.Lib.Adelic.Hecke.ClassSums

/-! # `Strip.Lib.Adelic.Hecke.ClassSums`: `Twist` part

The `Twist`-layer declarations of `Strip.Lib.Adelic.Hecke.ClassSums`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Adelic.Hecke.ClassSums` for the overview. -/

@[expose] public section

noncomputable section

section ClassMean

open Pointwise DoubleCoset Finset SetLike Function MulAut Subgroup IsTopologicalGroup

namespace New

open HasFiniteType

variable {G W W' : Type*} [Group G] {Γ K K' : Subgroup G} [AddCommGroup W] [Module ℚ W]
  [AddCommGroup W'] [Module ℚ W'] {f : G → W}

/-! ### Finite sums over the classes -/

variable [TopologicalSpace G]

/-- Suppose `(Γ, K)` has finite type and all `Γ ∩ g K g⁻¹` are trivial, and let `f` be right
`K`-invariant with values in `A`. Then `classIntegral Γ K f`, the class sum of `f` at level
`K ∩ Stab f` divided by the index of that level in `K`, is a sum of elements of `A`, one for each
double coset in `Γ \ G / K`. -/
lemma classIntegral_mem_nsmul [HasFiniteType Γ K] (h_free : ∀ g : G, classAut Γ K g = ⊥)
    (hK : K ≤ rightStabilizer f) {A : Set W} (hA : ∀ g : G, f g ∈ A) :
    classIntegral Γ K f ∈ Nat.card (DoubleCosets Γ K) • A := by
  have h_sum : ∑ q : DoubleCosets Γ K, f q.out ∈ ∑ _q : DoubleCosets Γ K, A :=
    Set.finsetSum_mem_finsetSum univ _ _ fun q _ ↦ hA _
  simpa [classIntegral_eq_classSum hK, classSum, finsum_eq_sum_of_fintype, h_free] using h_sum

end New

end ClassMean

/-!
## Smooth and unitary representations and the mean over a compact subgroup

Averaging a smooth representation over a compact subgroup, without Haar measure: the mean is the
finite average `New.classIntegral` of a function that is fixed by a subgroup of finite index.

* `New.map_compactMean_of_const`: a semilinear map that is constant on the `H`-orbit of `x` takes
  the same value at the mean of `x`.
* `New.map_compactMean_of_factor`: the case of `φ ∘ ρ g` with `φ` invariant under a subgroup `K`
  and `H ⊆ (g⁻¹ K g) · Stab x`.
-/

section CompactMean

open Subgroup Topology ComplexOrder DoubleCoset Module

namespace New

variable {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ G V) (H : Subgroup G) {x : V} [TopologicalSpace G]

/-- The representation `ρ` is smooth: every vector is fixed by all `g` in some neighbourhood
of `1`. -/
class IsSmoothRep (ρ : Representation ℂ G V) : Prop where
  /-- The vector `x` is fixed by all `g` in some neighbourhood of `1`. -/
  eventually_fixed (x : V) : ∀ᶠ g : G in 𝓝 1, ρ g x = x

/-- A complex vector space is a rational vector space, so class integrals can take values in it. -/
local instance instModuleRat_lib : Module ℚ V := .restrictScalars ℚ ℂ V

/-- There is one double coset `{1} \ G / G`. -/
instance instUniqueQuotientSingletonSetOfNatUniv_lib : Unique (DoubleCoset.Quotient ({1} : Set G) (Set.univ : Set G)) where
  default := ⟦1⟧
  uniq q := q.out_eq.symm.trans ((eq (H := ⊥) (K := ⊤)).2 (by simp)).symm

variable [IsTopologicalGroup G] [IsSmoothRep ρ] [CompactSpace H]

/-- For a compact group `G` the pair `({1}, G)` has finite type. -/
instance instHasFiniteTypeBotSubgroupTopOfCompactSpace [CompactSpace G] : HasFiniteType (⊥ : Subgroup G) ⊤ where
  finite_classes := by simp [Fintype.finite]
  finite_aut g := by simp [Fintype.finite]
  isOpen := isOpen_univ
  isCompact := isCompact_univ

/-- For `ρ` smooth and `H` compact, the function `(a, b) ↦ ρ (a⁻¹ b) x` on `H × H` lies in
`smoothInvariants ⊥`: its stabiliser under right translation is open. -/
lemma orbit_mem_smoothInvariants (x : V) :
    (fun p : H × H ↦ ρ (p.1⁻¹ * p.2) x) ∈ smoothInvariants ⊥ := by
  -- Invariance under `⊥` is trivial. The stabiliser is a subgroup, so it is open as soon as it is
  -- a neighbourhood of `1`.
  refine ⟨by simp, isOpen_of_mem_nhds _ (g := 1) ?_⟩
  let f : H × H → G := fun p ↦ p.1⁻¹ * p.2
  -- For `(k, q)` near `(1, p)` the element `(f q)⁻¹ * f (q * k)` is near `1`, so it fixes `x`.
  have h_local (p : H × H) :
      ∀ᶠ z : (H × H) × H × H in 𝓝 (1, p), ρ (f (z.2 * z.1)) x = ρ (f z.2) x := by
    have h_cont : Continuous fun z : (H × H) × H × H ↦ (f z.2)⁻¹ * f (z.2 * z.1) := by fun_prop
    filter_upwards [h_cont.tendsto' (1, p) 1 (by simp) (IsSmoothRep.eventually_fixed (ρ := ρ) x)]
      with z hz
    rwa [← ρ.inv_apply_eq_iff, ← mul_apply_eq_comp, ← map_mul]
  -- By compactness one neighbourhood of `1` serves for all `q`.
  exact (isCompact_univ.eventually_forall_of_forall_eventually fun p _ ↦ h_local p).mono
    fun k hk q ↦ hk q (Set.mem_univ q)

/-- The mean of `ρ` over a compact subgroup `H`: the mean of `ρ (a⁻¹ b)` over `(a, b) ∈ H × H`.
Invariance of class integrals under right translation (`classIntegral_map_mul_right`) then gives
both sides: right translation in `a` multiplies `a⁻¹ b` on the left, and in `b` on the right. -/
@[irreducible] def compactMean : Module.End ℂ V where
  toFun x := classIntegral ⊥ ⊤ fun p : H × H ↦ ρ (p.1⁻¹ * p.2) x
  map_add' x y := by
    rw [← classIntegral_add (orbit_mem_smoothInvariants ρ H x) (orbit_mem_smoothInvariants ρ H y)]
    simp only [map_add, Pi.add_def]
  map_smul' c x := classIntegral_map_mul_right (DistribSMul.toAddMonoidHom V c) 1
    (orbit_mem_smoothInvariants ρ H x) (by simp)

variable {ρ H}
/-- An additive map `L` applied to the mean of `x` over `H` is the mean of
`L (ρ (h⁻¹ a⁻¹ b k) x)` over `(a, b) ∈ H × H`, for any `h, k ∈ H`. -/
lemma map_compactMean (L : V →+ W) (h k : H) {F : H × H → W}
    (hF : ∀ p : H × H, F p = L (ρ ((p.1 * h)⁻¹ * (p.2 * k)) x)) :
    L (compactMean ρ H x) = classIntegral ⊥ ⊤ F := by
  unfold compactMean
  exact (classIntegral_map_mul_right L (h, k) (orbit_mem_smoothInvariants ρ H x) hF).symm

/-! ### Properties of the mean -/

/-- The mean over `H` of any vector is fixed by `H`. -/
@[simp] lemma apply_compactMean {h : G} (hh : h ∈ H) (x : V) :
    ρ h (compactMean ρ H x) = compactMean ρ H x :=
  calc _ = classIntegral ⊥ ⊤ fun p : H × H ↦ ρ (p.1⁻¹ * p.2) x :=
        map_compactMean (ρ h).toAddMonoidHom ⟨h, hh⟩ 1 (by simp)
    _ = compactMean ρ H x := (map_compactMean (.id V) 1 1 (by simp)).symm

/-- A semilinear map `φ` that takes the value `c` on the whole `H`-orbit of `x` takes the value `c`
at the mean of `x` over `H`. -/
lemma map_compactMean_of_const {σ : ℂ →+* ℂ} (φ : V →ₛₗ[σ] W) {c : W}
    (h_const : ∀ k ∈ H, φ (ρ k x) = c) : φ (compactMean ρ H x) = c :=
  calc φ (compactMean ρ H x) = classIntegral ⊥ ⊤ fun _ : H × H ↦ c :=
        map_compactMean φ.toAddMonoidHom 1 1 fun p ↦ (h_const _ (by simp [mul_mem])).symm
    _ = classSum ⊥ ⊤ fun _ : H × H ↦ c := classIntegral_eq_classSum fun k _ ↦ by simp
    -- There is a single double coset, and its weight is `1`.
    _ = c := by simp [classSum, finsum_unique]

/-- The mean over `H` lies in `levelSpace ρ H`, the space of `H`-fixed vectors. -/
lemma compactMean_mem_levelSpace (x : V) : compactMean ρ H x ∈ levelSpace ρ H := by simp

end New

end CompactMean

end
