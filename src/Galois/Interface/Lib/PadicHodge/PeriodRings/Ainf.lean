module

public import TauCeti.NumberTheory.Padics.Cardinality
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module
import TauCeti.RingTheory.WittVector.ArtinSchreier.Basic
public import Mathlib.RingTheory.WittVector.Compare
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.Topology.Algebra.Nonarchimedean.Completion
public import TauCeti.RingTheory.Huber.Pair
public import TauCeti.RingTheory.Perfectoid.Integral.Basic
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
public import TauCeti.RingTheory.WittVector.Cyclotomic
import Mathlib.Algebra.CharP.Pi
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.TotallySplit
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import TauCeti.RingTheory.Perfectoid.Cyclotomic.Basic
import TauCeti.RingTheory.Perfectoid.Cyclotomic.Specialization.Kernel
import TauCeti.RingTheory.Perfectoid.Padic
public import Strip.Lib.General.Algebra.AbsIntegrallyClosed
public import Mathlib.RingTheory.SimpleRing.Principal
public import TauCeti.Analysis.Normed.Ring.Ultra
public import Strip.Lib.ClassField.Places.GaloisDefs
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.Basic
public import TauCeti.RingTheory.Perfectoid.PreTilt.ValuationRing
public import TauCeti.Topology.Algebra.UniformMulAction
public import TauCeti.Topology.MetricSpace.IsometricSMul
public import Mathlib.Analysis.Complex.Cardinality
public import Galois.Interface.Lib.PadicHodge.PeriodRings.AxTheorem

/-! # `Galois.Proof.Lib.PadicHodge.PeriodRings.Ainf`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Galois.Proof.Lib.PadicHodge.PeriodRings.Ainf`, split out of it in the layered
refactor (stage 3). See `Galois.Proof.Lib.PadicHodge.PeriodRings.Ainf` for the overview. -/

@[expose] public section

noncomputable section

namespace New.Period

/-! ## Fontaine's ring A_inf from the tilt of O_C, with Frobenius and Galois actions -/

section Ainf

open MulSemiringAction Variety Polynomial PreTilt IsOfFinOrder nonZeroDivisors WittVector Perfection
  NeZero Ideal.Quotient Fact ZMod ValuationRing Cardinal Complex IsPrimitiveRoot

variable {p : ℕ} [ThePrime p]

open TauCeti.Huber TauCeti.Perfectoid in
/-- `O_C` is a ring of integral elements of the perfectoid field `ℂ_p`: as a subring of `ℂ_p` it is
Tau Ceti's power-bounded subring `ℂ_p°` (`TauCeti.Huber.powerBoundedSubring_eq_integer`). -/
lemma _root_.New.valRingCp.isRingOfIntegralElements : IsRingOfIntegralElements (valRingCp p) := by
  have h_eq : powerBoundedSubring ℂ_[p] = valRingCp p := powerBoundedSubring_eq_integer
  exact h_eq ▸ isRingOfIntegralElements_powerBoundedSubring ℂ_[p]

/-- `O_C` is an integral perfectoid ring; in particular it is `p`-adically complete
(`TauCeti.Perfectoid.IsIntegralPerfectoid.isAdicComplete_span_natCast`). -/
instance instIsIntegralPerfectoidOC : TauCeti.Perfectoid.IsIntegralPerfectoid p OC :=
  valRingCp.isRingOfIntegralElements.isIntegralPerfectoid

/-! ### The rings -/

/-- The monoid ℕ × G_p, with G_p the absolute Galois group of Q_p; on the period rings with a
Frobenius φ, the pair (n, g) acts as φ^n g. -/
abbrev FrobGal : Type := Multiplicative ℕ × Gp p

/-- The ring O^♭, the inverse limit of O_C/p along x ↦ x^p, where O_C is the ring of integers of
C_p. -/
@[instance_reducible]
def OFlat : Type := PreTilt OC p
  deriving CommRing, CharP _ p, PerfectRing _ p, IsDomain, ValuationRing

/-- The ring A_inf of p-typical Witt vectors over the tilt O^♭ of the ring of integers of C_p. -/
abbrev Ainf : Type := WittVector p OFlat

/-- Fontaine's ring homomorphism θ from A_inf to the ring of integers of C_p, sending the
Teichmüller lift [x] to x^♯. -/
abbrev theta : Ainf →+* OC := fontaineTheta OC p

/-- `θ` sends the Teichmüller lift `[x]` to `x^♯`, the untilt of `x`. -/
@[simp]
lemma theta_teichmuller (x : OFlat) : theta (WittVector.teichmuller p x) = x.untilt :=
  fontaineTheta_teichmuller x

/-- For a ℚ≥0-module G, the monoid Multiplicative G is perfect: its p-th power map is multiplication
by p on G, which is bijective. -/
instance instPerfectRingMultiplicativeOfModuleNNRat_lib {G : Type*} [AddCommMonoid G] [Module ℚ≥0 G] : PerfectRing (Multiplicative G) p where
  bijective_frobenius := mod_cast MulAction.bijective₀ (G₀ := ℚ≥0) (α := G) (a := p) out

/-! ### The elements ε, τ, μ, ξ -/

/-- Every homomorphism a from the additive group ℚ to the multiplicative monoid of C_p with a(1) = 1
lifts to the tilt: some homomorphism χ: ℚ → O^♭ has χ(s)^♯ = a(s) for all s. -/
lemma exists_tilt_lift_of_character (a : Multiplicative ℚ →* ℂ_[p])
    (ha : a (Multiplicative.ofAdd 1) = 1) :
    ∃ χ : Multiplicative ℚ →* OFlat, ∀ s : Multiplicative ℚ, (χ s).untilt = a s := by
  -- The values of `a` are roots of unity, so they lie in `OC`.
  have h_mem (s : Multiplicative ℚ) : a s ∈ valRingCp p := by
    have h_den : s ^ s.toAdd.den = .ofAdd 1 ^ s.toAdd.num := by
      exact congrArg Multiplicative.ofAdd (by
        change s.toAdd.den • s.toAdd = s.toAdd.num • (1 : ℚ)
        rw [nsmul_eq_mul, zsmul_eq_mul, Rat.den_mul_eq_num, mul_one])
    have h_fin : IsOfFinOrder (a s ^ s.toAdd.den) := by simp [← map_pow, h_den, ha]
    exact mem_valRingCp.mpr (h_fin.of_pow s.toAdd.den_nz).norm_eq_one.le
  -- Send `s` to the compatible sequence `a (s / p ^ n)` of `p`-power roots of `a s` in `OC`,
  -- then reduce the sequence modulo `p`.
  let roots : Multiplicative ℚ →* Perfection OC p :=
    liftMonoidHom p (Multiplicative ℚ) OC (a.codRestrict _ h_mem)
  refine ⟨(mapMonoidHom p (Ideal.Quotient.mk (Ideal.span {(p : OC)})).toMonoidHom).comp roots,
    fun s ↦ ?_⟩
  -- Untilting the reduction of a compatible sequence returns its zeroth term.
  change ((PreTilt.untilt (O := OC) (p := p)
    (mapMonoidHom p (Ideal.Quotient.mk (Ideal.span {(p : OC)})).toMonoidHom (roots s)) : OC) :
      ℂ_[p]) = a s
  exact (congrArg _ (teichmuller₀_mapMonoidHom_idealQuotientMk (x := roots s))).trans
    (by simp [roots])

/-- The map s ↦ ε^s: a chosen homomorphism from ℚ to the multiplicative monoid of O^♭ with
(ε^s)^♯ a primitive root of unity of order the denominator of s. -/
def epsPow : Multiplicative ℚ →* OFlat :=
  -- Transport the complex roots of unity along a chosen abstract field isomorphism.
  let ι : ℂ ≃+* PadicAlgCl p :=
    (TauCeti.Padic.nonempty_ringEquiv_complex p (PadicAlgCl p)).some.symm
  (exists_tilt_lift_of_character
    { toFun s := algebraMap (PadicAlgCl p) ℂ_[p] (ι (exp (2 * Real.pi * I * s.toAdd)))
      map_one' := by simp
      map_mul' := by simp [mul_add, exp_add] }
    (by simp)).choose

/-- `(ε^s)^♯` is a primitive root of unity of order the denominator of `s`. -/
lemma isPrimitiveRoot_untilt_epsPow (s : Multiplicative ℚ) :
    IsPrimitiveRoot (epsPow s).untilt s.toAdd.den := by
  -- the untilt is the image of `exp (2 π i s)` under injective ring maps
  rw [← coe_submonoidClass_iff, epsPow, (exists_tilt_lift_of_character _ _).choose_spec s]
  · simp [map_of_injective, RingHom.injective, EquivLike.injective, isPrimitiveRoot_exp_rat]
  · simp

/-- The element ε^{1/p} of O^♭, for the compatible system ε = (1, ζ_p, ζ_{p²}, …) of
`New.Period.epsPow`. -/
def epsRoot : OFlat := epsPow (Multiplicative.ofAdd p⁻¹)

/-- The element ε = (1, ζ_p, ζ_{p²}, …) of O^♭, defined as the p-th power of the chosen element
ε^{1/p}. -/
def epsTilt : OFlat := epsRoot ^ p

/-- `ε^1`, that is `epsPow` at `1`, is `epsTilt`. -/
@[simp]
lemma epsPow_one : epsPow (Multiplicative.ofAdd 1) = epsTilt := by
  simp [epsTilt, epsRoot, ← map_pow, ← ofAdd_nsmul]

/-- `ζ_p = (ε^{1/p})^♯` is a primitive `p`-th root of unity. -/
lemma isPrimitiveRoot_untilt_epsRoot : IsPrimitiveRoot epsRoot.untilt p := by
  simpa [epsRoot, NeZero.ne] using isPrimitiveRoot_untilt_epsPow (Multiplicative.ofAdd (p : ℚ)⁻¹)

/-- The untilt `ε^♯` of `epsTilt` is `1`. -/
@[simp]
lemma untilt_epsTilt : epsTilt.untilt = 1 := by simpa using isPrimitiveRoot_untilt_epsPow (.ofAdd 1)

/-- The element τ = [ε^{1/p}] − 1 of A_inf, where the brackets denote the Teichmüller lift. -/
def tau : Ainf := WittVector.teichmuller p epsRoot - 1

/-- The element μ = [ε] − 1 of A_inf, where the brackets denote the Teichmüller lift: Tau Ceti's
cyclotomic period element `cyclotomicMu p ε`. -/
def mu : Ainf := TauCeti.WittVector.cyclotomicMu p epsTilt

/-- The element ξ of A_inf equal to the sum of [ε^{1/p}]^i for 0 ≤ i < p, so that ξτ = μ: Tau Ceti's
cyclotomic period element `cyclotomicXi p ε`. -/
def xi : Ainf := TauCeti.WittVector.cyclotomicXi p epsTilt

/-- `μ = [ε] - 1`, with `[ε]` the Teichmüller lift of `epsTilt`. -/
lemma mu_eq : mu = WittVector.teichmuller p epsTilt - 1 := TauCeti.WittVector.cyclotomicMu_def ..

/-- The `p`-th root of ε in the perfect ring `O^♭` is ε^{1/p}. -/
@[simp]
lemma frobeniusEquiv_symm_epsTilt : (frobeniusEquiv OFlat p).symm epsTilt = epsRoot :=
  (frobeniusEquiv OFlat p).symm_apply_apply epsRoot

/-- `ξ` is the sum of `[ε^{1/p}]^i` for `0 ≤ i < p`. -/
lemma xi_eq_sum : xi = ∑ i ∈ Finset.range p, WittVector.teichmuller p epsRoot ^ i := by
  rw [xi, TauCeti.WittVector.cyclotomicXi_def, frobeniusEquiv_symm_epsTilt]

/-- In `A_inf`, ξ·τ = μ, where μ = [ε] − 1, τ = [ε^{1/p}] − 1 and ξ = Σ_{0≤i<p} [ε^{1/p}]^i, the
brackets denoting Teichmüller lifts. -/
lemma xi_mul_tau : xi * tau = mu := by rw [xi_eq_sum, tau, geom_sum_mul, mu_eq, epsTilt, map_pow]

variable {A R N S : Type*} [CommRing A] [MulSemiringAction FrobGal A] [SMul N A] [CommRing R]
  [CharP R p] [CommRing S] {M : Type*} [Monoid M] (n : ℕ) (g : Gp p) (x : OFlat)

/-! ### Frobenius, the Galois action and the ℤ_p-algebra structures -/

/-- For a ring A with an action of ℕ × G_p, the ring endomorphism given by the generator of ℕ
paired with the identity of G_p, the Frobenius φ. -/
def frobEnd : A →+* A := toRingHom FrobGal A (Multiplicative.ofAdd 1, 1)

/-- `W(R)` is a `ℤ_p = W(𝔽_p)`-algebra for every ring `R` of characteristic `p`. -/
instance instAlgebraPadicIntWittVector_lib : Algebra ℤ_[p] (WittVector p R) :=
  ((WittVector.map (castHom dvd_rfl R)).comp (equiv p).symm).toAlgebra

/-- Frobenius and `G_p` act on `O^♭`. -/
instance actOFlat : MulSemiringAction FrobGal OFlat := by
  -- `(n, g)` acts by the map induced by `g` on the tilt, followed by `x ↦ x ^ p ^ n`
  apply actionOfHoms _
    fun m ↦ (iterateFrobenius _ p m.1.toAdd).comp (PreTilt.map p (toRingHom _ _ m.2))
  · simp [show toRingHom (Gp p) OC 1 = RingHom.id OC by aesop, RingHom.ext_iff]
  · have hab (a b : Gp p) :
        toRingHom (Gp p) OC (a * b) = (toRingHom (Gp p) OC a).comp (toRingHom (Gp p) OC b) := by
      aesop (add simp mul_smul)
    simp [iterateFrobenius_def, hab, PreTilt.map_comp, pow_add, pow_mul', RingHom.ext_iff]

/-- An action of `FrobGal` on `A` induces a `MulSemiringAction` of `Gp p` on `A`. It is obtained by
composing with the right inclusion of `Gp p` into `FrobGal`. -/
instance (priority := 100) FrobGal.galAct : MulSemiringAction (Gp p) A :=
  compHom (M := FrobGal) _ (.inr ..)

@[instance 100]
lemma FrobGal.smulCommClass_gal [SMulCommClass FrobGal N A] : SMulCommClass (Gp p) N A :=
  SMul.comp.smulCommClass _

/-- The pair (n, g) of `FrobGal` acts on `A` as g followed by the n-th iterate of the Frobenius
φ. -/
@[local simp]
lemma FrobGal.smul_def (x : A) : (Multiplicative.ofAdd n, g) • x = frobEnd^[n] (g • x) := by
  -- `φ` is the action of `(ofAdd 1, 1)` and `g` that of `(1, g)`; the pair `(ofAdd n, g)` is
  -- their product `(ofAdd 1, 1) ^ n * (1, g)`
  have h_frob : ⇑(frobEnd : A →+* A) = fun y : A ↦ ((Multiplicative.ofAdd 1, 1) : FrobGal) • y :=
    rfl
  have h_gal : g • x = ((1, g) : FrobGal) • x := rfl
  have h_pair : ((Multiplicative.ofAdd n, g) : FrobGal) =
      (Multiplicative.ofAdd 1, 1) ^ n * (1, g) := by simp [← ofAdd_nsmul]
  rw [h_frob, h_gal, smul_iterate_apply, smul_smul, h_pair]

/-- The action of `g` in `G_p` commutes with the Frobenius φ. -/
@[simp]
lemma smul_frobEnd (x : A) : g • frobEnd x = frobEnd (g • x) := by
  -- `g` acts as `(1, g)` and `φ` as `(ofAdd 1, 1)`, and these two elements of `FrobGal` commute
  change ((1, g) : FrobGal) • ((Multiplicative.ofAdd 1, 1) : FrobGal) • x =
    ((Multiplicative.ofAdd 1, 1) : FrobGal) • ((1, g) : FrobGal) • x
  simp only [smul_smul, Prod.mk_mul_mk, one_mul, mul_one]

open algebraMap

/-- For a ring homomorphism f : R → S of rings of characteristic p, the induced map W(f) of Witt
vectors commutes with the maps from ℤ_p. -/
lemma wittVector_map_algebraMap [CharP S p] (f : R →+* S) (a : ℤ_[p]) :
    WittVector.map (p := p) f a = algebraMap ℤ_[p] (WittVector p S) a := by
  -- Both sides are `W` of a ring map `𝔽_p → S` applied to `a` in `W(𝔽_p) = ℤ_p`, and any two ring
  -- maps out of `𝔽_p` agree.
  have h_comp : f.comp (castHom dvd_rfl R) = castHom dvd_rfl S := (f.comp _).ext_zmod _
  change WittVector.map f (WittVector.map (castHom dvd_rfl R) ((equiv p).symm a)) =
    WittVector.map (castHom dvd_rfl S) ((equiv p).symm a)
  ext i
  simp [← h_comp]

instance instSMulCommClassPadicIntWittVector_lib [MulSemiringAction M R] : SMulCommClass M ℤ_[p] (WittVector p R) :=
  ⟨fun m a x ↦ map_smul
    ({ toRingHom := WittVector.map (MulSemiringAction.toRingHom M R m)
       commutes' := wittVector_map_algebraMap _ } : WittVector p R →ₐ[ℤ_[p]] WittVector p R) a x⟩

instance instSMulCommClassPadicIntOfIsScalarTowerOfSMulDistribClassAinf [MulSemiringAction M Ainf] [MulSemiringAction M S] [Algebra ℤ_[p] S] [Algebra Ainf S]
    [IsScalarTower ℤ_[p] Ainf S] [SMulCommClass M ℤ_[p] Ainf] [SMulDistribClass M Ainf S] :
    SMulCommClass M ℤ_[p] S where
  smul_comm := by simp [← algebraMap_smul Ainf, smul_distrib_smul]

/-- On `O^♭` the Frobenius `φ`, written `frobEnd`, is `x ↦ x ^ p`. -/
lemma OFlat.frobEnd_apply : frobEnd x = x ^ p := by
  -- `φ = (ofAdd 1, 1)` acts by the identity of `G_p` on the tilt followed by `x ↦ x ^ p`
  have h_frob : frobEnd x = PreTilt.map p (toRingHom (Gp p) OC 1) x ^ p ^ 1 := rfl
  simp [h_frob, show toRingHom (Gp p) OC 1 = RingHom.id OC by aesop]

variable {G : Type*} [Group G] [MulSemiringAction G OFlat] [MulSemiringAction FrobGal S]

instance instSMulDistribClassGpOfFrobGal [SMul S A] [SMulDistribClass FrobGal S A] : SMulDistribClass (Gp p) S A :=
  ⟨fun g ↦ smul_distrib_smul ((1, g) : FrobGal)⟩

/-- The Frobenius `frobEnd` commutes with the map from `S` to `A`. -/
@[simp]
lemma frobEnd_algebraMap [Algebra S A] [SMulDistribClass FrobGal S A] (x : S) :
    frobEnd (x : A) = frobEnd x := smul_algebraMap_eq_algebraMap_smul ..

end Ainf

section ThetaKernel

open WittVector IsLocalRing MulSemiringAction Variety ZMod Set

variable {p : ℕ} [ThePrime p]

variable {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p] {a c : WittVector p k}

/-! ### Witt vectors over a perfect ring: lifting from the reduction modulo `p` -/

/-- For k perfect of characteristic p, the prime p divides a Witt vector `a` in W(k) if and only
if its zeroth coordinate vanishes. -/
lemma Witt.p_dvd_iff : ↑p ∣ a ↔ constantCoeff a = 0 := by
  simp [← Ideal.mem_span_singleton, ← ker_constantCoeff]

open Ideal Period.Witt Function RingHom PadicComplex Pi OFlat NeZero Fact SModEq IsUltrametricDist

/-- In W(k), `a` lies in the ideal (p, c) if and only if the zeroth coordinate of `c` divides that
of `a`. -/
lemma Witt.mem_span_pair_iff : a ∈ span {↑p, c} ↔ constantCoeff c ∣ constantCoeff a := by
  simp [span_insert, ← ker_constantCoeff, sup_comm, map_span, mem_span_singleton,
    ← comap_map_of_surjective', constantCoeff_surjective]

variable (g : Gp p) (m : FrobGal) (t : OFlat) (a : Ainf)

/-! ### The actions of Frobenius and Galois, units, and generators of the kernel of `θ` -/

/-- On `A_inf = W(O^♭)` the Frobenius `φ` of the action of `ℕ × G_p` is the Frobenius of Witt
vectors, since `φ` acts on `O^♭` as `x ↦ x ^ p`. -/
lemma frobEnd_eq_frobenius : frobEnd a = WittVector.frobenius a := by
  ext n
  -- `φ` acts on the Witt coordinates
  change frobEnd (a.coeff n) = (WittVector.frobenius a).coeff n
  rw [OFlat.frobEnd_apply, coeff_frobenius_charP]

/-- The action of `m` in `ℕ × G_p` commutes with the Teichmüller lift: `m • [t] = [m • t]`. -/
lemma smul_teichmuller : m • teichmuller p t = teichmuller p (m • t) :=
  map_teichmuller p (toRingHom FrobGal OFlat m) t

/-- The Frobenius `φ` sends the Teichmüller lift `[t]` to `[t] ^ p`. -/
@[simp]
lemma frobEnd_teichmuller : frobEnd (teichmuller p t) = teichmuller p t ^ p := by
  rw [show frobEnd (teichmuller p t) = teichmuller p (frobEnd t) from smul_teichmuller _ t,
    OFlat.frobEnd_apply, map_pow]

/-- The `j`-th iterate of `φ` sends `[x]` to `[x ^ p ^ j]`. -/
lemma iterate_frobEnd_teichmuller (j : ℕ) (x : OFlat) :
    frobEnd^[j] (teichmuller p x) = teichmuller p (x ^ p ^ j) := by
  induction j with
  | zero => simp
  | succ j ih => simp [iterate_succ_apply', ih, ← map_pow, ← pow_mul, ← pow_succ]

/-- The map `θ` commutes with the action of `g` in `G_p`: `θ (g • a) = g • θ a`. -/
@[simp]
lemma theta_smul : theta (g • a) = g • theta a := by
  -- `g` acts on Witt coordinates by `PreTilt.map`, raised to the power `p ^ 0 = 1`.
  have h_act : g • a = a.map (PreTilt.map p (toRingHom _ _ g)) := WittVector.ext fun n ↦ pow_one _
  rw [h_act, WittVector.theta_natural, toRingHom_apply]

/-- The zeroth Witt coordinate of `φ a` is the `p`-th power of that of `a`. -/
lemma constantCoeff_frobEnd : constantCoeff (frobEnd a) = constantCoeff a ^ p := by
  rw [frobEnd_eq_frobenius, constantCoeff_apply, constantCoeff_apply, coeff_frobenius_charP]

/-- The zeroth Witt coordinate of `φ ^ n a` is the `p ^ n`-th power of that of `a`. -/
lemma constantCoeff_iterate_frobEnd (n : ℕ) :
    constantCoeff (frobEnd^[n] a) = constantCoeff a ^ p ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', constantCoeff_frobEnd, ih, ← pow_mul, ← pow_succ]

variable {c a δ y : Ainf}

open Multiplicative

/-- Let `a ∈ A_inf` divide each of its conjugates `g' • a` under the Galois group `G_p`. Then
for every `g ∈ G_p` the conjugate `g • a` is associated to `a`. -/
lemma associated_smul_of_dvd (h : ∀ g : Gp p, a ∣ g • a) : Associated (g • a) a := by
  -- apply `g` to `a ∣ g⁻¹ • a`
  have h_inv : g • a ∣ g • (g⁻¹ • a) := map_dvd (toRingHom (Gp p) Ainf g) (h g⁻¹)
  rw [smul_inv_smul] at h_inv
  exact associated_of_dvd_dvd h_inv (h g)

/-- The Frobenius `φ` is bijective on `A_inf`, because `O^♭` is a perfect ring. -/
lemma frobEnd_bijective : Bijective (frobEnd : Ainf → Ainf) := by
  rw [funext frobEnd_eq_frobenius]
  exact frobenius_bijective p OFlat

/-! ### The elements `ξ`, `μ`, `τ` under `φ`, `θ` and reduction, and the kernel of `θ` -/

@[simp]
lemma frobEnd_tau : frobEnd tau = mu := by simp [tau, mu_eq, epsTilt]

/-- `θ τ = ζ_p - 1` is not zero, where `ζ_p = (ε^{1/p})^♯` is a primitive `p`-th root of unity. -/
@[simp]
lemma theta_tau_ne_zero : theta tau ≠ 0 := by
  simp [tau, sub_eq_zero, isPrimitiveRoot_untilt_epsRoot.ne_one (Fact.out : p.Prime).one_lt]

/-- The `j`-th iterate of `φ` sends `μ` to `[ε ^ p ^ j] - 1`. -/
lemma iterate_frobEnd_mu (j : ℕ) : frobEnd^[j] mu = teichmuller p (epsTilt ^ p ^ j) - 1 := by
  simp [mu_eq, ← iterate_frobEnd_teichmuller]

/-- `θ` kills every iterate `φ^j μ`. -/
@[simp]
lemma theta_iterate_frobEnd_mu (j : ℕ) : theta (frobEnd^[j] mu) = 0 := by
  -- `(ε ^ p ^ j)^♯ = (ε^♯) ^ p ^ j = 1`
  simp [iterate_frobEnd_mu]

/-- `θ μ = 0`, since `μ = [ε] - 1` and `ε^♯ = 1`. -/
lemma theta_mu : theta mu = 0 := by simpa using theta_iterate_frobEnd_mu 0

/-- `θ ξ = 0`, because `θ ξ * θ τ = θ μ = 0` and `θ τ ≠ 0`. -/
@[simp]
lemma theta_xi : theta xi = 0 := by
  exact (mul_eq_zero.mp (by rw [← map_mul, xi_mul_tau, theta_mu])).resolve_right theta_tau_ne_zero

variable {t g}

/-- `p` does not divide `τ`: otherwise the reduction `ε^{1/p} - 1` of `τ` modulo `p` is zero, so
`ε^{1/p} = 1` and `θ τ = 0`. -/
lemma not_p_dvd_tau : ¬↑p ∣ tau := by
  intro h_dvd
  rw [tau, p_dvd_iff, map_sub, map_one, sub_eq_zero] at h_dvd
  have h_eps : epsRoot = 1 := by simpa using h_dvd
  exact theta_tau_ne_zero (by simp [tau, h_eps])

/-- The reduction `ε - 1` of `μ` modulo `p` is not zero. -/
lemma constantCoeff_mu_ne_zero : constantCoeff mu ≠ 0 := by
  simp [← frobEnd_tau, constantCoeff_frobEnd, ← p_dvd_iff, not_p_dvd_tau, ne p,
    -constantCoeff_apply]

/-- Fontaine's description of the kernel of `θ : A_inf → O_C`: it is generated by `ξ` (Tau Ceti's
`TauCeti.Huber.IsRingOfIntegralElements.ker_fontaineTheta_eq_span_cyclotomicXi`), since
`ζ_p = (ε^{1/p})^♯` is a primitive `p`-th root of unity. -/
lemma ker_theta_eq_span_xi : ker theta = span {xi} := by
  have h_sum := isPrimitiveRoot_untilt_epsRoot.geom_sum_eq_zero (Fact.out : p.Prime).one_lt
  rw [← frobeniusEquiv_symm_epsTilt] at h_sum
  exact valRingCp.isRingOfIntegralElements.ker_fontaineTheta_eq_span_cyclotomicXi h_sum

/-- For `a ∈ A_inf`, `θ a = 0` if and only if `ξ` divides `a`. -/
lemma theta_eq_zero_iff_xi_dvd : theta a = 0 ↔ xi ∣ a := by
  rw [← mem_ker, ker_theta_eq_span_xi, mem_span_singleton]

/-- `p` does not divide `ξ`: otherwise it divides `ξ τ = μ`, whose reduction modulo `p` is not
zero. -/
@[simp] lemma not_p_dvd_xi : ¬↑p ∣ xi := by
  intro h
  exact constantCoeff_mu_ne_zero (p_dvd_iff.mp (by simpa [← xi_mul_tau] using h.mul_right tau))

/-- The zeroth Witt coefficient of `ξ`, its reduction modulo `p`, is nonzero. -/
lemma constantCoeff_xi_ne_zero : constantCoeff xi ≠ 0 := not_p_dvd_xi ∘ Witt.p_dvd_iff.mpr

/-! ### Adic separation of `O^♭` and divisibility by `μ` and `τ` -/

/-- If a ∈ A_inf satisfies θ(φ^j a) = 0 for all j ≥ 0, then μ divides a in A_inf. -/
lemma mu_dvd_of_theta_frobEnd {a : Ainf} (h_theta : ∀ j : ℕ, theta (frobEnd^[j] a) = 0) :
    mu ∣ a := by
  have hε : IsPrimitiveRoot
      (PreTilt.untilt ((frobeniusEquiv OFlat p).symm epsTilt)) p := by
    rw [frobeniusEquiv_symm_epsTilt]
    exact isPrimitiveRoot_untilt_epsRoot
  have hφ : (WittVector.frobeniusEquiv p OFlat : Ainf → Ainf) = frobEnd := by
    funext x
    rw [WittVector.frobeniusEquiv_apply, ← frobEnd_eq_frobenius]
  have h_theta' (j : ℕ) : fontaineTheta OC p
      ((⇑(WittVector.frobeniusEquiv p OFlat))^[j] a) = 0 := by
    rw [hφ]
    exact h_theta j
  -- The library uses the integers for the norm valuation on `ℂ_[p]`, which are `OC`.
  have hp_nonunit : Fact ¬IsUnit (p : OC) := inferInstance
  have hcomplete : IsAdicComplete (span {(p : OC)}) OC := inferInstance
  have h_mu : TauCeti.Perfectoid.mu p epsTilt ∣ a :=
    @PreTilt.mu_dvd_of_forall_fontaineTheta_iterate_eq_zero p _ (ℂ_[p]) _ _ _ _
      hp_nonunit hcomplete epsTilt hε a h_theta'
  simpa only [mu_eq, TauCeti.Perfectoid.mu_eq] using h_mu

/-- If a in A_inf satisfies θ(φ^j a) = 0 for all j ≥ 1, then τ = [ε^{1/p}] − 1 divides a in
A_inf. -/
lemma tau_dvd_of_theta_frobEnd (h_theta : ∀ j : ℕ, theta (frobEnd^[j + 1] a) = 0) :
    tau ∣ a := by
  -- `φ a` is killed by every `θ ∘ φ ^ j`, so `φ τ = μ` divides `φ a`; then apply the bijection `φ`.
  have h_phi : frobEnd tau ∣ frobEnd a := by simpa using mu_dvd_of_theta_frobEnd h_theta
  exact (map_dvd_iff (MulEquiv.ofBijective (frobEnd : Ainf →+* Ainf) frobEnd_bijective)).mp h_phi

/-! ### Primes and adic completeness of `A_inf` -/

/-- Each `g ∈ G_p` commutes with `φ` and `θ`, so `τ` divides every conjugate `g' • τ` by
`tau_dvd_of_theta_frobEnd`; hence `g • τ` is associated to `τ`. -/
lemma associated_smul_tau : Associated (g • tau) tau := by
  refine associated_smul_of_dvd g fun g' ↦ tau_dvd_of_theta_frobEnd fun j ↦ ?_
  rw [← Commute.iterate_right (smul_frobEnd g'), theta_smul, iterate_succ_apply, frobEnd_tau,
    theta_iterate_frobEnd_mu, smul_zero]

/-- Every `m = (n, g)` in `FrobGal = ℕ × G_p`, acting as φⁿ g, maps `ξ` into the ideal `(p, ξ)`. -/
lemma smul_xi_mem_span : m • xi ∈ span {↑p, xi} := by
  -- For `m = (n, g)`: `ξ` divides `g • ξ` as `θ` commutes with `G_p`, and `m • ξ = φ ^ n (g • ξ)`,
  -- whose constant coefficient is a power of that of `g • ξ`.
  obtain ⟨n, g⟩ := m
  have h_xi_dvd : xi ∣ g • xi := by rw [← theta_eq_zero_iff_xi_dvd, theta_smul, theta_xi, smul_zero]
  have h_act : (n, g) • xi = frobEnd^[n.toAdd] (g • xi) := FrobGal.smul_def n.toAdd g xi
  rw [mem_span_pair_iff, h_act, constantCoeff_iterate_frobEnd]
  exact dvd_pow (map_dvd constantCoeff h_xi_dvd) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

end ThetaKernel

end New.Period

end
