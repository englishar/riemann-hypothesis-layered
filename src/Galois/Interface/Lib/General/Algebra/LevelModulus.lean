module

import Mathlib.LinearAlgebra.PiTensorProduct.Finite
public import Strip.Lib.Adelic.AutomorphicForms.PAdicGauge
public import Twist.Lib.General.LinearAlgebra.BlockEmbeddings
public import Strip.Lib.Weil.DualPair.KernelDecay
public import Strip.Lib.Weil.DualPair.KernelLaws
public import Twist.Lib.General.Algebra.LevelModulus

/-! # `Strip.Lib.General.Algebra.LevelModulus`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.General.Algebra.LevelModulus`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.General.Algebra.LevelModulus` for the overview. -/

@[expose] public section

namespace New

/-!
## The level modulus of a set of chosen places and its places

For chosen places `S` (`New.LevelPlaces`: two finite families, with products `M` and `Q`, no place
conjugate to itself or to another), `New.LevelPlaces.levelModulus S c b` is the modulus `M ^ c Q` or
`M ^ c`, according to `b`.
-/

section LevelModulus

open Matrix NumberField Ideal IsPrime Set Finset Rows

variable {E : Type} [Field E] [NumberField E] {ι : Type*} [Fintype ι] {u : ι → FinPlace E}

variable [IsCMField E] (S : LevelPlaces E)

/-- The modulus M is the product of the chosen places of S. -/
lemma LevelPlaces.ideal_levelModulus_one_false :
    (S.levelModulus 1 false).ideal = ∏ i : S.ChosenIndex, (S.chosenPlace i).asIdeal := by
  simp [LevelPlaces.levelModulus]

end LevelModulus

/-! ## Residue data and translates of the vacuum -/

section ResidueDataApi

open Matrix Set Valued Rows Modulus NumberField

open Space stdLattice Ideal

variable {n n' E : Type} [Field E] [CMType E] {ι : Type*} [Fintype ι] {w : ι → FinPlace E}
  (f : ((i : ι) → Matrix n' n (ResField (w i))) → ℂ) [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {x : n' × n → 𝔸f E} {𝔪 : Modulus E} [WeilData E] {s : n → ℤˣ} {s' : n' → ℤˣ}
  (V : Space E n s) (V' : Space E n' s')

/-- Let the ideal of the modulus `𝔪` be `(star g)`, and let `x` be a finite adelic vector of
`V.hom V' = Hom(V, V')` with `g x` in `Ô E` (integral). Apply the Heisenberg operator `ϱ` of
`New.finVec x` (finite part `α x`, where `α` is the finite idele of the Weil data; real part zero)
to the vacuum `vacElem`. The result is `∑_T New.stdLattice.selfDualAddChar E (z T) • New.modDatum V
V' 𝔪 (Pi.single T 1) Fock.vacVector` for some `z`, where `T` runs over the matrices modulo `𝔪`, and
each datum has real part the Gaussian `Fock.vacVector`, equals the lift of the indicator of `T` at
the places dividing `𝔪`, and equals the vacuum elsewhere. -/
lemma exists_rho_finVec_vacElem_eq_sum_modDatum {g : 𝓞 E} (h_ideal : 𝔪.ideal = span {star g})
    (hx : ∀ i : n' × n, algebraMap E (𝔸f E) g * x i ∈ Ô E) :
    ∃ z : Matrix n' n 𝔪.ResidueRing → 𝔸f E,
      (V.hom V').ϱ (finVec x) (Space.vacElem (V.hom V')) =
        ∑ T : Matrix n' n 𝔪.ResidueRing,
          selfDualAddChar E (z T) • modDatum V V' 𝔪 (Pi.single T 1) Fock.vacVector := by
  -- `x` differs by a lattice vector `y` from its part above the conjugates of the places of `𝔪`.
  -- The operator `finHeisenbergOp y` fixes the vacuum, and the translate of the vacuum by that part
  -- is the datum of an additive character modulo `𝔪` (`schrodingerOp_char_eq_translate_projOn`).
  -- First: for `a = c * conj g`, `c` integral, `a * conj (x q) = c * conj (g * x q)` is integral.
  have h_ker_mul (q : n' × n) (a : Ô E) (ha : 𝔪.reduction a = 0) : ↑a * star (x q) ∈ Ô E := by
    obtain ⟨c, rfl⟩ : ∃ c : Ô E, c * algebraMap (𝓞 E) (Ô E) (star g) = a := by
      simpa [𝔪.reduction_eq_zero_iff, h_ideal, map_span, mem_span_singleton'] using ha
    simpa [mul_assoc] using mul_mem c.property (star_mem_Ô (hx q))
  let y : n' × n → 𝔸f E := star (idem 𝔪.places) • x - x
  have hy : y ∈ stdLattice E (n' × n) := fun q ↦ by
    have h_red : 𝔪.reduction (⟨idem 𝔪.places, idem_mem_Ô _⟩ - 1) = 0 := by
      simpa [sub_eq_zero] using 𝔪.reduction_idem_mul 1
    simpa [y, sub_mul] using star_mem_Ô (h_ker_mul q _ h_red)
  -- The character is `r ↦ 𝔪.primAddChar (r ⬝ᵥ 𝔪.reduction ∘ u)` for the integral vector
  -- `u = 𝔪.generator * conj x`.
  let u : n' × n → Ô E := fun q ↦ ⟨𝔪.generator * star (x q),
    h_ker_mul q ⟨𝔪.generator, 𝔪.generator_spec.1⟩ (by simp [generator_spec])⟩
  have h_part : x + y = star (idem 𝔪.places • 𝔪.generator⁻¹.val • Subtype.val ∘ u) := by
    ext; simp [y, u]
  -- The translate is a multiple of the operator of that character applied to the vacuum.
  let W := V.hom V'
  have h_translate : W.ϱ (finVec x) W.vacElem =
      semichar y • selfDualAddChar E (half * star y ⬝ᵥ x) •
        schrodingerOp W 𝔪.places (𝔪.liftFn fun r ↦ 𝔪.primAddChar (r ⬝ᵥ 𝔪.reduction ∘ u))
          W.vacElem := calc
    _ = semichar y • W.ϱ (finVec x) (W.ϱ (finVec y) W.vacElem) := by
      conv_lhs => rw [← finHeisenbergOp_vacElem hy]
      simp [W, finHeisenbergOp]
    _ = semichar y • selfDualAddChar E (half * star y ⬝ᵥ x) • W.ϱ (finVec (x + y)) W.vacElem := by
      rw [rho_finVec_rho_finVec]
    _ = _ := by rw [schrodingerOp_char_eq_translate_projOn, projOn_vacElem, h_part]
  have h_lift : (fun r : n' × n → 𝔪.ResidueRing ↦ 𝔪.primAddChar (r ⬝ᵥ 𝔪.reduction ∘ u)) =
    (fun T ↦ 𝔪.primAddChar (matrixToVec T ⬝ᵥ 𝔪.reduction ∘ u)) ∘ vecToMatrix := rfl
  rw [h_translate, h_lift, ← modDatum_vacVector, modDatum_eq_sum]
  -- The scalars `semichar y`, `selfDualAddChar E (half * star y ⬝ᵥ x)` and the values of
  -- `𝔪.primAddChar` are all values of `selfDualAddChar`.
  have h_psi : ∀ r : 𝔪.ResidueRing, ∃ a : 𝔸f E, 𝔪.primAddChar r = selfDualAddChar E a :=
    𝔪.reduction_surjective.forall.2 fun b ↦ ⟨_, 𝔪.primAddChar_reduction b⟩
  choose a ha using h_psi
  simp only [ha, Finset.smul_sum, smul_smul, semichar, ← AddChar.map_add_eq_mul]
  -- So `z T` is the sum of the arguments of the three scalars at `T`.
  exact ⟨fun T ↦ traceOneAdele * half * star y ⬝ᵥ y +
    (half * star y ⬝ᵥ x + a (matrixToVec T ⬝ᵥ 𝔪.reduction ∘ u)), rfl⟩

end ResidueDataApi

end New
