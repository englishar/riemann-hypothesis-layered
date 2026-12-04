module

import Mathlib.Data.Rat.Cast.OfScientific
public import Strip.Lib.Weil.CompactLift.ThetaKernelDefs
public import Strip.New.UpperBound.Objects.LabelsAndIndexTypes
public import Strip.Lib.General.LinearAlgebra.TensorChains
import Twist.Lib.General.LinearAlgebra.BlockEmbeddings
import Twist.Lib.Shimura.HeckeTower.HeckeData
import Strip.New.Reduction.Data.Sizes
public import Twist.New.UpperBound.Objects.LiftChains

/-! # `Strip.New.UpperBound.Objects.LiftChains`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.New.UpperBound.Objects.LiftChains`, split out of it in the layered
refactor (stage 3). See `Strip.New.UpperBound.Objects.LiftChains` for the overview. -/

@[expose] public section

noncomputable section

namespace New.Data

open Parameters Real Finset Subgroup Fintype Function Embedding

variable {P : Parameters} {D : Data P} (i : Fin 2) {w : FinPlace D.E} {n : Type} [Fintype n]
  [DecidableEq n]

/-! ### The principal level and the orders of stabilisers -/

variable {K : Subgroup (Gf D.E n)}

/-- For the standard definite hermitian space on an index set `n` with at most `2 * D.n D.m`
elements, a subgroup K of the stabiliser of the standard lattice and any finite adelic g, the
stabiliser of gK in the rational unitary group has order dividing `New.Data.chosenGroupOrder`.

A consequence of a unitary variant of Minkowski's lemma on integral matrices of finite order. -/
lemma card_classAut_dvd_chosenGroupOrder (hn : Fintype.card n ≤ 2 * D.n D.m)
    (hK : K ≤ stdLevel D.E n) (g : Gf D.E n) :
    Nat.card (classAut stdRatPoints K g) ∣ D.chosenGroupOrder := by
  -- Conjugate by `g⁻¹` into `K ≤ stdLevel`, then reduce at the chosen places.
  let conj : Gf D.E n →* Gf D.E n := (MulAut.conj g⁻¹).toMonoidHom
  have h_le : classAut stdRatPoints K g ≤ (stdLevel D.E n).comap conj :=
    inf_le_right.trans (comap_mono hK)
  let red : classAut stdRatPoints K g →*
      ∀ x : (i : Fin 2) × D.ChosenPlace i, GL n (ResField (D.chosenPlace x)) :=
    (stdLevel.reduceFamily D.chosenPlace).comp
      ((conj.subgroupComap (stdLevel D.E n)).comp (inclusion h_le))
  -- The kernel lies in the stabiliser for `D.chosenLevel`, which is trivial.
  have h_inj : Injective red := (injective_iff_map_eq_one red).2 fun ⟨γ, hγ_rat, hγ_K⟩ h_red ↦ by
    have h_mem : γ ∈ classAut stdRatPoints D.chosenLevel g :=
      ⟨hγ_rat, mem_levelOf.2 ⟨hK hγ_K, h_red⟩⟩
    exact Subtype.ext (by simpa [D.classAut_eq_bot_of_le_chosenLevel le_rfl hn g] using h_mem)
  have h_rank : 2 * D.n D.m ≤ D.r * D.t := D.nat_le_of_hasLogBound
  exact (card_dvd_of_injective _ h_inj).trans (D.card_GL_dvd_chosenGroupOrder (hn.trans h_rank))

end New.Data

end
