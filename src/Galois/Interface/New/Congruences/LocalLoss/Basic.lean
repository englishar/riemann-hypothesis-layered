module

import Mathlib.Algebra.Azumaya.Basic
import Mathlib.RingTheory.TotallySplit
public import Strip.New.Reduction.Data.AdmissibleData
public import Galois.Interface.Lib.General.NumberTheory.PadicLimitsValuation
public import Galois.Interface.Lib.ClassField.Cohomology.ContinuousCocycles
public import Galois.Interface.Lib.GaloisRep.Main.LocalConditions
public import Galois.Interface.Lib.GaloisRep.Main.SelmerModules
public import Galois.Interface.Lib.General.NumberTheory.CoefficientRings

/-! # `Galois.Proof.New.Congruences.LocalLoss.Basic`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Galois.Proof.New.Congruences.LocalLoss.Basic`, split out of it in the layered
refactor (stage 3). See `Galois.Proof.New.Congruences.LocalLoss.Basic` for the overview. -/

@[expose] public section

noncomputable section

namespace New.Selmer

/-!
## Signs of embeddings, jump conditions of a main summand and the defect bound

* `New.Selmer.IsMainSummandWeights`: where the jumps of a main summand lie and how many are small or
  negative.

The numbers `D.k = D.r + 1 - D.m`, `D.halfGap = D.r ^ 8` (`r ^ 10` at `strip34`) (half the gap) and
`D.natB` are read off
the data.
-/

section MainSummandWeights

variable {E : Type*} [Field E] {P : Parameters} (D : Data P)

open scoped Classical in
/-- The sign of a complex embedding σ of E: 1 if σ is the embedding the CM type chooses at its
place, and −1 otherwise. -/
def cmSign [c : PlaceEmbedding E] (σ : E →+* ℂ) : ℤˣ :=
  if σ = c.Φ (NumberField.InfinitePlace.mk σ) then 1 else -1

/-- The conditions on the jumps `J σ` (a multiset of integers for each complex embedding `σ`) of a
main summand of rank `r` with a string of length `t`, for admissible data `D`: each jump is low or
near `∓w_j(σ)`, where `w_j = D.liftWeight j` is the weight of the `j`-th lift, `j ≤ D.m`; few jumps
have `|u| ≤ 2 halfGap²`, and at most `r` jumps at `σ` and `σ̄` together are negative. -/
structure IsMainSummandWeights (r t : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ) where
  /-- The rank `r` lies between `1` and `D.r`. -/
  rank_mem : r ∈ Set.Icc 1 D.r
  /-- The length `t` of the string is at most `D.t`. -/
  t_le : t ≤ D.t
  /-- For one `j ≤ m`, each jump `u` at an embedding `σ` is low, `Δ / 4 ≤ |u| ≤ 2 m Δ` with
  `Δ = D.gap = 2 halfGap`, or high: within `D.t` of `-w_j(σ)` if `σ` is in the CM type, of `w_j(σ)`
  otherwise. -/
  low_or_high : ∃ j ≤ D.m, ∀ σ : D.E →+* ℂ, ∀ u ∈ J σ,
    D.gap ≤ 4 * u.natAbs ∧ u.natAbs ≤ 2 * D.m * D.gap ∨
    |cmSign σ * u + D.liftWeight j (NumberField.InfinitePlace.mk σ)| ≤ D.t
  /-- At most `r m / k` jumps `u` at `σ` are small: `|u| ≤ 2 halfGap²`. -/
  card_small_le (σ : D.E →+* ℂ) : (J σ).countP (·.natAbs ≤ 2 * D.halfGap ^ 2) * D.k ≤ r * D.m
  /-- At most `r` jumps at `σ` and `σ̄` together are negative. -/
  card_neg_le (σ : D.E →+* ℂ) : (J σ).countP (· < 0) + (J (star σ)).countP (· < 0) ≤ r

/-- The crystalline loss of three natural numbers h, b, l: the l-adic valuation of the product of
(2b)! and P^(h³), where P is the product of the natural numbers k with
max(b − 30h³, 0) < k ≤ b + 30h³. -/
@[irreducible]
def crystallineLoss (h b l : ℕ) : ℕ :=
  padicValNat l
    ((2 * b).factorial * (∏ k ∈ Finset.Ioc (b - 30 * h ^ 3) (b + 30 * h ^ 3), k) ^ h ^ 3)

/-- The unit at `l` of the bound on the loss of a lift, for the data `D`:
`10⁶ (m/k) (natB v_l(M) + crystallineLoss halfGap natB l)`, where `v_l` is the `l`-adic valuation
and `M = D.M` is the product of the two level primes. -/
def defectBound (l : ℕ) : NNReal :=
  10 ^ 6 * (D.m / D.k * (D.natB * padicValNat l D.M + crystallineLoss D.halfGap D.natB l))

end MainSummandWeights

/-! ## Cocycles obeying the relations among the u(g) − 1, and summands of a lift -/

section CocyclesAndSummands

open Matrix LinearMap Module Submodule Finsupp Ideal

open scoped Pointwise

/-- The index sets of the summands of a lift: `r` for the main summand, and one point for each of
the `t` characters, which are `1 × 1` summands. -/
def SummandCoordIndex (r : Type) {t : ℕ} : Option (Fin t) → Type
  | none => r
  | .some _ => Unit

/-- Each index set `SummandCoordIndex r i` is finite if `r` is. -/
instance instFintypeSummandCoordIndex {r : Type} [inst : Fintype r] {t : ℕ} :
    ∀ i : Option (Fin t), Fintype (SummandCoordIndex r i)
  | none => inst
  | .some _ => PUnit.fintype

/-- Each index set `SummandCoordIndex r i` has decidable equality if `r` has. -/
instance instDecidableEqSummandCoordIndex {r : Type} [inst : DecidableEq r] {t : ℕ} :
    ∀ i : Option (Fin t), DecidableEq (SummandCoordIndex r i)
  | none => inst
  | .some _ => instDecidableEqPUnit

end CocyclesAndSummands

/-!
## Crystalline conditions above ℓ as relations on cocycles, and crystalline colength

* `New.Selmer.localChart`: a chosen identification of the decomposition group at `v` with an open
  subgroup of `Gal(ℚ̄_ℓ / ℚ_ℓ)`. It supplies actual local data for the universally quantified
  conditions `IsGoodAt`, `IsFiniteTypeAt`, `HasJumpsAt` and `PolyKillsAt` at the chosen place.

A relation is a finitely supported matrix-valued `f`, and `c` obeys it if `∑ γ, f γ • c γ = 0`.
`New.relationsOn Z` is the set of relations that hold on `Z`, `New.obeying R B` the module of
functions with values in `Bⁿ` that obey the relations `R`, and `New.relLength S T` the length of
`S / (S ⊓ T)`.
-/

section CrystallineConditions

variable (ℓ : ℕ) [ThePrime ℓ] {n : Type*} [Fintype n] [DecidableEq n]
  (E : Type) [Field E] [EmbeddedNumberField E] (v : placesDividing E ℓ) {O : CoeffRing ℓ}

/-- A chosen embedding Ω → ℚ̄_ℓ that induces the chosen place of Ω above v, together with the
homomorphism to Gal(ℚ̄_ℓ over ℚ_ℓ) from the decomposition group of that place that goes with it in
the sense of `New.GaloisRep.InducesPlace`. -/
instance localChart : GaloisRep.PadicPlaceEmbedding E (placeOver v.val) ℓ :=
  -- Membership of `v` in `placesDividing E ℓ` implies that `ℓ` has valuation less than 1
  -- at `placeOver v.1`. First choose an embedding inducing exactly that place, then use
  -- `exists_inducesPlace` to choose the compatible open embedding of its decomposition group.
  -- Both chosen maps are read off the type of `loc`.
  have loc :=
    (exists_inducesPlace E _
      (exists_comap_intQpBar_eq
        (v.1.isPlaceOver_placeOver.valuation_natCast_lt_one_iff.2 v.2)).choose_spec).choose_spec
  { isOpen_range := ⟨loc.2.1.isOpen_range⟩, inducesPlace := loc, .. }

variable {ℓ E} (u : Gal(Ω/E) →* Matrix n n O)

/-- The O-module Z_f at v: crystalline cocycles (`New.Period.crysCocycles`) of the decomposition
group of the chosen place above v, with values in O^n acted on through u. -/
def crysCocyclesAt : Submodule O (decompGroup Gal(Ω/E) (placeOver v.val) → n → ↑O) :=
  Period.crysCocycles
    (actionRep O (n → ↑O) (u.comp (decompGroup Gal(Ω/E) (placeOver v.val)).subtype))

/-- The linear relations that hold on the crystalline cocycles `New.Selmer.crysCocyclesAt v u` for
some v above ℓ, extended by zero from the decomposition group to relations on functions on
Gal(Ω/E). -/
def crysRelations : Set (Gal(Ω/E) →₀ Matrix n n O) :=
  ⋃ v : placesDividing E ℓ, Finsupp.mapDomain Subtype.val '' relationsOn (crysCocyclesAt v u)

end CrystallineConditions

end New.Selmer

end
