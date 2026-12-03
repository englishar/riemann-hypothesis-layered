module

public import Strip.Lib.Weil.DualPair.FiniteAction
import Strip.Lib.Weil.Construction.CanonicalTheta
import Strip.Lib.Weil.DualPair.WeilAction
public import Strip.Lib.Weil.DualPair.KernelLaws
public import Twist.Lib.Weil.DualPair.Defs
public import Twist.Lib.Weil.MixedModel.NamedData

/-! # `Strip.Lib.Weil.DualPair.KernelLaws`: `Twist` part

The `Twist`-layer declarations of `Strip.Lib.Weil.DualPair.KernelLaws`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Weil.DualPair.KernelLaws` for the overview. -/

@[expose] public section

noncomputable section

section KernelLaws

namespace New

open NumberField Matrix MvPolynomial ComplexConjugate WeilData Space Fock Weil CoordChange Modulus
  Fintype Function Pi Ideal.Quotient

variable {E : Type} [Field E] [CMType E]
  {n n' n₁ n₂ : Type _} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype n₁]
  [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [WeilData E] {s : n → ℤˣ} {s' : n' → ℤˣ}
  {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} (S : Space E n s) (T : Space E n' s') (a b : AutChar E)
  (𝔪 : Modulus E) (V : Space E n₁ s₁)

omit [WeilData E] in
@[simp]
lemma Modulus.factor_reductionGL {𝔪 𝔫 : Modulus E} {h : 𝔫.ideal ≤ 𝔪.ideal} {k : stdLevel E n} :
    (reductionGL 𝔫 k).val.map (factor h) = (reductionGL 𝔪 k).val :=
  Matrix.ext fun i j ↦ by simp [reductionGL]

/-! ### Passing to a smaller ideal -/

variable {S T a b 𝔪}

omit [WeilData E] in
/-- For a CM field `E`, moduli `𝔪` and `𝔪'` with `𝔪'.ideal ≤ 𝔪.ideal`, a set `R` of finite places
such that `𝔪.places ∪ R = 𝔪'.places`, a finite index type `ι`, and a function `Ψ` on `ι`-tuples
over `𝔪.ResidueRing`, multiplying `𝔪.liftFn Ψ` by the box indicator `boxIndicator ι R` gives the
lift at `𝔪'` of `Ψ` composed with the reduction map `factor h`. -/
private lemma liftFn_mul_boxIndicator {ι : Type _} [Fintype ι] {𝔪' : Modulus E}
    (h : 𝔪'.ideal ≤ 𝔪.ideal) {R : Set (FinPlace E)}
    (h_union : 𝔪.places ∪ R = 𝔪'.places) (Ψ : (ι → 𝔪.ResidueRing) → ℂ) :
    𝔪.liftFn Ψ * boxIndicator ι R =
      𝔪'.liftFn fun x : ι → 𝔪'.ResidueRing ↦ Ψ (factor h ∘ x) := by
  have h_sub : 𝔪.places ⊆ 𝔪'.places := h_union ▸ Set.subset_union_left
  funext x
  have h_int : (∀ i : ι, idem 𝔪'.places * x i ∈ Ô E) ↔
      (∀ i : ι, idem 𝔪.places * x i ∈ Ô E) ∧ x ∈ integralBox ι R := by
    simp [← h_union, idem_mul_mem_Ô, mem_integralBox, or_imp, forall_and]
  simp only [Pi.mul_apply, liftFn_apply, boxIndicator_apply]
  by_cases hx : ∀ i : ι, idem 𝔪'.places * x i ∈ Ô E
  · obtain ⟨hx_old, hx_new⟩ := h_int.1 hx
    -- The parts of `x` at the two sets of places agree modulo `𝔪`.
    have h_red (i : ι) : 𝔪.reduction ⟨idem 𝔪.places * x i, hx_old i⟩ =
        factor h (𝔪'.reduction ⟨idem 𝔪'.places * x i, hx i⟩) := by
      simpa using 𝔪.reduction_congr fun w hw ↦ by simp [hw, h_sub hw]
    simp [dite_eq_left hx, dite_eq_left hx_old, ite_eq_left hx_new, h_red, Function.comp_def]
  · -- Either `x` is not integral at `𝔪.places`, or it lies outside the box at `R`.
    obtain hx_old | hx_new := not_and_or.1 (mt h_int.2 hx)
    · rw [dite_eq_right hx, dite_eq_right hx_old, zero_mul]
    · rw [dite_eq_right hx, ite_eq_right hx_new, mul_zero]

/-- If the ideal 𝔪′ is contained in 𝔪, the datum modulo 𝔪′ given by the pullback of Ψ under
reduction to O_E/𝔪 and by the real Fock vector v equals the datum modulo 𝔪 given by Ψ and v. -/
lemma modDatum_factor {𝔪' : Modulus E} (h : 𝔪'.ideal ≤ 𝔪.ideal) (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)
    (v : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E (homSigns s s')))) :
    modDatum S T 𝔪' (fun x : Matrix n' n 𝔪'.ResidueRing ↦ Ψ (x.map (factor h))) v =
      modDatum S T 𝔪 Ψ v := by
  -- The box function at the new places `R` names a projection that fixes the vacuum, so by
  -- `schrodingerOp_union` the right side is named at `𝔪'.places` by `𝔪.liftFn _` times this box
  -- function.
  let R : Set (FinPlace E) := 𝔪'.places \ 𝔪.places
  have h_sub : 𝔪.places ⊆ 𝔪'.places := fun w hw ↦ h.trans hw
  have h_union : 𝔪.places ∪ R = 𝔪'.places := Set.union_sdiff_cancel h_sub
  have h_conj : (𝔪.places ∪ R).IsConjDisjoint := by simpa [h_union] using 𝔪'.isConjDisjoint_places
  have h_diff : R.IsConjDisjoint :=
    𝔪'.isConjDisjoint_places.mono Set.sdiff_subset (Set.preimage_mono Set.sdiff_subset)
  have h_lift : 𝔪.liftFn (Ψ ∘ vecToMatrix) * boxIndicator (n' × n) R =
      𝔪'.liftFn ((fun X : Matrix n' n 𝔪'.ResidueRing ↦ Ψ (X.map (factor h))) ∘ vecToMatrix) :=
    liftFn_mul_boxIndicator h h_union (Ψ ∘ vecToMatrix)
  rw [modDatum, modDatum, ← h_lift, ← h_union,
    schrodingerOp_union _ h_conj disjoint_sdiff_self_right,
    schrodingerOp_boxIndicator h_diff, projOn_vacElem]

/-! ### Relabelling, and the seesaw identity for a standard space split into blocks -/

/-- The theta kernel θ[Ψ, P](g, h) is unchanged when the coordinates of S and T are relabelled
by sign-compatible bijections e, e′ and Ψ, P, g, h are relabelled accordingly. -/
lemma modKernel_reindex (e : n ≃ n₁) (he : s ∘ e.symm = s₁) (e' : n' ≃ n₂) (he' : s' ∘ e'.symm = s₂)
    (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) (g : G E s)
    (h : G E s') :
    modKernel (S.reindex (t := s₁) e he) (T.reindex (t := s₂) e' he') a b 𝔪
        (fun x : Matrix n₂ n₁ 𝔪.ResidueRing ↦ Ψ (x.submatrix e' e)) (renameRowsCols e' e P)
        (G.reindex e he g) (G.reindex e' he' h) =
      modKernel S T a b 𝔪 Ψ P g h := by
  subst he he'
  -- View the relabelled space as the sum of `S.hom T` and the zero space `V₀`, on which the
  -- trivial datum has theta value `1`; then `θ`, `ω` and the data are multiplicative.
  let S' : Space E n₁ (s ∘ e.symm) := S.reindex e rfl
  let T' : Space E n₂ (s' ∘ e'.symm) := T.reindex e' rfl
  let g' : G E (s ∘ e.symm) := G.reindex e rfl g
  let h' : G E (s' ∘ e'.symm) := G.reindex e' rfl h
  let ε : (n' × n) ⊕ Empty ≃ n₂ × n₁ := .trans (.sumEmpty ..) (e'.prodCongr e)
  let V₀ : Space E Empty 1 := stdSpace E Empty
  let f₀ : 𝒮 V₀ :=
    V₀.integrated (polyVector (realSigns E 1) 1) (V₀.schrodingerOp 𝔪.places (𝔪.liftFn 1) V₀.vacElem)
  have h_one : V₀.θ (V₀.ω 1 f₀) = 1 := by
    simp [f₀, liftFn_one, schrodingerOp_boxIndicator 𝔪.isConjDisjoint_places, theta_apply,
      vacElem_apply_eq_prod_lineTheta, funext_iff]
  have h_signs : homSigns (s ∘ e.symm) (s' ∘ e'.symm) ∘ ε = homSigns s s' ⊕ᵥ 1 := by
    simp [ε, funext_iff, pairSign]
  have h_point : (S'.hom T').x.val.submatrix ε ε = fromBlocks (S.hom T).x 0 0 V₀.x := by
    simp [S', T', ε, ← ext_iff, hom, Space.reindex]
  have h_group : (G.onHom (g', h')).adeleMatrix.submatrix ε ε =
      fromBlocks (G.onHom (g, h)).adeleMatrix 0 0 (1 : G E (1 : Empty → ℤˣ)).adeleMatrix := by
    simp [g', h', ε, ← ext_iff, ← map_inv]
  -- The product of the datum with the trivial one is the relabelled datum.
  have h_datum : boxProd (V := S'.hom T') h_signs
        (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) f₀ =
      modDatum S' T' 𝔪 (fun x : Matrix n₂ n₁ 𝔪.ResidueRing ↦ Ψ (x.submatrix e' e))
        (polyVector (realSigns E (homSigns (s ∘ e.symm) (s' ∘ e'.symm)))
          (renameRowsCols e' e P)) := by
    simp only [modDatum, f₀, boxProd_integrated_schrodingerOp_liftFn, map_one, Pi.one_apply,
      mul_one]
    rfl
  have h_char : pairChar a b (g', h') = pairChar a b (g, h) := by
    simp [g', h', G.det, U.det, ← G.adeleMatrix.eq_1]
  simp only [modKernel, pairTheta, pairWeil_apply, map_smul]
  rw [h_char, ← h_datum, omega_boxProd _ h_group, theta_boxProd _ h_point, h_one, mul_one]

end New

end KernelLaws

end
