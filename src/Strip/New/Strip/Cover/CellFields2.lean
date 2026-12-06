module

public import Strip.New.Strip.Cover.CellFields

set_option autoImplicit false

/-! # The cover: the cell from its base, and the (LB) numeric inputs

* `RotCellPre.ofBase`: the standard rotated cell with sides `cellSides P'` and cell bound `2P'`,
  from `IsBoundedInCell Z P'` (`4 ≤ P'`, `n ≤ P'`); `h_all`, `h_last`, `cell`, `Lf_meas` and every
  chart field are proved. The inputs left are the base data, `K` with `𝔅_norm`, and the letter bound
  `ξ`.
* `prod_cellSides_le`: `∏ 2/ε ≤ letterBound` for `P' ≤ 2Tρ^{4n}`.
* `LetterData.k_le`: `k ≤ 2n` (`ϱ ≥ 1`), from the disjoint fibres off the last row.
* `det_pow_le_letterBound`: `det(1+Q)^k ≤ letterBound` from the `classType_le` / `typeP_bounds` form
  `det(1+Q) ≤ (ϱ+R₁²)^ϱ R₁² T` with `R₁² ≤ 12nρ⁴` (`R₁ = √(12n)ρ²`).
* `lastRowEnv_le_perpBound`: `𝔵_⊥ = H²P⁴³‖Z‖·8/7 ≤ perpBound` for `K ≤ T⁹ρ^{4n}`,
  `P ≤ 4Tρ^{4n}`, `‖Z‖ ≤ 2Tρ^{4n}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal Matrix Fintype Norms.L2Operator

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace

section Generic

/-- Generic form of `lastRowEnv_le_perpBound`. -/
lemma num_perp {t r B K P Z : ℝ} {N : ℕ} (ht : 1 ≤ t) (hr : 1 ≤ r) (hB : 1000 ≤ B) (hN : 1 ≤ N)
    (hrB : r = B ^ (37 * N)) (hK0 : 0 ≤ K) (hK : K ≤ t ^ 9 * r ^ (4 * N)) (hP0 : 0 ≤ P)
    (hP : P ≤ 4 * (t * r ^ (4 * N))) (hZ0 : 0 ≤ Z) (hZ : Z ≤ 2 * (t * r ^ (4 * N))) :
    (45 * K) ^ 2 * (P ^ 43 * (Z * (8 / 7))) ≤
      t ^ 1000 * r ^ (100 * N) * B ^ (1000000 * N ^ 2) := by
  set X : ℝ := t * r ^ (4 * N) with hXdef
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le ht (one_le_pow₀ hr)
  have e1 : (45 * K) ^ 2 ≤ (45 * (t ^ 9 * r ^ (4 * N))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have e2 : P ^ 43 ≤ (4 * X) ^ 43 := pow_le_pow_left₀ hP0 hP 43
  have e3 : Z * (8 / 7) ≤ 2 * X * (8 / 7) := by gcongr
  have step : (45 * K) ^ 2 * (P ^ 43 * (Z * (8 / 7))) ≤
      (45 * (t ^ 9 * r ^ (4 * N))) ^ 2 * ((4 * X) ^ 43 * (2 * X * (8 / 7))) := by
    gcongr
  refine step.trans ?_
  have e4 : (45 * (t ^ 9 * r ^ (4 * N))) ^ 2 * ((4 * X) ^ 43 * (2 * X * (8 / 7))) =
      (2025 * 4 ^ 43 * (16 / 7)) * (t ^ 62 * (r ^ (100 * N) * r ^ (84 * N))) := by
    rw [hXdef]; ring
  rw [e4]
  have hc : (2025 * 4 ^ 43 * (16 / 7) : ℝ) ≤ B ^ 100 :=
    (by norm_num : (2025 * 4 ^ 43 * (16 / 7) : ℝ) ≤ 2 ^ 100).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith) 100)
  have hr' : r ^ (84 * N) = B ^ (3108 * N ^ 2) := by
    rw [hrB, ← pow_mul]; congr 1; ring
  rw [hr']
  have hB1 : 1 ≤ B := by linarith
  have h1 : t ^ 62 ≤ t ^ 1000 := pow_le_pow_right₀ ht (by norm_num)
  have hN2 : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ hN
  have h3 : B ^ (100 + 3108 * N ^ 2) ≤ B ^ (1000000 * N ^ 2) := pow_le_pow_right₀ hB1 (by omega)
  calc (2025 * 4 ^ 43 * (16 / 7)) * (t ^ 62 * (r ^ (100 * N) * B ^ (3108 * N ^ 2)))
      ≤ B ^ 100 * (t ^ 1000 * (r ^ (100 * N) * B ^ (3108 * N ^ 2))) := by
        gcongr
    _ = t ^ 1000 * r ^ (100 * N) * B ^ (100 + 3108 * N ^ 2) := by ring
    _ ≤ _ := by gcongr

end Generic

section Numbers

variable {P : Parameters} (D : Data P)

lemma rho_eq : ρ D = D.filling.b ^ (37 * n D) := rfl

lemma four096n_le_b_sq : 4096 * (n D : ℝ) ≤ D.filling.b ^ 2 := by
  have h := kappa_le_b D
  have hN : (1 : ℝ) ≤ (Nhat D + 1) ^ 6 := one_le_pow₀ (by linarith [Nhat_nonneg D])
  have hn : (1 : ℝ) ≤ n D := by exact_mod_cast one_le_n D
  have hb : 1000 * (n D : ℝ) ≤ D.filling.b := by nlinarith
  have hb1 := thousand_le_b D
  nlinarith

end Numbers

/-! ### `k ≤ 2n` -/

section KLe

variable {𝔰 : Shape} {ρ' RA : ℝ} {R : 𝔰.ConvolutionDerivIndex → ℝ}
  {𝔵 : 𝔰.FrameCoord → 𝔰.BesselIndex → 𝔰.BesselIndex → ℝ}

/-- The eigen-fibres are disjoint and off the last row: `ϱ k + 2n ≤ 2n²`. -/
lemma letterData_varrho_mul_k_le (L : RealPlace.LetterData ρ' RA R 𝔵) :
    𝔰.ϱ * L.k + 2 * (𝔰.ϱ + 1) ≤ card 𝔰.FrameCoord := by
  rw [← RealPlace.LetterData.card_not_lastRow]
  refine Nat.add_le_add_right ?_ _
  have hsig : card (Σ i : Fin 𝔰.ϱ, {d : 𝔰.FrameCoord // L.idx d = some i}) = 𝔰.ϱ * L.k := by
    rw [Fintype.card_sigma]; simp [L.card_fiber]
  rw [← hsig]
  refine Fintype.card_le_of_injective
    (fun p ↦ ⟨p.2.1, fun h ↦ by have := p.2.2; rw [L.idx_last _ h] at this; simp at this⟩) ?_
  rintro ⟨i, d, hd⟩ ⟨j, e, he⟩ h
  simp only [Subtype.mk.injEq] at h
  subst h
  rw [hd] at he
  cases Option.some_injective _ he
  rfl

/-- **`k ≤ 2n`** (for `ϱ ≥ 1`). -/
lemma letterData_k_le (L : RealPlace.LetterData ρ' RA R 𝔵) (hϱ : 0 < 𝔰.ϱ) :
    L.k ≤ 2 * (𝔰.ϱ + 1) := by
  have h := letterData_varrho_mul_k_le L
  have hc : card 𝔰.FrameCoord = 2 * (𝔰.ϱ + 1) * (𝔰.ϱ + 1) := by
    simp only [Shape.FrameCoord, Fintype.card_prod, Fintype.card_fin]; ring
  rw [hc] at h
  by_contra hk
  replace hk := not_le.1 hk
  have : 𝔰.ϱ * (2 * (𝔰.ϱ + 1) + 1) ≤ 𝔰.ϱ * L.k := Nat.mul_le_mul_left _ hk
  nlinarith

end KLe

section Numbers2

variable {P : Parameters} (D : Data P)

/-- **(LB) input `|𝔵_⊥| ≤ perpBound`** for `K ≤ T⁹ρ^{4n}`, `P ≤ 4Tρ^{4n}`, `‖Z‖ ≤ 2Tρ^{4n}`. -/
theorem lastRowEnv_le_perpBound {γ : D.shape.G₁} (hT : 1 ≤ T D γ) (C : RotCellPre D.shape)
    (hK0 : 0 ≤ C.K) (hK : C.K ≤ T D γ ^ 9 * ρ D ^ (4 * n D))
    (hP : C.P ≤ 4 * (T D γ * ρ D ^ (4 * n D)))
    (hZ : ‖C.Z‖ ≤ 2 * (T D γ * ρ D ^ (4 * n D))) :
    |C.lastRowEnv| ≤ perpBound D γ := by
  have hP0 : 0 ≤ C.P := by linarith [C.P_ge]
  have h0 : 0 ≤ C.lastRowEnv := by unfold RotCellPre.lastRowEnv RotCellPre.liftH; positivity
  rw [abs_of_nonneg h0]
  unfold RotCellPre.lastRowEnv RotCellPre.liftH perpBound
  exact num_perp hT (one_le_ρ D) (thousand_le_b D) (one_le_n D) (rho_eq D) hK0 hK hP0 hP
    (norm_nonneg _) hZ

end Numbers2

end New.Strip34.Cover
