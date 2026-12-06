module

public import Strip.New.Strip.Cover.TubeB2
public import Strip.New.Strip.Cover.TubeDet

set_option autoImplicit false

/-! # (MB) Corollary B′: a Löwner net on `1 + G̃⁻¹`

`subPieces_of_loewnerNet` / `tubeMass_le_classσ_loewnerNet_sum` with `dualGram` replaced by the
Fix-invariant `1 + G̃(y)⁻¹` (`G̃ = Φ_Eᴴ Φ_E`, `phiGramInv = G̃⁻¹`). On the `j`-th piece
`G̃⁻¹ ≤ Q_j := 2P_j − 1`, so B1 is `h_gram` of `tubeMass_le_of_fibre_chol` with `C = 4ρ′²`.

* **`one_le_one_add_phiGramInv`**: `1 ≤ 1 + G̃⁻¹`.
* **`subPieces_of_phiNet`**: disjoint measurable pieces covering `A`, `G̃⁻¹ ≤ 2P_j − 1` on piece `j`,
  `det(1 + (2P_j − 1)) ≤ 2^ϱ e^κ`.
* **`tubeMass_le_phiNet_sum`**: for any fibre bound `K` on `A`,
  `μ⁻¹ 𝔳 tubeMeas(A) ≤ #N · M` once `μ⁻¹ 𝔳 K (4πρ′²)^{#(a<c)} (2^ϱ e^κ)^ϱ |I| ≤ M`.
-/

@[expose] public section

noncomputable section
open MeasureTheory Matrix Matrix.Norms.L2Operator
open scoped ComplexOrder MatrixOrder ENNReal

namespace New.Strip34.Cover
open New.RealPlace New.BesselSystem Shape New.ShearHaar

variable {𝔰 : Shape}

lemma phiGramInv_eq_gram (z : 𝔰.G₁) :
    (phiE z * phiGramInv z)ᴴ * (phiE z * phiGramInv z) = phiGramInv z := by
  rw [conjTranspose_mul, phiGramInv_isHermitian, Matrix.mul_assoc, ← Matrix.mul_assoc (phiE z)ᴴ,
    mul_phiGramInv, Matrix.mul_one]

lemma posSemidef_phiGramInv (z : 𝔰.G₁) : (phiGramInv z).PosSemidef := by
  have := posSemidef_conjTranspose_mul_self (phiE z * phiGramInv z)
  rwa [phiGramInv_eq_gram] at this

lemma one_le_one_add_phiGramInv (z : 𝔰.G₁) : 1 ≤ 1 + phiGramInv z := by
  rw [Matrix.le_iff, add_sub_cancel_left]; exact posSemidef_phiGramInv z

lemma continuous_one_add_phiGramInv :
    Continuous fun z : 𝔰.G₁ => 1 + phiGramInv z :=
  continuous_const.add continuous_phiGramInv

/-- The sub-piece of `A` at the net point `P` (before disjointification), for `1 + G̃⁻¹`. -/
def netCellG (A : Set 𝔰.G₁) (P : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) : Set 𝔰.G₁ :=
  {y | y ∈ A ∧ (2⁻¹ : ℂ) • P ≤ 1 + phiGramInv y ∧ 1 + phiGramInv y ≤ (2 : ℂ) • P}

lemma measurableSet_netCellG {A : Set 𝔰.G₁} (hA : MeasurableSet A)
    (P : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) : MeasurableSet (netCellG A P) := by
  have e : netCellG A P = A ∩ ({y | (2⁻¹ : ℂ) • P ≤ 1 + phiGramInv y} ∩
      {y | 1 + phiGramInv y ≤ (2 : ℂ) • P}) := by
    ext y; simp only [netCellG, Set.mem_inter_iff, Set.mem_setOf_eq]
  rw [e]
  exact hA.inter ((isClosed_le continuous_const continuous_one_add_phiGramInv).measurableSet.inter
    (isClosed_le continuous_one_add_phiGramInv continuous_const).measurableSet)

/-- The `j`-th disjointified piece. -/
def netPieceG (A : Set 𝔰.G₁) {N : Finset (Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)}
    (e : Fin N.card ≃ N) (j : Fin N.card) : Set 𝔰.G₁ :=
  netCellG A (e j) \ ⋃ j' ∈ {j' : Fin N.card | j' < j}, netCellG A (e j')

/-- **Theorem 5.2 for `1 + G̃⁻¹`.** -/
theorem subPieces_of_phiNet {A : Set 𝔰.G₁} (hA : MeasurableSet A) {K : ℝ}
    (hK : ∀ y ∈ A, (1 + phiGramInv y).det.re ≤ Real.exp K)
    {N : Finset (Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)} (hN : LoewnerNet 𝔰.ϱ K N)
    (e : Fin N.card ≃ N) :
    (∀ j, MeasurableSet (netPieceG A e j)) ∧
      Pairwise (fun i j ↦ Disjoint (netPieceG A e i) (netPieceG A e j)) ∧
      A = ⋃ j, netPieceG A e j ∧
      ∀ j, (∀ y ∈ netPieceG A e j, phiGramInv y ≤ (2 : ℂ) • (e j : Matrix _ _ ℂ) - 1) ∧
        ((1 : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) + ((2 : ℂ) • (e j : Matrix _ _ ℂ) - 1)).det.re ≤
          2 ^ 𝔰.ϱ * Real.exp K := by
  refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_, ?_, fun j ↦ ⟨fun y hy ↦ ?_, ?_⟩⟩
  · exact (measurableSet_netCellG hA _).diff
      (MeasurableSet.biUnion (Set.to_countable _) fun j' _ ↦ measurableSet_netCellG hA _)
  · rcases lt_or_gt_of_ne hij with h | h
    · refine Set.disjoint_left.2 fun y hyi hyj ↦ hyj.2 ?_
      exact Set.mem_biUnion (x := i) h hyi.1
    · refine Set.disjoint_left.2 fun y hyi hyj ↦ hyi.2 ?_
      exact Set.mem_biUnion (x := j) h hyj.1
  · ext y
    constructor
    · intro hy
      obtain ⟨P', hP', h1, h2⟩ := hN.cover (1 + phiGramInv y) (one_le_one_add_phiGramInv y)
        (hK y hy)
      have hex : ∃ j : Fin N.card, y ∈ netCellG A (e j) :=
        ⟨e.symm ⟨P', hP'⟩, by simp [netCellG, hy, h1, h2]⟩
      classical
      have hexn : ∃ n, ∃ h : n < N.card, y ∈ netCellG A (e ⟨n, h⟩) := by
        obtain ⟨i, hi⟩ := hex; exact ⟨i, i.2, hi⟩
      obtain ⟨hjlt, hj⟩ := Nat.find_spec hexn
      refine Set.mem_iUnion.2 ⟨⟨Nat.find hexn, hjlt⟩, hj, ?_⟩
      simp only [Set.mem_iUnion, not_exists]
      intro j' hj' hy'
      exact Nat.find_min hexn (Fin.lt_def.1 hj') ⟨j'.2, hy'⟩
    · intro hy
      obtain ⟨j, hj, -⟩ := Set.mem_iUnion.1 hy
      exact hj.1
  · have h2 := hy.1.2.2
    rw [Matrix.le_iff] at h2 ⊢
    have : (2 : ℂ) • (e j : Matrix _ _ ℂ) - 1 - phiGramInv y =
        (2 : ℂ) • (e j : Matrix _ _ ℂ) - (1 + phiGramInv y) := by abel
    rwa [this]
  · have e1 : (1 : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) + ((2 : ℂ) • (e j : Matrix _ _ ℂ) - 1) =
        (2 : ℂ) • (e j : Matrix _ _ ℂ) := by abel
    rw [e1, det_smul, Fintype.card_fin]
    have hP := hN.det_le _ (e j).2
    have hre : ((2 : ℂ) ^ 𝔰.ϱ * (e j).1.det).re = 2 ^ 𝔰.ϱ * (e j).1.det.re := by
      rw [show (2 : ℂ) ^ 𝔰.ϱ = ((2 ^ 𝔰.ϱ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
    rw [hre]
    exact mul_le_mul_of_nonneg_left hP (by positivity)

/-- **Corollary B′ (net sum)**: the (MB) row for `A ⊆ frameBox ρ′` with `det(1 + G̃⁻¹) ≤ e^κ` on `A`,
for any fibre bound `K` on `A`. No `dualGram`, no slice hypothesis. -/
theorem tubeMass_le_phiNet_sum {b : ℝ} {f : ℕ} (X : BesselSystem 𝔰 b f) {A : Set 𝔰.G₁}
    (hA : MeasurableSet A) {ρ' : ℝ} (hAρ : A ⊆ frameBox ρ') {κ : ℝ}
    (hκ : ∀ y ∈ A, (1 + phiGramInv y).det.re ≤ Real.exp κ)
    {N : Finset (Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)} (hN : LoewnerNet 𝔰.ϱ κ N)
    {K : ℝ≥0∞} (h_fibre : ∀ y : 𝔰.G₁, ∫⁻ u : besselU0 (T := 𝔰.middleGram (1 : ℂ)),
      A.indicator 1 (u * y) ∂𝔰.besselHaar₀ ≤ K) (μB 𝔳 : ℝ≥0∞) {M : ℝ}
    (hnum : μB⁻¹ * 𝔳 * (K * .ofReal ((Real.pi * (4 * ρ' ^ 2)) ^
        Fintype.card {p : Fin (𝔰.ϱ + 1) × Fin (𝔰.ϱ + 1) // p.1 < p.2} *
        (2 ^ 𝔰.ϱ * Real.exp κ) ^ 𝔰.ϱ) * Fintype.card X.Index) ≤ ENNReal.ofReal M) :
    μB⁻¹ * 𝔳 * tubeMeas X A 1 .univ ≤ (N.card : ℝ≥0∞) * ENNReal.ofReal M := by
  classical
  set e : Fin N.card ≃ N := N.equivFin.symm
  obtain ⟨hmeas, hdisj, hcover, hpiece⟩ := subPieces_of_phiNet hA hκ hN e
  have hpc : ∀ j, μB⁻¹ * 𝔳 * tubeMeas X (netPieceG A e j) 1 .univ ≤ ENNReal.ofReal M := by
    intro j
    obtain ⟨hQle, hdet⟩ := hpiece j
    set Q := (2 : ℂ) • ((e j : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)) - 1
    have hQ : Q.PosSemidef := posSemidef_two_smul_sub_one (hN.one_le _ (e j).2)
    have hsub : netPieceG A e j ⊆ A := fun y hy => hy.1.1
    have hQ1 : Q ≤ 1 + Q := by rw [Matrix.le_iff, add_sub_cancel_right]; exact PosSemidef.one
    refine tubeMass_le_of_fibre_chol X (hmeas j) hQ (C := 4 * ρ' ^ 2) (K := K) (by positivity) ?_ ?_ μB 𝔳 (le_trans ?_ hnum)
    · intro y hy s hs hsy c w
      refine (norm_sq_star_dotProduct_frameMatrix_le_phiE hs (hAρ (hsub hy)) (hAρ (hsub hsy))
        (hQle _ hsy) c w).trans ?_
      exact mul_le_mul_of_nonneg_left (qf_le_of_le hQ1 w) (by positivity)
    · intro y
      exact (lintegral_mono fun u => Set.indicator_le_indicator_of_subset hsub
        (fun _ => zero_le) _).trans (h_fibre y)
    · have hd0 : 0 ≤ (1 + Q).det.re :=
        (Complex.nonneg_iff.1 (PosDef.one.add_posSemidef hQ).det_pos.le).1
      gcongr
  have h := tubeMass_iUnion_le_card_mul X (netPieceG A e) hmeas hdisj (μB⁻¹ * 𝔳)
    (ENNReal.ofReal M) hpc
  rw [Fintype.card_fin] at h
  rw [hcover]
  exact h

end New.Strip34.Cover
