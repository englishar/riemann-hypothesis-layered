module

public import Strip.New.Strip.Cover.CellFields2

set_option autoImplicit false

/-! # (LB) from a Loewner piece

`L.Q = 2•P′ − 1` with `det P′ ≤ T³ρ^{19ϱ+25}` gives `det(1+Q)^k ≤ letterBound`.
-/

@[expose] public section

noncomputable section

open Matrix Fintype

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace

variable {P : Parameters} {D : Data P}

lemma num_det_gen150 {t r B d : ℝ} {N k eT eρ : ℕ} (ht : 1 ≤ t) (hr : 1 ≤ r) (hB : 1 ≤ B)
    (hd1 : 1 ≤ d) (hd : d ≤ t ^ eT * r ^ eρ) (hk : k ≤ 2 * N)
    (heT : 2 * N * eT ≤ 1000 * N) (heρ : 2 * N * eρ ≤ 200 * N ^ 2) :
    d ^ k ≤ t ^ (1000 * N) * r ^ (200 * N ^ 2) * B ^ (1000000 * N ^ 3) := by
  calc d ^ k ≤ d ^ (2 * N) := pow_le_pow_right₀ hd1 hk
    _ ≤ (t ^ eT * r ^ eρ) ^ (2 * N) := pow_le_pow_left₀ (by linarith) hd _
    _ = t ^ (2 * N * eT) * r ^ (2 * N * eρ) := by
        rw [mul_pow, ← pow_mul, ← pow_mul]; ring_nf
    _ ≤ t ^ (1000 * N) * r ^ (200 * N ^ 2) * 1 := by
        rw [mul_one]
        exact mul_le_mul (pow_le_pow_right₀ ht heT) (pow_le_pow_right₀ hr heρ)
          (by positivity) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (one_le_pow₀ hB) (by positivity)

/-- **(LB) at the re-frozen `letterBound` (`ρ^{200n²}`)**: `2n·eρ ≤ 200n²`. -/
theorem det_pow_le_letterBound_of_det200 {γ : D.shape.G₁} (hT : 1 ≤ T D γ) {RA : ℝ}
    {R : D.shape.ConvolutionDerivIndex → ℝ}
    {𝔵 : D.shape.FrameCoord → D.shape.BesselIndex → D.shape.BesselIndex → ℝ}
    (L : RealPlace.LetterData (ρ D) RA R 𝔵) {eT eρ : ℕ}
    (heT : 2 * n D * eT ≤ 1000 * n D) (heρ : 2 * n D * eρ ≤ 200 * n D ^ 2)
    (hdetQ : (1 + L.Q).det.re ≤ T D γ ^ eT * ρ D ^ eρ) :
    (1 + L.Q).det.re ^ L.k ≤ letterBound D γ := by
  have hdet : (1 + L.Q).det.re = ∏ i, (1 + L.lam i) :=
    det_one_add_re_eq_prod_eigen L.unitary L.unitary' L.eigen
  have hdet1 : 1 ≤ (1 + L.Q).det.re := by
    rw [hdet]
    exact Finset.prod_induction _ (fun x : ℝ ↦ 1 ≤ x)
      (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl
      (fun i _ ↦ by linarith [L.lam_nonneg i])
  unfold letterBound
  rcases Nat.eq_zero_or_pos D.shape.ϱ with h0 | hϱ
  · have : (1 + L.Q).det.re = 1 := by
      rw [hdet]
      have : IsEmpty (Fin D.shape.ϱ) := by rw [h0]; infer_instance
      rw [Finset.univ_eq_empty, Finset.prod_empty]
    rw [this, one_pow]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT) (one_le_pow₀ (one_le_ρ D)))
      (one_le_pow₀ (one_le_b D))
  exact num_det_gen150 hT (one_le_ρ D) (one_le_b D) hdet1 hdetQ (letterData_k_le L hϱ) heT heρ

end New.Strip34.Cover
