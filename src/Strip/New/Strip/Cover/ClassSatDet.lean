module

public import Strip.New.Strip.Cover.ClassSatA1
public import Strip.New.Strip.Cover.LiftSplitPiece

set_option autoImplicit false

/-! # Theorem A.4: the σ-free base determinant bound at `ρ+1` and radius `R_w + 2R_cap + 2`

`det_dualGram_le_of_base_slice_num` is hard-wired to `g` on the slice of radius `ρ D` and the Levi
radius `R_cap`. Theorem A produces `g ∈ 𝒯⁺` (`besselLength < ρ+1`) and the Levi radius
`R = R_w + 2R_cap + 2`. With `R² ≤ ρ^{10}` this gives

  `det P(u h g) ≤ T⁶ ρ^{86ϱ+56}`      (`det_dualGram_le_of_base_slice_num1`).

Exponent tally: `dfConst(ρ+1) ≤ 4^{2ϱ+1}ρ^{6ϱ+3}`, `leviBallBound ≤ ρ^{59ϱ+25}T³` (`12R⁶ ≤ ρ^{31}`),
the dual-frame determinant bound at `ρ+1`: `T³2^{18ϱ+25}ρ^{18ϱ+25}`; the powers of two `2^{22ϱ+27} ≤ ρ^{3ϱ+3}`. So
`83ϱ+53+3ϱ+3 = 86ϱ+56` (an earlier estimate `84ϱ+53` kept the `5^ϱ` and did not pay for `ρ+1`).
Fits both routes: `2n(86ϱ+56) ≤ 200n²` (letterBound), and the net count
`ϱ + ϱ² + 2ϱ(86ϱ+56) = 173ϱ²+113ϱ ≤ 192n²` (`fit_arith86`).
-/

@[expose] public section

noncomputable section

open Matrix

namespace New.Strip34.Cover

open New.RealPlace New.BesselSystem Shape New.ShearHaar

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁}

local notation "Mϱ" => Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ

lemma fit_arith86 (m : ℕ) : m + m ^ 2 + 2 * m * (86 * m + 56) ≤ 192 * (m + 1) ^ 2 := by
  nlinarith

/-- **Numeric σ-free base bound at `ρ+1`**, Levi radius `R` with `R² ≤ ρ^{10}`. -/
theorem det_dualGram_le_of_base_slice_num1 (B : SliceBase D γ) {ρ' : ℝ} {b : SliceBase D γ}
    {s : SliceShear D ρ' b} (c : CellInputP s) (hCE : ∀ x, c.CE x = CEk b x) (p : PieceIdx c)
    {R : ℝ} (hR0 : 0 ≤ R) (hR : R ^ 2 ≤ ρ D ^ 10)
    {u g : D.shape.G₁} (hu : u ∈ besselU0) (h : U (1 : Matrix D.shape.κ D.shape.κ ℂ))
    (hlev : InLeviBall ((((c.Qgl p)⁻¹ : GL (Fin D.shape.ϱ) ℂ)) : Mϱ) R u)
    (hg : g ∈ frameBox (ρ D + 1)) (hlen : besselLength (gramSection B.Z * g) ≤ ρ D + 1) :
    (dualGram (u * embedH h * g)).det.re ≤ T D γ ^ 6 * ρ D ^ (86 * D.shape.ϱ + 56) := by
  set r := ρ D with hr_def
  set m : ℕ := D.shape.ϱ
  have hb := thousand_le_b D
  have hbρ := b_le_ρ D
  have hr : (1000 : ℝ) ≤ r := hb.trans hbρ
  have hr1 : (1 : ℝ) ≤ r := by linarith
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hT := B.one_le_T
  have hT0 : (0 : ℝ) ≤ T D γ := by linarith
  have hn1 : (1 : ℝ) ≤ n D := by exact_mod_cast one_le_n D
  have hnr : 12 * ((m : ℝ) + 1) ^ 2 ≤ r := by
    have e : ((m : ℝ) + 1) = n D := by simp [m, n_eq D]
    rw [e]; nlinarith [n_sq_le_ρ (D := D)]
  have hρ3 : 3 * ((m : ℝ) + 1) ^ 2 ≤ r + 1 := by nlinarith
  have hmain := det_dualGram_le_of_base_slice B hR0 hρ3 hu h hlev hg hlen
  have hs2 : r + 1 ≤ 2 * r := by linarith
  -- the factors
  have hdf : dfConst D.shape (r + 1) ≤ 4 ^ (2 * m + 1) * r ^ (6 * m + 3) := by
    refine (dfConst_le (by linarith)).trans ?_
    calc (12 * ((m : ℝ) + 1) ^ 2 * (r + 1) ^ 2) ^ (2 * m + 1) ≤ (r * (2 * r) ^ 2) ^ (2 * m + 1) := by
          gcongr
      _ = 4 ^ (2 * m + 1) * r ^ (6 * m + 3) := by ring
  have hd := det_one_add_Qgl_inv_le c hCE p
  have hXi := Xi_le_rho (D := D)
  have hdle : 2 ^ m * (Xi D ^ (m + 1) * T D γ) ≤ r ^ m * ((r ^ 8) ^ (m + 1) * T D γ) := by
    have hXi0 : 0 ≤ Xi D := le_trans zero_le_one one_le_Xi
    gcongr; linarith
  have hlbb := leviBallBound_le_num (𝔰 := D.shape) _ hR (one_le_pow₀ hr1) (hd.trans hdle)
  have hlbb' : leviBallBound D.shape ((((c.Qgl p)⁻¹ : GL (Fin D.shape.ϱ) ℂ)) : Mϱ) R ≤
      r ^ (m + 1) * (r ^ 31) ^ m * (r ^ m * ((r ^ 8) ^ (m + 1) * T D γ)) ^ 3 := by
    refine hlbb.trans ?_
    have h3 : 3 * ((m : ℝ) + 1) ^ 2 ≤ r := by nlinarith
    have h12 : 12 * (r ^ 10) ^ 3 ≤ r ^ 31 := by
      have : (r ^ 10) ^ 3 = r ^ 30 := by ring
      rw [this, show r ^ 31 = r * r ^ 30 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    gcongr
  have hTp : T D γ ^ 3 * (r + 1) ^ (18 * (m + 1) + 7) ≤
      T D γ ^ 3 * (2 ^ (18 * m + 25) * r ^ (18 * m + 25)) := by
    gcongr
    calc (r + 1) ^ (18 * (m + 1) + 7) ≤ (2 * r) ^ (18 * (m + 1) + 7) := by gcongr
      _ = 2 ^ (18 * m + 25) * r ^ (18 * m + 25) := by ring
  have h2 : (2 : ℝ) ^ (22 * m + 27) ≤ r ^ (3 * m + 3) := by
    calc (2 : ℝ) ^ (22 * m + 27) ≤ 2 ^ (27 * m + 27) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = (2 ^ 9) ^ (3 * m + 3) := by rw [← pow_mul]; congr 1; ring
      _ ≤ r ^ (3 * m + 3) := by gcongr; linarith
  have h4 : (4 : ℝ) ^ (2 * m + 1) = 2 ^ (4 * m + 2) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; ring
  calc (dualGram (u * embedH h * g)).det.re
      ≤ (4 ^ (2 * m + 1) * r ^ (6 * m + 3)) *
          (r ^ (m + 1) * (r ^ 31) ^ m * (r ^ m * ((r ^ 8) ^ (m + 1) * T D γ)) ^ 3) *
          (T D γ ^ 3 * (2 ^ (18 * m + 25) * r ^ (18 * m + 25))) := by
        refine hmain.trans (mul_le_mul (mul_le_mul hdf hlbb' (leviBallBound_nonneg _ _)
          (by positivity)) hTp (by positivity) (by positivity))
    _ = 2 ^ (22 * m + 27) * (T D γ ^ 6 * r ^ (83 * m + 53)) := by rw [h4]; ring
    _ ≤ r ^ (3 * m + 3) * (T D γ ^ 6 * r ^ (83 * m + 53)) := by gcongr
    _ = T D γ ^ 6 * r ^ (86 * m + 56) := by ring

end New.Strip34.Cover
