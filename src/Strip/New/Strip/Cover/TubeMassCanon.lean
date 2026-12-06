module

public import Strip.New.Strip.Cover.TubeMassK
public import Strip.New.Strip.Cover.LiftSplitChart
public import Strip.New.Strip.Cover.HAsubF
public import Strip.New.Strip.Cover.TubeB2
public import Strip.New.Strip.Cover.TubeSliceP
public import Strip.New.Strip.Cover.BoxConstRow
public import Strip.New.Strip.Cover.CanonicalZ0

set_option autoImplicit false

/-! # (MB-H) the tube-mass field of `split_of_tubeCapK` at the canonical base

* **`netCell_J_lenetCell_a`**, **`netCell_detZnetCell_𝔳_le`**: the net cell has
  `J = e^{0.1} ≤ 2`, `a = rowGS(realFrameGram γ)`, `|det Z|⁻² ≤ T`, hence `𝔳 ≤ T^{2n}ρ^{6n²}`.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Matrix.Norms.L2Operator
open scoped ENNReal

namespace New.Strip34.Cover

open New.RealPlace New.BesselSystem Shape New.ShearHaar

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁}

local notation "Mϱ" => Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ

section Cell

/-- The net cell's Jacobian is `e^{0.1} ≤ 2`. -/
lemma netCell'_J_le (B : SliceBase D γ) (hB : B.Z = realFrameGram γ) {K : ℝ}
    {N : Finset Mϱ} (hN : LoewnerNet D.shape.ϱ K N) (e : Fin N.card ≃ N)
    (hent : ∀ a : Fin (D.shape.ϱ + 1), baseA B.Z a ≤ √(n D : ℝ) * ρ D ^ 2)
    {S : Set D.shape.UnipotentParams} (hSc : IsCompact S) (hS0 : volume S ≠ 0) (KB : ℝ)
    (hKn : ∀ ω ∈ twistBase (kTw B) (S),
      ‖((ω.2 : D.shape.G₁) : Matrix D.shape.BesselIndex D.shape.BesselIndex ℂ)‖ ≤ KB)
    (j : Fin N.card) : (netCell' B hB hN e hent hSc hS0 KB hKn j).toRotCell.J ≤ ENNReal.ofReal 2 := by
  show ENNReal.ofReal (Real.exp 0.1) ≤ _
  refine ENNReal.ofReal_le_ofReal ?_
  calc Real.exp 0.1 ≤ Real.exp (Real.log 2) :=
        Real.exp_le_exp.2 (by have := Real.log_two_gt_d9; linarith)
    _ = 2 := Real.exp_log (by norm_num)

/-- The net cell's row lengths are those of the frame Gram matrix. -/
lemma netCell'_a (B : SliceBase D γ) (hB : B.Z = realFrameGram γ) {K : ℝ}
    {N : Finset Mϱ} (hN : LoewnerNet D.shape.ϱ K N) (e : Fin N.card ≃ N)
    (hent : ∀ a : Fin (D.shape.ϱ + 1), baseA B.Z a ≤ √(n D : ℝ) * ρ D ^ 2)
    {S : Set D.shape.UnipotentParams} (hSc : IsCompact S) (hS0 : volume S ≠ 0) (KB : ℝ)
    (hKn : ∀ ω ∈ twistBase (kTw B) (S),
      ‖((ω.2 : D.shape.G₁) : Matrix D.shape.BesselIndex D.shape.BesselIndex ℂ)‖ ≤ KB)
    (j : Fin N.card) : (netCell' B hB hN e hent hSc hS0 KB hKn j).toRotCell.a =
    rowGS (realFrameGram γ) := by
  show baseA B.Z = _
  rw [hB]; rfl

/-- `|det Z|⁻² ≤ T` for the net cell (`Z = gsMat B.Z · leviFrame U₀`). -/
lemma netCell'_detZ (B : SliceBase D γ) (hB : B.Z = realFrameGram γ) {K : ℝ}
    {N : Finset Mϱ} (hN : LoewnerNet D.shape.ϱ K N) (e : Fin N.card ≃ N)
    (hent : ∀ a : Fin (D.shape.ϱ + 1), baseA B.Z a ≤ √(n D : ℝ) * ρ D ^ 2)
    {S : Set D.shape.UnipotentParams} (hSc : IsCompact S) (hS0 : volume S ≠ 0) (KB : ℝ)
    (hKn : ∀ ω ∈ twistBase (kTw B) (S),
      ‖((ω.2 : D.shape.G₁) : Matrix D.shape.BesselIndex D.shape.BesselIndex ℂ)‖ ≤ KB)
    (j : Fin N.card) : ‖(netCell' B hB hN e hent hSc hS0 KB hKn j).toRotCell.Z.det‖⁻¹ ^ 2 ≤
    T D γ := by
  have hZ : (netCell' B hB hN e hent hSc hS0 KB hKn j).toRotCell.Z =
      gsMat B.Z * leviFrame (netU hN e j) := baseZU_eq B.hZ _
  rw [hZ, det_mul, norm_mul, norm_det_leviFrame _ (netU_unitary hN e j), mul_one, det_gsMat']
  exact B.detZ

/-- **`𝔳 ≤ T^{2n}ρ^{6n²}`** for the net cell, given a point of the slice. -/
lemma netCell'_𝔳_le (B : SliceBase D γ) (hB : B.Z = realFrameGram γ) {K : ℝ}
    {N : Finset Mϱ} (hN : LoewnerNet D.shape.ϱ K N) (e : Fin N.card ≃ N)
    (hent : ∀ a : Fin (D.shape.ϱ + 1), baseA B.Z a ≤ √(n D : ℝ) * ρ D ^ 2)
    {S : Set D.shape.UnipotentParams} (hSc : IsCompact S) (hS0 : volume S ≠ 0) (KB : ℝ)
    (hKn : ∀ ω ∈ twistBase (kTw B) (S),
      ‖((ω.2 : D.shape.G₁) : Matrix D.shape.BesselIndex D.shape.BesselIndex ℂ)‖ ≤ KB)
    (j : Fin N.card)
    (hT : 1 ≤ T D γ) {z₀ : D.shape.G₁} (hz₀ : z₀ ∈ frameBox (ρ D))
    (hlen₀ : besselLength (γ * z₀) ≤ ρ D) :
    (netCell' B hB hN e hent hSc hS0 KB hKn j).toRotCell.𝔳.toReal ≤
      T D γ ^ (2 * n D) * ρ D ^ (6 * n D ^ 2) :=
  RotCell.𝔳_toReal_le_of_rowGS _ hT (netCell'_J_le B hB hN e hent hSc hS0 KB hKn j)
    (netCell'_detZ B hB hN e hent hSc hS0 KB hKn j) (netCell'_a B hB hN e hent hSc hS0 KB hKn j)
    hz₀ hlen₀

end Cell

section Rcap

lemma R1_sq_eq12 : R1 D ^ 2 = 12 * n D * (Nhat D + 1) ^ 2 * ρ D ^ 4 := by
  have hN0 := Nhat_nonneg D
  unfold R1 Rhat
  rw [Real.sq_sqrt (by positivity), mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring

lemma R1_eq : R1 D = √2 * ((Nhat D + 1) * Rhat D) := by
  have hN0 := Nhat_nonneg D
  have : 0 ≤ Rhat D := by unfold Rhat; positivity
  unfold R1; rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]

/-- `R₁² = 12n(N̂+1)²ρ⁴ ≤ ρ⁵/100`. -/
lemma R1_sq_le : 100 * R1 D ^ 2 ≤ ρ D ^ 5 := by
  have hk := kappa_le_b D
  have hbρ := b_le_ρ D
  have hn1 : (1 : ℝ) ≤ n D := by exact_mod_cast one_le_n D
  have hN2 : (2 : ℝ) ≤ Nhat D := by
    rw [Nhat]; have : (0 : ℝ) ≤ D.shape.k := Nat.cast_nonneg _; nlinarith
  have hM : (81 : ℝ) * (Nhat D + 1) ^ 2 ≤ (Nhat D + 1) ^ 6 := by
    have h4 : (81 : ℝ) ≤ (Nhat D + 1) ^ 4 := by
      calc (81 : ℝ) = 3 ^ 4 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 4
    nlinarith [sq_nonneg (Nhat D + 1)]
  have hn2 : (n D : ℝ) ≤ n D ^ 2 := by nlinarith
  have hc : 1200 * n D * (Nhat D + 1) ^ 2 ≤ ρ D := by
    have h0 : (0 : ℝ) ≤ (Nhat D + 1) ^ 2 := sq_nonneg _
    have : 81 * (n D * (Nhat D + 1) ^ 2) ≤ n D ^ 2 * (Nhat D + 1) ^ 6 :=
      mul_le_mul hn2 hM (by positivity) (by positivity) |>.trans_eq' (by ring)
    nlinarith
  rw [R1_sq_eq12, show ρ D ^ 5 = ρ D * ρ D ^ 4 by ring]
  have := one_le_ρ D
  nlinarith [pow_nonneg (show (0:ℝ) ≤ ρ D by linarith) 4]

/-- **`R_cap² ≤ ρ⁵`** (sharpens `Rcap_sq_le : R_cap² ≤ ρ⁹`; `R_cap ≈ poly(n,k)·ρ²`). -/
lemma Rcap_sq_le_five : Rcap D ^ 2 ≤ ρ D ^ 5 := by
  have hR := R1_sq_le (D := D)
  have hR0 := R1_nonneg D
  have hN0 := Nhat_nonneg D
  have hRh : 0 ≤ Rhat D := by unfold Rhat; positivity
  have hbm : bm D ≤ R1 D := by
    rw [R1_eq]; unfold bm bR
    have : Nhat D * Rhat D / 2 ≤ (Nhat D + 1) * Rhat D := by nlinarith
    exact mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)
  have hbm0 : 0 ≤ bm D := by unfold bm bR; positivity
  have hϱ : (D.shape.ϱ : ℝ) ≤ R1 D ^ 2 := by
    rw [R1_sq_eq12]
    have h1 := one_le_ρ D
    have hn : (D.shape.ϱ : ℝ) ≤ n D := by rw [n_eq]; push_cast; linarith
    have hM : (1 : ℝ) ≤ (Nhat D + 1) ^ 2 := one_le_pow₀ (by linarith)
    have h4 : (1 : ℝ) ≤ ρ D ^ 4 := one_le_pow₀ h1
    have hn0 : (0 : ℝ) ≤ n D := Nat.cast_nonneg _
    have : (n D : ℝ) ≤ n D * (Nhat D + 1) ^ 2 * ρ D ^ 4 := by
      calc (n D : ℝ) = n D * 1 * 1 := by ring
        _ ≤ _ := by gcongr
    linarith
  have hs2 : √2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hin : 0 ≤ Rc D + Romega D + D.shape.ϱ := by unfold Rc Romega; positivity
  unfold Rcap
  rw [Real.sq_sqrt (by positivity)]
  have hRo : Romega D ≤ 4 * R1 D ^ 2 := by unfold Romega; nlinarith
  have : √2 * (Rc D + Romega D + D.shape.ϱ) ≤ 2 * (13 * R1 D ^ 2) := by
    unfold Rc at hin ⊢
    exact mul_le_mul hs2 (by linarith) hin (by norm_num)
  nlinarith

end Rcap

section Num

lemma exp11_le_sq_ρ : Real.exp 11 ≤ ρ D ^ 2 := by
  have h1 : Real.exp 11 = Real.exp 1 ^ 11 := by rw [← Real.exp_natCast_mul]; norm_num
  have he := Real.exp_one_lt_d9
  have hρ := thousand_le_rho (D := D)
  rw [h1]
  calc Real.exp 1 ^ 11 ≤ (2.7182818286 : ℝ) ^ 11 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le he.le 11
    _ ≤ 1000 ^ 2 := by norm_num
    _ ≤ ρ D ^ 2 := pow_le_pow_left₀ (by norm_num) hρ 2

/-- `b2Const ≤ Tρ^{7ϱ+8}` for `1 ≤ ρ₀ ≤ ρ`. -/
lemma b2Const_le {ρ₀ : ℝ} (h1 : 1 ≤ ρ₀) (hρ₀ : ρ₀ ≤ ρ D) (hT : 1 ≤ T D γ) :
    b2Const D γ ρ₀ ≤ T D γ * ρ D ^ (7 * D.shape.ϱ + 8) := by
  have hρ := thousand_le_rho (D := D)
  have h2 : ρ₀ ^ 2 ≤ ρ D ^ 2 := pow_le_pow_left₀ (by linarith) hρ₀ 2
  have ha : 1 + ρ₀ ^ 2 ≤ ρ D ^ 3 := by nlinarith [sq_nonneg (ρ D)]
  have hb : ρ₀ + 1 ≤ ρ D ^ 2 := by nlinarith
  unfold b2Const
  have e : ρ D ^ (7 * D.shape.ϱ + 8) =
      (ρ D ^ 3) ^ D.shape.ϱ * ((ρ D ^ 2) ^ 4 * ((ρ D ^ 2) ^ 2) ^ D.shape.ϱ) := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; ring_nf
  rw [e]
  have h0 : 0 ≤ ρ₀ := by linarith
  gcongr

lemma exps_le (m P : ℕ) (hP : P ≤ (m + 1) ^ 2) :
    192 * (m + 1) ^ 2 + 2 * (m + 1) + 5 * m ^ 2 + 6 * (m + 1) ^ 2 + 3 * P + m * (8 * m + 8) ≤
      100000 * (m + 1) ^ 2 := by nlinarith

lemma card_pairs_le :
    Fintype.card {p : Fin (D.shape.ϱ + 1) × Fin (D.shape.ϱ + 1) // p.1 < p.2} ≤ n D ^ 2 := by
  refine (Fintype.card_subtype_le _).trans ?_
  simp [n_eq, sq]

/-- **The real inequality `hnum`** of `tubeMass_le_chartBase` at the canonical chart:
`#N ≤ T^{3928n}ρ^{192n²}`, `R = R_w + a` with `2ϱk·a ≤ 11n·R_w`, `1 ≤ R_S`, `(R_w+a)² ≤ ρ⁵`,
`c = 𝗀/2`, `𝔳 ≤ T^{2n}ρ^{6n²}`, `κ = log b2Const` at `1 ≤ ρ₀ ≤ ρ`, `ρ′ = ρ`. -/
theorem hnum_chartK (v : NumberField.InfinitePlace D.E) (hT : 1 ≤ T D γ) {Nc : ℕ}
    (hN : (Nc : ℝ) ≤ T D γ ^ (3928 * n D) * ρ D ^ (192 * n D ^ 2))
    {Rw a RS : ℝ} (hw : 0 < Rw) (ha : 0 ≤ a)
    (hka : 2 * (D.shape.ϱ : ℝ) * D.shape.k * a ≤ 11 * n D * Rw)
    (hRS1 : 1 ≤ RS) (hR5 : (Rw + a) ^ 2 ≤ ρ D ^ 5)
    {c : ℝ} (hc : c = gramDiscReal (realFrameGram γ) / 2) (hg : 0 < gramDiscReal (realFrameGram γ))
    {V : ℝ} (hV0 : 0 ≤ V) (hV : V ≤ T D γ ^ (2 * n D) * ρ D ^ (6 * n D ^ 2))
    {ρ₀ : ℝ} (h1 : 1 ≤ ρ₀) (hρ₀ : ρ₀ ≤ ρ D) :
    (Nc : ℝ) * (((Rw + a) / Rw) ^ (2 * D.shape.ϱ * D.shape.k) *
        ((Rw + a) ^ 2 / RS) ^ (D.shape.ϱ ^ 2) /
        (D.shape.openCellConst * c ^ (D.shape.k - 1)) * V *
        ((Real.pi * (4 * ρ D ^ 2)) ^
          Fintype.card {p : Fin (D.shape.ϱ + 1) × Fin (D.shape.ϱ + 1) // p.1 < p.2} *
          (2 ^ D.shape.ϱ * Real.exp (Real.log (b2Const D γ ρ₀))) ^ D.shape.ϱ) *
        Fintype.card (D.filling.besselSystem v).Index) ≤ TubeMassBound D v γ := by
  set r := ρ D with hr
  set T' := T D γ with hT'
  set ϱ := D.shape.ϱ with hϱ
  set P := Fintype.card {p : Fin (ϱ + 1) × Fin (ϱ + 1) // p.1 < p.2} with hP
  have hρ := thousand_le_rho (D := D)
  have hρ1 : (1 : ℝ) ≤ r := by linarith
  have hnρ := n_sq_le_ρ (D := D)
  have hn1 : (1 : ℝ) ≤ n D := by exact_mod_cast one_le_n D
  have hϱn : (ϱ : ℝ) + 1 = n D := by rw [hϱ, n_eq]; push_cast; ring
  have hb2 := b2Const_le h1 hρ₀ hT
  have hb2pos : 0 < b2Const D γ ρ₀ := by unfold b2Const; positivity
  rw [Real.exp_log hb2pos]
  -- the ratio factors
  have hr1 : ((Rw + a) / Rw) ^ (2 * ϱ * D.shape.k) ≤ r ^ (2 * n D) := by
    have e1 : (Rw + a) / Rw = a / Rw + 1 := by field_simp; ring
    rw [e1]
    calc (a / Rw + 1) ^ (2 * ϱ * D.shape.k) ≤ Real.exp (a / Rw) ^ (2 * ϱ * D.shape.k) :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (a / Rw)]) _
      _ = Real.exp ((2 * ϱ * D.shape.k : ℕ) * (a / Rw)) := by rw [← Real.exp_natCast_mul]
      _ ≤ Real.exp 11 ^ n D := by
          rw [← Real.exp_natCast_mul]
          refine Real.exp_le_exp.2 ?_
          rw [mul_div_assoc', div_le_iff₀ hw]
          simp only [Nat.cast_mul, Nat.cast_ofNat]; linarith
      _ ≤ (r ^ 2) ^ n D := pow_le_pow_left₀ (Real.exp_pos _).le exp11_le_sq_ρ _
      _ = r ^ (2 * n D) := (pow_mul _ _ _).symm
  have hr2 : ((Rw + a) ^ 2 / RS) ^ (ϱ ^ 2) ≤ r ^ (5 * ϱ ^ 2) := by
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    calc (Rw + a) ^ 2 / RS ≤ (Rw + a) ^ 2 := div_le_self (by positivity) hRS1
      _ ≤ r ^ 5 := hR5
  have hX1 : (Real.pi * (4 * r ^ 2)) ^ P ≤ r ^ (3 * P) := by
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have hpi := Real.pi_lt_d2
    calc Real.pi * (4 * r ^ 2) = (Real.pi * 4) * r ^ 2 := by ring
      _ ≤ r * r ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = r ^ 3 := by ring
  have hX2 : (2 ^ ϱ * b2Const D γ ρ₀) ^ ϱ ≤ T' ^ ϱ * r ^ (ϱ * (8 * ϱ + 8)) := by
    have h2 : (2 : ℝ) ^ ϱ ≤ r ^ ϱ := pow_le_pow_left₀ (by norm_num) (by linarith) _
    calc (2 ^ ϱ * b2Const D γ ρ₀) ^ ϱ ≤ (r ^ ϱ * (T' * r ^ (7 * ϱ + 8))) ^ ϱ :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul h2 hb2 hb2pos.le (by positivity)) _
      _ = _ := by
          rw [mul_left_comm, ← pow_add]
          ring
  -- assemble
  have hc0 : 0 < c := by rw [hc]; positivity
  set F := (Fintype.card (D.filling.besselSystem v).Index : ℝ) /
    (D.shape.openCellConst * c ^ (D.shape.k - 1)) with hF
  have hF0 : 0 ≤ F := div_nonneg (Nat.cast_nonneg _)
    (mul_nonneg D.shape.openCellConst_pos.le (pow_pos hc0 _).le)
  have hTMB : TubeMassBound D v γ = T' ^ (10000 * n D) * r ^ (100000 * n D ^ 2) * F := by
    rw [TubeMassBound, openCellFactor, hF, hc]
  rw [hTMB]
  have e : (Nc : ℝ) * (((Rw + a) / Rw) ^ (2 * ϱ * D.shape.k) * ((Rw + a) ^ 2 / RS) ^ (ϱ ^ 2) /
        (D.shape.openCellConst * c ^ (D.shape.k - 1)) * V *
        ((Real.pi * (4 * r ^ 2)) ^ P * (2 ^ ϱ * b2Const D γ ρ₀) ^ ϱ) *
        Fintype.card (D.filling.besselSystem v).Index) =
      ((Nc : ℝ) * ((((Rw + a) / Rw) ^ (2 * ϱ * D.shape.k) * ((Rw + a) ^ 2 / RS) ^ (ϱ ^ 2)) * V *
        ((Real.pi * (4 * r ^ 2)) ^ P * (2 ^ ϱ * b2Const D γ ρ₀) ^ ϱ))) * F := by
    rw [hF]; ring
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ hF0
  have hPn : P ≤ n D ^ 2 := card_pairs_le
  calc (Nc : ℝ) * ((((Rw + a) / Rw) ^ (2 * ϱ * D.shape.k) * ((Rw + a) ^ 2 / RS) ^ (ϱ ^ 2)) * V *
        ((Real.pi * (4 * r ^ 2)) ^ P * (2 ^ ϱ * b2Const D γ ρ₀) ^ ϱ))
      ≤ (T' ^ (3928 * n D) * r ^ (192 * n D ^ 2)) * ((r ^ (2 * n D) * r ^ (5 * ϱ ^ 2)) *
          (T' ^ (2 * n D) * r ^ (6 * n D ^ 2)) *
          (r ^ (3 * P) * (T' ^ ϱ * r ^ (ϱ * (8 * ϱ + 8))))) := by
        gcongr
    _ = T' ^ (3928 * n D + 2 * n D + ϱ) *
          r ^ (192 * n D ^ 2 + 2 * n D + 5 * ϱ ^ 2 + 6 * n D ^ 2 + 3 * P + ϱ * (8 * ϱ + 8)) := by
        rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]; ring
    _ ≤ T' ^ (10000 * n D) * r ^ (100000 * n D ^ 2) := by
        have hn : n D = ϱ + 1 := n_eq D
        refine mul_le_mul (pow_le_pow_right₀ hT ?_) (pow_le_pow_right₀ hρ1 ?_)
          (by positivity) (by positivity)
        · rw [hn]; omega
        · rw [hn] at hPn ⊢; exact exps_le _ _ hPn

end Num

section Main

lemma fit_b2 (m : ℕ) : m + m ^ 2 + 2 * m * (7 * m + 8) ≤ 192 * (m + 1) ^ 2 := by nlinarith

/-- **The tube-mass field of `split_of_tubeCapK`** at any slice base `B` (`B.Z = realFrameGram γ`):
the chart `Q`, tube inside `shiftedBallF Q (R_w + a) σ` with `2ϱk·a ≤ 11n·R_w` and
`1 ≤ R_S` (any `R_S ≤ R_w²/(2ϱ)` of the separation window), `(R_w+a)² ≤ ρ⁵`; `Ω ⊆ sliceFix γ ρ₀` (`1 ≤ ρ₀ ≤ ρ`), tube in `frameBox ρ`, a slice point `z₀`.
The net of `tubeMass_le_chartBase` is a fresh Löwner net at `κ = log b2Const`; `c = netC B`. -/
theorem tubeMass_le_chartK (v : NumberField.InfinitePlace D.E) (hT : 1 ≤ T D γ)
    (B : SliceBase D γ) (hB : B.Z = realFrameGram γ) {Ω : Set D.shape.G₁}
    (t : D.shape.FixerFactors → D.shape.G₁) (t_mem : ∀ x, t x ∈ besselFixer)
    (Q : GL (Fin D.shape.ϱ) ℂ) (hQ : IsUnit (Q : Mϱ).det) {Rw RS a : ℝ} (hw : 0 < Rw)
    (hs : 0 < RS) (ha : 0 ≤ a)
    (hka : 2 * (D.shape.ϱ : ℝ) * D.shape.k * a ≤ 11 * n D * Rw)
    (hRS1 : 1 ≤ RS) (hR5 : (Rw + a) ^ 2 ≤ ρ D ^ 5) {σ : Mϱ} (hσ : σᴴ = -σ)
    (hAQ : tubeCap t (twistBase (kTw B) (chartBase (D := D) (Q : Mϱ) Rw RS)) Ω ⊆
      shiftedBallF Q (Rw + a) σ)
    {ρ₀ : ℝ} (h1 : 1 ≤ ρ₀) (hρ₀ : ρ₀ ≤ ρ D) (hΩ : Ω ⊆ sliceFix γ ρ₀)
    (hAρ : tubeCap t (twistBase (kTw B) (chartBase (D := D) (Q : Mϱ) Rw RS)) Ω ⊆ frameBox (ρ D))
    {z₀ : D.shape.G₁} (hz₀ : z₀ ∈ frameBox (ρ D)) (hlen₀ : besselLength (γ * z₀) ≤ ρ D)
    (hent : ∀ a : Fin (D.shape.ϱ + 1), baseA B.Z a ≤ √(n D : ℝ) * ρ D ^ 2)
    (KB : ℝ) (hKn : ∀ ω ∈ twistBase (kTw B) (chartBase (D := D) (Q : Mϱ) Rw RS),
      ‖((ω.2 : D.shape.G₁) : Matrix D.shape.BesselIndex D.shape.BesselIndex ℂ)‖ ≤ KB)
    {K : ℝ} {Nc : Finset Mϱ} (hNc : LoewnerNet D.shape.ϱ K Nc) (e : Fin Nc.card ≃ Nc)
    (j : Fin Nc.card) :
    (D.shape.fixerMeasure (netC B)
        (twistBase (kTw B) (chartBase (D := D) (Q : Mϱ) Rw RS)))⁻¹ *
      (netCell' B hB hNc e hent (isCompact_chartBase hQ Rw RS)
        (volume_chartBase_ne_zero (Q : Mϱ) hw hs) KB hKn j).toRotCell.𝔳 *
        tubeMeas (D.filling.besselSystem v)
          (tubeCap t (twistBase (kTw B) (chartBase (D := D) (Q : Mϱ) Rw RS)) Ω) 1 .univ ≤
            ENNReal.ofReal (TubeMassBound D v γ) := by
  have hρ1 := one_le_ρ D
  have hb2 := b2Const_le h1 hρ₀ hT
  have hb21 : 1 ≤ b2Const D γ ρ₀ := by
    unfold b2Const
    refine one_le_mul_of_one_le_of_one_le hT (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by nlinarith)) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
        (one_le_pow₀ (one_le_pow₀ (by linarith)))))
  have hb2x : b2Const D γ ρ₀ ≤ T D γ ^ 6 * ρ D ^ (7 * D.shape.ϱ + 8) := by
    refine hb2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    simpa using pow_le_pow_right₀ hT (show 1 ≤ 6 by norm_num)
  obtain ⟨N, hN, hcard⟩ := exists_loewnerNet_slack hT hb21 hb2x (by rw [n_eq]; exact fit_b2 _)
  have hγ : realFrameGram γ ∈ D.shape.openCell := hB ▸ B.hZ
  have hg : 0 < gramDiscReal (realFrameGram γ) := mem_openCell_iff.1 hγ
  have hc : netC B = gramDiscReal (realFrameGram γ) / 2 := by
    show gramDiscReal (gsMat B.Z) / 2 = _
    rw [hB, gramDiscReal_gsMat hγ]
  have hV := netCell'_𝔳_le B hB hNc e hent (isCompact_chartBase hQ Rw RS)
    (volume_chartBase_ne_zero (Q : Mϱ) hw hs) KB hKn j hT hz₀ hlen₀
  have hκ : ∀ y ∈ tubeCap t (twistBase (kTw B) (chartBase (D := D) (Q : Mϱ) Rw RS)) Ω,
      (1 + phiGramInv y).det.re ≤ Real.exp (Real.log (b2Const D γ ρ₀)) := by
    rw [Real.exp_log (by linarith)]
    exact det_one_add_phiGramInv_le_tubeCap B h1 t t_mem _ hΩ
  have hn := hnum_chartK (Nc := N.card) (c := netC B) (V := T D γ ^ (2 * n D) * ρ D ^ (6 * n D ^ 2))
    v hT hcard hw ha hka hRS1 hR5 hc hg (by positivity) le_rfl h1 hρ₀
  exact tubeMass_le_chartBase (v := v) (γ := γ) (c := netC B) (k₀ := kTw B)
    (Rw := Rw) (RS := RS) (R := Rw + a) (V := T D γ ^ (2 * n D) * ρ D ^ (6 * n D ^ 2))
    isClosed_closure.measurableSet hAρ hκ hN Q hσ hAQ
    (by rw [hc]; positivity) (kTw_mem B) (by linarith) hw hs (RotCell.𝔳_ne_top _) hV
    hn

end Main

section Canon

/-- **`tubeMass_le` of `split_of_tubeCapK` at `B = canonZ0`**, `Q = c.Qgl i.1`,
`σ = skewOf(ofInt i.2)`, `t x = kTw⁻¹·k_x`, tube radius `R_w + √ϱ·R_cap` (`hAsubF_canonZ0`).
Radii: `2ϱR_S ≤ R_w²`, `1 ≤ R_S`, `2ϱk√ϱR_cap ≤ 11n·R_w`, `(R_w+√ϱR_cap)² ≤ ρ⁵`. -/
theorem tubeMass_le_canonZ0 (v : NumberField.InfinitePlace D.E) (B : SliceBase D γ)
    (hB : B.Z = realFrameGram γ) (hB' : (B.canonZ0 hB).Z = realFrameGram (gramSection (gsMat B.Z)))
    (hT : 1 ≤ T D (gramSection (gsMat B.Z))) {ρ' : ℝ} {hρ : 1 ≤ ρ'}
    {hρρ : ρ' ≤ ρ D} (c : CellInputP (sliceShearK (B.canonZ0 hB) hρ hρρ))
    (hCE : ∀ x, c.CE x = CEk (B.canonZ0 hB) x) (i : CellClassIdxP c)
    (hQ : IsUnit ((c.Qgl i.1 : GL (Fin D.shape.ϱ) ℂ) : Mϱ).det)
    {Rw RS : ℝ} (hw : 0 < Rw) (hs : 0 < RS) (hRS : 2 * D.shape.ϱ * RS ≤ Rw ^ 2) (hRS1 : 1 ≤ RS)
    (hka : 2 * (D.shape.ϱ : ℝ) * D.shape.k * (√(D.shape.ϱ : ℝ) * Rcap D) ≤ 11 * n D * Rw)
    (hR5 : (Rw + √(D.shape.ϱ : ℝ) * Rcap D) ^ 2 ≤ ρ D ^ 5)
    {Ω : Set D.shape.G₁} (hΩ : Ω ⊆ cellRegionSP c i) {ρ₀ : ℝ} (h1 : 1 ≤ ρ₀) (hρ₀ : ρ₀ ≤ ρ D)
    (hΩs : Ω ⊆ sliceFix (gramSection (gsMat B.Z)) ρ₀)
    (hAρ : tubeCap (fun x ↦ (kTw (B.canonZ0 hB))⁻¹ * D.shape.fixerShift x)
      (twistBase (kTw (B.canonZ0 hB)) (chartBase (D := D) ((c.Qgl i.1 : GL _ ℂ) : Mϱ) Rw RS)) Ω ⊆
        frameBox (ρ D))
    {z₀ : D.shape.G₁} (hz₀ : z₀ ∈ frameBox (ρ D))
    (hlen₀ : besselLength (gramSection (gsMat B.Z) * z₀) ≤ ρ D)
    (hent : ∀ a : Fin (D.shape.ϱ + 1), baseA (B.canonZ0 hB).Z a ≤ √(n D : ℝ) * ρ D ^ 2)
    (KB : ℝ) (hKn : ∀ ω ∈ twistBase (kTw (B.canonZ0 hB))
        (chartBase (D := D) ((c.Qgl i.1 : GL _ ℂ) : Mϱ) Rw RS),
      ‖((ω.2 : D.shape.G₁) : Matrix D.shape.BesselIndex D.shape.BesselIndex ℂ)‖ ≤ KB)
    {K : ℝ} {Nc : Finset Mϱ} (hNc : LoewnerNet D.shape.ϱ K Nc) (e : Fin Nc.card ≃ Nc)
    (j : Fin Nc.card) :
    (D.shape.fixerMeasure (netC (B.canonZ0 hB))
        (twistBase (kTw (B.canonZ0 hB)) (chartBase (D := D) ((c.Qgl i.1 : GL _ ℂ) : Mϱ) Rw RS)))⁻¹ *
      (netCell' (B.canonZ0 hB) hB' hNc e hent (isCompact_chartBase hQ Rw RS)
        (volume_chartBase_ne_zero _ hw hs) KB hKn j).toRotCell.𝔳 *
        tubeMeas (D.filling.besselSystem v)
          (tubeCap (fun x ↦ (kTw (B.canonZ0 hB))⁻¹ * D.shape.fixerShift x)
            (twistBase (kTw (B.canonZ0 hB))
              (chartBase (D := D) ((c.Qgl i.1 : GL _ ℂ) : Mϱ) Rw RS)) Ω) 1 .univ ≤
            ENNReal.ofReal (TubeMassBound D v (gramSection (gsMat B.Z))) := by
  have hcap : 0 ≤ Rcap D := Real.sqrt_nonneg _
  have hAQ := hAsubF_canonZ0 B hB c hCE i hw.le hRS hcap hΩ
  exact tubeMass_le_chartK v hT (B.canonZ0 hB) hB' _ (shift_t_mem _) (c.Qgl i.1) hQ
    hw hs (by positivity) hka hRS1 hR5 (skewOf_conjTranspose _) hAQ h1 hρ₀ hΩs hAρ hz₀ hlen₀
    hent KB hKn hNc e j

end Canon

end New.Strip34.Cover
