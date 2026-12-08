module

public import Strip.New.Strip.Cover.ClassCells

set_option autoImplicit false

/-! # The smoothed (box, σ) classes

The hard σ-cut `χ_k·1[⌊S′_k⌋ = σ]` has no flat-top separation. Here the
classes are xi's smoothed ones: for a node `j`, the S′-cube factor of the convolution
`φ₁^s ∗ φ₂^{s,σ}` integrates (over `S′_r ∈ 𝔠`) to `ϑ = 1_𝔠 ∗ 1_{−𝔠}`, evaluated at
`S′_{u_z} − ω′ + σ`, after the isometric substitution `(Y′_r, s) ↦ ρ̂ ∈ 𝔸`:

  `χ_{k,σ}(z) = ∫_{Λ ∈ B_k} J(𝒜̂(z)) Σ_j α_j |B_b|⁻¹ ∫_𝔸 1[|ρ̂| ≤ b]·1[|X_j(z,Λ) − ρ̂| ≤ a]·
      ϑ(S′_k(z) − ω_j(z,Λ,ρ̂) − σ) dρ̂ dΛ.`

* `tent`, `theta` (`ϑ(v) = ∏_q (1 − |v_q|)₊`, the 1D form of `1_{[0,1)} ∗ 1_{(−1,0]}`), and
  **`sum_theta_eq_one`** (`Σ_σ ϑ(· + σ) = 1`) / `sum_theta_le_one`.
* `SmoothInput`: the 𝔸-point `X_j(z, Λ)` of the class (only `|X_j|² = |Λ⁻¹𝒜̂(z)|²/x_j` is used
  here: on paper `X_j = x_j^{-1/2}·Λ⁻¹𝒜̂(z)` in the isometric coordinates `(Y′, s)`) and the
  S′-phase `ω_j(z, Λ, ρ̂)` (on paper `ω′ = ½(Y′_uY′_rᴴ − Y′_rY′_uᴴ)` in the chart of box `k`),
  with `|ω| ≤ R_ω = 2R₁(b_{m̂} + R₁)` on the support. `SmoothInput.radial` shows it is inhabited.
* `cellχs` and **`sum_cellχs`** (Σ_σ χ_{k,σ} = χ_k on the slice: Lemma 4.1̂ (2), via
  `sum_theta_eq_one`, the widened cell lemma `mem_cells_of_near` and the flat-top identity
  `|B_b|⁻¹|B_b ∩ B_a(X_j)| = g(|Λ⁻¹𝒜̂|²/x_j)`).
* **`sum_norm_cellχs_le`**: `Σ_{k,σ}|χ_{k,σ}| ≤ (4e)^{m̂}` (Σ_σ ϑ ≤ 1, then the node weights
  `cm·Σ_j|α_j| x_j^m M₀ ≤ (4e)^m`, `nodeAbs_le`).
* **The widened region** `cellRegionS`: `S′_k(z) ∈ σ + (−1, 1)^{ϱ²} + {|w| ≤ R_ω}`, and
  the cell count is unchanged: every such σ is a cell of the determinantal set `{detW ≤ 𝒟̂}` (`detW_le_of_near`, using the
  `Ĉ₃` slack `(1 + 96ϱ²)(1 + 12R₁²(b_{m̂}+R₁)²)` that was left unused).
* **`classWeightsσs`**: the smoothed `ClassWeights D γ ρ′ ((4e)^{m̂})`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal Metric New.BesselSystem New.RealPlace New.ShearHaar New.ShearPartition

namespace New.ShearPartition

/-- The radial profile of a transported bump is unchanged. -/
lemma FlatBump.cast_g {m : ℕ} {Rs S Rs' S' : ℝ} (h1 : Rs = Rs') (h2 : S = S')
    (G : FlatBump m Rs S) : (G.cast h1 h2).g = G.g := by
  subst h1; subst h2; rfl

/-- **The node weights** (Lemma 3.2): `cm·Σ_j |α_j| x_j^m M₀ ≤ (4e)^m` at the nodes `1 + j/m`. -/
theorem FlatBump.nodeAbs_le {m : ℕ} {Rs S : ℝ} (G : FlatBump m Rs S) (hm : 0 < m) :
    cm m * ∑ j, |G.α (nodes m) j| * (nodes m j ^ m * G.M0) ≤ (4 * Real.exp 1) ^ m := by
  have hxp : ∀ j, 0 < nodes m j := fun j ↦ lt_of_lt_of_le one_pos (one_le_nodes m j)
  have hβ : 0 < G.β := inv_pos.2 (mul_pos (cm_pos m) G.M0_pos)
  calc cm m * ∑ j, |G.α (nodes m) j| * (nodes m j ^ m * G.M0)
      = ∑ j, nodes m j ^ m * |∏ l ∈ Finset.univ.erase j, (nodes m j - nodes m l)|⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hM0 : 0 < G.M0 := G.M0_pos
        rw [FlatBump.α, abs_div, abs_of_pos hβ, FlatBump.β]
        field_simp [(cm_pos m).ne', hM0.ne']
    _ ≤ ∑ j, 2 ^ m * |∏ l ∈ Finset.univ.erase j, (nodes m j - nodes m l)|⁻¹ :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (hxp j).le (nodes_le_two hm j) m) (inv_nonneg.2 (abs_nonneg _))
    _ = 2 ^ m * ∑ j, |∏ l ∈ Finset.univ.erase j, (nodes m j - nodes m l)|⁻¹ := by
        rw [Finset.mul_sum]
    _ ≤ 2 ^ m * (2 * Real.exp 1) ^ m :=
        mul_le_mul_of_nonneg_left (sum_inv_abs_prod_nodes_le hm) (by positivity)
    _ = (4 * Real.exp 1) ^ m := by rw [← mul_pow]; ring

end New.ShearPartition

namespace New.Strip34.Cover

/-! ### `ϑ = 1_𝔠 ∗ 1_{−𝔠}` and `Σ_σ ϑ(· − σ) = 1` -/

section Theta

/-- The tent `(1 − |t|)₊ = (1_{[0,1)} ∗ 1_{(−1,0]})(t)`. -/
def tent (t : ℝ) : ℝ := max 0 (1 - |t|)

lemma tent_nonneg (t : ℝ) : 0 ≤ tent t := le_max_left _ _

lemma tent_le_one (t : ℝ) : tent t ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg t])

lemma continuous_tent : Continuous tent :=
  continuous_const.max (continuous_const.sub continuous_abs)

lemma abs_lt_one_of_tent_ne_zero {t : ℝ} (h : tent t ≠ 0) : |t| < 1 := by
  by_contra h'
  exact h (max_eq_left (by linarith [not_lt.1 h']))

lemma tent_sub_eq_zero {t : ℝ} {k : ℤ} (hk : k ≠ ⌊t⌋) (hk' : k ≠ ⌊t⌋ + 1) : tent (t - k) = 0 := by
  by_contra h
  have h1 := abs_lt.1 (abs_lt_one_of_tent_ne_zero h)
  have f1 := Int.floor_le t
  have f2 := Int.lt_floor_add_one t
  have a1 : ((⌊t⌋ - 1 : ℤ) : ℝ) < k := by push_cast; linarith
  have a2 : (k : ℝ) < ((⌊t⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
  have b1 : ⌊t⌋ - 1 < k := by exact_mod_cast a1
  have b2 : k < ⌊t⌋ + 2 := by exact_mod_cast a2
  omega

lemma tent_pair (t : ℝ) : tent (t - ⌊t⌋) + tent (t - ((⌊t⌋ + 1 : ℤ) : ℝ)) = 1 := by
  have f1 := Int.floor_le t
  have f2 := Int.lt_floor_add_one t
  have e1 : tent (t - ⌊t⌋) = 1 - (t - ⌊t⌋) := by
    unfold tent; rw [abs_of_nonneg (by linarith)]; exact max_eq_right (by linarith)
  have e2 : tent (t - ((⌊t⌋ + 1 : ℤ) : ℝ)) = t - ⌊t⌋ := by
    have e : t - ((⌊t⌋ + 1 : ℤ) : ℝ) = (t - ⌊t⌋) - 1 := by push_cast; ring
    rw [e]; unfold tent; rw [abs_of_neg (by linarith), max_eq_right (by linarith)]; ring
  rw [e1, e2]; ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `ϑ(v) = ∏_q (1 − |v_q|)₊ = (1_𝔠 ∗ 1_{−𝔠})(v)`. -/
def theta (v : ι → ℝ) : ℝ := ∏ q, tent (v q)

/-- An integer vector as a real one. -/
def ofInt (σ : ι → ℤ) : ι → ℝ := fun q ↦ (σ q : ℝ)

lemma theta_nonneg (v : ι → ℝ) : 0 ≤ theta v := Finset.prod_nonneg fun q _ ↦ tent_nonneg _

lemma theta_le_one (v : ι → ℝ) : theta v ≤ 1 :=
  Finset.prod_le_one₀ (fun q _ ↦ tent_nonneg _) fun q _ ↦ tent_le_one _

lemma continuous_theta : Continuous (theta (ι := ι)) :=
  continuous_finsetProd _ fun q _ ↦ continuous_tent.comp (continuous_apply q)

lemma abs_lt_one_of_theta_ne_zero {v : ι → ℝ} (h : theta v ≠ 0) (q : ι) : |v q| < 1 :=
  abs_lt_one_of_tent_ne_zero ((Finset.prod_ne_zero_iff.1 h) q (Finset.mem_univ q))

/-- The `2^{#ι}` lattice points around `y`. -/
def nbhd (y : ι → ℝ) : Finset (ι → ℤ) := Fintype.piFinset fun q ↦ {⌊y q⌋, ⌊y q⌋ + 1}

lemma theta_sub_eq_zero (y : ι → ℝ) {σ : ι → ℤ} (hσ : σ ∉ nbhd y) : theta (y - ofInt σ) = 0 := by
  simp only [nbhd, Fintype.mem_piFinset, not_forall] at hσ
  obtain ⟨q, hq⟩ := hσ
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
  exact Finset.prod_eq_zero (Finset.mem_univ q) (by
    simp only [Pi.sub_apply, ofInt]; exact tent_sub_eq_zero hq.1 hq.2)

lemma sum_nbhd_theta (y : ι → ℝ) : ∑ σ ∈ nbhd y, theta (y - ofInt σ) = 1 := by
  unfold nbhd theta
  simp only [Pi.sub_apply, ofInt]
  rw [← Finset.prod_univ_sum (t := fun q ↦ ({⌊y q⌋, ⌊y q⌋ + 1} : Finset ℤ))
    (f := fun q k ↦ tent (y q - (k : ℝ)))]
  refine Finset.prod_eq_one fun q _ ↦ ?_
  rw [Finset.sum_pair (by omega)]
  exact tent_pair (y q)

/-- **`Σ_σ ϑ(· + σ) = 1`**, over any finite set of σ containing those with `ϑ ≠ 0`. -/
theorem sum_theta_eq_one (y : ι → ℝ) (F : Finset (ι → ℤ))
    (hF : ∀ σ, theta (y - ofInt σ) ≠ 0 → σ ∈ F) : ∑ σ ∈ F, theta (y - ofInt σ) = 1 := by
  rw [← sum_nbhd_theta y]
  have h1 : ∑ σ ∈ F ∩ nbhd y, theta (y - ofInt σ) = ∑ σ ∈ F, theta (y - ofInt σ) :=
    Finset.sum_subset Finset.inter_subset_left fun σ hσ hn ↦
      theta_sub_eq_zero y fun h ↦ hn (Finset.mem_inter.2 ⟨hσ, h⟩)
  have h2 : ∑ σ ∈ F ∩ nbhd y, theta (y - ofInt σ) = ∑ σ ∈ nbhd y, theta (y - ofInt σ) :=
    Finset.sum_subset Finset.inter_subset_right fun σ hσ hn ↦ by
      by_contra h; exact hn (Finset.mem_inter.2 ⟨hF σ h, hσ⟩)
  rw [← h1, h2]

theorem sum_theta_le_one (y : ι → ℝ) (F : Finset (ι → ℤ)) : ∑ σ ∈ F, theta (y - ofInt σ) ≤ 1 := by
  rw [← sum_nbhd_theta y]
  have h1 : ∑ σ ∈ F ∩ nbhd y, theta (y - ofInt σ) = ∑ σ ∈ F, theta (y - ofInt σ) :=
    Finset.sum_subset Finset.inter_subset_left fun σ hσ hn ↦
      theta_sub_eq_zero y fun h ↦ hn (Finset.mem_inter.2 ⟨hσ, h⟩)
  rw [← h1]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    fun σ _ _ ↦ theta_nonneg _

/-- The unit cell `𝔠 = [0, 1)^ι`. -/
def cell01 : Set (ι → ℝ) := Set.univ.pi fun _ ↦ Set.Ico 0 1

lemma tent_eq_ofReal (t : ℝ) :
    tent t = (ENNReal.ofReal (min 1 (t + 1) - max 0 t)).toReal := by
  rw [ENNReal.toReal_ofReal']
  unfold tent
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h, min_eq_left (by linarith), max_eq_right h, max_comm]
  · rw [abs_of_neg h, min_eq_right (by linarith), max_eq_left h.le, max_comm]; ring_nf

/-- **The S′-cube factor** (the `S′_r`-integral): `ϑ(v) = |𝔠 ∩ (v + 𝔠)|`, i.e.
`ϑ(v) = ∫ 1_𝔠(w)·1_𝔠(w − v) dw` (`1_𝔠` on the `φ₁` side, `1_{−𝔠}(v − w)` on the `φ₂` side). -/
theorem theta_eq_volume (v : ι → ℝ) :
    theta v = (volume (cell01 ∩ {w : ι → ℝ | w - v ∈ cell01})).toReal := by
  have e : cell01 ∩ {w : ι → ℝ | w - v ∈ cell01} =
      Set.univ.pi fun q ↦ Set.Ico (max 0 (v q)) (min 1 (v q + 1)) := by
    ext w
    simp only [cell01, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_setOf_eq, Set.mem_Ico, Pi.sub_apply, max_le_iff, lt_min_iff]
    constructor
    · rintro ⟨h1, h2⟩ q
      have := h1 q; have := h2 q
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · intro h
      exact ⟨fun q ↦ ⟨(h q).1.1, (h q).2.1⟩, fun q ↦ ⟨by linarith [(h q).1.2],
        by linarith [(h q).2.2]⟩⟩
  rw [e, volume_pi_pi, ENNReal.toReal_prod]
  unfold theta
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [Real.volume_Ico, tent_eq_ofReal]

lemma cubeIdx_ofInt (σ : ι → ℤ) : cubeIdx 1 (ofInt σ) = σ := by
  funext q; simp [cubeIdx, ofInt]

end Theta

/-! ### The smoothed classes -/

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁} {ρ' : ℝ} {b : SliceBase D γ}
  {s : SliceShear D ρ' b}

variable (D) in
/-- The number of shear coordinates `m̂ = #SLIdx(n)` (the profile's `m`). -/
abbrev mC : ℕ := Fintype.card (SLIdx (n D))

variable (D) in
lemma ftBump_g (m : ℕ) : (ftBump D m).g = flatTopG (bR D) (aR D) (eA D) := by
  unfold ftBump; rw [FlatBump.cast_g]; rfl

variable (D) in
/-- The profile as a node sum of flat tops: `k(u) = Σ_j α_j g(u/x_j)`. -/
lemma profile_k (hϱ : 1 ≤ D.shape.ϱ) (u : ℝ) :
    (profile D hϱ).k u = ∑ j, (ftBump D (mC D)).α (nodes (mC D)) j *
      flatTopG (bR D) (aR D) (eA D) (u / nodes (mC D) j) := by
  show (ftBump D (mC D)).profile (nodes (mC D)) u = _
  unfold FlatBump.profile; rw [ftBump_g]

lemma nodes_pos (j : Fin (mC D + 1)) : 0 < nodes (mC D) j :=
  lt_of_lt_of_le one_pos (one_le_nodes _ j)

lemma shearQ_nonneg' {p : ℕ} (A : Matrix (Fin (n D)) (Fin p) ℂ) (x : Coord (n D)) :
    0 ≤ shearQ A x := by unfold shearQ; positivity

variable (D) in
lemma R1_sq_eq : R1 D ^ 2 = 2 * (aR D + bR D) ^ 2 := by
  rw [R1, Real.sq_sqrt (by positivity), aR_add_bR_sq]

variable {c : CellInput s}

lemma eNorm'_neg {ι : Type} [Fintype ι] (w : ι → ℝ) : eNorm' (-w) = eNorm' w := by
  unfold eNorm'; rw [WithLp.toLp_neg, norm_neg]

variable (D) in
/-- The node weight `α_j |B_b|⁻¹`. -/
def nodeW (j : Fin (mC D + 1)) : ℝ :=
  (ftBump D (mC D)).α (nodes (mC D)) j * ((volume (closedBall (0 : AhatE D) (bR D))).toReal)⁻¹

/-! #### Basic bounds -/

lemma ball_vol_lt_top : volume (closedBall (0 : AhatE D) (bR D)) < ⊤ :=
  measure_closedBall_lt_top

lemma integrable_ballInd :
    Integrable ((closedBall (0 : AhatE D) (bR D)).indicator (1 : AhatE D → ℝ)) := by
  have h : IntegrableOn (fun _ : AhatE D ↦ (1 : ℝ)) (closedBall 0 (bR D)) :=
    integrableOn_const ball_vol_lt_top.ne
  exact h.integrable_indicator measurableSet_closedBall

lemma volume_chartBox_lt_top (s : SliceShear D ρ' b) (k : ClassIdx b) :
    volume (chartBox (ϱ := n D) b.Z 1 k.1) < ⊤ := by
  rw [volume_chartBox (ϱ := n D) b.Z (linIndep_Z s) one_pos]
  exact ENNReal.mul_lt_top ofReal_lt_top ofReal_lt_top

/-! #### The cells of a smoothed class -/

/-! #### `Σ_σ χ_{k,σ} = χ_k` -/

/-! #### `Σ_{k,σ}|χ_{k,σ}| ≤ (4e)^{m̂}` -/

/-- The node-majorant profile `g′(u) = Σ_j |α_j| g(u/x_j)`. -/
def absProfile (D : Data P) (u : ℝ) : ℝ :=
  ∑ j, |(ftBump D (mC D)).α (nodes (mC D)) j| * (ftBump D (mC D)).g (u / nodes (mC D) j)

lemma absProfile_nonneg (u : ℝ) : 0 ≤ absProfile D u :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) ((ftBump D (mC D)).nonneg _)

lemma measurable_absProfile : Measurable (absProfile D) :=
  Finset.measurable_sum _ fun j _ ↦ measurable_const.mul
    ((ftBump D (mC D)).measurable.comp (measurable_id.div_const _))

lemma absProfile_le (u : ℝ) : absProfile D u ≤ ∑ j, |(ftBump D (mC D)).α (nodes (mC D)) j| :=
  Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right (abs_nonneg _) ((ftBump D (mC D)).le_one _)

lemma absProfile_eq_zero (hϱ : 1 ≤ D.shape.ϱ) {u : ℝ} (hu : R1 D ^ 2 < u) : absProfile D u = 0 := by
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [(ftBump D (mC D)).vanish _ ?_, mul_zero]
  have hx2 := nodes_le_two (card_SLIdx_pos (two_le_n hϱ)) j
  rw [lt_div_iff₀ (nodes_pos j), ← aR_add_bR_sq]
  rw [R1_sq_eq] at hu
  nlinarith [sq_nonneg (aR D + bR D)]

/-- **`J·∫ g′(q(Λ)) dΛ ≤ (4e)^{m̂}`** (the shear chart, the shift bound, `nodeAbs_le`). -/
lemma integral_absProfile_le (hϱ : 1 ≤ D.shape.ϱ) (z : D.shape.G₁) :
    shearJ (s.A z) * ∫ x, absProfile D (shearQ (s.A z) x) ≤ (4 * Real.exp 1) ^ mC D := by
  have hm : 0 < mC D := card_SLIdx_pos (two_le_n hϱ)
  have key := (shearChart (s.A z) (linIndep_A s z)).integral_eq hm (measurable_absProfile (D := D))
  rw [key]
  have hS : (0 : ℝ) ≤ ((Nhat D + 1) * Rhat D) ^ 2 := sq_nonneg _
  have hint : ∀ j, IntegrableOn (fun u ↦ (ftBump D (mC D)).g (u / nodes (mC D) j) *
      u ^ (mC D - 1)) (Set.Ioi 0) := fun j ↦
    (ftBump D (mC D)).integrableOn_g_div hS (nodes_pos j) _
  have hintA : IntegrableOn (fun u ↦ absProfile D u * u ^ (mC D - 1)) (Set.Ioi 0) := by
    have e : (fun u ↦ absProfile D u * u ^ (mC D - 1)) = fun u ↦ ∑ j,
        |(ftBump D (mC D)).α (nodes (mC D)) j| *
          ((ftBump D (mC D)).g (u / nodes (mC D) j) * u ^ (mC D - 1)) := by
      funext u; unfold absProfile; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [e]; exact integrable_finsetSum _ fun j _ ↦ (hint j).const_mul _
  calc cm (mC D) * ∫ τ in Set.Ioi 0, absProfile D (shearR2 (s.A z) + τ) * τ ^ (mC D - 1)
      ≤ cm (mC D) * ∫ u in Set.Ioi 0, absProfile D u * u ^ (mC D - 1) :=
        mul_le_mul_of_nonneg_left (integral_shift_le (k := absProfile D) (m := mC D - 1)
          (s := shearR2 (s.A z)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (absProfile_nonneg (D := D)) hintA) (cm_pos _).le
    _ = cm (mC D) * ∑ j, |(ftBump D (mC D)).α (nodes (mC D)) j| *
          (nodes (mC D) j ^ mC D * (ftBump D (mC D)).M0) := by
        congr 1
        have e : (fun u ↦ absProfile D u * u ^ (mC D - 1)) = fun u ↦ ∑ j,
            |(ftBump D (mC D)).α (nodes (mC D)) j| *
              ((ftBump D (mC D)).g (u / nodes (mC D) j) * u ^ (mC D - 1)) := by
          funext u; unfold absProfile; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [e, integral_finsetSum _ fun j _ ↦ (hint j).const_mul _]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_const_mul, integral_comp_div_mul_pow _ (nodes_pos j), Nat.sub_add_cancel hm,
          FlatBump.M0]
    _ ≤ (4 * Real.exp 1) ^ mC D := (ftBump D (mC D)).nodeAbs_le hm

lemma integrableOn_absProfile (k : ClassIdx b) (z : D.shape.G₁) :
    IntegrableOn (fun x ↦ shearJ (s.A z) * absProfile D (shearQ (s.A z) x))
      (chartBox (ϱ := n D) b.Z 1 k.1) :=
  Measure.integrableOn_of_bounded (M := shearJ (s.A z) * ∑ j, |(ftBump D (mC D)).α (nodes (mC D)) j|)
    (volume_chartBox_lt_top s k).ne
    ((measurable_const.mul (measurable_absProfile.comp
      ((measurable_shearQ_uncurry s.measurable_A).comp
        (measurable_const.prodMk measurable_id)))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by
      have hJ := shearJ_pos _ (linIndep_A s z)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hJ, abs_of_nonneg (absProfile_nonneg _)]
      exact mul_le_mul_of_nonneg_left (absProfile_le _) hJ.le)

/-! #### Measurability, support, and the class weights -/

end New.Strip34.Cover
