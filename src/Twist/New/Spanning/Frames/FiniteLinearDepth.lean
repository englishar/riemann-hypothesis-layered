module

public import Strip.New.Spanning.Frames.FiniteShells
public import Strip.New.Spanning.Frames.FiniteDepth
public import Strip.New.Spanning.Frames.Depth
public import Twist.New.Spanning.Frames.LinearDepth
public import Strip.New.Spanning.Frames.TwoGauges
public import Strip.New.Spanning.Frames.Gains
public import Twist.New.Spanning.Frames.FiniteShells

set_option maxHeartbeats 4000000
set_option autoImplicit false

/-!
# The linear depth relation at the finite places

A multiplicative (ultrametric, per-floor) version of the descent `GaugesDifferLe.of_succ`: instead
of one size scale for all floors, each floor `a` multiplies the comparison constant by
`d_a * star d_a`, where `d_a` is any unit in `𝔡_a`. Over all floors the constant is
`∏ d_a star d_a`, of modulus `∏ |d_a|²`, so the height of a position is at most `∏ depth_a²`
(no power `99 n`). Head floors get units `α g` by Cramer's rule in the gauge of scale `1`.
-/

@[expose] public section

namespace New.Floors

open Matrix MeasureTheory Measure ENNReal Fintype FloorGroups InnerProductSpace Subgroup
  IntegralPlace Place Set PlaceData Size SemilocalField QuotientGroup Finset BesselIndex Sum

variable {A ι : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A] [P : IntegralPlace A]
  [Fintype ι] [DecidableEq ι] {m : ℕ} {T : 𝔰.Form A} [IsHermitianUnit T.splitGram]

namespace IntegralPlace.Linear

/-- Multiplicative comparison of the lengths at `g` and `g'` on `Y^(l)` modulo `r`, with constant
`μ`: if `c g⁻¹ ω` is integral, then `μ c r⁻¹ (g⁻¹ ω - g'⁻¹ ω')` is integral for a lift `ω'`. -/
def MulDiffer (r : Aˣ) (g g' : T.G) (l : ℕ) (μ : A) : Prop :=
  ∀ (c : A) (ω : 𝔰.BesselIndex → A), IsOrthogonalBelow l ω →
    c • (g⁻¹.val.val *ᵥ ω) ∈ intVectors (integers : Subring A) 𝔰.BesselIndex →
    ∃ ω' : 𝔰.BesselIndex → A, CongrBelow l ω ω' ∧
      (μ * c * r⁻¹.val) • (g⁻¹.val.val *ᵥ ω - g'⁻¹.val.val *ᵥ ω') ∈
        intVectors (integers : Subring A) 𝔰.BesselIndex

/-- Integral vectors have an integral form. -/
lemma form_mem {u v : 𝔰.BesselIndex → A} (hJ : IsIntMatrix (integers : Subring A) T.splitGram)
    (hu : u ∈ intVectors (integers : Subring A) 𝔰.BesselIndex)
    (hv : v ∈ intVectors (integers : Subring A) 𝔰.BesselIndex) :
    star u ⬝ᵥ T.splitGram *ᵥ v ∈ (integers : Subring A) :=
  sum_mem fun i _ ↦ mul_mem (isAdelic.toIsStarStable.star_mem (hu i)) (hJ.mulVec hv i)

/-- **The ultrametric floor step.** -/
lemma MulDiffer.of_succ {r : Aˣ} {g g' : T.G} {a : Fin 𝔰.ϱ} {μ : A} {d : Aˣ}
    (hJ : IsIntMatrix (integers : Subring A) T.splitGram)
    (hr_star : star r.val = r) (hr : r.val ∈ integers) (hμ : μ ∈ integers)
    (hd : d.val ∈ integers)
    (hf : ∃ f, CongrBelow a (Pi.single (inl a) 1) f ∧
      g⁻¹.val.val *ᵥ f ∈ intVectors (integers : Subring A) 𝔰.BesselIndex)
    (hf' : ∃ f', CongrBelow a (Pi.single (inl a) 1) f' ∧
      g'⁻¹.val.val *ᵥ f' ∈ intVectors (integers : Subring A) 𝔰.BesselIndex)
    (hζ : ∃ ζ : 𝔰.BesselIndex → A, IsOrthogonalBelow a ζ ∧ ζ (eStar a) = 1 ∧
      d.val • (g⁻¹.val.val *ᵥ ζ) ∈ intVectors (integers : Subring A) 𝔰.BesselIndex ∧
      ∃ ζ', CongrBelow a ζ ζ' ∧ (d.val * r⁻¹.val) • (g⁻¹.val.val *ᵥ ζ - g'⁻¹.val.val *ᵥ ζ') ∈
        intVectors (integers : Subring A) 𝔰.BesselIndex)
    (h : MulDiffer r g g' (a + 1) μ) : MulDiffer r g g' a (μ * d * star d.val) := by
  intro c ω hω hω_int
  obtain ⟨f, hf, hf_int⟩ := hf
  obtain ⟨f', hf', hf'_int⟩ := hf'
  obtain ⟨ζ, hζ, hζ_one, hζ_int, ζ', hζ', hζ_agree⟩ := hζ
  set M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := g⁻¹.val.val with hM
  set M' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := g'⁻¹.val.val with hM'
  have hd_star : star d.val ∈ integers := isAdelic.toIsStarStable.star_mem hd
  have hr_inv : star r⁻¹.val = r⁻¹.val := by
    rw [← inverse_star_unit, hr_star, Ring.inverse_unit]
  set α : A := ω (eStar a) with hα
  have h_form : star (M *ᵥ f) ⬝ᵥ T.splitGram *ᵥ M *ᵥ ω = α := by
    rw [hM, U.form_mulVec_mulVec, hf.form_eq_left hω a.is_lt.le]
    simp [hα]
  have hα_int : c * α ∈ integers := by
    have : c * α = star (M *ᵥ f) ⬝ᵥ T.splitGram *ᵥ (c • (M *ᵥ ω)) := by
      rw [mulVec_smul, dotProduct_smul, h_form, smul_eq_mul]
    rw [this]
    exact form_mem hJ hf_int hω_int
  set ω₀ : 𝔰.BesselIndex → A := ω - α • ζ with hω₀
  have hω₀_orth : IsOrthogonalBelow (a + 1) ω₀ := fun b hb ↦ by
    obtain hb | hb := Nat.lt_succ_iff_lt_or_eq.1 hb
    · simp [hω₀, hω b hb, hζ b hb]
    · simp [hω₀, hα, Fin.ext hb, hζ_one]
  have hω₀_int : (c * d.val) • (M *ᵥ ω₀) ∈ intVectors (integers : Subring A) 𝔰.BesselIndex := by
    intro k
    have : ((c * d.val) • (M *ᵥ ω₀)) k =
        d.val * (c • (M *ᵥ ω)) k - (c * α) * (d.val • (M *ᵥ ζ)) k := by
      simp only [hω₀, mulVec_sub, mulVec_smul, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    rw [this]
    exact sub_mem (mul_mem hd (hω_int k)) (mul_mem hα_int (hζ_int k))
  obtain ⟨ω₀', hω₀', h_agree⟩ := h (c * d.val) ω₀ hω₀_orth hω₀_int
  set μ₀ : A := ω₀' (inl a) - ω₀ (inl a) with hμ₀
  -- the vector `d g'⁻¹ ζ'` is integral
  have hζ'_int : d.val • (M' *ᵥ ζ') ∈ intVectors (integers : Subring A) 𝔰.BesselIndex := by
    intro k
    have : (d.val • (M' *ᵥ ζ')) k =
        (d.val • (M *ᵥ ζ)) k - r.val * ((d.val * r⁻¹.val) • (M *ᵥ ζ - M' *ᵥ ζ')) k := by
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have : r.val * r⁻¹.val = 1 := Units.mul_inv r
      linear_combination (d.val * ((M *ᵥ ζ) k - (M' *ᵥ ζ') k)) * this
    rw [this]
    exact sub_mem (hζ_int k) (mul_mem hr (hζ_agree k))
  have hμ₀_int : μ * c * d.val * star d.val * r⁻¹.val * μ₀ ∈ integers := by
    have h_eq : μ₀ = star (M' *ᵥ ζ') ⬝ᵥ T.splitGram *ᵥ (M' *ᵥ ω₀') -
        star (M *ᵥ ζ) ⬝ᵥ T.splitGram *ᵥ (M *ᵥ ω₀) := by
      rw [hM, hM', U.form_mulVec_mulVec, U.form_mulVec_mulVec, hμ₀,
        hω₀'.form_sub_form (T := T) hω₀_orth hζ hζ_one hζ']
    have h_id : μ * c * d.val * star d.val * r⁻¹.val * μ₀ =
        -(star (d.val • (M' *ᵥ ζ')) ⬝ᵥ T.splitGram *ᵥ
            ((μ * (c * d.val) * r⁻¹.val) • (M *ᵥ ω₀ - M' *ᵥ ω₀'))) -
          μ * (star ((d.val * r⁻¹.val) • (M *ᵥ ζ - M' *ᵥ ζ')) ⬝ᵥ T.splitGram *ᵥ
            ((c * d.val) • (M *ᵥ ω₀))) := by
      rw [h_eq]
      simp only [star_smul, star_mul', hr_inv, mulVec_smul, mulVec_sub, smul_dotProduct,
        dotProduct_smul, star_sub, sub_dotProduct, dotProduct_sub, smul_eq_mul]
      ring
    rw [h_id]
    exact sub_mem (neg_mem (form_mem hJ hζ'_int h_agree))
      (mul_mem hμ (form_mem hJ hζ_agree hω₀_int))
  refine ⟨α • ζ' + (ω₀' - μ₀ • f'), fun k hk ↦ ?_, ?_⟩
  · rw [Pi.add_apply, hω₀'.sub_smul hf' k hk]
    simp [hω₀, hζ' k hk]
  · intro k
    have h_id : ((μ * d.val * star d.val * c * r⁻¹.val) •
        (M *ᵥ ω - M' *ᵥ (α • ζ' + (ω₀' - μ₀ • f')))) k =
        star d.val * ((μ * (c * d.val) * r⁻¹.val) • (M *ᵥ ω₀ - M' *ᵥ ω₀')) k +
        (μ * star d.val * (c * α)) * ((d.val * r⁻¹.val) • (M *ᵥ ζ - M' *ᵥ ζ')) k +
        (μ * c * d.val * star d.val * r⁻¹.val * μ₀) * (M' *ᵥ f') k := by
      simp only [hω₀, mulVec_add, mulVec_sub, mulVec_smul, Pi.smul_apply, Pi.sub_apply,
        Pi.add_apply, smul_eq_mul]
      ring
    rw [h_id]
    exact add_mem (add_mem (mul_mem hd_star (h_agree k))
      (mul_mem (mul_mem (mul_mem hμ hd_star) hα_int) (hζ_agree k))) (mul_mem hμ₀_int (hf'_int k))

/-- The descent over the floors below `j`: the constants multiply. -/
lemma MulDiffer.on_whole_space {r : Aˣ} {g g' : T.G} (hJ : IsIntMatrix (integers : Subring A) T.splitGram)
    (hr_star : star r.val = r) (hr : r.val ∈ integers) (e : ℕ → A) {j : ℕ} (hj : j ≤ 𝔰.ϱ)
    (hf : ∀ a : Fin 𝔰.ϱ, a.val < j → ∃ f, CongrBelow a (Pi.single (inl a) 1) f ∧
      g⁻¹.val.val *ᵥ f ∈ intVectors (integers : Subring A) 𝔰.BesselIndex)
    (hf' : ∀ a : Fin 𝔰.ϱ, a.val < j → ∃ f', CongrBelow a (Pi.single (inl a) 1) f' ∧
      g'⁻¹.val.val *ᵥ f' ∈ intVectors (integers : Subring A) 𝔰.BesselIndex)
    (hζ : ∀ a : Fin 𝔰.ϱ, a.val < j → ∃ d : Aˣ, d.val ∈ integers ∧ d.val * star d.val = e a ∧
      ∃ ζ : 𝔰.BesselIndex → A, IsOrthogonalBelow a ζ ∧ ζ (eStar a) = 1 ∧
      d.val • (g⁻¹.val.val *ᵥ ζ) ∈ intVectors (integers : Subring A) 𝔰.BesselIndex ∧
      ∃ ζ', CongrBelow a ζ ζ' ∧ (d.val * r⁻¹.val) • (g⁻¹.val.val *ᵥ ζ - g'⁻¹.val.val *ᵥ ζ') ∈
        intVectors (integers : Subring A) 𝔰.BesselIndex)
    {μ : A} (hμ : μ ∈ integers) (h : MulDiffer r g g' j μ) :
    MulDiffer r g g' 0 (μ * ∏ a ∈ Finset.range j, e a) := by
  induction j generalizing μ with
  | zero => simpa using h
  | succ j ih =>
    have hjϱ : j < 𝔰.ϱ := hj
    obtain ⟨d, hd, hde, hζj⟩ := hζ ⟨j, hjϱ⟩ (Nat.lt_succ_self j)
    have h_step : MulDiffer r g g' j (μ * d * star d.val) :=
      MulDiffer.of_succ (a := ⟨j, hjϱ⟩) hJ hr_star hr hμ hd (hf ⟨j, hjϱ⟩ (Nat.lt_succ_self j))
        (hf' ⟨j, hjϱ⟩ (Nat.lt_succ_self j)) hζj h
    have hμ' : μ * d * star d.val ∈ integers :=
      mul_mem (mul_mem hμ hd) (isAdelic.toIsStarStable.star_mem hd)
    have := ih hjϱ.le (fun a ha ↦ hf a (ha.trans (Nat.lt_succ_self j)))
      (fun a ha ↦ hf' a (ha.trans (Nat.lt_succ_self j)))
      (fun a ha ↦ hζ a (ha.trans (Nat.lt_succ_self j))) hμ' h_step
    have h_eq : μ * d * star d.val * ∏ a ∈ Finset.range j, e a =
        μ * ∏ a ∈ Finset.range (j + 1), e a := by
      rw [prod_range_succ, ← hde]; ring
    rwa [h_eq] at this

/-- On the whole space, the constant `μ` clears the denominators of `(x - 1) / r`, up to `star`. -/
lemma MulDiffer.mem_of_zero {r : Aˣ} {g x : T.G} (hJ : IsIntMatrix (integers : Subring A) T.splitGram)
    (hJinv : IsIntMatrix (integers : Subring A) T.splitGram⁻¹)
    (hr_star : star r.val = r) {μ : A} (h : MulDiffer r g (g * x) 0 μ) (a b : 𝔰.BesselIndex) :
    star μ * (r⁻¹.val • ((x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) - 1)) a b ∈ integers := by
  set N : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := r⁻¹.val • (x⁻¹.val.val - 1) with hN
  have h_col (k n : 𝔰.BesselIndex) : μ * N n k ∈ integers := by
    set ω : 𝔰.BesselIndex → A := g.val.val *ᵥ Pi.single k 1 with hω
    have hω_int : (1 : A) • (g⁻¹.val.val *ᵥ ω) ∈ intVectors (integers : Subring A) _ := by
      intro i
      have : g⁻¹.val.val *ᵥ ω = Pi.single k 1 := by
        rw [hω, mulVec_mulVec]
        change (g⁻¹ * g : T.G).val.val *ᵥ _ = _
        rw [inv_mul_cancel]
        exact one_mulVec _
      rw [this, one_smul, Pi.single_apply]
      split_ifs <;> simp
    obtain ⟨ω', h_congr, h_agree⟩ := h 1 ω (fun b hb ↦ absurd hb b.val.not_lt_zero) hω_int
    obtain rfl : ω = ω' := funext fun m ↦ (h_congr m (Nat.zero_le _)).symm
    have h_entry : μ * N n k = -((μ * 1 * r⁻¹.val) • (g⁻¹.val.val *ᵥ ω - (g * x)⁻¹.val.val *ᵥ ω)) n := by
      simp only [hN, hω, mulVec_mulVec]
      simp [mul_sub, Matrix.mul_assoc, Matrix.sub_mulVec, mulVec_single]
      ring
    rw [h_entry]
    exact neg_mem (h_agree n)
  have hr_inv : star r⁻¹.val = r⁻¹.val := by
    rw [← inverse_star_unit, hr_star, Ring.inverse_unit]
  have h_adj : T.splitGram * (star μ • r⁻¹.val • (x.val.val - 1)) = (μ • N)ᴴ * T.splitGram := by
    have h_inv : T.splitGram * x.val.val = x⁻¹.val.valᴴ * T.splitGram := by
      simpa only [inv_inv] using U.form_mul_inv_eq x⁻¹
    simp [hN, hr_inv, conjTranspose_smul, h_inv, mul_sub, Matrix.sub_mul, smul_smul, mul_comm]
  have h_det : IsUnit T.splitGram.det := IsHermitianUnit.isUnit.map detMonoidHom
  have hX : star μ • r⁻¹.val • (x.val.val - 1) = T.splitGram⁻¹ * ((μ • N)ᴴ * T.splitGram) := by
    rw [← h_adj, nonsing_inv_mul_cancel_left _ _ h_det]
  have hY : IsIntMatrix (integers : Subring A) (μ • N)ᴴ := fun i j ↦ by
    simpa using isAdelic.toIsStarStable.star_mem (h_col i j)
  have := (hJinv.mul (hY.mul hJ)) a b
  rw [← hX] at this
  simpa [smul_smul] using this

end IntegralPlace.Linear

namespace IntegralPlace.IsLargeLatticeData

open Linear

variable {F : PlaceData ι T (m + 1)} [h : IsLargeLatticeData F]

include h in
/-- The Gram matrix and its inverse are integral. -/
lemma splitGram_int : IsIntMatrix (integers : Subring A) T.splitGram ∧
    IsIntMatrix (integers : Subring A) T.splitGram⁻¹ := by
  have := (h.gauge 1 (one_mem integers) (star_one A)).splitGram_and_inv_mem
  exact ⟨fun i j ↦ by simpa using this.1 i j, fun i j ↦ by simpa using this.2 i j⟩

/-- A point near at `j` has integral lifts of the `e_a`, `a < j`. -/
lemma exists_int_lift {j : ℕ} {g : T.G} (h_near : F.IsNear j g) {a : Fin 𝔰.ϱ} (ha : a.val < j) :
    ∃ f, CongrBelow a (Pi.single (inl a) 1) f ∧
      g⁻¹.val.val *ᵥ f ∈ intVectors (integers : Subring A) 𝔰.BesselIndex := by
  obtain ⟨⟨f, hf, hf_len⟩⟩ := Gauge.isBalanced_of_isNear
    (Γ := h.gauge 1 (one_mem integers) (star_one A)) h_near ha
  exact ⟨f, hf, fun i ↦ by simpa [LengthLeAt, vecsOfSize] using hf_len i⟩

/-- **Head units at the finite places, by Cramer's rule in the gauge of scale `1`.** If the head `r`
is adapted to the gauge of scale `α`, then `α z⁻¹ e*_a` is integral for `a < j`. -/
lemma alpha_smul_mem_of_isHead {j : ℕ} {α : Aˣ} {hα : α.val ∈ integers}
    {hα_star : star α.val = α.val} {r : ℕ → Aˣ} (hr : (h.gauge α hα hα_star).IsHead j r)
    {z : T.G} (hz : F.IsNear j z) (h_near : F.IsNear j ((weylElem j r)⁻¹ * z)) {a : Fin 𝔰.ϱ}
    (ha : a.val < j) :
    α.val • (z⁻¹.val.val *ᵥ Pi.single (eStar a) 1) ∈
      intVectors (integers : Subring A) 𝔰.BesselIndex := by
  obtain ⟨s, hs, h_box⟩ := hz
  let Γ₁ : Gauge F := h.gauge 1 (one_mem integers) (star_one A)
  set Pr : Aˣ := ∏ b ∈ Finset.range (a + 1), r b
  have h_cr (i : 𝔰.BesselIndex) : Pr.val * s.val.val i (eStar a) ∈ integers := by
    have := head_prod_mul_dual_mem_ofSize (S := Γ₁.toSize) Γ₁.hasMatrixSize_boxSet h_near hs
      h_box ha i
    simpa [Γ₁, Pr, Units.coe_prod] using this
  have hP : α.val * Pr⁻¹.val ∈ integers := by simpa using hr (a + 1) ha
  have h_col : α.val • (s.val.val *ᵥ Pi.single (eStar a) 1) ∈
      intVectors (integers : Subring A) 𝔰.BesselIndex := by
    intro i
    have : (α.val • (s.val.val *ᵥ Pi.single (eStar a) 1)) i =
        (α.val * Pr⁻¹.val) * (Pr.val * s.val.val i (eStar a)) := by
      have h_e : (s.val.val *ᵥ Pi.single (eStar a) 1) i = s.val.val i (eStar a) := by
        simp [mulVec, dotProduct, Pi.single_apply]
      rw [Pi.smul_apply, h_e, smul_eq_mul]
      have := Units.inv_mul Pr
      linear_combination (-(α.val * s.val.val i (eStar a))) * this
    rw [this]
    exact mul_mem hP (h_cr i)
  have h_eq : z⁻¹.val.val *ᵥ Pi.single (eStar a) 1 =
      (s * z)⁻¹.val.val *ᵥ s.val.val *ᵥ Pi.single (eStar a) 1 := by
    rw [mulVec_mulVec]
    simp [mul_assoc]
  have h_inv : IsIntMatrix (integers : Subring A) (s * z)⁻¹.val.val :=
    (inv_mem (boxSet_eq.le h_box)).1.isIntMatrix
  rw [h_eq, ← mulVec_smul]
  exact h_inv.mulVec h_col

/-- Under a head, `α g ∈ 𝔡_a` for `a < j`. -/
lemma alpha_mul_levelUnit_mem_stableProducts {j : ℕ} {α : Aˣ} {hα : α.val ∈ integers}
    {hα_star : star α.val = α.val} {p q : ℕ → Aˣ} (hp : (h.gauge α hα hα_star).IsHead j p)
    (hq : (h.gauge α hα hα_star).IsHead j q) {x y : T.G} (hx : F.IsNear j x)
    (hy : F.IsNear j (x * y)) (hpx : F.IsNear j ((weylElem j p)⁻¹ * x))
    (hqy : F.IsNear j ((weylElem j q)⁻¹ * (x * y))) {a : Fin 𝔰.ϱ} (ha : a.val < j) :
    (α * F.levelUnit).val ∈ F.stableProducts a x y := by
  have hg : F.levelUnit.val ∈ integers := h.integral_data.2.2.1
  set e : 𝔰.BesselIndex → A := Pi.single (eStar a) 1
  set w : 𝔰.BesselIndex → A := (α * F.levelUnit).val • e
  have h1 := alpha_smul_mem_of_isHead hp hx hpx ha
  have h2 := alpha_smul_mem_of_isHead hq hy hqy ha
  have h_orth : IsOrthogonalBelow a w := fun b hb ↦ by
    have h_ne : (eStar b : 𝔰.BesselIndex) ≠ eStar a := by simpa using (Fin.ne_of_lt hb)
    simp [w, e, Pi.single_apply, h_ne]
  refine ⟨w, ⟨h_orth, w, .refl a w, ?_⟩, by simp [w, e]⟩
  rw [closePairs_eq]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · show (x⁻¹.val.val *ᵥ w) i ∈ integers
    have : (x⁻¹.val.val *ᵥ w) i = F.levelUnit.val * (α.val • (x⁻¹.val.val *ᵥ e)) i := by
      simp only [w, mulVec_smul, Pi.smul_apply, smul_eq_mul, Units.val_mul]; ring
    rw [this]; exact mul_mem hg (h1 i)
  · show (F.levelUnit⁻¹.val • (x⁻¹.val.val *ᵥ w - (x * y)⁻¹.val.val *ᵥ w)) i ∈ integers
    have : (F.levelUnit⁻¹.val • (x⁻¹.val.val *ᵥ w - (x * y)⁻¹.val.val *ᵥ w)) i =
        (α.val • (x⁻¹.val.val *ᵥ e)) i - (α.val • ((x * y)⁻¹.val.val *ᵥ e)) i := by
      simp only [w, mulVec_smul, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Units.val_mul]
      have : F.levelUnit⁻¹.val * F.levelUnit.val = 1 := Units.inv_mul _
      linear_combination (α.val * ((x⁻¹.val.val *ᵥ e) i - ((x * y)⁻¹.val.val *ᵥ e) i)) * this
    rw [this]; exact sub_mem (h1 i) (h2 i)

/-- A unit `d ∈ 𝔡_a` gives the dual `d⁻¹ w` of `e_a`. -/
lemma dual_of_mem_stableProducts {a : Fin 𝔰.ϱ} {x y : T.G} {d : Aˣ}
    (hd : d.val ∈ F.stableProducts a x y) :
    ∃ ζ : 𝔰.BesselIndex → A, IsOrthogonalBelow a ζ ∧ ζ (eStar a) = 1 ∧
      d.val • (x⁻¹.val.val *ᵥ ζ) ∈ intVectors (integers : Subring A) 𝔰.BesselIndex ∧
      ∃ ζ', CongrBelow a ζ ζ' ∧ (d.val * F.levelUnit⁻¹.val) •
        (x⁻¹.val.val *ᵥ ζ - (x * y)⁻¹.val.val *ᵥ ζ') ∈
        intVectors (integers : Subring A) 𝔰.BesselIndex := by
  obtain ⟨w, ⟨h_orth, w', h_congr, h_close⟩, hw⟩ := hd
  rw [closePairs_eq] at h_close
  obtain ⟨h_int, h_cong⟩ := h_close
  refine ⟨d⁻¹.val • w, h_orth.smul _, ?_, ?_, d⁻¹.val • w', h_congr.smul _, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    change d⁻¹.val * w (eStar a) = 1
    rw [show w (eStar a) = d.val from hw, Units.inv_mul]
  · rwa [mulVec_smul, smul_smul, Units.mul_inv, one_smul]
  · rwa [mulVec_smul, mulVec_smul, ← smul_sub, smul_smul, mul_right_comm, Units.mul_inv,
      one_mul]

/-- The top of the descent: the pair is close on `Y^(ϱ)` with constant `1`. -/
lemma mulDiffer_top {x y u v : T.G} (hu : u ∈ T.besselU) (hv : v ∈ T.besselU)
    (hy : v * y ∈ F.boxSet)
    (h_close : IsIntMatrix (integers : Subring A)
      (F.levelUnit⁻¹.val • ((v * y).val.val - (u * x).val.val))) :
    MulDiffer F.levelUnit x y 𝔰.ϱ 1 := by
  intro c ω hω hω_int
  have h_mem : v⁻¹ * u ∈ unipotentBelow 𝔰.ϱ :=
    (unipotentBelow_eq_besselU .refl).ge (mul_mem (inv_mem hv) hu)
  refine ⟨(v⁻¹ * u).val.val *ᵥ ω, hω.congrBelow_mulVec h_mem, ?_⟩
  have h_eq : F.levelUnit⁻¹.val • (x⁻¹.val.val *ᵥ ω - y⁻¹.val.val *ᵥ (v⁻¹ * u).val.val *ᵥ ω) =
      ((v * y)⁻¹.val.val * (F.levelUnit⁻¹.val • ((v * y).val.val - (u * x).val.val))) *ᵥ
        x⁻¹.val.val *ᵥ ω := by
    simp [smul_mulVec, sub_mulVec, mul_sub, sub_mul, mul_assoc]
  have h_inv : IsIntMatrix (integers : Subring A) (v * y)⁻¹.val.val :=
    (inv_mem (boxSet_eq.le hy)).1.isIntMatrix
  rw [show (1 * c * F.levelUnit⁻¹.val) = c * F.levelUnit⁻¹.val by ring, ← smul_smul, h_eq,
    ← mulVec_smul]
  exact (h_inv.mul h_close).mulVec hω_int

/-- **A large denominator forces a deep vector, with linear exponents.** As
`exists_volume_stableProducts_le`, but the condition is
`(2 / |α|) ^ (1000 n) · |c| ≤ 2 σ ^ (100 n)`. -/
theorem exists_volume_stableProducts_le_linear (Z : F.IntermediateGroup) {j : ℕ}
    {p q : ℕ → Aˣ} {α : Aˣ} {hα : α.val ∈ integers} {hα_star : star α.val = α.val}
    (hp_head : (h.gauge α hα hα_star).IsHead j p) (hq_head : (h.gauge α hα hα_star).IsHead j q)
    (hg_size : j ≠ 0 → F.levelUnit⁻¹.val ∈ (h.gauge α hα hα_star).ofSize 1) {c : Aˣ}
    {σ : ℝ≥0∞} (hσ_lt : σ < 1)
    (hσ_bound : (2 / P.modulus α) ^ (1000 * 𝔰.n) * P.modulus c ≤ 2 * σ ^ (100 * 𝔰.n))
    {x y : T.G}
    (h_den : ∀ ε : A, ε ∈ integers →
      (∀ i k : 𝔰.BesselIndex, ε * (F.levelUnit⁻¹.val • (x.val.val - 1)) i k ∈ integers) →
        c⁻¹.val * ε ∈ integers)
    (h_pair : ⟪Z.besselVector y, Z.besselVector (y * x)⟫_ℂ ≠ 0)
    (hp_near : F.IsNear j ((weylElem j p)⁻¹ * y))
    (hq_near : F.IsNear j ((weylElem j q)⁻¹ * (y * x))) :
    ∃ i : Fin 𝔰.ϱ, j ≤ i ∧ volume (F.stableProducts i y x) ≤ σ ^ 2 := by
  by_contra! h_large
  obtain ⟨hJ, hJinv⟩ := splitGram_int (F := F)
  obtain ⟨-, -, hg, hg_star⟩ := h.integral_data
  obtain ⟨hmα0, hmα_top⟩ := modulus_ne_zero_and_ne_top α
  have hmα1 : P.modulus α ≤ 1 := modulus_le_one α hα
  have hσ1 : σ ≤ 1 := hσ_lt.le
  let Γ₁ : Gauge F := h.gauge 1 (one_mem integers) (star_one A)
  obtain ⟨u, hu, v, hv, huy, hvyx, h_close⟩ :=
    exists_mem_boxSet_hasMatrixSize_of_inner_ne_zero Z (Γ := Γ₁) h_pair
  have h_close' : IsIntMatrix (integers : Subring A)
      (F.levelUnit⁻¹.val • ((v * (y * x)).val.val - (u * y).val.val)) :=
    fun a b ↦ by simpa [Γ₁] using h_close a b
  have hy_near (l : ℕ) : F.IsNear l y :=
    ⟨u, mem_partialUnitriangularGroup_of_mem_besselU hu, huy⟩
  have hyx_near (l : ℕ) : F.IsNear l (y * x) :=
    ⟨v, mem_partialUnitriangularGroup_of_mem_besselU hv, hvyx⟩
  -- a unit in each `𝔡_a`, of modulus at least `(σ |α|)²`
  have h_units (a : Fin 𝔰.ϱ) : ∃ d : Aˣ, d.val ∈ integers ∧ d.val ∈ F.stableProducts a y x ∧
      (σ * P.modulus α) ^ 2 ≤ P.modulus d := by
    by_cases ha : a.val < j
    · refine ⟨α * F.levelUnit, mul_mem hα hg,
        alpha_mul_levelUnit_mem_stableProducts hp_head hq_head (hy_near j) (hyx_near j)
          hp_near hq_near ha, ?_⟩
      have hαg : P.modulus (α * F.levelUnit⁻¹).val ≤ 1 :=
        modulus_le_one _ (by simpa using hg_size (by lia))
      have h_le : P.modulus α ≤ P.modulus F.levelUnit := by
        have hg0 := modulus_ne_zero_and_ne_top F.levelUnit
        rw [Units.val_mul, map_mul, modulus_inv] at hαg
        exact (ENNReal.mul_inv_le_iff hg0.1 hg0.2).1 hαg |>.trans_eq (one_mul _)
      calc (σ * P.modulus α) ^ 2 ≤ (1 * P.modulus α) ^ 2 := by gcongr
        _ = P.modulus α * P.modulus α := by ring
        _ ≤ P.modulus α * P.modulus F.levelUnit := by gcongr
        _ = P.modulus (α * F.levelUnit).val := by rw [Units.val_mul, map_mul]
    · obtain ⟨d, hd, hd_mem, hd_vol⟩ := exists_unit_mem_stableProducts Z a x h_pair
      refine ⟨d, hd, hd_mem, ?_⟩
      calc (σ * P.modulus α) ^ 2 ≤ (σ * 1) ^ 2 := by gcongr
        _ = σ ^ 2 := by ring
        _ ≤ volume (F.stableProducts a y x) := (h_large a (by lia)).le
        _ ≤ P.modulus d := hd_vol
  choose d hd_int hd_mem hd_mod using h_units
  let e : ℕ → A := fun k ↦ if hk : k < 𝔰.ϱ then (d ⟨k, hk⟩).val * star (d ⟨k, hk⟩).val else 1
  have h_top : MulDiffer F.levelUnit y (y * x) 𝔰.ϱ 1 := mulDiffer_top hu hv hvyx h_close'
  have h_whole := MulDiffer.on_whole_space hJ hg_star hg e le_rfl
    (fun a ha ↦ exists_int_lift (hy_near 𝔰.ϱ) ha) (fun a ha ↦ exists_int_lift (hyx_near 𝔰.ϱ) ha)
    (fun a _ ↦ ⟨d a, hd_int a, by simp [e, a.is_lt], dual_of_mem_stableProducts (hd_mem a)⟩)
    (one_mem _) h_top
  let D : Aˣ := ∏ a : Fin 𝔰.ϱ, d a * star (d a)
  have hD : (1 : A) * ∏ a ∈ Finset.range 𝔰.ϱ, e a = D.val := by
    rw [one_mul, Finset.prod_range, Units.coe_prod]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    simp [e, a.is_lt, Units.coe_star]
  rw [hD] at h_whole
  have h_mem := MulDiffer.mem_of_zero hJ hJinv hg_star h_whole
  have hD_int : D.val ∈ integers := by
    rw [Units.coe_prod]
    exact prod_mem fun a _ ↦ mul_mem (hd_int a) (by
      rw [Units.coe_star]; exact isAdelic.toIsStarStable.star_mem (hd_int a))
  have h_div : c⁻¹.val * star D.val ∈ integers :=
    h_den _ (isAdelic.toIsStarStable.star_mem hD_int) h_mem
  have h_mD : P.modulus D.val ≤ P.modulus c := by
    have := modulus_le_one (c⁻¹ * star D) (by simpa [Units.coe_star] using h_div)
    have hc0 := modulus_ne_zero_and_ne_top c
    rw [Units.val_mul, map_mul, modulus_inv, Units.coe_star,
      (modulus_star_and_neg _).1] at this
    rw [← mul_one (P.modulus c)]
    exact (ENNReal.inv_mul_le_iff hc0.1 hc0.2).1 this
  have h_lower : (σ * P.modulus α) ^ (4 * 𝔰.ϱ) ≤ P.modulus D.val := by
    rw [Units.coe_prod, map_prod]
    calc (σ * P.modulus α) ^ (4 * 𝔰.ϱ) = ∏ _a : Fin 𝔰.ϱ, ((σ * P.modulus α) ^ 2) ^ 2 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_mul]
          ring_nf
      _ ≤ ∏ a : Fin 𝔰.ϱ, P.modulus (d a * star (d a)).val :=
          Finset.prod_le_prod fun a _ ↦ by
            rw [Units.val_mul, map_mul, Units.coe_star, (modulus_star_and_neg _).1, ← sq]
            gcongr
            exact hd_mod a
  -- compare
  set L : ℝ≥0∞ := 2 / P.modulus α with hL_def
  have hL2 : 2 ≤ L := two_le_two_div_modulus hα
  have hL1 : 1 ≤ L := one_le_two.trans hL2
  have hLα : L * P.modulus α = 2 := ENNReal.div_mul_cancel hmα0 hmα_top
  have hn : 4 * 𝔰.ϱ + 1 ≤ 100 * 𝔰.n := by simp [Shape.n]; lia
  obtain ⟨k, hk⟩ : ∃ k, 1000 * 𝔰.n = k + 1 + 4 * 𝔰.ϱ := ⟨1000 * 𝔰.n - 1 - 4 * 𝔰.ϱ, by
    simp [Shape.n]; lia⟩
  rcases eq_or_ne σ 0 with rfl | hσ0
  · have hc0 := (modulus_ne_zero_and_ne_top c).1
    have : L ^ (1000 * 𝔰.n) * P.modulus c = 0 := by
      refine le_antisymm (hσ_bound.trans_eq ?_) zero_le
      simp [Shape.n]
    simp [mul_eq_zero, hc0, (zero_lt_two.trans_le hL2).ne'] at this
  set X : ℝ≥0∞ := 2 * σ ^ (4 * 𝔰.ϱ)
  have hX0 : X ≠ 0 := by simp [X, hσ0]
  have hXtop : X ≠ ∞ := by simp [X, (hσ_lt.trans_le le_top).ne, mul_eq_top]
  have h_key : X ≤ X * σ :=
    calc X ≤ L ^ (k + 1) * 2 ^ (4 * 𝔰.ϱ) * σ ^ (4 * 𝔰.ϱ) := by
          refine mul_le_mul_of_nonneg_right ?_ zero_le
          calc (2 : ℝ≥0∞) ≤ L ^ (k + 1) := hL2.trans (le_self_pow₀ hL1 (by lia))
            _ ≤ L ^ (k + 1) * 2 ^ (4 * 𝔰.ϱ) := le_mul_of_one_le_right' (one_le_pow₀ one_le_two)
      _ = L ^ (1000 * 𝔰.n) * (σ * P.modulus α) ^ (4 * 𝔰.ϱ) := by
          rw [hk, ← hLα]; ring
      _ ≤ L ^ (1000 * 𝔰.n) * P.modulus c := by gcongr; exact h_lower.trans h_mD
      _ ≤ 2 * σ ^ (100 * 𝔰.n) := hσ_bound
      _ ≤ 2 * σ ^ (4 * 𝔰.ϱ + 1) := mul_le_mul_of_nonneg_left (pow_le_pow_right_of_le_one' hσ1 hn) zero_le
      _ = X * σ := by simp only [X, pow_succ]; ring
  have h3 : X * σ < X := by simpa [mul_comm] using ENNReal.mul_lt_mul_left hX0 hXtop hσ_lt
  exact (h_key.trans_lt h3).false


/-- **`FinitePlaceLinearDepth` holds**: at the finite places the dyadic shells are shells
with depth exponents `(100 n, 1000 n)`. -/
theorem _root_.New.Floors.finitePlaceLinearDepth : New.Floors.FinitePlaceLinearDepth := by
  intro A ι 𝔰 _ _ P _ _ m T _ F Z h j p q Γ α hα hα_star hΓ hp hq hg t
  have hS := isShell_dyadicShell Z hΓ hp hq hg t
  subst hΓ
  refine ⟨hS.one_le_height, hS.height_ne_top, hS.exists_cover, fun x hx σ hσ_lt hσ ↦ ?_⟩
  obtain ⟨J, ⟨hJ, rfl⟩, hxJ⟩ := Set.mem_iUnion₂.1 hx
  have h_half : (2 : ℝ≥0∞) ^ Nat.clog 2 J.cardQuot ≤ 2 * J.cardQuot := by
    exact_mod_cast two_pow_clog_le_two_mul hJ
  obtain ⟨c, -, h_card, hJ_eq⟩ := exists_generator_of_mem_idealShell hxJ
  obtain ⟨-, hx_den⟩ := hxJ
  obtain ⟨hc0, hc_top⟩ := modulus_ne_zero_and_ne_top c
  have h_bound : (2 / P.modulus α) ^ (1000 * 𝔰.n) * P.modulus c ≤ 2 * σ ^ (100 * 𝔰.n) := by
    have hσ' : (2 / P.modulus α) ^ (1000 * 𝔰.n) ≤ σ ^ (100 * 𝔰.n) * 2 ^ Nat.clog 2 J.cardQuot :=
      hσ
    calc (2 / P.modulus α) ^ (1000 * 𝔰.n) * P.modulus c
        ≤ σ ^ (100 * 𝔰.n) * (2 * (P.modulus c)⁻¹) * P.modulus c := by
          gcongr
          rw [← h_card]
          exact hσ'.trans (by gcongr)
      _ = 2 * σ ^ (100 * 𝔰.n) * ((P.modulus c)⁻¹ * P.modulus c) := by ring
      _ = 2 * σ ^ (100 * 𝔰.n) := by rw [ENNReal.inv_mul_cancel hc0 hc_top, mul_one]
  have h_dvd (ε : A) (hε : ε ∈ integers)
      (h_den : ∀ i k : 𝔰.BesselIndex, ε * (F.levelUnit⁻¹.val • (x.val.val - 1)) i k ∈ integers) :
      c⁻¹.val * ε ∈ integers :=
    (hx_den.trans hJ_eq).subset ⟨hε, h_den⟩
  exact hasDeepVector_inv_iff.2 fun y ⟨hy, h_near_p, h_near_q⟩ ↦
    exists_volume_stableProducts_le_linear Z hp hq hg hσ_lt h_bound h_dvd hy h_near_p h_near_q

end IntegralPlace.IsLargeLatticeData

end New.Floors

/-- The linear depth relation at the finite places (`finitePlaceLinearDepth`, proved above) as an
instance instFiniteSharpDepth : the shell bounds of `Strip.New.Spanning.Frames.FiniteShells` that take `[FiniteSharpDepth]` hold
unconditionally. -/
instance New.Floors.instFiniteSharpDepth : New.Floors.FiniteSharpDepth :=
  ⟨New.Floors.finitePlaceLinearDepth⟩
