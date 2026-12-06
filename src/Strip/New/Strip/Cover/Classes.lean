module

public import Strip.New.Strip.Cover.Ledger
public import Strip.New.Strip.Cover.ClassType
public import Strip.New.Strip.Cover.SepFlatBump

set_option autoImplicit false

/-! # The classes at `n` rows

Constructs the frozen `ClassWeights D γ ρ Λ⋆` (`Λ⋆ = (4e)^{m̂}`) of `Cover/Interface.lean` from
the slice inputs, taken **abstractly** as `SliceShear` (has not landed):
a measurable family `𝒜̂(z) ∈ ℂ^{n×p}` that contains the columns of the base matrix `Z` of a
`SliceBase` ("𝒜̂ contains the columns Z"), factors as `𝒜̂(z) = Z·W(z)`,
and has `r(𝒜̂(z))² ≤ R̂_*² = 6nρ⁴` on the slice.

* the profile: the flat indicator bump at `R̂_*` (`indBump`), `FlatBump.toShearProfile` at the
  nodes `1 + j/m̂`, `R₁ = √2 R̂_*`, `Λ_abs ≤ (4e)^{m̂}`;
* **the box classes** (`boxWeights` + `shearChart(𝒜̂(z))` at `ϱ → n`):
  `χ_k(z) = ∫_{B_k} J(𝒜̂(z)) K(|Λ⁻¹𝒜̂(z)|²) dΛ` over the chart boxes `B_k` of side 1 of the base
  chart `ψ_Z` (`ClassBoxes`), which cover `𝓛̂ = {|Λ⁻¹Z|_F ≤ R₁}` uniformly in `z`;
* the regions `region k = {z : ∃ Λ ∈ B_k, |Λ⁻¹𝒜̂(z)|_F ≤ R₁}` and `supp`;
* `card_le`: `#K ≤ (π(R₁ + √(2m̂))²)^{m̂}/m̂! ≤ NclassBound` (class-set volume + box count);
* **`classShape`** (an interface request): every `z ∈ region k` has a class matrix
  `C = Λ⁻¹Z`, `Λ ∈ B_k ∩ 𝓛̂`, with `|C·W(z)|_F ≤ R₁` (the Levi-ball radius `R_w = R₁` in the
  class chart) and the type bounds (`c_Q = 1`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal New.BesselSystem New.RealPlace New.ShearHaar New.ShearPartition

namespace New.Strip34.Cover

variable {P : Parameters} (D : Data P)

/-- `R̂_* = (6n)^{1/2} ρ²`. -/
def Rhat : ℝ := √(6 * n D) * ρ D ^ 2

/-- `R₁ = √2 (N̂+1) R̂_*` (the outer radius of the shear profile of the flat-top bump
with `b = N̂R̂_*/2`, `a = b + R̂_*`, so `a + b = (N̂+1)R̂_*`). For an indicator bump it was `√2 R̂_*`. -/
def R1 : ℝ := √(2 * ((Nhat D + 1) * Rhat D) ^ 2)

/-- The flat-top inner radius `b = N̂R̂_*/2`. -/
def bR : ℝ := Nhat D * Rhat D / 2

/-- The flat-top outer radius `a = b + R̂_*`. -/
def aR : ℝ := bR D + Rhat D

lemma one_le_ρ : 1 ≤ ρ D := one_le_pow₀ D.filling.one_le_b

lemma Rhat_nonneg : 0 ≤ Rhat D := by unfold Rhat; have := one_le_ρ D; positivity

lemma R1_nonneg : 0 ≤ R1 D := Real.sqrt_nonneg _

lemma R1_sq : R1 D ^ 2 = 12 * n D * ρ D ^ 4 * (Nhat D + 1) ^ 2 := by
  rw [R1, Real.sq_sqrt (by positivity), mul_pow, Rhat, mul_pow, Real.sq_sqrt (by positivity)]; ring

lemma Rhat_pos : 0 < Rhat D := by
  unfold Rhat; have := one_le_ρ D; have : (0 : ℝ) < n D := Nat.cast_pos.2 (one_le_n D)
  positivity

lemma Nhat_pos : 0 < Nhat D := by
  unfold Nhat; have : (0 : ℝ) < n D := Nat.cast_pos.2 (one_le_n D); positivity

lemma bR_pos : 0 < bR D := by unfold bR; have := Nhat_pos D; have := Rhat_pos D; positivity

lemma bR_lt_aR : bR D < aR D := by unfold aR; linarith [Rhat_pos D]

lemma aR_sub_bR : aR D - bR D = Rhat D := by unfold aR; ring

lemma aR_add_bR_sq : (aR D + bR D) ^ 2 = ((Nhat D + 1) * Rhat D) ^ 2 := by
  unfold aR bR; ring

/-- `N̂` as a natural number: the real dimension of `𝔸 = ℂ^{n×(κ+n)}`. -/
def NhatN : ℕ := 2 * n D * (D.shape.k + n D)

lemma Nhat_eq : Nhat D = (NhatN D : ℝ) := by unfold Nhat NhatN; push_cast; ring

lemma NhatN_pos : 0 < NhatN D := by exact_mod_cast (Nhat_eq D) ▸ Nhat_pos D

/-- The flat-top space `𝔸 ≅ ℝ^{N̂}`. -/
abbrev AhatE : Type := EuclideanSpace ℝ (Fin (NhatN D))

/-- A unit vector of `𝔸` (the radial direction of `flatTopG`). -/
def eA : AhatE D := EuclideanSpace.single ⟨0, NhatN_pos D⟩ 1

lemma norm_eA : ‖eA D‖ = 1 := by simp [eA]

instance nontrivial_AhatE : Nontrivial (AhatE D) :=
  nontrivial_of_ne (eA D) 0 (fun h ↦ by simpa [h] using norm_eA D)

/-- Transport a flat bump along equalities of its radii. -/
def _root_.New.ShearPartition.FlatBump.cast {m : ℕ} {Rs S Rs' S' : ℝ} (h1 : Rs = Rs')
    (h2 : S = S') (G : FlatBump m Rs S) : FlatBump m Rs' S' := h1 ▸ h2 ▸ G

/-- **The flat-top bump** (`SepFlatBump.flatTopBump` on `𝔸`, `b = N̂R̂_*/2`,
`a = b + R̂_*`), as a `FlatBump m R̂_* ((N̂+1)R̂_*)²`. -/
def ftBump (m : ℕ) : FlatBump m (Rhat D) (((Nhat D + 1) * Rhat D) ^ 2) :=
  (flatTopBump (E := AhatE D) m (bR_pos D) (bR_lt_aR D) (norm_eA D)).cast (aR_sub_bR D)
    (aR_add_bR_sq D)

/-- **Slice input, abstract** (instantiated by `sliceShear`): the slice matrix `𝒜̂(z)` at a base point. -/
structure SliceShear {γ : D.shape.G₁} (ρ' : ℝ) (b : SliceBase D γ) where
  p : ℕ
  A : D.shape.G₁ → Matrix (Fin (n D)) (Fin p) ℂ
  measurable_A (i : Fin (n D)) (j : Fin p) : Measurable fun z ↦ A z i j
  /-- `𝒜̂(z)` contains the columns `Z`. -/
  col : Fin (n D) ↪ Fin p
  A_col (z : D.shape.G₁) (i a : Fin (n D)) : A z i (col a) = b.Z i a
  detZ_ne : b.Z.det ≠ 0
  /-- `𝒜̂(z) = Z · W(z)` (`W = [[𝒴(z); νe₀ᵀ], 1]`). -/
  W : D.shape.G₁ → Matrix (Fin (n D)) (Fin p) ℂ
  A_eq (z : D.shape.G₁) : A z = b.Z * W z
  /-- `r(𝒜̂(z))² ≤ R̂_*²` on the slice. -/
  r2_le (z : D.shape.G₁) : z ∈ frameBox ρ' → besselLength (γ * z) ≤ ρ' → shearR2 (A z) ≤ Rhat D ^ 2

/-! ### The flat indicator bump -/

variable {D}

lemma two_le_n (hϱ : 1 ≤ D.shape.ϱ) : 2 ≤ n D := by
  have e : n D = D.shape.ϱ + 1 := rfl
  omega

lemma card_SLIdx_eq : Fintype.card (SLIdx (n D)) = mhat D := by
  rw [card_SLIdx]; simp only [n, Shape.n, mhat, Nat.add_sub_cancel]

variable (D)

/-- The shear profile: `K` from the flat-top bump (`ftBump`), outer radius `R₁`. -/
def profile (hϱ : 1 ≤ D.shape.ϱ) : ShearProfile (Fintype.card (SLIdx (n D))) (Rhat D) (R1 D) :=
  have hm := card_SLIdx_pos (two_le_n hϱ)
  (ftBump D _).toShearProfile hm (sq_nonneg _) (nodes_injective hm) (one_le_nodes _)
    (nodes_le_two hm)

/-! ### The classes -/

variable {D} {γ : D.shape.G₁} {ρ' : ℝ} {b : SliceBase D γ}

/-- The class index set: the chart boxes of side `1` meeting the chart ball (`boxIdx`). -/
abbrev ClassIdx (b : SliceBase D γ) : Type := boxIdx (ϱ := n D) b.Z 1 (R1 D)

/-- The class weight integrand `(z, Λ) ↦ J(𝒜̂(z)) K(|Λ⁻¹𝒜̂(z)|²)`. -/
def classIntegrand (s : SliceShear D ρ' b) (hϱ : 1 ≤ D.shape.ϱ) (z : D.shape.G₁)
    (x : Coord (n D)) : ℝ :=
  shearJ (s.A z) * (profile D hϱ).k (shearQ (s.A z) x)

/-- **The box class** `χ_k(z) = ∫_{B_k} J(𝒜̂(z)) K(|Λ⁻¹𝒜̂(z)|²) dΛ`. -/
def classχ (s : SliceShear D ρ' b) (hϱ : 1 ≤ D.shape.ϱ) (k : ClassIdx b) (z : D.shape.G₁) : ℂ :=
  ((boxClass volume (fun k : ClassIdx b ↦ chartBox (ϱ := n D) b.Z 1 k.1)
    (classIntegrand s hϱ z) k : ℝ) : ℂ)

lemma linIndep_A (s : SliceShear D ρ' b) (z : D.shape.G₁) : LinearIndependent ℂ (rowVec (s.A z)) :=
  linearIndependent_rowVec_of_cols s.detZ_ne s.col (s.A_col z)

lemma linIndep_Z (s : SliceShear D ρ' b) : LinearIndependent ℂ (rowVec (ϱ := n D) b.Z) :=
  linearIndependent_rowVec_of_cols (p := n D) s.detZ_ne (Function.Embedding.refl _) fun _ _ ↦ rfl

def boxWeights_classχ (s : SliceShear D ρ' b) (hϱ : 1 ≤ D.shape.ϱ) :=
  boxWeights (G := D.shape.G₁) (volume : Measure (Coord (n D))) (card_SLIdx_pos (two_le_n hϱ))
    (profile D hϱ) (fun z ↦ shearChart (s.A z) (linIndep_A s z))
    (fun k : ClassIdx b ↦ measurableSet_chartBox (ϱ := n D) b.Z 1 k.1)
    (chartBox_disjoint (ϱ := n D) b.Z 1 (R1 D))
    (fun z x hx ↦ mem_iUnion_chartBox (ϱ := n D) b.Z one_pos
      ((shearQ_le_of_cols s.col (s.A_col z) x).trans hx))
    {z | z ∈ frameBox ρ' ∧ besselLength (γ * z) ≤ ρ'} (fun z hz ↦ s.r2_le z hz.1 hz.2)

/-! ### The class count -/

variable (D) in
/-- The box-count bound `(112 n² (N̂+1)² ρ⁴)^{n²}` (with `R₁ = √2(N̂+1)R̂_*`). -/
def boxBound : ℝ := (112 * (n D : ℝ) ^ 2 * (Nhat D + 1) ^ 2 * ρ D ^ 4) ^ (n D ^ 2)

lemma one_le_boxBase : 1 ≤ 112 * (n D : ℝ) ^ 2 * (Nhat D + 1) ^ 2 * ρ D ^ 4 := by
  have hn1 : (1 : ℝ) ≤ n D := by exact_mod_cast one_le_n D
  have h1 : 1 ≤ (n D : ℝ) ^ 2 := one_le_pow₀ hn1
  have h2 : 1 ≤ (Nhat D + 1) ^ 2 := one_le_pow₀ (by linarith [Nhat_nonneg D])
  have h3 : 1 ≤ ρ D ^ 4 := one_le_pow₀ (one_le_ρ D)
  have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  nlinarith

variable (D) in
/-- **The box count at side `1`** (`card_boxIdx_le`) against `boxBound`. -/
lemma boxCount_le (hϱ : 1 ≤ D.shape.ϱ) :
    (Real.pi * (R1 D + 1 * √(2 * Fintype.card (SLIdx (n D)))) ^ 2) ^
        Fintype.card (SLIdx (n D)) / (Fintype.card (SLIdx (n D))).factorial ≤ boxBound D := by
  set m := Fintype.card (SLIdx (n D))
  have hmn : m ≤ n D ^ 2 := card_SLIdx_le _
  have hmn' : (m : ℝ) ≤ (n D : ℝ) ^ 2 := by exact_mod_cast hmn
  have hρ := one_le_ρ D
  have hn1 : (1 : ℝ) ≤ n D := by exact_mod_cast one_le_n D
  have hN := Nhat_nonneg D
  set base : ℝ := 112 * (n D : ℝ) ^ 2 * (Nhat D + 1) ^ 2 * ρ D ^ 4
  have hbase : 1 ≤ base := one_le_boxBase
  have hX : Real.pi * (R1 D + 1 * √(2 * (m : ℝ))) ^ 2 ≤ base := by
    have h1 : (R1 D + 1 * √(2 * (m : ℝ))) ^ 2 ≤ 2 * R1 D ^ 2 + 2 * (2 * m) := by
      have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * m by positivity)
      nlinarith [sq_nonneg (R1 D - √(2 * (m : ℝ)))]
    rw [R1_sq] at h1
    have hρ4 : 1 ≤ ρ D ^ 4 := one_le_pow₀ hρ
    have hM : 1 ≤ (Nhat D + 1) ^ 2 := one_le_pow₀ (by linarith)
    have hρM : 1 ≤ ρ D ^ 4 * (Nhat D + 1) ^ 2 := one_le_mul_of_one_le_of_one_le hρ4 hM
    have h2 : (R1 D + 1 * √(2 * (m : ℝ))) ^ 2 ≤ 28 * (n D : ℝ) ^ 2 * (ρ D ^ 4 * (Nhat D + 1) ^ 2) := by
      have a1 : (n D : ℝ) * (ρ D ^ 4 * (Nhat D + 1) ^ 2) ≤ (n D : ℝ) ^ 2 * (ρ D ^ 4 * (Nhat D + 1) ^ 2) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      have a2 : (m : ℝ) ≤ (n D : ℝ) ^ 2 * (ρ D ^ 4 * (Nhat D + 1) ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_left hρM (show (0 : ℝ) ≤ (n D : ℝ) ^ 2 by positivity)]
      nlinarith
    have hpi := Real.pi_lt_four
    have h3 : (0 : ℝ) ≤ (R1 D + 1 * √(2 * (m : ℝ))) ^ 2 := sq_nonneg _
    calc Real.pi * (R1 D + 1 * √(2 * (m : ℝ))) ^ 2
        ≤ 4 * (28 * (n D : ℝ) ^ 2 * (ρ D ^ 4 * (Nhat D + 1) ^ 2)) := by nlinarith
      _ = base := by ring
  have hfac : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 m.factorial_ne_zero
  have h0 : 0 ≤ (Real.pi * (R1 D + 1 * √(2 * (m : ℝ))) ^ 2) ^ m := by positivity
  calc (Real.pi * (R1 D + 1 * √(2 * (m : ℝ))) ^ 2) ^ m / m.factorial
      ≤ (Real.pi * (R1 D + 1 * √(2 * (m : ℝ))) ^ 2) ^ m := div_le_self h0 hfac
    _ ≤ base ^ m := pow_le_pow_left₀ (by positivity) hX m
    _ ≤ base ^ (n D ^ 2) := pow_le_pow_right₀ hbase hmn

/-! ### The headline -/

/-- A bookkeeping label: the real parts of the box index (first component) through
`SLIdx n ≃ Fin m̂`, the imaginary parts dropped (`σ = 0`). -/
def classLabel (k : ClassIdx b) : ClassLabel D :=
  (fun i ↦ k.1 (Sum.inl ((Fintype.equivFinOfCardEq card_SLIdx_eq).symm i)), fun _ _ ↦ 0)

variable (D) in
/-- **`1 ≤ ϱ` at `strip34`** (discharges the `hϱ` hypotheses below): `m ≥ e^{log x/4} ≥ 4` since
`log x ≥ 100 log log b ≥ 10⁴ · 64`, and `ϱ = m/2 − 1`. -/
lemma one_le_varrho (hD : D.profile = .strip34) : 1 ≤ D.shape.ϱ := by
  haveI : Fact (D.profile = .strip34) := ⟨hD⟩
  have h64 := (New.Data.le_constantBound (P := P)).1
  obtain ⟨s1, s2, -, -, -⟩ := D.scale_inequalities
  have hX : 12 ≤ D.logX := by linarith
  have hm := D.m_mem_strip34
  have e : (4 : ℝ) ≤ Real.exp (D.logX / 4) := by
    have := Real.add_one_le_exp (D.logX / 4); linarith
  have h4 : (4 : ℝ) ≤ D.m := e.trans hm.1
  have h4' : 4 ≤ D.m := by exact_mod_cast h4
  show 1 ≤ D.m / 2 - 1
  omega

/-! ### The region shape (interface request;, Theorem 5.1̂ input) -/

end New.Strip34.Cover
