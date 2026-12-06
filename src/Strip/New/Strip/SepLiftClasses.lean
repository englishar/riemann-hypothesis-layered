module

public import Strip.New.Strip.AveragedCellCover
public import Strip.New.Strip.ShearPartition
public import Strip.New.Strip.FrameRows

set_option autoImplicit false

/-! # Cut-free class data (`SepLiftClasses`) and the re-indexing to `SepLiftCover`

Track G (geometric) and Theorem 3.2:
a family of signed, box-indexed classes with the Theorem A lift data and a separation per class,
**without** kernel pieces. Any finite partition of unity by admissible cuts on the same classes gives a
`SepLiftCover` with no outer piece (`toSepLiftCover`), and its Theorem B″ constant is the square of the
sum over cuts of the class sums (`massSq_toSepLiftCover`). `sliceMassAvg_of_classes` is Corollary 3.3:
class data plus a kernel partition give `SliceMassAvgHypothesis κ Λ 0`. -/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal Finset ComplexConjugate ProbabilityTheory Measure

namespace New

open Matrix.Norms.L2Operator

namespace Strip34

/-- `(4e)^m ≤ b^K` for `b ≥ 11` and `m ≤ K` (the absorption of `Λ_abs ≤ (4e)^{m̂}` into
`LamBoundHypothesis`, `m̂ = n(n−1)/2 ≤ k²`). -/
lemma four_exp_pow_le {b : ℝ} (hb : 11 ≤ b) {m K : ℕ} (hmK : m ≤ K) :
    (4 * Real.exp 1) ^ m ≤ b ^ K := by
  have he : 4 * Real.exp 1 ≤ 11 := by
    have := Real.exp_one_lt_d9; linarith
  calc (4 * Real.exp 1) ^ m ≤ b ^ m :=
        pow_le_pow_left₀ (by positivity) (he.trans hb) m
    _ ≤ b ^ K := pow_le_pow_right₀ (by linarith) hmK

/-- **`LamBoundHypothesis` for `Λ = (4e)^{m̂}`**, `m̂ = n(n−1)/2`, `n = ϱ + 1` (Theorem 3.1̂,
`FlatBump.lamAbs_le`), given `m̂ ≤ k²` at `strip34` (the inequality the docstring of
`LamBoundHypothesis` assumes; it is not derived here from the shape). Uses `1000 ≤ b`. -/
theorem lamBoundHypothesis_fourExp
    (h : ∀ (P : Parameters) (D : Data P), D.profile = .strip34 →
      (D.shape.ϱ + 1) * D.shape.ϱ / 2 ≤ D.shape.k ^ 2) :
    LamBoundHypothesis (fun _ D _ _ ↦ (4 * Real.exp 1) ^ ((D.shape.ϱ + 1) * D.shape.ϱ / 2)) :=
  fun P D hD _ _ ↦ ⟨by positivity,
    four_exp_pow_le (by linarith [D.filling.thousand_le_b]) (h P D hD)⟩

/-- **`m̂ ≤ k²` at `strip34`**: `n = ϱ + 1 ≤ m ≤ k` there, since `m ≤ 2x^{1/4}` and
`r ≥ e⁵⁰x^{3/4}` give `2m ≤ r + 1 = k + m`, and `k = card κ = n₀ = D.k`. -/
theorem mhat_le_k_sq (P : Parameters) (D : Data P) (hD : D.profile = .strip34) :
    (D.shape.ϱ + 1) * D.shape.ϱ / 2 ≤ D.shape.k ^ 2 := by
  haveI : Fact (D.profile = .strip34) := ⟨hD⟩
  have hX : 0 ≤ D.logX := by
    have := (Data.le_constantBound (P := P)).1
    have := D.scale_inequalities
    have : 0 ≤ Real.log D.logB := by linarith
    linarith
  have hm := D.m_mem_strip34
  have hr := D.r_mem_strip34
  have h1 : (2 * D.m : ℝ) ≤ D.r := by
    have e1 : Real.exp (D.logX / 4) ≤ Real.exp (3 * D.logX / 4) :=
      Real.exp_le_exp.2 (by linarith)
    have e2 : (4 : ℝ) ≤ Real.exp 50 := by have := Real.add_one_le_exp (50 : ℝ); linarith
    have e3 : Real.exp (3 * D.logX / 4 + 50) = Real.exp (3 * D.logX / 4) * Real.exp 50 :=
      Real.exp_add _ _
    have e4 : 0 ≤ Real.exp (D.logX / 4) := (Real.exp_pos _).le
    have e5 : 0 ≤ Real.exp (3 * D.logX / 4) := (Real.exp_pos _).le
    nlinarith [hm.2, hr.1]
  have h2m : 2 * D.m ≤ D.r := by exact_mod_cast h1
  have hk : D.m ≤ D.k := by have := D.r_add_one; omega
  have hsk : D.k ≤ D.shape.k := by
    show D.k ≤ Fintype.card (Fin (D.n 0 - 1) ⊕ Unit)
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, Data.n]
    omega
  have hϱ : D.shape.ϱ = D.m / 2 - 1 := rfl
  rcases Nat.eq_zero_or_pos D.shape.ϱ with h0 | hpos
  · have h0' : D.ϱ = 0 := h0
    simp [h0']
  have hϱm : D.shape.ϱ + 1 ≤ D.shape.k := by omega
  calc (D.shape.ϱ + 1) * D.shape.ϱ / 2 ≤ (D.shape.ϱ + 1) * D.shape.ϱ := Nat.div_le_self _ _
    _ ≤ D.shape.k * D.shape.k := Nat.mul_le_mul hϱm (by omega)
    _ = D.shape.k ^ 2 := (sq _).symm

end Strip34

/-! ### Box classes of the shear partition as `SepLiftClasses` weights -/

namespace ShearPartition

open MeasureTheory

/-- **The slice weights of the shear partition** (Theorem 3.1̂ with box classes):
at each slice point `z`, a class chart (Lemma 3.0) `h z` for the radius
`q z` and Jacobian `J z`, a shear profile `P`, and disjoint measurable boxes `B k` covering every class
of radius `≤ R₁`. The box weights `χ_k(z) = ∫_{B_k} J(z) k(q_z(Λ)) dΛ` give `∑_k χ_k(z) = 1` on the
slice (where `r(𝒜(z)) ≤ R_*`) and `∑_k ‖χ_k(z)‖ ≤ Λ_abs` everywhere: the fields `sum_χ` and `abs_χ`
of `New.BesselSystem.SepLiftClasses`. -/
theorem boxWeights {G : Type*} {L : Type*} [MeasurableSpace L] (μ : Measure L) {K : Type*}
    [Fintype K] {m : ℕ} (hm : 0 < m) {Rs R₁ : ℝ} (P : ShearProfile m Rs R₁)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {q : G → L → ℝ} {J r2 : G → ℝ}
    (h : ∀ z, ShearChart μ E m (q z) (J z) (r2 z))
    {B : K → Set L} (hB : ∀ k, MeasurableSet (B k)) (hdisj : Pairwise (Function.onFun Disjoint B))
    (hcov : ∀ z Λ, q z Λ ≤ R₁ ^ 2 → Λ ∈ ⋃ k, B k) (slice : Set G)
    (hslice : ∀ z ∈ slice, r2 z ≤ Rs ^ 2) :
    (∀ z ∈ slice, ∑ k, ((boxClass μ B (fun Λ ↦ J z * P.k (q z Λ)) k : ℝ) : ℂ) = 1) ∧
      ∀ z, ∑ k, ‖((boxClass μ B (fun Λ ↦ J z * P.k (q z Λ)) k : ℝ) : ℂ)‖ ≤ P.lamAbs := by
  refine ⟨fun z hz ↦ ?_, fun z ↦ ?_⟩
  · rw [← Complex.ofReal_sum, (P.boxClasses μ hm (h z) hB hdisj (hcov z)).1 (hslice z hz),
      Complex.ofReal_one]
  · simp_rw [Complex.norm_real, Real.norm_eq_abs]
    exact (P.boxClasses μ hm (h z) hB hdisj (hcov z)).2

end ShearPartition

end New
