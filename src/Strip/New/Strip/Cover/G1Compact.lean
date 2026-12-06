module

public import Strip.New.Strip.Cover.SliceCut

set_option autoImplicit false

/-! # Compactness in `U(J)`: closed and norm-bounded sets are compact

For an involution `J` (`J·J = 1`), `g⁻¹ = J gᴴ J` on `U(J)`, so `g ↦ g.val` identifies a
norm-bounded closed subset of `U(J)` with a compact set of matrices.
-/

@[expose] public section

noncomputable section

open Matrix Matrix.Norms.L2Operator

namespace New.Strip34.Cover
open New.RealPlace New.BesselSystem Shape New.ShearHaar

section Generic

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrices of norm `≤ R` in the form set `{M | Mᴴ J M = J}`. -/
def formBall (J : Matrix n n ℂ) (R : ℝ) : Set (Matrix n n ℂ) :=
  {M | ‖M‖ ≤ R ∧ star M * J * M = J}

lemma isCompact_formBall (J : Matrix n n ℂ) (R : ℝ) : IsCompact (formBall J R) := by
  have h1 : IsCompact (Metric.closedBall (0 : Matrix n n ℂ) R) := isCompact_closedBall _ _
  refine h1.of_isClosed_subset ?_ fun M hM ↦ by simpa [Metric.mem_closedBall] using hM.1
  have hc : Continuous fun M : Matrix n n ℂ ↦ star M * J * M :=
    ((continuous_star.matrix_mul continuous_const).matrix_mul continuous_id)
  exact (isClosed_le continuous_norm continuous_const).inter (isClosed_eq hc continuous_const)

lemma formBall_inv {J : Matrix n n ℂ} (hJ : J * J = 1) {R : ℝ} {M : Matrix n n ℂ}
    (hM : M ∈ formBall J R) : (J * star M * J) * M = 1 ∧ M * (J * star M * J) = 1 := by
  have h1 : J * star M * J * M = 1 := by
    calc J * star M * J * M = J * (star M * J * M) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hM.2, hJ]
  exact ⟨h1, mul_eq_one_comm.1 h1⟩

/-- The element of `U(J)` with matrix `M ∈ formBall`. -/
def formElt {J : Matrix n n ℂ} (hJ : J * J = 1) {R : ℝ} (M : formBall J R) : unitaryGroupOf J :=
  ⟨⟨M.1, J * star M.1 * J, (formBall_inv hJ M.2).2, (formBall_inv hJ M.2).1⟩,
    mem_unitaryGroupOf_iff.mpr M.2.2⟩

lemma continuous_formElt {J : Matrix n n ℂ} (hJ : J * J = 1) {R : ℝ} :
    Continuous (formElt hJ (R := R)) := by
  refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨continuous_subtypeVal, ?_⟩) _
  exact (continuous_const.matrix_mul (continuous_star.comp continuous_subtypeVal)).matrix_mul
    continuous_const

/-- **Closed, norm-bounded subsets of `U(J)` are compact.** -/
theorem isCompact_of_isClosed_of_norm_le {J : Matrix n n ℂ} (hJ : J * J = 1)
    {S : Set (unitaryGroupOf J)} (hS : IsClosed S) {R : ℝ}
    (hR : ∀ g ∈ S, ‖((g : GL n ℂ) : Matrix n n ℂ)‖ ≤ R) : IsCompact S := by
  have hK : IsCompact (Set.range (formElt hJ (R := R))) := by
    have := isCompact_iff_compactSpace.1 (isCompact_formBall J R)
    exact isCompact_range (continuous_formElt hJ)
  refine hK.of_isClosed_subset hS fun g hg ↦ ?_
  refine ⟨⟨((g : GL n ℂ) : Matrix n n ℂ), hR g hg, mem_unitaryGroupOf_iff.mp g.2⟩, ?_⟩
  exact Subtype.ext (Units.ext rfl)

end Generic

/-- **On `G₁`**: closed and norm-bounded sets are compact. -/
theorem isCompact_G₁_of_norm_le {𝔰 : Shape} {S : Set 𝔰.G₁} (hS : IsClosed S) {R : ℝ}
    (hR : ∀ g ∈ S, ‖g.val.val‖ ≤ R) : IsCompact S :=
  isCompact_of_isClosed_of_norm_le (J := 𝔰.J₁) IsHermitianInvolution.mul_self hS hR

end New.Strip34.Cover
