module

public import Strip.New.Strip.Cover.Interface

set_option autoImplicit false

/-! # The kernel partition

Constructs a `KernelPartition D v Rm` for every datum, place and radius cap `Rm`.

**The partition is the one-piece partition `ψ = 1`**: it is admissible for `oneSchurConstants` at
every `R ≥ 1`, and its letter constant is `2b⁵ ≤ 3b⁵`. In the frozen `ClassDataHypothesis` the cut
is not used for localisation (the classes are cut-free, `O = 0`), which is why no finer partition is
needed here.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace

variable {𝔰 : Shape}

/-! ### The cut `1` -/

/-- The single kernel piece `ψ ≡ 1`. -/
def oneCut (𝔰 : Shape) : C(𝔰.G₁, ℝ) := 1

@[simp] lemma oneCut_apply (g : 𝔰.G₁) : oneCut 𝔰 g = 1 := rfl

lemma one_le_NB {P : Parameters} (D : Data P) : (1 : ℝ) ≤ NB D := by
  unfold NB; have : (0 : ℝ) ≤ ((n D : ℝ) + 1) ^ (1000 * n D ^ 2) := by positivity
  linarith

/-- **The kernel partition**: one piece, `ψ = 1`, for any radius cap `Rm`. -/
def kernelPartition {P : Parameters} (D : Data P) (v : NumberField.InfinitePlace D.E) (Rm : ℝ) :
    KernelPartition D v Rm where
  ι := Unit
  cut _ := oneCut D.shape
  nonneg _ _ := zero_le_one
  sum_one _ := by simp
  fixes _ := fun _ _ _ ↦ rfl
  piece _ _ hR _ := ⟨hR, rfl⟩
  card_le := by simpa using one_le_NB D
  B_le _ _ _ := by
    have hb : 0 < D.b := Real.exp_pos _
    have hfb : D.filling.b = D.b := rfl
    simp only [oneSchurConstants, Bkernel, hfb]
    rw [abs_of_nonneg (by positivity)]
    linarith [pow_pos hb 5]

end New.Strip34.Cover

