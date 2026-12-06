module

public import Strip.New.Strip.Cover.ClassPieceTwist
public import Strip.New.Strip.Cover.SmoothOmega

set_option autoImplicit false

/-! # Lift item 1: the concrete base ball `S = {‖q.1‖_F ≤ R_w, ‖H_q‖_F ≤ R_S}`

xi's base in parameter coordinates, matching `baseBound_of_twistBase'`:

* `baseBall Rw RS := {q | ‖q.1‖_F ≤ Rw ∧ ‖unipotentH q‖_F ≤ RS}`;
* **`isCompact_baseBall`**: closed, and inside the box `|q.1_ij| ≤ Rw`, `|q.2_ab| ≤ 2(RS + Rw²/2)`
  (`q.2 = skewCoords(skewOfReal q.2)`, `skewOfReal q.2 = H_q + ½q.1q.1ᴴ`);
* **`volume_baseBall_ne_zero`** (`Rw, RS > 0`): it contains the box of side `δ = m/(8N)`,
  `m = min(Rw, RS, 1)`, `N = (ϱ+1)(κ+1)`, of positive product volume;
* `baseBall_spec`: the `hS` input of `baseBound_of_twistBase'`.
* **`RotCellPre.ofClassPieceBall`**: `ofClassPieceS` at `S = baseBall Rw RS`.
-/

@[expose] public section

noncomputable section
open MeasureTheory ENNReal Matrix Metric
open scoped Matrix.Norms.Frobenius

namespace New.Strip34.Cover
open New.RealPlace New.BesselSystem Shape New.ShearHaar

variable {𝔰 : Shape}

/-- xi's base `{‖Y‖_F ≤ R_w, ‖H‖_F ≤ R_S}` in parameter coordinates. -/
def baseBall (Rw RS : ℝ) : Set 𝔰.UnipotentParams :=
  {q | ‖q.1‖ ≤ Rw ∧ ‖unipotentH q‖ ≤ RS}

lemma baseBall_spec {Rw RS : ℝ} : ∀ q ∈ baseBall (𝔰 := 𝔰) Rw RS, ‖q.1‖ ≤ Rw ∧ ‖unipotentH q‖ ≤ RS :=
  fun _ h ↦ h

lemma norm_entry_le_frob {m l : Type*} [Fintype m] [Fintype l] (M : Matrix m l ℂ) (i : m) (j : l) :
    ‖M i j‖ ≤ ‖M‖ := by
  have h := frob_norm_sq M
  have h1 : ‖M i j‖ ^ 2 ≤ frobSq M := by
    unfold frobSq
    exact (Finset.single_le_sum (f := fun j' ↦ ‖M i j'‖ ^ 2) (fun _ _ ↦ by positivity)
      (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i' ↦ ∑ j', ‖M i' j'‖ ^ 2) (fun _ _ ↦ by positivity)
        (Finset.mem_univ i))
  rw [← h] at h1
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

lemma frob_le_of_entries {m l : Type*} [Fintype m] [Fintype l] (M : Matrix m l ℂ) {d : ℝ}
    (hd : 0 ≤ d) (h : ∀ i j, ‖M i j‖ ≤ d) :
    ‖M‖ ^ 2 ≤ (Fintype.card m * Fintype.card l : ℝ) * d ^ 2 := by
  rw [frob_norm_sq]
  unfold frobSq
  calc ∑ i, ∑ j, ‖M i j‖ ^ 2 ≤ ∑ _i : m, ∑ _j : l, d ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
    _ = _ := by simp; ring

lemma frob_mul_conj_le {m l : Type*} [Fintype m] [Fintype l] (A : Matrix m l ℂ) :
    ‖A * Aᴴ‖ ≤ ‖A‖ ^ 2 := by
  rw [sq]
  exact (Matrix.frobenius_norm_mul _ _).trans (by rw [Matrix.frobenius_norm_conjTranspose])

end New.Strip34.Cover
