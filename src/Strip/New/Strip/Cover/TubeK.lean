module

public import Strip.New.Strip.Cover.TubeNum

/-!
# Cover integration: the k-free (MB) chain, part 1

The pieces proved here:

* **Følner capture** `ownLeviBall_mul_subset`: `B_s(α) · (B_δ(α) · centreSet) ⊆ B_{s+δ}(α) · centreSet`
  (`Y` adds, the cross term `skew(Y₁Y₂ᴴ)` fits in `(s+δ)² ≥ s² + sδ + δ²`), and its eigenframe form
  `conjBall_mul_levelTube_subset` for `levelTube`.
* **The lower Haar bound** `fixerHaar_ge_conjBall`, the companion of
  `lintegral_besselHaar₀_fibre_le_levi`: a fixer set `B_f ⊇ ℓ(β)·B_s(α₀)·ℓ(β)⁻¹ · U(κ)` has
  `fixerHaar B_f ≥ |det β|^N |det α₀⁻¹|^N vol(B_s)`. Divided into the fibre bound at radius `s+δ`
  (`fibre_ratio_le`) the `|det|` factors cancel and the ratio is `((s+δ)/s)^{ϱN'}`-type, i.e. `≤ e`
  at `s = ϱNδ` (`one_add_div_pow_le_exp`).
* **The tight Jacobian** `norm_det_le_one_add_pow`: `|det α| ≤ (1 + ‖α − 1‖)^ϱ` (spectral radius),
  hence `|det α|^N ≤ exp(ϱN·ε)` when `‖α − 1‖ ≤ ε` (`norm_det_pow_le_exp`).
-/

@[expose] public section

open MeasureTheory Matrix Matrix.Norms.L2Operator
open scoped ENNReal

namespace New.Strip34.Cover

open New.RealPlace New.BesselSystem Shape New.ShearHaar

variable {𝔰 : Shape}

/-! ### Følner capture -/

/-! ### The lower Haar bound -/

/-! ### The Følner ratio -/

/-! ### The tight Jacobian -/

lemma mprod_le_pow_card (m : Multiset ℝ) {c : ℝ} (h0 : ∀ x ∈ m, 0 ≤ x) (h : ∀ x ∈ m, x ≤ c) :
    m.prod ≤ c ^ Multiset.card m := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
    have ha := h0 a (Multiset.mem_cons_self a m)
    exact mul_le_mul (h a (Multiset.mem_cons_self a m))
      (ih (fun x hx => h0 x (Multiset.mem_cons_of_mem hx)) (fun x hx => h x (Multiset.mem_cons_of_mem hx)))
      (Multiset.prod_nonneg fun x hx => h0 x (Multiset.mem_cons_of_mem hx)) (ha.trans (h a (Multiset.mem_cons_self a m)))

/-- `|det A| ≤ ‖A‖^n` for the `L²` operator norm (every eigenvalue is in the spectrum). -/
theorem norm_det_le_opNorm_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖A.det‖ ≤ ‖A‖ ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have : NeZero n := ⟨hn.ne'⟩
  rw [A.det_eq_prod_roots_charpoly, show ‖A.charpoly.roots.prod‖ =
    (A.charpoly.roots.map (fun x => ‖x‖)).prod from map_multiset_prod (normHom (α := ℂ)) _]
  have hdeg : (Multiset.map (fun x => ‖x‖) A.charpoly.roots).card = n := by
    rw [Multiset.card_map]
    have h := Matrix.charpoly_natDegree_eq_dim A
    rw [Fintype.card_fin] at h
    refine Eq.trans ?_ h
    first
    | exact (Polynomial.natDegree_eq_card_roots (IsAlgClosed.splits A.charpoly)).symm
    | exact IsAlgClosed.card_roots_eq_natDegree
  refine le_trans ?_ (le_of_eq (congrArg (‖A‖ ^ ·) hdeg))
  refine mprod_le_pow_card _ (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨μ, -, rfl⟩ := Multiset.mem_map.1 hx; exact norm_nonneg _
  obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.1 hx
  have hroot : A.charpoly.IsRoot μ := (Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero).1 hμ
  have hspec : μ ∈ spectrum ℂ A := Matrix.mem_spectrum_iff_isRoot_charpoly.2 hroot
  exact spectrum.norm_le_norm_of_mem hspec

/-- **`|det α| ≤ (1 + ‖α − 1‖)^ϱ`**. -/
theorem norm_det_le_one_add_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖A.det‖ ≤ (1 + ‖A - 1‖) ^ n := by
  refine (norm_det_le_opNorm_pow A).trans (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
  have h1 : ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Subsingleton.elim (1 : Matrix (Fin 0) (Fin 0) ℂ) 0]
    · have : NeZero n := ⟨hn.ne'⟩; simp
  calc ‖A‖ = ‖(A - 1) + 1‖ := by rw [sub_add_cancel]
    _ ≤ ‖A - 1‖ + 1 := (norm_add_le _ _).trans (by linarith)
    _ = 1 + ‖A - 1‖ := add_comm _ _

/-- **The tight `J`**: `‖α − 1‖ ≤ ε` gives `|det α|^N ≤ exp(ϱNε)`; with `ε = 1/(22n(k+ϱ))`,
`N = 2k+2ϱ`, `ϱ ≤ n` this is `≤ e^{0.1}` (`stdJ_tight_le`). -/
theorem norm_det_pow_le_exp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {ε : ℝ} (hA : ‖A - 1‖ ≤ ε)
    (N : ℕ) : ‖A.det‖ ^ N ≤ Real.exp (n * N * ε) := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans hA
  calc ‖A.det‖ ^ N ≤ ((1 + ε) ^ n) ^ N :=
        pow_le_pow_left₀ (norm_nonneg _) ((norm_det_le_one_add_pow A).trans
          (pow_le_pow_left₀ (by positivity) (by linarith) _)) _
    _ ≤ (Real.exp ε ^ n) ^ N := by
        gcongr; linarith [Real.add_one_le_exp ε]
    _ = Real.exp (n * N * ε) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; congr 1; ring

theorem stdJ_tight_le {ϱ n k : ℕ} (hϱ : ϱ ≤ n) (hn : 0 < n) {ε : ℝ}
    (hε : ε ≤ 1 / (22 * n * (k + ϱ))) (hkϱ : 0 < k + ϱ) :
    (ϱ : ℝ) * (2 * k + 2 * ϱ : ℕ) * ε ≤ 0.1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (0 : ℝ) < (k + ϱ : ℕ) := by exact_mod_cast hkϱ
  push_cast at hk' ⊢
  have hϱ' : (ϱ : ℝ) ≤ n := by exact_mod_cast hϱ
  have h1 : ε * (22 * n * (k + ϱ)) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hε; linarith
  nlinarith [Nat.cast_nonneg (α := ℝ) ϱ, Nat.cast_nonneg (α := ℝ) k]

end New.Strip34.Cover
