module

public import Strip.New.Strip.ShearHaar

set_option autoImplicit false

/-! # Xi Lemma 4.3̂′ — the Jacobian as leading Gram minors, and its finite-rank expansion

* `gsMatR A`: the Gram–Schmidt rows as a matrix; **`eq_gsL_mul_gsMatR`**: `A = L_A · G_A`.
* **`leadGram_eq_prod_rowGS`**: the leading Gram minor `det((AAᴴ)_{<b,<b}) = ∏_{a<b} d_a²`.
* **`shearJ_eq_prod_leadGram`**: `J(A) = ∏_{a<b} d_a² = ∏_b det((AAᴴ)_{<b,<b})`.
* **`det_eq_sum_of_entries`**: if every entry of `M` is `Σ_k f_{ijk} g_{ijk}`, then `det M` is
  `Σ_{σ, κ} sign σ · ∏ f · ∏ g`.
* **`gram_det_add`**: `det(((A+O)(A+O)ᴴ)_{S,S}) = Σ_θ gramTermA θ A · gramTermO θ O` (finite
  rank: each term is a product of an `A`-only and an `O`-only factor).
* **`shearJ_add_finiteRank`**: `J(A + O) = Σ_θ FA θ A · FO θ O`, over a finite index type.
-/

@[expose] public section

noncomputable section
open Matrix

namespace New.Strip34.Cover
open New.ShearHaar

variable {ϱ p : ℕ}

/-- The Gram–Schmidt rows `g_a` as a matrix. -/
def gsMatR (A : Matrix (Fin ϱ) (Fin p) ℂ) : Matrix (Fin ϱ) (Fin p) ℂ :=
  fun a j => (gsRow A a).ofLp j

/-- **`A = L_A G_A`.** -/
theorem eq_gsL_mul_gsMatR (A : Matrix (Fin ϱ) (Fin p) ℂ) : A = gsL A * gsMatR A := by
  ext b j
  have h := congrArg (fun v : EuclideanSpace ℂ (Fin p) => v.ofLp j) (rowVec_eq_sum A b)
  simpa [rowVec, gsMatR, Matrix.mul_apply] using h

lemma gsMatR_mul_conjTranspose (A : Matrix (Fin ϱ) (Fin p) ℂ) :
    gsMatR A * (gsMatR A)ᴴ = diagonal fun a => ((rowGS A a ^ 2 : ℝ) : ℂ) := by
  ext a a'
  have hin : (gsMatR A * (gsMatR A)ᴴ) a a' = inner ℂ (gsRow A a') (gsRow A a) := by
    simp [gsMatR, Matrix.mul_apply, PiLp.inner_apply, mul_comm]
  rw [hin]
  by_cases h : a = a'
  · subst h
    rw [inner_self_eq_norm_sq_to_K, diagonal_apply_eq, rowGS]; push_cast; rfl
  · rw [gsRow_orth A (Ne.symm h), diagonal_apply_ne _ h]

variable (A : Matrix (Fin ϱ) (Fin p) ℂ)

/-- The leading Gram minor `det((AAᴴ)_{<b,<b})`. -/
def leadGram (b : Fin ϱ) : ℂ :=
  det ((A * Aᴴ).submatrix (Subtype.val : {a : Fin ϱ // a < b} → Fin ϱ) Subtype.val)

/-- **The leading Gram minor is `∏_{a<b} d_a²`.** -/
theorem leadGram_eq_prod_rowGS (b : Fin ϱ) :
    leadGram A b = ∏ a : {a : Fin ϱ // a < b}, ((rowGS A a.1 ^ 2 : ℝ) : ℂ) := by
  set e : {a : Fin ϱ // a < b} → Fin ϱ := Subtype.val
  set L' : Matrix {a : Fin ϱ // a < b} {a : Fin ϱ // a < b} ℂ := (gsL A).submatrix e e
  set G' : Matrix {a : Fin ϱ // a < b} (Fin p) ℂ := (gsMatR A).submatrix e id
  have hA' : A.submatrix e id = L' * G' := by
    ext i j
    conv_lhs => rw [eq_gsL_mul_gsMatR A]
    simp only [submatrix_apply, Matrix.mul_apply, id, L', G', e]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map
      (Function.Embedding.subtype fun a : Fin ϱ => a < b)))]
    · rw [Finset.sum_map]; rfl
    · intro a _ ha
      have : ¬ a < b := fun h => ha (Finset.mem_map.2 ⟨⟨a, h⟩, Finset.mem_univ _, rfl⟩)
      have hia : i.1 < a := lt_of_lt_of_le i.2 (not_lt.1 this)
      simp [gsL, not_lt.2 hia.le, hia.ne']
  have hsub : (A * Aᴴ).submatrix e e = A.submatrix e id * (A.submatrix e id)ᴴ := by
    ext i j; simp [Matrix.mul_apply]
  have hG : G' * G'ᴴ = diagonal fun a => ((rowGS A a.1 ^ 2 : ℝ) : ℂ) := by
    have := congrArg (fun M => M.submatrix e e) (gsMatR_mul_conjTranspose A)
    rw [show G' * G'ᴴ = (gsMatR A * (gsMatR A)ᴴ).submatrix e e by ext i j; simp [G', Matrix.mul_apply],
      this]
    ext i j
    by_cases h : i = j
    · subst h; simp [e]
    · rw [submatrix_apply, diagonal_apply_ne _ (fun h' => h (Subtype.ext h')), diagonal_apply_ne _ h]
  have hL : det L' = 1 := by
    rw [det_of_isLowerTriangular L' (fun i j hij => by
      have hij' : i < j := hij
      simp only [L', submatrix_apply, e, gsL]
      have : ¬ j.1 < i.1 := fun h => (lt_asymm (Subtype.coe_lt_coe.2 hij') h).elim
      simp [this, (Subtype.coe_lt_coe.2 hij').ne'])]
    exact Finset.prod_eq_one fun i _ => by simp [L', gsL, e]
  rw [leadGram, hsub, hA', conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc G',
    det_mul, det_mul, hG, det_conjTranspose, hL, det_diagonal]
  simp [e]

/-- **`J(A) = ∏_b det((AAᴴ)_{<b,<b})`**. -/
theorem shearJ_eq_prod_leadGram : ((shearJ A : ℝ) : ℂ) = ∏ b, leadGram A b := by
  simp_rw [leadGram_eq_prod_rowGS, shearJ]
  push_cast
  exact (Fintype.prod_equiv (Equiv.subtypeProdEquivSigmaSubtype fun b a : Fin ϱ => a < b)
    (fun q : SLIdx ϱ => ((rowGS A q.1.2 : ℂ) ^ 2))
    (fun s : (Σ b : Fin ϱ, {a : Fin ϱ // a < b}) => ((rowGS A s.2.1 : ℂ) ^ 2))
    fun q => rfl).trans
    (Fintype.prod_sigma (fun s : (Σ b : Fin ϱ, {a : Fin ϱ // a < b}) => ((rowGS A s.2.1 : ℂ) ^ 2)))

/-! ### The multilinear expansion -/

/-- **Determinant of a matrix of finite-rank entries.** -/
theorem det_eq_sum_of_entries {m K : Type} [Fintype m] [DecidableEq m] [Fintype K]
    (M : Matrix m m ℂ) (f g : m → m → K → ℂ) (hM : ∀ i j, M i j = ∑ k, f i j k * g i j k) :
    det M = ∑ σ : Equiv.Perm m, ∑ κ : m → K,
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, f (σ i) i (κ i)) * ∏ i, g (σ i) i (κ i) := by
  rw [det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp_rw [hM]
  rw [Finset.prod_univ_sum, Units.smul_def, zsmul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [Finset.prod_mul_distrib, mul_assoc]

/-- The `A`-factor of one Gram entry term. -/
def gramFA {m : Type} (A : Matrix m (Fin p) ℂ) (i j : m) (k : Fin p × Bool × Bool) : ℂ :=
  (if k.2.1 then A i k.1 else 1) * (if k.2.2 then star (A j k.1) else 1)

/-- The `O`-factor of one Gram entry term. -/
def gramFO {m : Type} (O : Matrix m (Fin p) ℂ) (i j : m) (k : Fin p × Bool × Bool) : ℂ :=
  (if k.2.1 then 1 else O i k.1) * (if k.2.2 then 1 else star (O j k.1))

lemma gram_entry_add {m : Type} (A O : Matrix m (Fin p) ℂ) (i j : m) :
    ((A + O) * (A + O)ᴴ) i j = ∑ k, gramFA A i j k * gramFO O i j k := by
  rw [Fintype.sum_prod_type, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [gramFA, gramFO, Fintype.sum_prod_type]
  ring

/-- **Finite-rank expansion of a Gram minor of `A + O`.** -/
theorem gram_det_add {m n : Type} [Fintype m] [DecidableEq m] (e : m → n)
    (A O : Matrix n (Fin p) ℂ) :
    det (((A + O) * (A + O)ᴴ).submatrix e e) =
      ∑ θ : Equiv.Perm m × (m → Fin p × Bool × Bool),
        (((Equiv.Perm.sign θ.1 : ℤ) : ℂ) * ∏ i, gramFA A (e (θ.1 i)) (e i) (θ.2 i)) *
          ∏ i, gramFO O (e (θ.1 i)) (e i) (θ.2 i) := by
  rw [det_eq_sum_of_entries _ (fun i j k => gramFA A (e i) (e j) k)
    (fun i j k => gramFO O (e i) (e j) k) (fun i j => by
      rw [submatrix_apply]; exact gram_entry_add A O (e i) (e j)), Fintype.sum_prod_type]

/-- The index type of the expansion of `J(A + O)`. -/
abbrev JIdx (ϱ p : ℕ) : Type :=
  ∀ b : Fin ϱ, Equiv.Perm {a : Fin ϱ // a < b} × ({a : Fin ϱ // a < b} → Fin p × Bool × Bool)

/-- The `A`-factor of a term of `J(A + O)`. -/
def JFA (A : Matrix (Fin ϱ) (Fin p) ℂ) (θ : JIdx ϱ p) : ℂ :=
  ∏ b, (((Equiv.Perm.sign (θ b).1 : ℤ) : ℂ) *
    ∏ i, gramFA A ((θ b).1 i).1 i.1 ((θ b).2 i))

/-- The `O`-factor of a term of `J(A + O)`. -/
def JFO (O : Matrix (Fin ϱ) (Fin p) ℂ) (θ : JIdx ϱ p) : ℂ :=
  ∏ b, ∏ i, gramFO O ((θ b).1 i).1 i.1 ((θ b).2 i)

/-- **`J(A + O)` is finite rank in `(A, O)`**:
`J(A + O) = Σ_{θ ∈ JIdx} JFA A θ · JFO O θ`. -/
theorem shearJ_add_finiteRank (A O : Matrix (Fin ϱ) (Fin p) ℂ) :
    ((shearJ (A + O) : ℝ) : ℂ) = ∑ θ : JIdx ϱ p, JFA A θ * JFO O θ := by
  rw [shearJ_eq_prod_leadGram]
  simp_rw [leadGram, gram_det_add]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [JFA, JFO, ← Finset.prod_mul_distrib]

end New.Strip34.Cover
