module

public import Strip.New.Strip.KZCoh

set_option autoImplicit false

/-!
# Lemma TR

The Euler operators `θ_j` (multiply the coefficient of `x^γ` by `γ_j`), `X = ∑_j x_j θ_j` and
`𝔈⁺ = ∑_j θ_j x_j` on Laurent polynomials and on formal series (functions `(n → ℤ) → ℂ`, acted on by
Laurent polynomials through `conv P f γ = ∑_β P_β f(γ - β)`).

* `X` is a derivation, and `X D₀ = S D₀` with `S = ∑_j N_{-ε_j} x_j` (`N_{-ε_j}` the number of
  indices of the other sign), so `X D₀^k = k S D₀^k`.
* `𝔈⁺(P Q) = X(P) Q + P 𝔈⁺(Q)` and `𝔈⁺ alt_ε(x^κ) = ∑_c (κ_c + 1) alt_ε(x^{κ + e_c})`.
* On series, `𝔈⁺(conv P f) = conv (X P) f + conv P (𝔈⁺ f)`.

Applying `𝔈⁺` to (CH) gives `D₀^{N'+1} · B = 0` for
`B = 𝔈⁺ t_l + S t_l - ∑_{c ∈ Reg⁺} (κ_c + 1) t_{l_c}`; Lemma U gives `B(μ + δ) = 0`:

  `∑_{j : μ - e_j dom} ((μ + δ)_j + N_{-ε_j}) m_l(μ - e_j) = ∑_{c ∈ Reg⁺} (κ_c + 1) m_{l_c}(μ)`.
-/

@[expose] public section

noncomputable section

namespace New.KZ

open Finset AddMonoidAlgebra New.Orbital

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}

/-! ### `θ_j` -/

/-- `θ_j`: the coefficient of `x^γ` is multiplied by `γ_j`. -/
def theta (j : n) (P : ℂ[n → ℤ]) : ℂ[n → ℤ] :=
  ofCoeff (Finsupp.onFinset P.coeff.support (fun γ ↦ (γ j : ℂ) * P.coeff γ) fun γ h ↦ by
    simp only [Finsupp.mem_support_iff]; intro h0; exact h (by rw [h0, mul_zero]))

omit [Fintype n] [DecidableEq n] in
@[simp] lemma coeff_theta (j : n) (P : ℂ[n → ℤ]) (γ : n → ℤ) :
    (theta j P).coeff γ = (γ j : ℂ) * P.coeff γ := by
  simp [theta, Finsupp.onFinset_apply]

omit [Fintype n] [DecidableEq n] in
lemma theta_add (j : n) (P Q : ℂ[n → ℤ]) : theta j (P + Q) = theta j P + theta j Q := by
  ext γ; simp [coeff_add, mul_add]

omit [Fintype n] [DecidableEq n] in
lemma theta_sub (j : n) (P Q : ℂ[n → ℤ]) : theta j (P - Q) = theta j P - theta j Q := by
  ext γ; simp [coeff_sub, mul_sub]

omit [Fintype n] [DecidableEq n] in
lemma theta_zero (j : n) : theta j (0 : ℂ[n → ℤ]) = 0 := by ext γ; simp

omit [Fintype n] [DecidableEq n] in
lemma theta_single (j : n) (a : n → ℤ) (x : ℂ) :
    theta j (single a x) = single a ((a j : ℂ) * x) := by
  ext γ
  simp only [coeff_theta, coeff_single]
  by_cases h : a = γ
  · subst h; simp
  · simp [Finsupp.single_apply, h]

omit [Fintype n] [DecidableEq n] in
lemma theta_sum {ι : Type*} (j : n) (s : Finset ι) (P : ι → ℂ[n → ℤ]) :
    theta j (∑ i ∈ s, P i) = ∑ i ∈ s, theta j (P i) := by
  ext γ; simp [coeff_sum, Finsupp.finsetSum_apply, Finset.mul_sum]

omit [Fintype n] [DecidableEq n] in
/-- `θ_j` is a derivation. -/
lemma theta_mul (j : n) (P Q : ℂ[n → ℤ]) :
    theta j (P * Q) = theta j P * Q + P * theta j Q := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp [theta_zero]
  | add P₁ P₂ h₁ h₂ => rw [add_mul, theta_add, h₁, h₂, theta_add]; ring
  | single a x =>
    induction Q using AddMonoidAlgebra.induction_linear with
    | zero => simp [theta_zero]
    | add Q₁ Q₂ h₁ h₂ => rw [mul_add, theta_add, h₁, h₂, theta_add]; ring
    | single b y =>
      rw [single_mul_single, theta_single, theta_single, theta_single, single_mul_single,
        single_mul_single, ← AddMonoidAlgebra.single_add]
      congr 1
      simp only [Pi.add_apply]; push_cast; ring

/-! ### `X = ∑_j x_j θ_j` and `𝔈⁺ = ∑_j θ_j x_j` -/

/-- `X_d P = ∑_j x^{d_j} θ_j P` for a family of exponents `d`: `d_j = e_j` gives `X` (here),
`d_j = -e_j` gives `X⁻` (`KZDual`). -/
def xopAt (d : n → n → ℤ) (P : ℂ[n → ℤ]) : ℂ[n → ℤ] := ∑ j : n, single (d j) 1 * theta j P

/-- `𝔈_d P = ∑_j θ_j (x^{d_j} P)`. -/
def eopAt (d : n → n → ℤ) (P : ℂ[n → ℤ]) : ℂ[n → ℤ] := ∑ j : n, theta j (single (d j) 1 * P)

section At

variable (d : n → n → ℤ)

omit [DecidableEq n] in
lemma xopAt_mul (P Q : ℂ[n → ℤ]) : xopAt d (P * Q) = xopAt d P * Q + P * xopAt d Q := by
  unfold xopAt
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [theta_mul]; ring

omit [DecidableEq n] in
lemma xopAt_sub (P Q : ℂ[n → ℤ]) : xopAt d (P - Q) = xopAt d P - xopAt d Q := by
  simp only [xopAt, theta_sub, mul_sub, Finset.sum_sub_distrib]

lemma xopAt_one : xopAt d (1 : ℂ[n → ℤ]) = 0 := by
  have : xopAt d (1 * 1 : ℂ[n → ℤ]) = xopAt d 1 + xopAt d 1 := by rw [xopAt_mul]; simp
  simpa using this

lemma xopAt_prod {ι : Type*} (s : Finset ι) (f g : ι → ℂ[n → ℤ])
    (h : ∀ i ∈ s, xopAt d (f i) = g i * f i) :
    xopAt d (∏ i ∈ s, f i) = (∑ i ∈ s, g i) * ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [xopAt_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, xopAt_mul, h a (mem_insert_self a s),
      ih fun i hi ↦ h i (mem_insert_of_mem hi)]
    ring

lemma xopAt_pow {P S : ℂ[n → ℤ]} (h : xopAt d P = S * P) (k : ℕ) :
    xopAt d (P ^ k) = (k : ℂ) • (S * P ^ k) := by
  induction k with
  | zero => simp [xopAt_one]
  | succ k ih =>
    rw [pow_succ, xopAt_mul, ih, h, smul_mul_assoc, Nat.cast_succ, add_smul, one_smul]
    ring

lemma coeff_eopAt (P : ℂ[n → ℤ]) (γ : n → ℤ) :
    (eopAt d P).coeff γ = ∑ j : n, (γ j : ℂ) * P.coeff (-d j + γ) := by
  simp only [eopAt, coeff_sum, Finsupp.finsetSum_apply, coeff_theta, coeff_single_one_mul_shift]

omit [DecidableEq n] in
lemma eopAt_mul (P Q : ℂ[n → ℤ]) : eopAt d (P * Q) = xopAt d P * Q + P * eopAt d Q := by
  unfold eopAt xopAt
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_left_comm, theta_mul]; ring

end At

/-- `X P = ∑_j x_j θ_j P`. -/
abbrev xop : ℂ[n → ℤ] → ℂ[n → ℤ] := xopAt fun j ↦ Pi.single j 1

/-- `𝔈⁺ P = ∑_j θ_j (x_j P)`. -/
abbrev eop : ℂ[n → ℤ] → ℂ[n → ℤ] := eopAt fun j ↦ Pi.single j 1

lemma xop_mul (P Q : ℂ[n → ℤ]) : xop (P * Q) = xop P * Q + P * xop Q := xopAt_mul _ P Q

lemma xop_sub (P Q : ℂ[n → ℤ]) : xop (P - Q) = xop P - xop Q := xopAt_sub _ P Q

lemma xop_one : xop (1 : ℂ[n → ℤ]) = 0 := xopAt_one _

lemma xop_prod {ι : Type*} (s : Finset ι) (f g : ι → ℂ[n → ℤ]) (h : ∀ i ∈ s, xop (f i) = g i * f i) :
    xop (∏ i ∈ s, f i) = (∑ i ∈ s, g i) * ∏ i ∈ s, f i := xopAt_prod _ s f g h

lemma xop_pow {P S : ℂ[n → ℤ]} (h : xop P = S * P) (k : ℕ) :
    xop (P ^ k) = (k : ℂ) • (S * P ^ k) := xopAt_pow _ h k

lemma xop_single_one (a : n) :
    xop (single (Pi.single a 1) (1 : ℂ)) = single (Pi.single a 1) 1 * single (Pi.single a 1) 1 := by
  simp only [xop, xopAt, theta_single]
  rw [Finset.sum_eq_single a]
  · simp
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp

lemma xop_binomial (a b : n) :
    xop (single (Pi.single a 1) (1 : ℂ) - single (Pi.single b 1) 1) =
      (single (Pi.single a 1) 1 + single (Pi.single b 1) 1) *
        (single (Pi.single a 1) 1 - single (Pi.single b 1) 1) := by
  rw [xop_sub, xop_single_one, xop_single_one]; ring

/-- `X (l.rootProd r) = S · l.rootProd r` with `S = ∑_{pairs} (x_a + x_b)`. -/
lemma xop_rootProd (l : HCParam ε) (r : ℤˣ → ℤˣ → Prop) [DecidableRel r] :
    xop (l.rootProd r) = (∑ a : n, ∑ b : n with r (ε a) (ε b) ∧ l b < l a,
      (single (Pi.single a 1) (1 : ℂ) + single (Pi.single b 1) 1)) * l.rootProd r := by
  rw [HCParam.rootProd]
  refine xop_prod _ _ _ fun a _ ↦ ?_
  exact xop_prod _ _ _ fun b _ ↦ xop_binomial a b

lemma coeff_eop (P : ℂ[n → ℤ]) (γ : n → ℤ) :
    (eop P).coeff γ = ∑ j : n, (γ j : ℂ) * P.coeff (-Pi.single j 1 + γ) := coeff_eopAt _ P γ

lemma eop_mul (P Q : ℂ[n → ℤ]) : eop (P * Q) = xop P * Q + P * eop Q := eopAt_mul _ P Q

/-- `𝔈⁺ alt_ε(x^κ) = ∑_c (κ_c + 1) alt_ε(x^{κ + e_c})`. -/
lemma eop_alternant (κ : n → ℤ) :
    eop (alternant ε κ) = ∑ c : n, ((κ c + 1 : ℤ) : ℂ) • alternant ε (κ + Pi.single c 1) := by
  have hcomp : ∀ (w : Equiv.Perm n) (c : n),
      (κ + Pi.single c 1) ∘ w = κ ∘ w + Pi.single (w.symm c) 1 := fun w c ↦ by
    funext i; simp [Pi.single_apply, Equiv.eq_symm_apply]
  simp only [eop, eopAt, alternant, Finset.mul_sum, mul_ite, mul_zero, single_mul_single, one_mul,
    theta_sum, Finset.smul_sum, smul_ite, smul_zero]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : ε ∘ w = ε
  · simp only [hw, ite_true, hcomp]
    conv_rhs => rw [← Equiv.sum_comp w]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Equiv.symm_apply_apply, theta_single, smul_single, smul_eq_mul]
    rw [add_comm (κ ∘ w)]
    congr 1
    simp only [Pi.add_apply, Function.comp_apply, Pi.single_eq_same]
    push_cast; ring
  · simp [hw, theta_zero]

/-- The number `N_{-ε_j}` of indices of the other sign. -/
def oppCount (ε : n → ℤˣ) (j : n) : ℕ := #{i | ε i ≠ ε j}

/-- `S = ∑_j N_{-ε_j} x_j`. -/
def oppSum (ε : n → ℤˣ) : ℂ[n → ℤ] := ∑ j : n, (oppCount ε j : ℂ) • single (Pi.single j 1) 1

lemma card_opp_eq {l : HCParam ε} (hl : Function.Injective l) (j : n) :
    #{b | ε j ≠ ε b ∧ (-l) b < (-l) j} + #{a | ε a ≠ ε j ∧ (-l) j < (-l) a} = oppCount ε j := by
  unfold oppCount
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [mem_union, mem_filter, mem_univ, true_and, Pi.neg_apply, neg_lt_neg_iff]
    constructor
    · rintro (⟨h1, -⟩ | ⟨h1, -⟩)
      · exact Ne.symm h1
      · exact h1
    · intro h
      have hij : i ≠ j := fun e ↦ h (e ▸ rfl)
      rcases lt_or_gt_of_ne (hl.ne hij) with h' | h'
      · exact Or.inr ⟨h, h'⟩
      · exact Or.inl ⟨Ne.symm h, h'⟩
  · rw [Finset.disjoint_filter]
    intro i _ h1 h2
    simp only [Pi.neg_apply, neg_lt_neg_iff] at h1 h2
    exact lt_asymm h1.2 h2.2

lemma pair_sum_eq_oppSum {l : HCParam ε} (hl : Function.Injective l) :
    (∑ a : n, ∑ b : n with ε a ≠ ε b ∧ (-l) b < (-l) a,
      (single (Pi.single a 1) (1 : ℂ) + single (Pi.single b 1) 1)) = oppSum ε := by
  set X : n → ℂ[n → ℤ] := fun j ↦ single (Pi.single j 1) 1 with hX
  have h1 : ∑ a : n, ∑ b : n with ε a ≠ ε b ∧ (-l) b < (-l) a, X a =
      ∑ a : n, ((#{b | ε a ≠ ε b ∧ (-l) b < (-l) a} : ℕ) : ℂ) • X a := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_const, Nat.cast_smul_eq_nsmul]
  have h2 : ∑ a : n, ∑ b : n with ε a ≠ ε b ∧ (-l) b < (-l) a, X b =
      ∑ b : n, ((#{a | ε a ≠ ε b ∧ (-l) b < (-l) a} : ℕ) : ℂ) • X b := by
    rw [Finset.sum_comm' (t' := univ) (s' := fun b ↦ ({a | ε a ≠ ε b ∧ (-l) b < (-l) a} : Finset n))
      (f := fun _ b ↦ X b) (by intro a b; simp)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_const, Nat.cast_smul_eq_nsmul]
  show ∑ a : n, ∑ b : n with ε a ≠ ε b ∧ (-l) b < (-l) a, (X a + X b) = _
  simp only [Finset.sum_add_distrib]
  rw [h1, h2, ← Finset.sum_add_distrib, oppSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← add_smul, ← card_opp_eq hl j]
  push_cast
  rfl

lemma xop_rootProd_neg {l : HCParam ε} (hl : Function.Injective l) :
    xop ((-l).rootProd Ne) = oppSum ε * (-l).rootProd Ne := by
  rw [xop_rootProd, pair_sum_eq_oppSum hl]

lemma coeff_oppSum_mul (A : ℂ[n → ℤ]) (γ : n → ℤ) :
    (oppSum ε * A).coeff γ = ∑ j : n, (oppCount ε j : ℂ) * A.coeff (-Pi.single j 1 + γ) := by
  simp only [oppSum, Finset.sum_mul, smul_mul_assoc, coeff_sum, Finsupp.finsetSum_apply,
    coeff_smul, Finsupp.smul_apply, smul_eq_mul, coeff_single_one_mul_shift]

/-! ### Laurent polynomials acting on formal series -/

/-- `conv P f γ = ∑_β P_β f(γ - β)`. -/
def conv (P : ℂ[n → ℤ]) (f : (n → ℤ) → ℂ) (γ : n → ℤ) : ℂ :=
  P.coeff.sum fun β x ↦ x * f (-β + γ)

lemma conv_add_left (P Q : ℂ[n → ℤ]) (f : (n → ℤ) → ℂ) (γ : n → ℤ) :
    conv (P + Q) f γ = conv P f γ + conv Q f γ := by
  unfold conv
  rw [coeff_add, Finsupp.sum_add_index'] <;> intros <;> ring

lemma conv_smul_left (c : ℂ) (P : ℂ[n → ℤ]) (f : (n → ℤ) → ℂ) (γ : n → ℤ) :
    conv (c • P) f γ = c * conv P f γ := by
  unfold conv
  rw [coeff_smul, Finsupp.sum_smul_index' (by intros; ring), Finsupp.mul_sum]
  exact Finsupp.sum_congr fun _ _ ↦ by ring

lemma conv_sum_left {ι : Type*} (s : Finset ι) (P : ι → ℂ[n → ℤ]) (f : (n → ℤ) → ℂ) (γ : n → ℤ) :
    conv (∑ i ∈ s, P i) f γ = ∑ i ∈ s, conv (P i) f γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [conv]
  | insert a s ha ih => rw [Finset.sum_insert ha, conv_add_left, ih, Finset.sum_insert ha]

lemma conv_eq_sum_of_subset (P : ℂ[n → ℤ]) (f : (n → ℤ) → ℂ) (γ : n → ℤ) {s : Finset (n → ℤ)}
    (hs : P.coeff.support ⊆ s) : conv P f γ = ∑ β ∈ s, P.coeff β * f (-β + γ) :=
  Finsupp.sum_of_support_subset _ hs _ fun _ _ ↦ zero_mul _

lemma conv_single_one_mul (e : n → ℤ) (Q : ℂ[n → ℤ]) (f : (n → ℤ) → ℂ) (γ : n → ℤ) :
    conv (single e 1 * Q) f γ = conv Q f (-e + γ) := by
  classical
  have hsub : (single e (1 : ℂ) * Q).coeff.support ⊆ Q.coeff.support.map (addLeftEmbedding e) := by
    intro β hβ
    rw [Finsupp.mem_support_iff, coeff_single_one_mul_shift] at hβ
    exact mem_map.2 ⟨-e + β, Finsupp.mem_support_iff.2 hβ, by simp⟩
  rw [conv_eq_sum_of_subset _ _ _ hsub, Finset.sum_map]
  unfold conv
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp only [addLeftEmbedding_apply, coeff_single_one_mul_shift, neg_add_cancel_left]
  rw [show -(e + β) + γ = -β + (-e + γ) by abel]

lemma conv_theta (j : n) (P : ℂ[n → ℤ]) (f : (n → ℤ) → ℂ) (γ : n → ℤ) :
    conv (theta j P) f γ = P.coeff.sum fun β x ↦ (β j : ℂ) * x * f (-β + γ) := by
  have hsub : (theta j P).coeff.support ⊆ P.coeff.support := by
    intro β hβ
    rw [Finsupp.mem_support_iff, coeff_theta] at hβ
    exact Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hβ)
  rw [conv_eq_sum_of_subset _ _ _ hsub]
  exact Finset.sum_congr rfl fun β _ ↦ by rw [coeff_theta]

lemma conv_xopAt (d : n → n → ℤ) (P : ℂ[n → ℤ]) (f : (n → ℤ) → ℂ) (γ : n → ℤ) :
    conv (xopAt d P) f γ =
      P.coeff.sum fun β x ↦ x * ∑ j : n, (β j : ℂ) * f (-β + (-d j + γ)) := by
  rw [xopAt, conv_sum_left]
  simp only [conv_single_one_mul, conv_theta, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

lemma conv_xop (P : ℂ[n → ℤ]) (f : (n → ℤ) → ℂ) (γ : n → ℤ) :
    conv (xop P) f γ =
      P.coeff.sum fun β x ↦ x * ∑ j : n, (β j : ℂ) * f (-β + (-Pi.single j 1 + γ)) :=
  conv_xopAt _ P f γ

lemma conv_oppSum_mul (P : ℂ[n → ℤ]) (f : (n → ℤ) → ℂ) (γ : n → ℤ) :
    conv (oppSum ε * P) f γ = ∑ j : n, (oppCount ε j : ℂ) * conv P f (-Pi.single j 1 + γ) := by
  simp only [oppSum, Finset.sum_mul, smul_mul_assoc, conv_sum_left, conv_smul_left,
    conv_single_one_mul]

/-- `𝔈_d` on formal series: `(𝔈_d f)(γ) = ∑_j γ_j f(γ - d_j)`. -/
def eopFAt (d : n → n → ℤ) (f : (n → ℤ) → ℂ) (γ : n → ℤ) : ℂ :=
  ∑ j : n, (γ j : ℂ) * f (-d j + γ)

lemma eopFAt_coeff (d : n → n → ℤ) (A : ℂ[n → ℤ]) : eopFAt d A.coeff = (eopAt d A).coeff := by
  funext γ; rw [eopFAt, coeff_eopAt]

/-- Leibniz rule: `𝔈_d (P · f) = X_d(P) · f + P · 𝔈_d f`. -/
lemma eopFAt_conv (d : n → n → ℤ) (P : ℂ[n → ℤ]) (f : (n → ℤ) → ℂ) (γ : n → ℤ) :
    eopFAt d (conv P f) γ = conv (xopAt d P) f γ + conv P (eopFAt d f) γ := by
  rw [conv_xopAt]
  simp only [eopFAt, conv, Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show -d j + (-β + γ) = -β + (-d j + γ) by abel]
  simp only [Pi.add_apply, Pi.neg_apply]
  push_cast; ring

/-- `𝔈⁺` on formal series: `(𝔈⁺ f)(γ) = ∑_j γ_j f(γ - e_j)`. -/
abbrev eopF : ((n → ℤ) → ℂ) → (n → ℤ) → ℂ := eopFAt fun j ↦ Pi.single j 1

lemma eopF_coeff (A : ℂ[n → ℤ]) : eopF A.coeff = (eop A).coeff := eopFAt_coeff _ A

/-- Leibniz rule: `𝔈⁺ (P · f) = X(P) · f + P · 𝔈⁺ f`. -/
lemma eopF_conv (P : ℂ[n → ℤ]) (f : (n → ℤ) → ℂ) (γ : n → ℤ) :
    eopF (conv P f) γ = conv (xop P) f γ + conv P (eopF f) γ := eopFAt_conv _ P f γ

/-! ### Lemma TR -/

section TR

variable {l : HCParam ε} {s : (n → ℤ) → ℤ} {ν : (n → ℤ) → n → ℤ}

/-- `B = 𝔈⁺ t_l + S t_l - ∑_{c ∈ Reg⁺} (κ_c + 1) t_{l_c}`. -/
def trSeries (l : HCParam ε) (s : (n → ℤ) → ℤ) (ν : (n → ℤ) → n → ℤ) (γ : n → ℤ) : ℂ :=
  ∑ j, ((γ j : ℂ) + oppCount ε j) * multSeries l s ν (-Pi.single j 1 + γ) -
    ∑ c ∈ regSet l, ((numeratorExponent l c + 1 : ℤ) : ℂ) * multSeries (shift l c) s ν γ

/-- `γ ↦ ∑_j g_j(γ) f(γ - e_j)` is antisymmetric when `f` is and the weights are equivariant. -/
lemma isWeylAntisymm_weighted_sum {f : (n → ℤ) → ℂ} (hf : IsWeylAntisymm ε f)
    (g : n → (n → ℤ) → ℂ) (hg : ∀ w : Equiv.Perm n, ε ∘ w = ε → ∀ j γ, g j (γ ∘ w) = g (w j) γ) :
    IsWeylAntisymm ε fun γ ↦ ∑ j, g j γ * f (-Pi.single j 1 + γ) := by
  intro w hw γ
  have e1 : ∀ j, -Pi.single j 1 + γ ∘ w = (-Pi.single (w j) 1 + γ) ∘ w := fun j ↦ by
    funext i; simp [Pi.single_apply, w.injective.eq_iff]
  show ∑ j, g j (γ ∘ w) * f (-Pi.single j 1 + γ ∘ w) = _ * ∑ j, g j γ * f (-Pi.single j 1 + γ)
  calc ∑ j, g j (γ ∘ w) * f (-Pi.single j 1 + γ ∘ w)
      = ∑ j, ((w.sign : ℤ) : ℂ) * (g (w j) γ * f (-Pi.single (w j) 1 + γ)) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [e1 j, hf w hw, hg w hw]; ring
    _ = ∑ j, ((w.sign : ℤ) : ℂ) * (g j γ * f (-Pi.single j 1 + γ)) :=
        Equiv.sum_comp w (fun j ↦ ((w.sign : ℤ) : ℂ) * (g j γ * f (-Pi.single j 1 + γ)))
    _ = _ := (Finset.mul_sum _ _ _).symm

lemma isWeylAntisymm_trSeries {h : ℕ} (hg : l.HasGap h) (hs : IsStraightening l s ν) :
    IsWeylAntisymm ε (trSeries l s ν) := by
  intro w hw γ
  have h1 := isWeylAntisymm_weighted_sum (isWeylAntisymm_multSeries hs hg.injective)
    (fun j γ ↦ (γ j : ℂ) + oppCount ε j) (fun w hw j γ ↦ by
      simp only [Function.comp_apply, oppCount]
      rw [show ε (w j) = ε j from congrFun hw j]) w hw γ
  have h2 : ∑ c ∈ regSet l, ((numeratorExponent l c + 1 : ℤ) : ℂ) *
      multSeries (shift l c) s ν (γ ∘ w) = (w.sign : ℂ) * ∑ c ∈ regSet l,
        ((numeratorExponent l c + 1 : ℤ) : ℂ) * multSeries (shift l c) s ν γ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hinj := mem_regSet.1 hc
    rw [isWeylAntisymm_multSeries ((sameOrder_shift hg hinj).isStraightening hs) hinj w hw γ]
    ring
  simp only [trSeries] at h1 ⊢
  rw [h1, h2, mul_sub]

lemma conv_trSeries (P : ℂ[n → ℤ]) (γ : n → ℤ) :
    conv P (trSeries l s ν) γ = conv P (eopF (multSeries l s ν)) γ +
      ∑ j, (oppCount ε j : ℂ) * conv P (multSeries l s ν) (-Pi.single j 1 + γ) -
      ∑ c ∈ regSet l, ((numeratorExponent l c + 1 : ℤ) : ℂ) * conv P (multSeries (shift l c) s ν) γ := by
  simp only [conv, trSeries, eopF, eopFAt, Finsupp.sum, add_mul, Finset.sum_add_distrib, mul_sub,
    Finset.mul_sum, Finset.sum_sub_distrib, mul_add]
  congr 1
  · congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [show -Pi.single j 1 + (-β + γ) = -β + (-Pi.single j 1 + γ) by abel]
    ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring

lemma trSeries_annihilated [Nonempty n]
    (hg : l.HasGap (gapThreshold n (10 * Fintype.card n ^ 5) + 2)) (hs : IsStraightening l s ν)
    (γ : n → ℤ) :
    ((-l).rootProd Ne ^ (4 * Fintype.card n ^ 2 + 1)).coeff.sum
      (fun β x ↦ x * trSeries l s ν (-β + γ)) = 0 := by
  have hl : l.Injective := hg.injective
  have hg0 : l.HasLargeGap (10 * Fintype.card n ^ 5) := HasGap.mono' (HasGap.mono' hg)
  set N' := 4 * Fintype.card n ^ 2 with hN'
  set D := (-l).rootProd Ne with hD
  set κ := numeratorExponent l with hκ
  set A : ℂ[n → ℤ] := D ^ N' * alternant ε κ with hA
  have CH : conv (D ^ (N' + 1)) (multSeries l s ν) = A.coeff := by
    funext γ'; exact (coeff_pow_mul_alternant_eq_multSeries hg0 hs γ').symm
  have CH_c : ∀ c ∈ regSet l, conv (D ^ (N' + 1)) (multSeries (shift l c) s ν) =
      (D ^ N' * alternant ε (κ + Pi.single c 1)).coeff := fun c hc ↦ by
    funext γ'
    have hinj := mem_regSet.1 hc
    have hord := sameOrder_shift hg hinj
    have := coeff_pow_mul_alternant_eq_multSeries (HasGap.mono' (hasGap_shift hg hinj))
      (hord.isStraightening hs) γ'
    rw [← (hord.neg).rootProd_eq Ne, numeratorExponent_shift hord] at this
    exact this.symm
  have hxD : xop D = oppSum ε * D := xop_rootProd_neg hl
  -- `𝔈⁺ A`
  have hE : eopF A.coeff γ = (N' : ℂ) * ∑ j, (oppCount ε j : ℂ) * A.coeff (-Pi.single j 1 + γ) +
      ∑ c, ((κ c + 1 : ℤ) : ℂ) * (D ^ N' * alternant ε (κ + Pi.single c 1)).coeff γ := by
    rw [eopF_coeff, hA, eop_mul, xop_pow hxD, eop_alternant, smul_mul_assoc, mul_assoc,
      Finset.mul_sum, coeff_add, Finsupp.add_apply, coeff_smul, Finsupp.smul_apply, smul_eq_mul,
      coeff_oppSum_mul, coeff_sum, Finsupp.finsetSum_apply]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [mul_smul_comm, coeff_smul, Finsupp.smul_apply, smul_eq_mul]
  have hX : conv (xop (D ^ (N' + 1))) (multSeries l s ν) γ =
      ((N' + 1 : ℕ) : ℂ) * ∑ j, (oppCount ε j : ℂ) * A.coeff (-Pi.single j 1 + γ) := by
    rw [xop_pow hxD, conv_smul_left, conv_oppSum_mul, CH]
  have hsing : ∀ c ∉ regSet l, (D ^ N' * alternant ε (κ + Pi.single c 1)).coeff γ = 0 := by
    intro c hc
    rw [hκ, alternant_shift_eq_zero hg (fun h ↦ hc (mem_regSet.2 h))]
    simp
  change conv (D ^ (N' + 1)) (trSeries l s ν) γ = 0
  have hL : conv (D ^ (N' + 1)) (eopF (multSeries l s ν)) γ =
      eopF (conv (D ^ (N' + 1)) (multSeries l s ν)) γ -
        conv (xop (D ^ (N' + 1))) (multSeries l s ν) γ := by
    rw [eopF_conv]; ring
  rw [conv_trSeries, hL, CH, hE, hX]
  rw [Finset.sum_congr (s₁ := regSet l) rfl fun c hc ↦ by rw [CH_c c hc]]
  have hsub : ∑ c, ((κ c + 1 : ℤ) : ℂ) * (D ^ N' * alternant ε (κ + Pi.single c 1)).coeff γ =
      ∑ c ∈ regSet l, ((κ c + 1 : ℤ) : ℂ) * (D ^ N' * alternant ε (κ + Pi.single c 1)).coeff γ :=
    (Finset.sum_subset (Finset.subset_univ (regSet l)) fun c _ hc ↦ by
      rw [hsing c hc, mul_zero]).symm
  rw [hsub]
  push_cast
  ring

/-- The dominant support of `B` lies in `⋃_j (Λ + δ + e_j + C)`. -/
lemma trSeries_support [Nonempty n]
    (hg : l.HasGap (gapThreshold n (10 * Fintype.card n ^ 5) + 2)) (hs : IsStraightening l s ν)
    (μ' : n → ℤ) (hμ' : IsKDominant ε (-l) μ') (hu0 : trSeries l s ν (μ' + l.lowerCount Eq) ≠ 0) :
    ∃ j, μ' - l.lowestKType - Pi.single j 1 ∈ l.rootCone ∨
      μ' - l.lowestKType + Pi.single j 1 ∈ l.rootCone := by
  classical
  have hl : l.Injective := hg.injective
  simp only [trSeries] at hu0
  by_cases hA : ∑ j, (((μ' + l.lowerCount Eq) j : ℂ) + oppCount ε j) *
      multSeries l s ν (-Pi.single j 1 + (μ' + l.lowerCount Eq)) = 0
  · rw [hA, zero_sub, neg_ne_zero] at hu0
    obtain ⟨c, hc, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu0
    have hne' := right_ne_zero_of_mul hne
    have hinj := mem_regSet.1 hc
    have hord := sameOrder_shift hg hinj
    have hdom : IsKDominant ε (-shift l c) μ' := (hord.isKDominant_iff μ').1 hμ'
    rw [hord.lowerCount_eq, multSeries_add_lowerCount (hord.isStraightening hs) hinj hdom] at hne'
    have : (shift l c).HasLargeGap (10 * Fintype.card n ^ 5) :=
      HasGap.mono' (hasGap_shift hg hinj)
    obtain ⟨-, -, -, hcone⟩ := Orbital.exists_kType_multiplicity_eq_finrank
      (l := shift l c) (A := 10 * Fintype.card n ^ 5) hdom
    have := hcone (by exact_mod_cast hne')
    rw [lowestKType_shift hord, ← hord.rootCone_eq] at this
    exact ⟨c, Or.inl (by rwa [sub_add_eq_sub_sub] at this)⟩
  · obtain ⟨j, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA
    have hne' := right_ne_zero_of_mul hne
    have hg0 : l.HasLargeGap (10 * Fintype.card n ^ 5) := HasGap.mono' (HasGap.mono' hg)
    rw [multSeries_sub_single hs hl hμ' j] at hne'
    split_ifs at hne' with hdom
    · obtain ⟨-, -, -, hcone⟩ := Orbital.exists_kType_multiplicity_eq_finrank
        (l := l) (A := 10 * Fintype.card n ^ 5) hdom
      exact ⟨j, Or.inl (by rw [sub_right_comm]; exact hcone (by exact_mod_cast hne'))⟩
    · exact absurd rfl hne'

open Classical in
/-- **Lemma TR**: for `l` of gap
`500 N³ + 10 N⁵ + 2` and dominant `μ` with `|μ - Λ(l)|_∞ ≤ 1`,
`∑_{j : μ - e_j dom} ((μ + δ)_j + N_{-ε_j}) m_l(μ - e_j) = ∑_{c ∈ Reg⁺} (κ_c + 1) m_{l + 2 e_c}(μ)`,
with `δ = l.lowerCount Eq` and `κ = numeratorExponent l`. -/
theorem sum_mult_sub_single_mul [Nonempty n]
    (hg : l.HasGap (gapThreshold n (10 * Fintype.card n ^ 5) + 2)) {μ : n → ℤ}
    (hμ : IsKDominant ε (-l) μ) (hwin : ∀ i, |μ i - l.lowestKType i| ≤ 1) :
    ∑ j with IsKDominant ε (-l) (μ - Pi.single j 1),
        ((((μ + l.lowerCount Eq) j : ℤ) : ℂ) + oppCount ε j) *
          Module.finrank ℂ (l.kHighestSpace (μ - Pi.single j 1)) =
      ∑ c ∈ regSet l, ((numeratorExponent l c + 1 : ℤ) : ℂ) *
        Module.finrank ℂ ((shift l c).kHighestSpace μ) := by
  have hl : l.Injective := hg.injective
  have hg0 : l.HasLargeGap (10 * Fintype.card n ^ 5) := HasGap.mono' (HasGap.mono' hg)
  choose s ν hν apply_eq using exists_sign_isKDominant hl
  have hs : IsStraightening l s ν := ⟨hν, apply_eq⟩
  have hU := eq_zero_of_rootProd_pow_mul_eq_zero hg0 (isWeylAntisymm_trSeries hg hs)
    (trSeries_annihilated hg hs) (trSeries_support hg hs) hμ hwin
  simp only [trSeries, sub_eq_zero] at hU
  rw [Finset.sum_congr rfl fun j _ ↦ by rw [multSeries_sub_single hs hl hμ j],
    Finset.sum_congr (s₁ := regSet l) rfl fun c hc ↦ (show
      ((numeratorExponent l c + 1 : ℤ) : ℂ) * multSeries (shift l c) s ν (μ + l.lowerCount Eq) =
      ((numeratorExponent l c + 1 : ℤ) : ℂ) * (Module.finrank ℂ ((shift l c).kHighestSpace μ) : ℂ) by
      have hinj := mem_regSet.1 hc
      have hord := sameOrder_shift hg hinj
      rw [hord.lowerCount_eq,
        multSeries_add_lowerCount (hord.isStraightening hs) hinj ((hord.isKDominant_iff μ).1 hμ)])]
    at hU
  simp only [mul_ite, mul_zero] at hU
  rw [← Finset.sum_filter] at hU
  exact hU

end TR

end New.KZ
