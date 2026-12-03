module

public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.Star.Real
public import Twist.New.Spanning.Frames.RealShells
public import Strip.New.Spanning.Frames.Depth
public import Strip.New.Spanning.Frames.Gains
public import Strip.New.Spanning.Frames.TwoGauges
public import Twist.New.Spanning.Frames.LinearDepth

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option maxRecDepth 20000


/-!
# The real-place linear depth relation by one block step over the head

Per-floor descents through `GaugesDifferLe.of_succ` lose a square on head floors
(numerically, Σ_a log √realDepth_a ≈ j²/2 on the alternating-pairs family). Here the
head floors are crossed in ONE step:

* `Size.GaugesDifferLe.of_block`: if the exact frame vectors e_b, e*_b (b < j) have size K at
  both points, the comparison on Y^(j) with cost t gives the comparison on the whole space with
  cost t + 4 K + 14 (no lifts, no duals, no units on the head floors);
* `Size.head_prod_mul_minor_mem_ofSize`: Cramer for every b-minor of the columns s e*_c, c < b;
* `Size.frame_mem_vecsOfSize`: the exact column s e_b (b < j) has size 8 ϱ + 1, by the cofactor
  formula (s e_b)_d = ± conj of a b-minor of the e*-block (the isometry relation);
* **`realPlaceLinearDepth : RealPlaceLinearDepth`** (unconditional).
-/

@[expose] public section

noncomputable section

namespace New.Floors

section Block

open Matrix BesselIndex Sum Fintype FloorGroups Finset Fin

variable {A : Type} [CommRing A] [StarRing A] {𝔰 : Shape} {T : 𝔰.Form A}
  {i j : ℕ} {r : Aˣ} {S : Size T}

namespace Size

omit [StarRing A] in
lemma form_single_inl (a : Fin 𝔰.ϱ) (ω : 𝔰.BesselIndex → A) [StarRing A] :
    star (Pi.single (inl a) 1 : 𝔰.BesselIndex → A) ⬝ᵥ T.splitGram *ᵥ ω = ω (eStar a) := by
  rw [show star (Pi.single (inl a) 1 : 𝔰.BesselIndex → A) = Pi.single (inl a) 1 by
    ext k; by_cases hk : k = inl a <;> simp [hk]]
  rw [single_one_dotProduct, splitGram_mulVec_apply (inl a) (by simp [floorOf])]
  rfl

lemma form_single_eStar (a : Fin 𝔰.ϱ) (ω : 𝔰.BesselIndex → A) :
    star (Pi.single (eStar a) 1 : 𝔰.BesselIndex → A) ⬝ᵥ T.splitGram *ᵥ ω = ω (inl a) := by
  rw [show star (Pi.single (eStar a) 1 : 𝔰.BesselIndex → A) = Pi.single (eStar a) 1 by
    ext k; by_cases hk : k = eStar a <;> simp [hk]]
  rw [single_one_dotProduct, splitGram_mulVec_apply (eStar a) (by simp [floorOf])]
  rfl

lemma add_mem_vecsOfSize {n : Type} {v w : n → A} (hv : v ∈ S.vecsOfSize i)
    (hw : w ∈ S.vecsOfSize i) : v + w ∈ S.vecsOfSize (i + 1) := by
  have h_neg : -w ∈ S.vecsOfSize i := fun k ↦ neg_mem_ofSize (hw k)
  simpa using sub_mem_vecsOfSize hv h_neg

lemma sum_fin_mem_vecsOfSize {n : Type} {f : Fin 𝔰.ϱ → n → A}
    (hf : ∀ a, f a ∈ S.vecsOfSize i) : ∑ a, f a ∈ S.vecsOfSize (i + 1) := fun k ↦ by
  rw [Finset.sum_apply]
  exact sum_fin_mem_ofSize (Nat.le_succ _) fun a ↦ hf a k

/-- **The block step.** Let r be a self-adjoint unit of size 1 and j ≤ ϱ. If the exact frame
vectors e_b and e*_b, b < j, have size K at g and at g' (for e*_b: at g, and modulo r between
g and g'), then a comparison on Y^(j) with cost t gives one on the whole space with cost
t + 4 K + 14. The cost does not grow with j. -/
lemma GaugesDifferLe.of_block {g g' : T.G} {t K : ℕ} (hr_star : star r.val = r)
    (hr_size : ↑r ∈ S.ofSize 1) (hj : j ≤ 𝔰.ϱ)
    (he : ∀ b : Fin 𝔰.ϱ, b.val < j →
      S.LengthLeAt g K (Pi.single (inl b) 1) ∧ S.LengthLeAt g' K (Pi.single (inl b) 1))
    (hes : ∀ a : Fin 𝔰.ϱ, a.val < j → S.LengthLeAt g K (Pi.single (eStar a) 1) ∧
      r⁻¹.val • (g⁻¹.val.val *ᵥ Pi.single (eStar a) 1 - g'⁻¹.val.val *ᵥ Pi.single (eStar a) 1)
        ∈ S.vecsOfSize K)
    (h : S.GaugesDifferLe r g g' j t) : S.GaugesDifferLe r g g' 0 (t + (4 * K + 14)) := by
  intro i ω _ hω_len
  set X : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := g⁻¹.val.val with hX
  set Y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := g'⁻¹.val.val with hY
  let es (a : Fin 𝔰.ϱ) : 𝔰.BesselIndex → A := Pi.single (eStar a) 1
  let ee (b : Fin 𝔰.ϱ) : 𝔰.BesselIndex → A := Pi.single (inl b) 1
  -- the coefficients α_a = ⟨e_a, ω⟩ on the head
  let α (a : Fin 𝔰.ϱ) : A := if a.val < j then ω (eStar a) else 0
  have hα (a : Fin 𝔰.ϱ) : α a ∈ S.ofSize (K + i + 3) := by
    by_cases ha : a.val < j
    · have h_form : star (X *ᵥ ee a) ⬝ᵥ T.splitGram *ᵥ X *ᵥ ω = α a := by
        rw [U.form_mulVec_mulVec, form_single_inl]
        simp [α, ha]
      rw [← h_form]
      exact form_mem_ofSize (he a ha).1 hω_len
    · simp only [α, ha, ite_false]
      exact (S.zero_one_mem_ofSize _).1
  have hαes (a : Fin 𝔰.ϱ) : α a • (X *ᵥ es a) ∈ S.vecsOfSize (K + i + 3 + K) := by
    by_cases ha : a.val < j
    · exact smul_mem_vecsOfSize (hα a) (hes a ha).1
    · simp only [α, ha, ite_false, zero_smul]
      exact fun _ ↦ (S.zero_one_mem_ofSize _).1
  set ω₀ : 𝔰.BesselIndex → A := ω - ∑ a, α a • es a with hω₀
  have hω₀_orth : IsOrthogonalBelow j ω₀ := fun b hb ↦ by
    have h_sum : (∑ a, α a • es a) (eStar b) = α b := by
      rw [Finset.sum_apply, Finset.sum_eq_single b]
      · simp [es]
      · intro a _ hab
        simp [es, Pi.single_apply, hab]
      · simp
    rw [hω₀, Pi.sub_apply, h_sum]
    simp [α, hb]
  set i₀ : ℕ := 2 * K + i + 5 with hi₀
  have hω₀_len : S.LengthLeAt g i₀ ω₀ := by
    have h_eq : X *ᵥ ω₀ = X *ᵥ ω - ∑ a, α a • (X *ᵥ es a) := by
      simp [hω₀, mulVec_sub, mulVec_sum, mulVec_smul]
    change X *ᵥ ω₀ ∈ _
    rw [h_eq]
    exact mem_vecsOfSize_mono (sub_mem_vecsOfSize (mem_vecsOfSize_mono hω_len)
      (sum_fin_mem_vecsOfSize hαes)) (by omega)
  obtain ⟨ω₀', hω₀', h_agree⟩ : S.AgreesModulo r g g' j (i₀ + t) ω₀ :=
    h i₀ ω₀ hω₀_orth hω₀_len
  -- ω₀' - ω₀ lies in the span of the e_b, b < j
  let μ (b : Fin 𝔰.ϱ) : A := ω₀' (inl b) - ω₀ (inl b)
  have hμ_zero (b : Fin 𝔰.ϱ) (hb : ¬ b.val < j) : μ b = 0 := by
    simp [μ, hω₀' (inl b) (by simpa [level] using hb)]
  have hω₀'_eq : ω₀' = ω₀ + ∑ b, μ b • ee b := by
    ext k
    obtain b | m | b := k
    · rw [Pi.add_apply, Finset.sum_apply, Finset.sum_eq_single b]
      · simp [ee, μ]
      · intro a _ hab
        simp [ee, Pi.single_apply, Ne.symm hab]
      · simp
    · have hlev : j ≤ level (inr (inl m) : 𝔰.BesselIndex) := by
        simpa [level] using hj
      rw [hω₀' _ hlev, Pi.add_apply, Finset.sum_apply]
      simp [ee, Pi.single_apply]
    · have hlev : j ≤ level (eStar b : 𝔰.BesselIndex) := hj.trans (le_level_eStar b)
      rw [hω₀' _ hlev, Pi.add_apply, Finset.sum_apply]
      simp [ee, Pi.single_apply]
  have hμ (b : Fin 𝔰.ϱ) : (r⁻¹.val * μ b) • (Y *ᵥ ee b) ∈
      S.vecsOfSize (K + (i₀ + t) + 6 + K) := by
    by_cases hb : b.val < j
    · have h_form : μ b = star (Y *ᵥ es b) ⬝ᵥ T.splitGram *ᵥ (Y *ᵥ ω₀') -
          star (X *ᵥ es b) ⬝ᵥ T.splitGram *ᵥ (X *ᵥ ω₀) := by
        rw [U.form_mulVec_mulVec, U.form_mulVec_mulVec, form_single_eStar, form_single_eStar]
      have h_size : r⁻¹.val * μ b ∈ S.ofSize (K + (i₀ + t) + 6) := by
        rw [h_form]
        exact form_sub_form_mem_ofSize hr_star hr_size (hes b hb).1 (hes b hb).2
          (mem_vecsOfSize_mono hω₀_len) h_agree
      exact smul_mem_vecsOfSize h_size (he b hb).2
    · simp only [hμ_zero b hb, mul_zero, zero_smul]
      exact fun _ ↦ (S.zero_one_mem_ofSize _).1
  have hαd (a : Fin 𝔰.ϱ) : α a • (r⁻¹.val • (X *ᵥ es a - Y *ᵥ es a)) ∈
      S.vecsOfSize (K + i + 3 + K) := by
    by_cases ha : a.val < j
    · exact smul_mem_vecsOfSize (hα a) (hes a ha).2
    · simp only [α, ha, ite_false, zero_smul]
      exact fun _ ↦ (S.zero_one_mem_ofSize _).1
  refine ⟨ω, CongrBelow.refl 0 ω, ?_⟩
  have hω_eq : ω = ω₀ + ∑ a, α a • es a := by simp [hω₀]
  have h_terms : r⁻¹.val • (X *ᵥ ω - Y *ᵥ ω) =
      (r⁻¹.val • (X *ᵥ ω₀ - Y *ᵥ ω₀') + ∑ b, (r⁻¹.val * μ b) • (Y *ᵥ ee b)) +
        ∑ a, α a • (r⁻¹.val • (X *ᵥ es a - Y *ᵥ es a)) := by
    set Sα : 𝔰.BesselIndex → A := ∑ a, α a • es a
    set Sμ : 𝔰.BesselIndex → A := ∑ b, μ b • ee b
    have e1 : X *ᵥ ω - Y *ᵥ ω = (X *ᵥ ω₀ - Y *ᵥ ω₀') + Y *ᵥ Sμ + (X *ᵥ Sα - Y *ᵥ Sα) := by
      rw [hω_eq, hω₀'_eq]
      simp only [mulVec_add]
      abel
    have e2 : Y *ᵥ Sμ = ∑ b, μ b • (Y *ᵥ ee b) := by
      simp [Sμ, mulVec_sum, mulVec_smul]
    have e3 : X *ᵥ Sα - Y *ᵥ Sα = ∑ a, α a • (X *ᵥ es a - Y *ᵥ es a) := by
      simp [Sα, mulVec_sum, mulVec_smul, smul_sub, Finset.sum_sub_distrib]
    rw [e1, e2, e3, smul_add, smul_add, Finset.smul_sum, Finset.smul_sum]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun b _ ↦ smul_smul _ _ _
    · exact Finset.sum_congr rfl fun a _ ↦ smul_comm _ _ _
  rw [h_terms]
  have h1 : r⁻¹.val • (X *ᵥ ω₀ - Y *ᵥ ω₀') ∈ S.vecsOfSize (4 * K + i + t + 12) :=
    mem_vecsOfSize_mono h_agree (by omega)
  have h2 : ∑ b, (r⁻¹.val * μ b) • (Y *ᵥ ee b) ∈ S.vecsOfSize (4 * K + i + t + 12) :=
    mem_vecsOfSize_mono (sum_fin_mem_vecsOfSize hμ) (by omega)
  have h3 : ∑ a, α a • (r⁻¹.val • (X *ᵥ es a - Y *ᵥ es a)) ∈
      S.vecsOfSize (4 * K + i + t + 13) :=
    mem_vecsOfSize_mono (sum_fin_mem_vecsOfSize hαd) (by omega)
  exact mem_vecsOfSize_mono (add_mem_vecsOfSize (add_mem_vecsOfSize h1 h2) h3) (by omega)

/-- The recursion over the floors l ≤ a < l + k, with uniform sizes `c`. -/
lemma GaugesDifferLe.descend {g g' : T.G} {c : ℕ} (hr_star : star r.val = r)
    (hr_size : ↑r ∈ S.ofSize 1) {l : ℕ}
    (hfloor : ∀ a : Fin 𝔰.ϱ, l ≤ a.val → S.InducedLengthLe g a c (Pi.single (inl a) 1) ∧
      S.InducedLengthLe g' a c (Pi.single (inl a) 1) ∧ S.HasShortDual r g g' a c) :
    ∀ (k t : ℕ), l + k ≤ 𝔰.ϱ → S.GaugesDifferLe r g g' (l + k) t →
      S.GaugesDifferLe r g g' l (t + (4 * c + 12) * k) := by
  intro k
  induction k with
  | zero => intro t _ h; simpa using h
  | succ k ih =>
    intro t hk h
    let a : Fin 𝔰.ϱ := ⟨l + k, by omega⟩
    obtain ⟨hg, hg', hd⟩ := hfloor a (by simp [a])
    have h' : S.GaugesDifferLe r g g' (a + 1) t := by
      simpa [a, Nat.add_assoc] using h
    have h_step := h'.of_succ hr_star hr_size hg hg' hd
    have := ih (t + (4 * c + 12)) (by omega) (by simpa [a] using h_step)
    rw [show t + (4 * c + 12) * (k + 1) = t + (4 * c + 12) + (4 * c + 12) * k by ring]
    exact this

variable [IsHermitianUnit T.splitGram] {s g : T.G} {p : ℕ → Aˣ}

/-- **Cramer for all minors.** Let `K` be a set of isometries whose matrices have size 1, let
η w_p⁻¹ g ∈ K for some η ∈ R^(j), and let s ∈ R^(j) with s g ∈ K. For n ≤ j, n ≤ ϱ, and any rows
`R`, the product p₀ ⋯ p_(n-1) times the n-minor of the columns s e*_c (c < n) on the rows `R` has
size 8 n. -/
lemma head_prod_mul_minor_mem_ofSize {K : Set T.G}
    (hK : ∀ ⦃x : T.G⦄, x ∈ K → S.HasMatrixSize 1 (x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A))
    (h_near : ∃ η : T.G, η ∈ partialUnitriangularGroup j ∧ η * ((weylElem j p)⁻¹ * g) ∈ K)
    (hs : s ∈ partialUnitriangularGroup j) (hsK : s * g ∈ K) {n : ℕ} (hnj : n ≤ j)
    (hnϱ : n ≤ 𝔰.ϱ) (R : Fin n → 𝔰.BesselIndex) :
    (∏ b ∈ Finset.range n, p b).val *
      (Matrix.of fun (x k : Fin n) ↦ s.val.val (R x) (eStar (Fin.castLE hnϱ k))).det ∈
        S.ofSize (8 * n) := by
  obtain ⟨η, hη, hηK⟩ := h_near
  let c : Fin n → Fin 𝔰.ϱ := Fin.castLE hnϱ
  let Z : Matrix (Fin n) (Fin n) A :=
    (s * weylElem j p * η⁻¹).val.val.submatrix R fun d ↦ inl (c d)
  have Z_size : S.HasMatrixSize 7 Z := fun b d ↦ by
    simpa [Z, Matrix.mul_assoc] using (hK hsK).mul (hK hηK).inv (R b) (inl (c d))
  let L : Matrix (Fin n) (Fin n) A := of fun b d ↦ s.val.val (R b) (eStar (c d)) * p d
  let C : Matrix (Fin n) (Fin n) A :=
    η⁻¹.val.val.submatrix (fun b ↦ inl (c b)) fun d ↦ inl (c d)
  have column (m : 𝔰.BesselIndex) (d : Fin n) (hm : d ≤ level m) :
      η⁻¹.val.val m (inl (c d)) = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) m (inl (c d)) := by
    have hd := d.is_lt
    exact mem_partialUnitriangularGroup.mp (inv_mem hη) m _ hm
      (.inl ⟨by simp [c, floorOf]; omega, by simp [c, level]; omega⟩)
  have det_C : C.det = 1 := det_eq_one_of_unitriangular (lev := id) fun b d hbd ↦
    (column (inl (c b)) d hbd).trans (by simp [c, Matrix.one_apply])
  have Z_eq : Z = L * C := by
    let f (d : Fin n) : 𝔰.BesselIndex := inl (c d)
    have h_f : Function.Injective f := inl_injective.comp (Fin.castLE_injective _)
    have h_zero (d : Fin n) (m : 𝔰.BesselIndex) (hm : m ∉ Set.range f) :
        η⁻¹.val.val m (f d) = 0 := by
      change η⁻¹.val.val m (inl (c d)) = 0
      have h_level : ↑d ≤ level m := by
        obtain e | (e | e) := m
        · exact le_of_not_gt fun he ↦ hm ⟨⟨e, Nat.lt_trans he d.is_lt⟩, rfl⟩
        · exact (c d).is_lt.le
        · exact (c d).is_lt.le.trans (le_level_eStar e)
      rw [column m d h_level, one_apply_ne fun h_eq ↦ hm ⟨d, h_eq.symm⟩]
    have h_weyl : (s * weylElem j p).val.val.submatrix R f = L := Matrix.ext fun b e ↦ by
      have he_lt : e.val < j ∧ e.val < 𝔰.ϱ := by have := e.is_lt; omega
      simp [L, f, Matrix.mul_apply, c, he_lt, weylElem, weylOn, level]
    change ((s * weylElem j p).val.val * η⁻¹.val.val).submatrix R f = L * C
    rw [submatrix_mul_of_eq_zero_outside _ _ R f f h_f
      (fun _ d m hm ↦ by rw [h_zero d m hm, mul_zero]), h_weyl]
  have L_eq : L = (Matrix.of fun (x k : Fin n) ↦ s.val.val (R x) (eStar (c k))) *
      diagonal fun k : Fin n ↦ (p k : A) := by
    ext x k
    simp [L, mul_diagonal]
  have det_Z : Z.det = (∏ b ∈ Finset.range n, p b).val *
      (Matrix.of fun (x k : Fin n) ↦ s.val.val (R x) (eStar (c k))).det := by
    rw [det_eq_of_eq_mul_det_one C det_C Z_eq, L_eq, det_mul, det_diagonal, mul_comm,
      Units.coe_prod]
    congr 1
    exact Fin.prod_univ_eq_prod_range (fun b ↦ (p b : A)) n
  rw [← det_Z]
  exact det_mem_ofSize Z hnϱ Z_size

/-- **The exact frame vector, by the cofactor formula.** Under the hypotheses of Cramer's rule,
for b < j the column s e_b has size 8 ϱ + 1. Its coordinate at e_d is the conjugate of a b-minor
of the e*-block of s (isometry relation and adjugate), and Cramer bounds p₀ ⋯ p_(b-1) times it. -/
lemma frame_mem_vecsOfSize {K : Set T.G}
    (hK : ∀ ⦃x : T.G⦄, x ∈ K → S.HasMatrixSize 1 (x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A))
    (h_near : ∃ η : T.G, η ∈ partialUnitriangularGroup j ∧ η * ((weylElem j p)⁻¹ * g) ∈ K)
    (hs : s ∈ partialUnitriangularGroup j) (hsK : s * g ∈ K) (hp : S.IsHead j p)
    {b : Fin 𝔰.ϱ} (hb : b.val < j) :
    (s : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) *ᵥ Pi.single (inl b) 1 ∈
      S.vecsOfSize (8 * 𝔰.ϱ + 1) := by
  set M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := s.val.val with hM
  have hcol (m : 𝔰.BesselIndex) (hm : (b : ℕ) ≤ level m) :
      M m (inl b) = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) m (inl b) :=
    mem_partialUnitriangularGroup.mp hs m (inl b) hm
      (.inl ⟨by simpa [floorOf] using hb, by simpa [level] using hb⟩)
  set n : ℕ := b.val with hn
  have hnϱ : n + 1 ≤ 𝔰.ϱ := b.is_lt
  let c : Fin (n + 1) → Fin 𝔰.ϱ := Fin.castLE hnϱ
  have hc_last : c (last n) = b := Fin.ext (by simp [c, hn])
  have hc_lt (x : Fin (n + 1)) : (c x : ℕ) < j := by
    have := x.is_lt; simp only [c, coe_castLE]; omega
  have h_inj : Function.Injective fun x : Fin (n + 1) ↦ (inl (c x) : 𝔰.BesselIndex) :=
    inl_injective.comp (Fin.castLE_injective _)
  -- the column s e_b lives on the e_d, d ≤ b
  have h_supp (k : 𝔰.BesselIndex)
      (hk : k ∉ Set.range fun x : Fin (n + 1) ↦ (inl (c x) : 𝔰.BesselIndex)) :
      M k (inl b) = 0 := by
    by_cases hlev : (b : ℕ) ≤ level k
    · rw [hcol k hlev, one_apply_ne]
      rintro rfl
      exact hk ⟨last n, by simp [hc_last]⟩
    · obtain ⟨d, hd, rfl⟩ := exists_eq_inl_of_level_lt (not_le.1 hlev) b.is_lt.le
      exact absurd ⟨⟨d, by omega⟩, by simp [c]⟩ hk
  let C : Matrix (Fin (n + 1)) (Fin (n + 1)) A := of fun x y ↦ M (eStar (c x)) (eStar (c y))
  let zb : Fin (n + 1) → A := fun x ↦ star (M (inl (c x)) (inl b))
  -- the isometry relation ⟨s e_b, s e*_c⟩ = δ_bc
  have h_rel (y : Fin (n + 1)) : ∑ x, zb x * C x y = if y = last n then 1 else 0 := by
    have h_form : star (M *ᵥ Pi.single (inl b) 1) ⬝ᵥ T.splitGram *ᵥ M *ᵥ
        Pi.single (eStar (c y)) 1 = star (Pi.single (inl b) 1 : 𝔰.BesselIndex → A) ⬝ᵥ
          T.splitGram *ᵥ Pi.single (eStar (c y)) 1 := by
      rw [hM, U.form_mulVec_mulVec]
    rw [form_single_inl] at h_form
    have h_rhs : (Pi.single (eStar (c y)) 1 : 𝔰.BesselIndex → A) (eStar b) =
        if y = last n then 1 else 0 := by
      by_cases hy : y = last n
      · simp [hy, hc_last]
      · have : eStar b ≠ (eStar (c y) : 𝔰.BesselIndex) := by
          intro h_eq
          apply hy
          have h1 : b = c y := by simpa using h_eq
          ext
          have h2 := congrArg Fin.val h1
          simp only [c, coe_castLE] at h2
          simp only [val_last]
          omega
        simp [hy, Pi.single_apply, this]
    rw [← h_rhs, ← h_form, dotProduct]
    refine Fintype.sum_of_injective _ h_inj _ _ (fun k hk ↦ ?_) fun x ↦ ?_
    · simp [mulVec_single_one, h_supp k hk]
    · rw [splitGram_mulVec_apply (inl (c x)) (by simp [floorOf])]
      simp [zb, C, mulVec_single_one, oppositeIndex]
  -- C is lower unitriangular
  have C_low : C.BlockTriangular OrderDual.toDual := fun x y (hxy : x < y) ↦ by
    have hne (e : Fin 𝔰.ϱ) (he : e < c x) : (eStar (c y) : 𝔰.BesselIndex) ≠ eStar e := by
      have : c x < c y := Fin.lt_def.2 (by simp only [c, coe_castLE]; exact hxy)
      simpa using (he.trans this).ne'
    change M (eStar (c x)) (eStar (c y)) = 0
    rw [hM, partialUnitriangularGroup_apply_eStar hs (hc_lt x) _ hne]
    have : c x ≠ c y := fun h ↦ hxy.ne (Fin.castLE_injective _ h)
    simp [Matrix.one_apply, this]
  have C_diag (x : Fin (n + 1)) : C x x = 1 := by
    change M (eStar (c x)) (eStar (c x)) = 1
    rw [hM, partialUnitriangularGroup_apply_eStar hs (hc_lt x) _ fun e he ↦ by simpa using he.ne']
    simp
  have det_C : C.det = 1 := by
    rw [det_of_isLowerTriangular _ C_low]
    simp [C_diag]
  -- solve the system by the adjugate
  have hCt : Cᵀ *ᵥ zb = Pi.single (last n) 1 := by
    ext y
    rw [mulVec_transpose]
    simp only [vecMul, dotProduct, h_rel, Pi.single_apply]
  have hzb : zb = adjugate Cᵀ *ᵥ Pi.single (last n) 1 := by
    rw [← hCt, mulVec_mulVec, adjugate_mul, det_transpose, det_C, one_smul, one_mulVec]
  have h_cof (x : Fin (n + 1)) : zb x = (-1) ^ ((x : ℕ) + n) *
      (Matrix.of fun (i k : Fin n) ↦ M (eStar (c (x.succAbove i))) (eStar (Fin.castLE
        (Nat.le_of_succ_le hnϱ) k))).det := by
    rw [hzb, mulVec_single_one, col_apply, ← adjugate_transpose, transpose_apply,
      adjugate_apply, det_succ_row _ x, Fintype.sum_eq_single (last n)]
    · rw [updateRow_self, Pi.single_eq_same, mul_one, succAbove_last]
      congr 2
      ext i k
      rw [submatrix_apply, updateRow_ne (succAbove_ne x i)]
      simp only [C, of_apply]
      congr 3
    · intro y hy
      rw [updateRow_self, Pi.single_eq_of_ne hy, mul_zero, zero_mul]
  have h_entry (x : Fin (n + 1)) : zb x ∈ S.ofSize (1 + 8 * n) := by
    have h_minor := head_prod_mul_minor_mem_ofSize (p := p) hK h_near hs hsK (n := n) hb.le
      (Nat.le_of_succ_le hnϱ) fun i ↦ eStar (c (x.succAbove i))
    have h_prod : (∏ b ∈ Finset.range n, p b).val * zb x ∈ S.ofSize (8 * n) := by
      rw [h_cof, mul_left_comm]
      exact neg_one_pow_mul_mem_ofSize h_minor _
    have h_inv : (∏ b ∈ Finset.range n, p b)⁻¹.val ∈ S.ofSize 1 := hp n hb.le
    have := S.mul_mem_ofSize h_inv h_prod
    rwa [← mul_assoc, Units.inv_mul, one_mul] at this
  intro k
  rw [mulVec_single_one, col_apply]
  by_cases hk : k ∈ Set.range fun x : Fin (n + 1) ↦ (inl (c x) : 𝔰.BesselIndex)
  · obtain ⟨x, rfl⟩ := hk
    have h := star_mem_ofSize (h_entry x)
    simp only [zb, star_star] at h
    exact mem_ofSize_mono h (by have := b.is_lt; omega)
  · rw [h_supp k hk]
    exact (S.zero_one_mem_ofSize _).1

/-- The exact head vectors e_b and e*_b (b < j) have size 8 ϱ + 7 at g. -/
lemma frame_lengthLeAt {K : Set T.G}
    (hK : ∀ ⦃x : T.G⦄, x ∈ K → S.HasMatrixSize 1 (x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A))
    (h_near : ∃ η : T.G, η ∈ partialUnitriangularGroup j ∧ η * ((weylElem j p)⁻¹ * g) ∈ K)
    (hs : s ∈ partialUnitriangularGroup j) (hsK : s * g ∈ K) (hp : S.IsHead j p)
    {b : Fin 𝔰.ϱ} (hb : b.val < j) :
    S.LengthLeAt g (8 * 𝔰.ϱ + 7) (Pi.single (inl b) 1) ∧
      S.LengthLeAt g (8 * 𝔰.ϱ + 7) (Pi.single (eStar b) 1) := by
  have h_inv : S.HasMatrixSize 5 (s * g)⁻¹.val.val := (hK hsK).inv
  have h_eq (v : 𝔰.BesselIndex → A) :
      g⁻¹.val.val *ᵥ v = (s * g)⁻¹.val.val *ᵥ ((s : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) *ᵥ v) := by
    rw [mulVec_mulVec]
    congr 1
    rw [show g⁻¹ = (s * g)⁻¹ * s by group]
    rfl
  constructor
  · change g⁻¹.val.val *ᵥ _ ∈ _
    rw [h_eq]
    exact mem_vecsOfSize_mono (h_inv.mulVec (frame_mem_vecsOfSize hK h_near hs hsK hp hb))
      (by omega)
  · change g⁻¹.val.val *ᵥ _ ∈ _
    rw [h_eq]
    exact mem_vecsOfSize_mono (h_inv.mulVec (dual_mem_vecsOfSize hK h_near ⟨hs, hsK⟩ hp hb))
      (by omega)

end Size

end Block

section RealBlock

open MeasureTheory Size Fintype Real PlaceData Shape ENNReal Finset Gauge RealPlaceSizes Matrix
  BesselIndex FloorGroups Sum

variable {j s : ℕ} {𝔰 : Shape} {I : Type} [Fintype I] [DecidableEq I]
  {F : C(𝔰.G₁, EuclideanSpace ℂ I)} {p q : ℕ → ℂˣ} {ρ L b : ℝ}
  {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* Matrix.unitaryGroup I ℂ} {F₀ : C(𝔰.G₁, EuclideanSpace ℂ I)}
  {f : ℕ}

namespace IsCutBessel

/-- **Far means deep, with the head block crossed in one step.** No hypothesis on head units. -/
lemma exists_sq_le_realDepth_block (hF : IsCutBessel F rep ρ s b F₀ f) {hL : ρ ≤ L}
    (hp : (hF.gauge hL).IsHead j p) (hq : (hF.gauge hL).IsHead j q)
    {T : ℝ} (hLT : L ≤ T) {x y : 𝔰.G₁} (hx : x ∉ positionBall 𝔰 T)
    (hy : inner ℂ (F y) (F (y * x)) ≠ 0)
    (near_p : hF.complexData.IsNear j ((FloorGroups.weylElem j p)⁻¹ * y))
    (near_q : hF.complexData.IsNear j ((FloorGroups.weylElem j q)⁻¹ * (y * x))) :
    ∃ a : Fin 𝔰.ϱ, j ≤ a ∧ T ^ 2 ≤ realDepth a y (y * x) := by
  have h_cut : hF.complexData.IsCut F := hF.isCut_complexData
  have T_pos : 0 < T := by linarith [hF.four_le]
  let Γ : Gauge hF.complexData := hF.gauge (hL.trans hLT)
  by_contra! h_shallow
  obtain ⟨u, hu, u_box⟩ := h_cut.exists_mul_mem_box (x := y) fun h ↦ hy (by simp [h])
  obtain ⟨v, hv, v_box⟩ := h_cut.exists_mul_mem_box (x := y * x) fun h ↦ hy (by simp [h])
  have h_diff : Γ.HasMatrixSize 2
      (hF.complexData.levelUnit⁻¹.val • ((v * (y * x)).val.val - (u * y).val.val)) := by
    simpa using (Γ.hasMatrixSize_boxSet v_box).sub (Γ.hasMatrixSize_boxSet u_box)
  have h_head {p' : ℕ → ℂˣ} (hp' : (hF.gauge hL).IsHead j p') : Γ.IsHead j p' := fun l hl ↦
    (hF.mem_ofSize_gauge _).2 (((hF.mem_ofSize_gauge hL).1 (hp' l hl)).trans (by simpa using hLT))
  have hK : ∀ ⦃z : 𝔰.G₁⦄, z ∈ hF.complexData.boxSet →
      Γ.HasMatrixSize 1 (z : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) :=
    fun z hz ↦ Γ.hasMatrixSize_boxSet hz
  have h_near_y : hF.complexData.IsNear 𝔰.ϱ y :=
    ⟨u, mem_partialUnitriangularGroup_of_mem_besselU hu, u_box⟩
  have h_near_yx : hF.complexData.IsNear 𝔰.ϱ (y * x) :=
    ⟨v, mem_partialUnitriangularGroup_of_mem_besselU hv, v_box⟩
  set j' : ℕ := min j 𝔰.ϱ with hj'
  -- the top quotient, then the non-head floors one by one (each is shallow: a unit of size 1)
  have h_top : Γ.GaugesDifferLe hF.complexData.levelUnit y (y * x) 𝔰.ϱ 9 :=
    gaugesDifferLe_last_quotient_of_close hu hv v_box h_diff
  have h_floor (a : Fin 𝔰.ϱ) (ha : j' ≤ a.val) :
      Γ.InducedLengthLe y a 5 (Pi.single (inl a) 1) ∧
      Γ.InducedLengthLe (y * x) a 5 (Pi.single (inl a) 1) ∧
      Γ.HasShortDual hF.complexData.levelUnit y (y * x) a 5 := by
    have hja : j ≤ a := by have := a.is_lt; omega
    refine ⟨(isBalanced_of_isNear h_near_y a.is_lt).inducedLengthLe,
      (isBalanced_of_isNear h_near_yx a.is_lt).inducedLengthLe, ?_⟩
    exact hasShortDual_of_mem_stableProducts (c := (Units.mk0 (T : ℂ) (by simpa using T_pos.ne'))⁻¹)
      (by simpa [hF.stableProducts_eq, inv_mul_lt_one₀ (pow_pos T_pos 2)] using h_shallow a hja)
      (by simp [Γ, hF.mem_ofSize_gauge, abs_of_pos T_pos])
  have h_mid : Γ.GaugesDifferLe hF.complexData.levelUnit y (y * x) j'
      (9 + (4 * 5 + 12) * (𝔰.ϱ - j')) :=
    GaugesDifferLe.descend hF.complexData.star_levelUnit Γ.levelUnit_mem_ofSize h_floor _ _
      (by omega) (by simpa [show j' + (𝔰.ϱ - j') = 𝔰.ϱ by omega] using h_top)
  -- the head block in one step
  have hp' := h_head hp
  have hq' := h_head hq
  have hj'j : j' ≤ j := min_le_left _ _
  have hy_ex (a : Fin 𝔰.ϱ) (ha : a.val < j') :=
    frame_lengthLeAt hK near_p (mem_partialUnitriangularGroup_of_mem_besselU hu) u_box hp'
      (b := a) (ha.trans_le hj'j)
  have hyx_ex (a : Fin 𝔰.ϱ) (ha : a.val < j') :=
    frame_lengthLeAt hK near_q (mem_partialUnitriangularGroup_of_mem_besselU hv) v_box hq'
      (b := a) (ha.trans_le hj'j)
  have h_block := h_mid.of_block (K := 8 * 𝔰.ϱ + 8) hF.complexData.star_levelUnit
    Γ.levelUnit_mem_ofSize (min_le_right _ _)
    (fun b hb ↦ ⟨mem_vecsOfSize_mono (hy_ex b hb).1, mem_vecsOfSize_mono (hyx_ex b hb).1⟩)
    (fun a ha ↦ ⟨mem_vecsOfSize_mono (hy_ex a ha).2, by
      simp only [complexData_levelUnit, inv_one, Units.val_one, one_smul]
      exact sub_mem_vecsOfSize (hy_ex a ha).2 (hyx_ex a ha).2⟩)
  have h_final := h_block.hasMatrixSize_sub_one hF.complexData.star_levelUnit
  have h_size' := h_final.mono (j := 99 * 𝔰.n) (by have : 𝔰.n = 𝔰.ϱ + 1 := rfl; omega)
  exact hx fun a c ↦ by simpa [Γ, hF.mem_ofSize_gauge] using h_size' a c

/-- `hasDeepVector_of_notMem`, unconditionally (block step over the head). -/
lemma hasDeepVector_of_notMem_block (hF : IsCutBessel F rep ρ s b F₀ f) {hL : ρ ≤ L}
    (hp : (hF.gauge hL).IsHead j p) (hq : (hF.gauge hL).IsHead j q) {T τ : ℝ} (hLT : L ≤ T)
    (hτ : T⁻¹ ≤ τ / 2) {x : 𝔰.G₁} (hx : x ∉ positionBall 𝔰 T) :
    hF.complexData.HasDeepVector j p q F x (.ofReal τ ^ 2)⁻¹ := by
  rintro y ⟨hy, near_p, near_q⟩
  obtain ⟨a, ha, h_depth⟩ :=
    hF.exists_sq_le_realDepth_block (hL := hL) hp hq hLT hx hy near_p near_q
  have T_pos : 0 < T := by linarith [hF.four_le]
  have τ_pos : 0 < τ := by linarith [inv_pos.2 T_pos]
  have h_le : (τ ^ 2)⁻¹ ≤ realDepth a y (y * x) / π :=
    calc (τ ^ 2)⁻¹ ≤ ((2 * T⁻¹) ^ 2)⁻¹ := by
          gcongr
          linarith
      _ = T ^ 2 / 4 := by field
      _ ≤ realDepth a y (y * x) / π := div_le_div₀ realDepth_nonneg h_depth pi_pos pi_le_four
  refine ⟨a, ha, ?_⟩
  grw [hF.depth_eq, ← h_le, ← ofReal_pow τ_pos.le, ofReal_inv_of_pos (by positivity)]

/-- **Linear shells at ℂ, unconditionally.** -/
theorem isShellD_linear_block (hF : IsCutBessel F rep ρ s b F₀ f) {hL : ρ ≤ L}
    (hp : (hF.gauge hL).IsHead j p) (hq : (hF.gauge hL).IsHead j q) (i : ℕ) :
    (hF.gauge hL).IsShellD (100 * 𝔰.n) (1000 * 𝔰.n) j p q F (dyadicShell 𝔰 i) (2 ^ i) := by
  obtain ⟨h1, h2, h3, -⟩ := hF.isShell_dyadicShell hp hq i
  refine ⟨h1, h2, h3, fun x hx σ hσ_lt hσ ↦ ?_⟩
  have two_le_L : 2 ≤ L := by linarith [hF.four_le]
  have one_le_L : 1 ≤ L := one_le_two.trans two_le_L
  have hn : 1 ≤ 𝔰.n := 𝔰.ϱ.succ_pos
  lift σ to NNReal using hσ_lt.ne_top with τ
  have τ_lt : (τ : ℝ) < 1 := by exact_mod_cast hσ_lt
  have h_real : L ^ (2000 * 𝔰.n) ≤ (τ : ℝ) ^ (100 * 𝔰.n) * 2 ^ i :=
    calc L ^ (2000 * 𝔰.n) = ((hF.gauge hL).loss ^ (1000 * 𝔰.n)).toReal := by
          simp [RealPlaceSizes.gauge, ← pow_mul, zero_le_one.trans one_le_L, ← mul_assoc]
      _ ≤ ((τ : ℝ≥0∞) ^ (100 * 𝔰.n) * 2 ^ i).toReal := toReal_mono (by finiteness) hσ
      _ = (τ : ℝ) ^ (100 * 𝔰.n) * 2 ^ i := by simp
  have τ_pos : (0 : ℝ) < τ := τ.coe_nonneg.lt_of_ne fun h_zero ↦ by
    rw [← h_zero, zero_pow (by positivity), zero_mul] at h_real
    exact h_real.not_gt (by positivity)
  let T : ℝ := 2 * L ^ 19 / τ
  have hKT : L ^ 19 ≤ T := by
    rw [le_div_iff₀ τ_pos]
    nlinarith [pow_pos (by linarith : (0 : ℝ) < L) 19, τ_lt.le]
  have hLT : L ≤ T := (le_self_pow₀ one_le_L (by norm_num)).trans hKT
  have h_far : x ∉ positionBall 𝔰 T :=
    notMem_positionBall_of_mem_dyadicShell hx (one_le_L.trans hLT)
      (two_mul_pow_le_of_linear hn two_le_L τ_pos τ_lt.le h_real)
  have h_radius : T⁻¹ ≤ τ / 2 := by
    rw [show T = 2 * L ^ 19 / τ from rfl, inv_div, div_le_div_iff_of_pos_left τ_pos
      (by positivity) (by norm_num)]
    nlinarith [one_le_pow₀ one_le_L (n := 19)]
  simpa only [ofReal_coe_nnreal] using
    hF.hasDeepVector_of_notMem_block (hL := hL) hp hq hLT h_radius h_far

end IsCutBessel

end RealBlock

/-- **hR, unconditionally: the linear depth relation at ℂ.** -/
theorem realPlaceLinearDepth : RealPlaceLinearDepth :=
  fun hF _ hp hq i ↦ hF.isShellD_linear_block hp hq i

end New.Floors

/-- The linear depth relation at ℂ (`realPlaceLinearDepth`, proved above) as an instance instRealSharpDepth : the shell
bounds of `Twist.New.Spanning.Frames.RealShells` that take `[RealSharpDepth]` hold unconditionally. -/
instance New.Floors.instRealSharpDepth : New.Floors.RealSharpDepth :=
  ⟨New.Floors.realPlaceLinearDepth⟩
