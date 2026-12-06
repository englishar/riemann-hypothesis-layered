module

public import Strip.New.Strip.KZGOne

set_option autoImplicit false

/-!
# Theorem KZ-G

For `l₀` with gap `500 N³ + 10 N⁵ + 2 + t`, a monomial `q` of degree `j < t` in the entries of
`g` and `g⁻¹`, and `y ∈ M(l₀)`:

  `q(g) y(g) = ∑ᵢ (zᵢ ⋆ xᵢ)(g)` for all `g`,

a finite sum with `xᵢ ∈ M(lᵢ)`, `lᵢ = l₀ + 2νᵢ`, `‖νᵢ‖₁ < t`, `lᵢ` in the strict order of `l₀`,
`zᵢ ∈ L¹ ∩ L²` continuous, and `zᵢ ⋆ idem_{lᵢ} = zᵢ` (`New.KZ.Conv.kzG`; `⋆` is `New.convolve`).

Induction on the degree (step 5): with `h = a⁻¹ g`,
`g_{ij} (Z ⋆ u)(g) = ∑_b ((a_{ib} Z) ⋆ (h_{bj} u))(g)` and
`(g⁻¹)_{ij} (Z ⋆ u)(g) = ∑_b (((a⁻¹)_{bj} Z) ⋆ ((h⁻¹)_{ib} u))(g)` (`conv_entry`, `conv_invEntry`).
Step 4 writes `h_{bj} u` and `(h⁻¹)_{ib} u` as `∑_c Z'_c ⋆ u_c`, and associativity gives the new
kernels `(a_{ib} Z) ⋆ Z'_c`. The kernels lose one power of the weight per step; the base kernel is
`idem_{l₀}` (`conv_idem_ds`: `idem_l ⋆ y = y` on `M(l)`).
-/

@[expose] public section

noncomputable section

namespace New.KZ.Conv

open MeasureTheory ENNReal Matrix Norms.L2Operator Filter Topology ComplexConjugate Complex
  DiscreteSeries New.KZ.OS
open scoped InnerProductSpace

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}

/-! ### Products with entries -/

section Entries

variable {Z u : USign ε → ℂ}

lemma conv_entry (i j : n) (hZ : ∀ b, Integrable fun a : USign ε ↦ a.val.val i b * Z a)
    (hu : ∀ b, IsBoundedMeasurable fun h : USign ε ↦ h.val.val b j * u h) (g : USign ε) :
    g.val.val i j * conv Z u g =
      ∑ b, conv (fun a ↦ a.val.val i b * Z a) (fun h ↦ h.val.val b j * u h) g := by
  simp only [conv]
  rw [← integral_const_mul, ← integral_finsetSum _ fun b _ ↦ integrable_integrand (hZ b) (hu b) g]
  refine integral_congr_ae (.of_forall fun a ↦ ?_)
  have he : g.val.val i j = ∑ b, a.val.val i b * (a⁻¹ * g).val.val b j := by
    rw [← Matrix.mul_apply]; simp [← mul_assoc]
  beta_reduce
  rw [he, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

lemma conv_invEntry (i j : n) (hZ : ∀ b, Integrable fun a : USign ε ↦ (a⁻¹).val.val b j * Z a)
    (hu : ∀ b, IsBoundedMeasurable fun h : USign ε ↦ (h⁻¹).val.val i b * u h) (g : USign ε) :
    (g⁻¹).val.val i j * conv Z u g =
      ∑ b, conv (fun a ↦ (a⁻¹).val.val b j * Z a) (fun h ↦ (h⁻¹).val.val i b * u h) g := by
  simp only [conv]
  rw [← integral_const_mul, ← integral_finsetSum _ fun b _ ↦ integrable_integrand (hZ b) (hu b) g]
  refine integral_congr_ae (.of_forall fun a ↦ ?_)
  have he : (g⁻¹).val.val i j = ∑ b, ((a⁻¹ * g)⁻¹).val.val i b * (a⁻¹).val.val b j := by
    rw [← Matrix.mul_apply]; simp [mul_assoc]
  beta_reduce
  rw [he, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

end Entries

/-! ### Sums of convolution terms -/

/-- A term `z ⋆ x` with `x ∈ M(l)`. -/
abbrev Term (ε : n → ℤˣ) := Σ l : HCParam ε, (USign ε → ℂ) × l.DsModule

/-- The value of a term at `g`. -/
def Term.eval (T : Term ε) (g : USign ε) : ℂ := conv T.2.1 T.2.2.val.val g

/-- `l = l₀ + 2ν` with `‖ν‖₁ ≤ k`, in the strict order of `l₀`. -/
def IsShift (l₀ : HCParam ε) (k : ℕ) (l : HCParam ε) : Prop :=
  ∃ ν : HCParam ε, l = l₀ + 2 • ν ∧ ∑ a, |ν a| ≤ (k : ℤ) ∧ SameOrder l₀ l

/-- `F` is a finite sum of terms `z ⋆ x`, `x ∈ M(l)`, with `l` a shift of `l₀` of size `≤ k` and
gap `G`, and `z` a good kernel of weight `R` for `l`. -/
def Good (l₀ : HCParam ε) (k G R : ℕ) (F : USign ε → ℂ) : Prop :=
  ∃ L : List (Term ε), (∀ T ∈ L, IsShift l₀ k T.1 ∧ T.1.HasGap G ∧ KerOK T.1 R T.2.1) ∧
    ∀ g, F g = (L.map fun T ↦ T.eval g).sum

section GoodAlg

variable {l₀ : HCParam ε} {k G R : ℕ}

lemma Good.zero : Good l₀ k G R 0 := ⟨[], by simp, by simp⟩

lemma Good.add {F₁ F₂ : USign ε → ℂ} (h₁ : Good l₀ k G R F₁) (h₂ : Good l₀ k G R F₂) :
    Good l₀ k G R (F₁ + F₂) := by
  obtain ⟨L₁, hL₁, e₁⟩ := h₁
  obtain ⟨L₂, hL₂, e₂⟩ := h₂
  refine ⟨L₁ ++ L₂, fun T hT ↦ ?_, fun g ↦ by simp [e₁, e₂]⟩
  rcases List.mem_append.1 hT with h | h
  · exact hL₁ T h
  · exact hL₂ T h

lemma Good.congr {F F' : USign ε → ℂ} (h : Good l₀ k G R F) (e : ∀ g, F g = F' g) :
    Good l₀ k G R F' := by
  obtain ⟨L, hL, eL⟩ := h
  exact ⟨L, hL, fun g ↦ (e g).symm.trans (eL g)⟩

lemma Good.finsetSum {ι : Type*} (s : Finset ι) {F : ι → USign ε → ℂ}
    (h : ∀ i ∈ s, Good l₀ k G R (F i)) : Good l₀ k G R fun g ↦ ∑ i ∈ s, F i g := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Good.zero.congr fun g ↦ by simp
  | insert a s ha ih =>
    refine (Good.add (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))).congr fun g ↦ ?_
    simp [Finset.sum_insert ha]

lemma Good.single {T : Term ε} (hT : IsShift l₀ k T.1 ∧ T.1.HasGap G ∧ KerOK T.1 R T.2.1) :
    Good l₀ k G R T.eval :=
  ⟨[T], by simpa using hT, fun g ↦ by simp⟩

end GoodAlg

/-! ### Shifts -/

section Shifts

variable {l₀ l : HCParam ε} {k : ℕ}

lemma sum_abs_add_single_le (ν : HCParam ε) (c : n) (s : ℤ) (hs : |s| = 1) :
    ∑ a, |(ν + Pi.single c s : n → ℤ) a| ≤ ∑ a, |ν a| + 1 := by
  calc ∑ a, |(ν + Pi.single c s : n → ℤ) a| ≤ ∑ a, (|ν a| + |(Pi.single c s : n → ℤ) a|) :=
        Finset.sum_le_sum fun a _ ↦ abs_add_le _ _
    _ = ∑ a, |ν a| + 1 := by
        rw [Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single c (fun b _ hb ↦ by simp [hb]) (by simp)]
        simpa using hs

lemma IsShift.shift (h : IsShift l₀ k l) {c : n} (ho : SameOrder l (shift l c)) :
    IsShift l₀ (k + 1) (shift l c) := by
  obtain ⟨ν, rfl, hν, hs⟩ := h
  refine ⟨ν + Pi.single c 1, ?_, ?_, fun i j ↦ (hs i j).trans (ho i j)⟩
  · simp [shift, smul_add, add_assoc]
  · have := sum_abs_add_single_le ν c 1 (by simp)
    push_cast; omega

lemma IsShift.shiftNeg (h : IsShift l₀ k l) {c : n} (ho : SameOrder l (shiftNeg l c)) :
    IsShift l₀ (k + 1) (shiftNeg l c) := by
  obtain ⟨ν, rfl, hν, hs⟩ := h
  refine ⟨ν + Pi.single c (-1), ?_, ?_, fun i j ↦ (hs i j).trans (ho i j)⟩
  · simp [shiftNeg, smul_add, add_assoc, sub_eq_add_neg, Pi.single_neg]
  · have := sum_abs_add_single_le ν c (-1) (by simp)
    push_cast; omega

end Shifts

/-! ### Step 5: one factor -/

section Step

variable [Nonempty n]

/-- The gap of the numerical input, plus two. -/
abbrev G0 (n : Type) [Fintype n] : ℕ := gapThreshold n (10 * Fintype.card n ^ 5) + 2

lemma osGap_of {l : HCParam ε} {m : ℕ} (h : l.HasGap (G0 n + m + 1)) : OSGap l :=
  h.mono (by simp only [G0]; omega)

lemma hasLargeGap_of {l : HCParam ε} {m : ℕ} (h : l.HasGap (G0 n + m + 1)) :
    l.HasLargeGap (10 * Fintype.card n ^ 5 + 3 + m) :=
  h.mono (by simp only [gapThreshold, G0]; omega)

lemma KerOK.integrable {l : HCParam ε} {R : ℕ} {Z : USign ε → ℂ} (h : KerOK l R Z) :
    Integrable Z :=
  h.wint.integrable h.continuous

lemma isBoundedMeasurable_idem {A : ℕ} {l : HCParam ε} (hg : l.HasLargeGap A) :
    IsBoundedMeasurable (idem l) :=
  IsBoundedMeasurable.of_continuous (F := idem l) ⟨‖(l.formalDegree : ℂ)‖, fun g ↦ by
    rw [idem, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_dsCoeff_le_one hg g)⟩
    (by unfold idem; fun_prop)

/-- The new kernel `W ⋆ Z'` of the induction step is good. -/
lemma kerOK_conv {l' : HCParam ε} {A' m : ℕ} (hg' : l'.HasLargeGap A') {W Z' : USign ε → ℂ}
    (hW : WInt m W) (hWc : Continuous W) (hZ' : KerOK l' (m) Z') :
    KerOK l' m (conv W Z') := by
  have hWi := hW.integrable hWc
  obtain ⟨C, hC⟩ := hZ'.bounded
  exact
    { continuous := continuous_conv hWi hZ'.continuous hC
      bounded := ⟨_, norm_conv_le hWi hC⟩
      wint := hW.conv hZ'.wint hWc hZ'.continuous
      idem := by
        rw [conv_conv hWi hZ'.integrable (isBoundedMeasurable_idem hg'), hZ'.idem] }

/-- **Step 5, one factor `g_{ij}`, one term.** -/
theorem good_entry_term {l₀ l : HCParam ε} {k m : ℕ} (hgap : l.HasGap (G0 n + m + 1))
    (hsh : IsShift l₀ k l) {Z : USign ε → ℂ} (hZ : KerOK l (m + 1) Z) (x : l.DsModule)
    (i j : n) : Good l₀ (k + 1) (G0 n + m) m fun g ↦ g.val.val i j * conv Z x.val.val g := by
  have hg := osGap_of hgap
  have hA := hasLargeGap_of hgap
  obtain ⟨Z', u, hZ', heq⟩ := degreeOne hg hA x j
  have haZ (b : n) : WInt m fun a : USign ε ↦ a.val.val i b * Z a := hZ.wint.entry i b
  have haZc (b : n) : Continuous fun a : USign ε ↦ a.val.val i b * Z a :=
    ((U.continuous_mat).matrix_elem i b).mul hZ.continuous
  have hxb (b : n) : IsBoundedMeasurable fun h : USign ε ↦ h.val.val b j * x.val.val h :=
    .of_continuous (exists_bound_entryMul hA x b j) (continuous_entryMul b j (by fun_prop))
  have hZ'm (c : regSet l) (b : n) : KerOK (shift l c) m (Z' c b) :=
    ⟨(hZ' c b).continuous, (hZ' c b).bounded, (hZ' c b).wint.mono (by omega), (hZ' c b).idem⟩
  have hg' (c : regSet l) : (shift l c).HasLargeGap (10 * Fintype.card n ^ 5) :=
    hg.hasLargeGap_shift c.2
  have hcb (c : regSet l) (b : n) : IsBoundedMeasurable (conv (Z' c b) (u c).val.val) :=
    isBoundedMeasurable_conv (hZ' c b).integrable (by fun_prop)
      (exists_bound_ds (hg' c) (u c)).choose_spec
  -- the pointwise identity
  have key (g : USign ε) : g.val.val i j * conv Z x.val.val g =
      ∑ b, ∑ c, conv (conv (fun a ↦ a.val.val i b * Z a) (Z' c b)) (u c).val.val g := by
    rw [conv_entry i j (fun b ↦ (haZ b).integrable (haZc b)) hxb g]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hfun : (fun h : USign ε ↦ h.val.val b j * x.val.val h) =
        ∑ c, conv (Z' c b) (u c).val.val := by
      funext h; rw [heq b h, Finset.sum_apply]
    rw [hfun, conv_sum _ ((haZ b).integrable (haZc b)) fun c ↦ hcb c b, Finset.sum_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [conv_conv ((haZ b).integrable (haZc b)) (hZ' c b).integrable
      (isBoundedMeasurable_ds (hg' c) (u c))]
  refine (Good.finsetSum (Finset.univ : Finset n) fun b _ ↦
    Good.finsetSum (Finset.univ : Finset (regSet l)) fun c _ ↦
    Good.single (T := ⟨shift l c, conv (fun a ↦ a.val.val i b * Z a) (Z' c b), u c⟩)
      ⟨hsh.shift (hg.sameOrder c.2), hasGap_shift hgap (mem_regSet.1 c.2),
        kerOK_conv (hg' c) (haZ b) (haZc b) (hZ'm c b)⟩).congr fun g ↦ (key g).symm

/-- **Step 5, one factor `(g⁻¹)_{ij}`, one term.** -/
theorem good_invEntry_term {l₀ l : HCParam ε} {k m : ℕ} (hgap : l.HasGap (G0 n + m + 1))
    (hsh : IsShift l₀ k l) {Z : USign ε → ℂ} (hZ : KerOK l (m + 1) Z) (x : l.DsModule)
    (i j : n) :
    Good l₀ (k + 1) (G0 n + m) m fun g ↦ (g⁻¹).val.val i j * conv Z x.val.val g := by
  have hg := osGap_of hgap
  have hA := hasLargeGap_of hgap
  obtain ⟨Z', u, hZ', heq⟩ := degreeOneDual hg hA x i
  have haZ (b : n) : WInt m fun a : USign ε ↦ (a⁻¹).val.val b j * Z a := hZ.wint.invEntry b j
  have haZc (b : n) : Continuous fun a : USign ε ↦ (a⁻¹).val.val b j * Z a :=
    (continuous_invEntry b j).mul hZ.continuous
  have hxb (b : n) : IsBoundedMeasurable fun h : USign ε ↦ (h⁻¹).val.val i b * x.val.val h :=
    .of_continuous (exists_bound_invEntryMul hA x i b) (continuous_invEntryMul i b (by fun_prop))
  have hZ'm (c : regSetNeg l) (b : n) : KerOK (shiftNeg l c) m (Z' c b) :=
    ⟨(hZ' c b).continuous, (hZ' c b).bounded, (hZ' c b).wint.mono (by omega), (hZ' c b).idem⟩
  have hg' (c : regSetNeg l) : (shiftNeg l c).HasLargeGap (10 * Fintype.card n ^ 5) :=
    hg.hasLargeGap_shiftNeg c.2
  have hcb (c : regSetNeg l) (b : n) : IsBoundedMeasurable (conv (Z' c b) (u c).val.val) :=
    isBoundedMeasurable_conv (hZ' c b).integrable (by fun_prop)
      (exists_bound_ds (hg' c) (u c)).choose_spec
  have key (g : USign ε) : (g⁻¹).val.val i j * conv Z x.val.val g =
      ∑ b, ∑ c, conv (conv (fun a ↦ (a⁻¹).val.val b j * Z a) (Z' c b)) (u c).val.val g := by
    rw [conv_invEntry i j (fun b ↦ (haZ b).integrable (haZc b)) hxb g]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hfun : (fun h : USign ε ↦ (h⁻¹).val.val i b * x.val.val h) =
        ∑ c, conv (Z' c b) (u c).val.val := by
      funext h; rw [heq b h, Finset.sum_apply]
    rw [hfun, conv_sum _ ((haZ b).integrable (haZc b)) fun c ↦ hcb c b, Finset.sum_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [conv_conv ((haZ b).integrable (haZc b)) (hZ' c b).integrable
      (isBoundedMeasurable_ds (hg' c) (u c))]
  refine (Good.finsetSum (Finset.univ : Finset n) fun b _ ↦
    Good.finsetSum (Finset.univ : Finset (regSetNeg l)) fun c _ ↦
    Good.single (T := ⟨shiftNeg l c, conv (fun a ↦ (a⁻¹).val.val b j * Z a) (Z' c b), u c⟩)
      ⟨hsh.shiftNeg (hg.sameOrderNeg c.2), hasGap_shiftNeg hgap (mem_regSetNeg.1 c.2),
        kerOK_conv (hg' c) (haZ b) (haZc b) (hZ'm c b)⟩).congr fun g ↦ (key g).symm

end Step

/-! ### The base: `idem_l ⋆ y = y` on `M(l)` -/

section Base

variable [Nonempty n] {A : ℕ} {l : HCParam ε} (hg : l.HasLargeGap A)
include hg

omit hg in
lemma continuous_idem : Continuous (idem l) := by unfold idem; fun_prop

lemma integrable_idem : Integrable (idem l) := by
  have : idem l = (l.formalDegree : ℂ) • l.dsGenerator.val.val := by funext g; rfl
  rw [this]
  exact (hg.integrable l.dsGenerator).smul _

/-- `idem_l ⋆ c_l = c_l` (Schur orthogonality). -/
lemma conv_idem_dsCoeff : conv (idem l) l.dsGenerator.val.val = l.dsGenerator.val.val := by
  funext x
  rw [← convolve_eq_conv]
  unfold New.convolve idem
  have h := dsCoeff_schur_orthogonality hg x 1
  simp only [mul_one] at h
  rw [show ((1 : USign ε) : Matrix n n ℂ) = 1 by simp, dsCoeff_one, mul_one] at h
  have hgen (g : USign ε) : l.dsGenerator.val.val g = l.dsCoeff g := rfl
  simp only [hgen, smul_eq_mul]
  rw [← integral_const_mul] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun a ↦ ?_)
  simp only
  rw [dsCoeff_inv hg]
  ring

/-- **`idem_l ⋆ y = y` for `y ∈ M(l)`**: `y ↦ y` and `y ↦ idem_l ⋆ y` are derived intertwiners
agreeing on `c_l`. -/
theorem conv_idem_ds (y : l.DsModule) : conv (idem l) y.val.val = y.val.val := by
  have hd : √l.formalDegree ≠ 0 := (Real.sqrt_pos.2 (formalDegree_pos hg)).ne'
  let Φ : l.DsModule →ₗ[ℂ] (USign ε →₂[volume] ℂ) := (√l.formalDegree)⁻¹ • hg.toL2
  have hΦv (v : l.DsModule) : Φ v = (hg.memLp v).toLp := by
    change (√l.formalDegree)⁻¹ • (√l.formalDegree • (hg.memLp v).toLp) = _
    rw [smul_smul, inv_mul_cancel₀ hd, one_smul]
  have hΦ : IsDerivedAction rightRegularL2 Φ l.dsAction := by
    intro Y v
    simp only [hΦv]
    exact hasDerivAt_toLp hg Y v
  have hΨ := isDerivedAction_convMap hg (integrable_idem hg) continuous_idem
  have hgen : Φ l.dsGenerator = convMap hg (integrable_idem hg) continuous_idem l.dsGenerator := by
    rw [hΦv, convMap_apply]
    exact MemLp.toLp_congr _ _ (.of_forall fun x ↦ by rw [conv_idem_dsCoeff hg])
  have hy := congrArg (· y) (derived_unique hΦ hΨ hgen)
  simp only [hΦv, convMap_apply] at hy
  have hae := (MemLp.toLp_eq_toLp_iff _ _).1 hy
  obtain ⟨C, hC⟩ := exists_bound_ds hg y
  exact ((Continuous.ae_eq_iff_eq volume (by fun_prop)
    (continuous_conv (integrable_idem hg) (by fun_prop) hC)).1 hae).symm

lemma kerOK_idem {m : ℕ} (hm : m ≤ A + 1) : KerOK l m (idem l) where
  continuous := continuous_idem
  bounded := (isBoundedMeasurable_idem hg).bounded
  wint := by
    have : idem l = (l.formalDegree : ℂ) • l.dsGenerator.val.val := by funext g; rfl
    rw [this]
    exact (wint_ds hg l.dsGenerator hm).smul _
  idem := by
    have : idem l = (l.formalDegree : ℂ) • l.dsGenerator.val.val := by funext g; rfl
    nth_rewrite 2 [this]
    rw [conv_smul, conv_idem_dsCoeff hg, ← this]

end Base

/-! ### Monomials and the induction -/

/-- A factor: `(false, i, j) ↦ g_{ij}`, `(true, i, j) ↦ (g⁻¹)_{ij}`. -/
def factor (f : Bool × n × n) (g : USign ε) : ℂ :=
  if f.1 then (g⁻¹).val.val f.2.1 f.2.2 else g.val.val f.2.1 f.2.2

/-- The monomial `∏ factors` in the entries of `g` and `g⁻¹`; its degree is the length. -/
def mono (q : List (Bool × n × n)) (g : USign ε) : ℂ := (q.map fun f ↦ factor f g).prod

section Induction

variable [Nonempty n] {l₀ : HCParam ε}

theorem Good.mul_factor {k m : ℕ} {F : USign ε → ℂ} (hG : Good l₀ k (G0 n + m + 1) (m + 1) F)
    (f : Bool × n × n) : Good l₀ (k + 1) (G0 n + m) m fun g ↦ factor f g * F g := by
  obtain ⟨L, hL, eL⟩ := hG
  suffices h : ∀ L : List (Term ε),
      (∀ T ∈ L, IsShift l₀ k T.1 ∧ T.1.HasGap (G0 n + m + 1) ∧ KerOK T.1 (m + 1) T.2.1) →
      Good l₀ (k + 1) (G0 n + m) m fun g ↦ factor f g * (L.map fun T ↦ T.eval g).sum by
    exact (h L hL).congr fun g ↦ by rw [eL]
  intro L
  induction L with
  | nil => exact fun _ ↦ Good.zero.congr fun g ↦ by simp
  | cons T L ih =>
    intro hTL
    obtain ⟨hsh, hgap, hZ⟩ := hTL T (List.mem_cons_self ..)
    have hT : Good l₀ (k + 1) (G0 n + m) m fun g ↦ factor f g * T.eval g := by
      obtain ⟨l, Z, x⟩ := T
      rcases f with ⟨_ | _, i, j⟩
      · exact good_entry_term hgap hsh hZ x i j
      · exact good_invEntry_term hgap hsh hZ x i j
    refine (hT.add (ih fun T' h ↦ hTL T' (List.mem_cons_of_mem _ h))).congr fun g ↦ ?_
    simp [mul_add]

/-- **Step 5, the induction.** -/
theorem good_mono (q : List (Bool × n × n)) :
    ∀ m : ℕ, l₀.HasGap (G0 n + m + q.length) → ∀ y : l₀.DsModule,
      Good l₀ q.length (G0 n + m) m fun g ↦ mono q g * y.val.val g := by
  induction q with
  | nil =>
    intro m hl y
    have hA : l₀.HasLargeGap (10 * Fintype.card n ^ 5 + 2 + m) :=
      hl.mono (by simp only [gapThreshold, G0]; omega)
    refine (Good.single (T := ⟨l₀, idem l₀, y⟩)
      ⟨⟨0, by simp, by simp, fun _ _ ↦ Iff.rfl⟩, hl, kerOK_idem hA (by omega)⟩).congr
        fun g ↦ ?_
    simp [Term.eval, mono, conv_idem_ds hA y]
  | cons f q ih =>
    intro m hl y
    have hl' : l₀.HasGap (G0 n + (m + 1) + q.length) := hl.mono (by simp; omega)
    refine ((ih (m + 1) hl' y).mul_factor f).congr fun g ↦ ?_
    simp [mono, mul_assoc]

end Induction

/-! ### Theorem KZ-G -/

lemma KerOK.memLp {l : HCParam ε} {R : ℕ} {Z : USign ε → ℂ} [Nonempty n] (h : KerOK l R Z) :
    MemLp Z 2 := by
  obtain ⟨C, hC⟩ := h.bounded
  rw [memLp_two_iff_integrable_sq_norm h.continuous.aestronglyMeasurable]
  simpa [sq] using h.integrable.norm.mul_bdd h.continuous.norm.aestronglyMeasurable
    (.of_forall (by simpa using hC))

/-- **Theorem KZ-G**. Let `l₀` have gap `500 N³ + 10 N⁵ + 2 + t`, `q` a monomial of degree
`< t` in the entries of `g` and `g⁻¹`, and `y ∈ M(l₀)`. Then `q · y = ∑ zᵢ ⋆ xᵢ` everywhere, a finite
sum with `xᵢ ∈ M(lᵢ)`, `lᵢ = l₀ + 2νᵢ`, `‖νᵢ‖₁ < t`, `lᵢ` in the strict order of `l₀` and with
`OSGap`, and `zᵢ` continuous, in `L¹ ∩ L²`, with `zᵢ ⋆ idem_{lᵢ} = zᵢ`. -/
theorem kzG [Nonempty n] {l₀ : HCParam ε} {t : ℕ}
    (hgap : l₀.HasLargeGap (10 * Fintype.card n ^ 5 + 2 + t)) (q : List (Bool × n × n))
    (hq : q.length < t) (y : l₀.DsModule) :
    ∃ L : List (Term ε),
      (∀ T ∈ L, (∃ ν : HCParam ε, T.1 = l₀ + 2 • ν ∧ ∑ a, |ν a| < (t : ℤ) ∧ SameOrder l₀ T.1) ∧
        OSGap T.1 ∧ Continuous T.2.1 ∧ Integrable T.2.1 ∧ MemLp T.2.1 2 ∧
        New.convolve T.2.1 (idem T.1) = T.2.1) ∧
      ∀ g, mono q g * y.val.val g = (L.map fun T ↦ New.convolve T.2.1 T.2.2.val.val g).sum := by
  have hl : l₀.HasGap (G0 n + 0 + q.length) :=
    hgap.mono (by simp only [gapThreshold, G0]; omega)
  obtain ⟨L, hL, eL⟩ := good_mono q 0 hl y
  refine ⟨L, fun T hT ↦ ?_, fun g ↦ ?_⟩
  · obtain ⟨⟨ν, hν, hs, ho⟩, hG, hZ⟩ := hL T hT
    refine ⟨⟨ν, hν, by omega, ho⟩, hG.mono (by simp only [G0]; omega), hZ.continuous,
      hZ.integrable, hZ.memLp, ?_⟩
    funext x
    rw [convolve_eq_conv, hZ.idem]
  · exact (eL g).trans (by simp [Term.eval, convolve_eq_conv])

end New.KZ.Conv
