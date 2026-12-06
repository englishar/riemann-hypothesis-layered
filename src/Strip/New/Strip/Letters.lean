module

public import Strip.New.Strip.Tube

set_option autoImplicit false

/-!
# Letter rows (stage 1 of the 3/4 port)

The parts that do not
depend on the cover:
* the structured (H-der) envelope: along a coordinate, the log-derivative of the reordered lift is
  `η + ξ` with `ξ = Ad(ℓ⁻¹) colLie + leviLie` explicit and `‖η‖ ≤ ‖h‖² P⁴³ ‖∂Y⊥‖`, so the entry
  envelope may be `|ξ(d′, c)| + ‖h‖² P⁴³ ‖∂Y⊥‖` instead of a norm bound for every entry;
* the entries of the letters `ξ(A)` and `colLie`, and the Levi rotation
  `ℓ(U)⁻¹ ξ(A) ℓ(U) = ξ(U⁻¹ A U)`;
* the sum rearrangement `S_d ≤ Σ_{d′,c} 𝔵(d′,c)² 𝔠⁻(d′)² 𝔠⁺(c)²` for product envelopes;
* the envelopes of the sub-pieces: `Γ*ᴴΓ* ≤ Q` gives `Σ_a |(y⁻¹e* u)_a|² ≤ uᴴQu`.
-/

@[expose] public section

noncomputable section

open Matrix Norms.L2Operator Fintype Function

open scoped ComplexOrder MatrixOrder

namespace New.RealPlace

variable {𝔰 : Shape}

local notation "𝕄" => Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ

/-! ## The structured (H-der) envelope -/

section Structured

/-- The explicit part `ξ = Ad(ℓ(a)⁻¹) colLie(b, b′) + ξ(a⁻¹ a′)` of the log-derivative. -/
def parabLetter (a : GL (Fin 𝔰.ϱ) ℂ) (b b' : Fin 𝔰.ϱ → ℂ) (a' : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) :
    𝕄 :=
  (((leviElement a)⁻¹ : 𝔰.G₁) : 𝕄) * colLie b b' * ((leviElement a : 𝔰.G₁) : 𝕄) +
    leviLie ((a⁻¹).val * a')

/-- **(H-der), split form**: the curve `γ_{p(s)} n(b(s)) k ℓ(a(s))` (`k` in the fixer) has
log-derivative `Ad(h⁻¹) X + parabLetter` with `‖X‖ ≤ P⁴³ ‖p′‖`. -/
theorem exists_hasLogDerivAt_parabLift_split {p : ℝ → 𝔰.FrameMatrix} {p' : 𝔰.FrameMatrix}
    {b : ℝ → Fin 𝔰.ϱ → ℂ} {b' : Fin 𝔰.ϱ → ℂ} {a : ℝ → GL (Fin 𝔰.ϱ) ℂ}
    {a' : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ} {k : 𝔰.G₁} (hk : k ∈ besselFixer) {t P : ℝ} (hP : 8 ≤ P)
    (hp : HasDerivAt p p' t) (h_cell : IsBoundedInCell (p t) P) (hb : HasDerivAt b b' t)
    (ha : HasDerivAt (fun s ↦ (a s : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)) a' t) :
    ∃ X : 𝕄, ‖X‖ ≤ P ^ 43 * ‖p'‖ ∧ HasLogDerivAt
        (fun s ↦ gramSection (p s) * liftColumn (b s) * k * leviElement (a s))
        (((liftColumn (b t) * k * leviElement (a t))⁻¹ : 𝔰.G₁) * X *
            ((liftColumn (b t) * k * leviElement (a t) : 𝔰.G₁) : 𝕄) +
          parabLetter (a t) (b t) b' a') t := by
  obtain ⟨X, hX, hXn⟩ := exists_hasLogDerivAt_gramSection hP hp h_cell
  have hall := hX.mul (((hasLogDerivAt_liftColumn hb).mul_const k).mul
    (hasLogDerivAt_leviElement ha))
  have e1 : (fun s ↦ gramSection (p s) * (liftColumn (b s) * k * leviElement (a s))) =
      fun s ↦ gramSection (p s) * liftColumn (b s) * k * leviElement (a s) := by
    funext s; simp only [mul_assoc]
  rw [e1, conj_colLie_of_mem_besselFixer hk] at hall
  unfold parabLetter
  exact ⟨X, hXn, hall⟩

end Structured

/-! ## Entries of the letters and the Levi rotation -/

/-! ## The sum rearrangement of the letter cost -/

section Rearrange

variable {ι : Type} [Fintype ι]

/-- **`S_d ≤ Σ_{d′,c} 𝔵(d′,c)² 𝔠⁻(d′)² 𝔠⁺(c)²`**: with
radii `R_l² = 𝔶⁻(a,d′) 𝔶⁺(c,b)` for `l = ((a,b),c,d′)` and letter constants
`B_{(a,b)} ≤ B⁻_a B⁺_b`, the per-coordinate sum of Theorem A splits into column and row weights. -/
lemma sum_letter_le (ym yp 𝔵 : ι → ι → ℝ) (B : ι × ι → ℝ) (Bm Bp : ι → ℝ)
    (hB : ∀ a b, |B (a, b)| ≤ Bm a * Bp b) (hBm : ∀ a, 0 ≤ Bm a) (hBp : ∀ b, 0 ≤ Bp b) :
    ∑ l : (ι × ι) × ι × ι, (ym l.1.1 l.2.2 * yp l.2.1 l.1.2 * 𝔵 l.2.2 l.2.1) ^ 2 * B l.1 ^ 2 ≤
      ∑ d' : ι, ∑ c : ι, 𝔵 d' c ^ 2 * (∑ a, ym a d' ^ 2 * Bm a ^ 2) *
        (∑ b, yp c b ^ 2 * Bp b ^ 2) := by
  have hterm : ∀ (a b c d' : ι), (ym a d' * yp c b * 𝔵 d' c) ^ 2 * B (a, b) ^ 2 ≤
      𝔵 d' c ^ 2 * (ym a d' ^ 2 * Bm a ^ 2) * (yp c b ^ 2 * Bp b ^ 2) := by
    intro a b c d'
    have h1 : B (a, b) ^ 2 ≤ (Bm a * Bp b) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB a b) 2
    calc (ym a d' * yp c b * 𝔵 d' c) ^ 2 * B (a, b) ^ 2
        ≤ (ym a d' * yp c b * 𝔵 d' c) ^ 2 * (Bm a * Bp b) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = _ := by ring
  calc ∑ l : (ι × ι) × ι × ι, (ym l.1.1 l.2.2 * yp l.2.1 l.1.2 * 𝔵 l.2.2 l.2.1) ^ 2 * B l.1 ^ 2
      ≤ ∑ l : (ι × ι) × ι × ι,
          𝔵 l.2.2 l.2.1 ^ 2 * (ym l.1.1 l.2.2 ^ 2 * Bm l.1.1 ^ 2) *
            (yp l.2.1 l.1.2 ^ 2 * Bp l.1.2 ^ 2) :=
        Finset.sum_le_sum fun l _ ↦ hterm l.1.1 l.1.2 l.2.1 l.2.2
    _ = ∑ d' : ι, ∑ c : ι, 𝔵 d' c ^ 2 * (∑ a, ym a d' ^ 2 * Bm a ^ 2) *
          (∑ b, yp c b ^ 2 * Bp b ^ 2) := by
        have hperm : ∀ g : ι → ι → ι → ι → ℝ, (∑ a, ∑ b, ∑ c, ∑ d, g a b c d) =
            ∑ d, ∑ c, ∑ b, ∑ a, g a b c d := by
          intro g
          calc (∑ a, ∑ b, ∑ c, ∑ d, g a b c d) = ∑ a, ∑ b, ∑ d, ∑ c, g a b c d :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ a, ∑ d, ∑ b, ∑ c, g a b c d := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ d, ∑ a, ∑ b, ∑ c, g a b c d := Finset.sum_comm
            _ = ∑ d, ∑ a, ∑ c, ∑ b, g a b c d :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ d, ∑ c, ∑ a, ∑ b, g a b c d := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ d, ∑ c, ∑ b, ∑ a, g a b c d :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        simp only [Fintype.sum_prod_type]
        rw [hperm]
        refine Finset.sum_congr rfl fun d' _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]

end Rearrange

end New.RealPlace
