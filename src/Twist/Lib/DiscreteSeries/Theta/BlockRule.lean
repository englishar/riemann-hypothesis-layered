module

import Mathlib.Algebra.Order.Star.Int
public import Strip.Lib.DiscreteSeries.Theta.FockDualPair
public import Strip.Lib.DiscreteSeries.Theta.BlockRule

/-! # `Strip.Lib.DiscreteSeries.Theta.BlockRule`: `Twist` part

The `Twist`-layer declarations of `Strip.Lib.DiscreteSeries.Theta.BlockRule`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.DiscreteSeries.Theta.BlockRule` for the overview. -/

@[expose] public section

noncomputable section

namespace New

open Fintype Finset

section BlockRule
variable {n n' : Type} [Fintype n] [Fintype n'] {s : n → ℤˣ} {t : n' → ℤˣ}
  {γ γ' : ℤ} {l : HCParam s} {l' : HCParam t}

/-- If γ and γ' are raised by integers u and u', then λ + u' and λ' + u still satisfy the block
rule: the shifted entries do not change. -/
theorem IsBlockRule.shift (h : IsBlockRule γ γ' l l') (u u' : ℤ) :
    IsBlockRule (γ + u) (γ' + u') (toHCParam s fun c : n ↦ l c + 2 * u')
      (toHCParam t fun r : n' ↦ l' r + 2 * u) := by
  have hshift {ι : Type} (δ v : ℤ) (m : ℕ) (f : ι → ℤ) :
      shiftedEntry (δ + v) m (fun i : ι ↦ f i + 2 * v) = shiftedEntry δ m f := by
    funext i
    grind [shiftedEntry]
  have hgap {ι : Type} [Fintype ι] {ε : ι → ℤˣ} {f : HCParam ε} {g : ℕ} (hf : f.HasGap g) (v : ℤ) :
      (toHCParam ε fun i : ι ↦ f i + 2 * v).HasGap g :=
    { injective := fun i j hij ↦ hf.injective (by simpa using hij)
      parity := fun i ↦ by grind [hf.parity i]
      gap := fun i j hij ↦ by simpa using hf.gap i j hij }
  refine ⟨hgap h.hasGap_left u', hgap h.hasGap_right u, ?_, ?_, ?_, ?_⟩
  all_goals simp only [toHCParam, hshift]
  exacts [h.entries_of_le, h.entries_of_ge, h.sign_of_pos, h.sign_of_neg]

/-- The block rule for n ≤ n' when γ = e + ⌈n/2⌉ and γ' = e + ⌈n'/2⌉, as for characters whose
weights for spaces of ranks n, n' are e plus the fractional parts of n/2, n'/2. It holds iff three
conditions hold. First, both parameters have gap 500(n+n')³. Second, the entries of l' − (n mod 2)
are those of l − (n' mod 2) together with those of `centeredBlock e (n'−n)` = {2e + d−1, 2e + d−3,
…, 2e + 1−d} for d = n'−n (the block e + [d], doubled). Third, whenever l_c − (n' mod 2) = l'_r − (n
mod 2), s_c ≠ t_r exactly if this common entry is below 2e. -/
theorem isBlockRule_iff_of_character_conj {e : ℤ} (hle : card n ≤ card n')
    (hγ : γ = e + ((card n : ℤ) + 1) / 2) (hγ' : γ' = e + ((card n' : ℤ) + 1) / 2) :
    IsBlockRule γ γ' l l' ↔
      l.HasGap (500 * (card n + card n') ^ 3) ∧
      l'.HasGap (500 * (card n + card n') ^ 3) ∧
      univ.image (fun r : n' ↦ l' r - (card n : ℤ) % 2) =
        univ.image (fun c : n ↦ l c - (card n' : ℤ) % 2) ∪
          centeredBlock e (card n' - card n) ∧
      ∀ (c : n) (r : n'), l c - (card n' : ℤ) % 2 = l' r - (card n : ℤ) % 2 →
        (s c ≠ t r ↔ l c - (card n' : ℤ) % 2 < 2 * e) := by
  have hp : (card n : ℤ) - 2 * γ = -((card n : ℤ) % 2) - 2 * e := by omega
  have hp' : (card n' : ℤ) - 2 * γ' = -((card n' : ℤ) % 2) - 2 * e := by omega
  simpa only [sub_eq_add_neg] using isBlockRule_iff_of_offsets (l := l) (l' := l') hle hp hp'

end BlockRule

end New

end
