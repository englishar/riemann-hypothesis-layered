import Corollaries.DBN.DBNZeroFreeHalfplane
import Strip.New.Strip.FourFifths
import Strip.New.Strip.FiveSixths

/-!
# de Bruijn-Newman bounds from the unconditional zero-free strips

The `DBN.*` modules, ported from DrMurphyIsIn/qrh-debruijn-newman (Peter W. Murphy,
Apache-2.0; provenance and modifications in each file's first comment and in NOTICE), prove
`dbn_real_zeros_of_zeta_halfplane`: if `riemannZeta` has no zeros in `θ < Re s`, every zero of
`DBN.H t` is real for `t ≥ 2 (θ - 1/2)²`. Here the hypothesis is discharged by
`New.Strip.zeroFree_four_fifths` and `New.Strip.zeroFree_five_sixths`.
-/

namespace New.DBN

/-- Every zero of `H_t` is real for `t ≥ 9/50` (θ = 4/5). -/
theorem H_zeros_real_of_le_nine_fiftieths :
    ∀ t : ℝ, 9 / 50 ≤ t → ∀ z : ℂ, _root_.DBN.H t z = 0 → z.im = 0 := fun t ht z hz =>
  dbn_real_zeros_of_zeta_halfplane (4 / 5) (fun s hs => New.Strip.zeroFree_four_fifths s hs) t
    (by norm_num; linarith) z hz

/-- Every zero of `H_t` is real for `t ≥ 2/9` (θ = 5/6). -/
theorem H_zeros_real_of_le_two_ninths :
    ∀ t : ℝ, 2 / 9 ≤ t → ∀ z : ℂ, _root_.DBN.H t z = 0 → z.im = 0 := fun t ht z hz =>
  dbn_real_zeros_of_zeta_halfplane (5 / 6) (fun s hs => New.Strip.zeroFree_five_sixths s hs) t
    (by norm_num; linarith) z hz

end New.DBN
