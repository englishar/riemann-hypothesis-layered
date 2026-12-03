/-
Provenance: ported from DrMurphyIsIn/qrh-debruijn-newman
(https://github.com/DrMurphyIsIn/qrh-debruijn-newman),
commit b96cb435c739ef83a541b92e5f9cb53793bb0db7, file lean/dbn/DBNRealZerosIff.lean,
which copies it byte-identically from DrMurphyIsIn/Arda (https://github.com/DrMurphyIsIn/Arda),
commit 9d224adfad0b78708dbcc4ab67d451e4b4bda859, file telperion/examples/dbn/lean/DBNRealZerosIff.lean.
Author: Peter W. Murphy.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0);
see LICENSE and NOTICE in this repository.

Modified in this repository (Apache-2.0, section 4(b)): import path renamed; build options added;
six unused declarations removed (`H0EqXi`, `xiArg_re_eq_half_iff`, `xiArg_surj`, `xiArgInv_im`,
`dbn_rh_iff_H0_real_zeros_of_H0_eq_xi`, `dbn_rh_iff_H0_real_zeros_of_obligation`).
No statement of a kept declaration was changed. The original header below is kept verbatim; it may
mention declarations or files that this port does not include.
-/
/-
  DBNRealZerosIff -- Route C / C4 bridge on the de Bruijn-Newman island
  (telperion/docs/RH_ROUTES_ROADMAP_2026-09-16.md section 4, registry node
  RH.dbn_rh_iff_H0_real_zeros).

  The classical equivalence (de Bruijn 1950; Polymath15 arXiv:1904.12438 eq. (3); Titchmarsh 10.1)

    RH  <->  every zero of H_0 is real,

  with RH written in the registry's AND-ladder strip grammar
  (forall rho, zeta rho = 0 -> 0 < Re rho -> Re rho < 1 -> Re rho = 1/2), is proved here
  CONDITIONALLY on the C2 representation theorem

    H_0(z) = (1/8) xi(1/2 + i z/2)        (registry node RH.dbn_H0_eq_xi),

  which is NOT proved in THIS module.  (It is proved on the island as `dbn_H0_eq_xi` in DBNXi.lean,
  modules A-E of DESIGN_RH_dbn_H0_eq_xi_2026-09-22.md; this module does not import it.)  C2 enters
  every conditional statement below as an explicit hypothesis `hC2`, and is also packaged once as
  the named Prop obligation `DBN.H0EqXi` so the input has one canonical name.

  What IS proved here, axiom-clean (AxiomGuardDBN.lean):
    * the C4 change of variables z |-> 1/2 + i z/2: its real part, the fact that it carries
      the real axis EXACTLY onto the critical line, its explicit inverse s |-> -2 i (s - 1/2),
      and the imaginary part of that inverse (xiArg_re, xiArg_re_eq_half_iff, xiArg_surj,
      xiArgInv_im -- re-derived here; a sibling branch has the same four lemmas unmerged),
    * xi(s) = 0 <-> (zeta s = 0 and 0 < Re s < 1), unpacked from the pinned upstream
      LiCriterion.xi_zeros_are_nontrivial_zeros (discharged upstream via Lc/XiZeros, no axiom),
    * GIVEN C2: H_0 z = 0 <-> xi(1/2 + i z/2) = 0 (the factor 1/8 is a nonzero constant),
    * GIVEN C2: dbn_rh_iff_H0_real_zeros_of_H0_eq_xi, whose conclusion is the registry
      statement of RH.dbn_rh_iff_H0_real_zeros verbatim.

  The registry theorem `dbn_rh_iff_H0_real_zeros` itself is deliberately NOT stated in this
  module: its registry statement is unconditional.  It is stated in DBNRealZerosIffFinal.lean as
  the one-line specialisation `dbn_rh_iff_H0_real_zeros_of_H0_eq_xi dbn_H0_eq_xi`.

  SCOPE.  The equivalence is a BRIDGE between two grammars of the same open conjecture: proving
  it proves NOTHING about RH in either direction, bounds nothing about the de Bruijn-Newman
  constant, and does not prove C2.  Nothing here proves RH.  conjecture1_proved = False.
-/
import Corollaries.DBN.DBNDefs

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

namespace DBN


/-! ### The C4 change of variables `z ↦ 1/2 + i z/2` (unconditional) -/

/-- Real part of the C4 reindexing `z ↦ 1/2 + i z/2`. -/
theorem xiArg_re (z : ℂ) : (1 / 2 + Complex.I * z / 2).re = 1 / 2 - z.im / 2 := by
  simp only [Complex.add_re, Complex.div_ofNat_re, Complex.I_mul_re, Complex.one_re]
  ring


/-! ### Zeros of xi are exactly the strip zeros of zeta (upstream, unpacked) -/

/-- `LiCriterion.xi_zeros_are_nontrivial_zeros` with the subtype `NontrivialZero` unpacked into
the AND-ladder strip grammar used by the registry statement. -/
theorem riemannXi_eq_zero_iff_strip_zero (s : ℂ) :
    LiCriterion.riemannXi s = 0 ↔ riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1 := by
  rw [LiCriterion.xi_zeros_are_nontrivial_zeros s]
  constructor
  · rintro ⟨ρ, rfl⟩
    exact ρ.property
  · intro h
    exact ⟨⟨s, h⟩, rfl⟩

/-! ### The conditional bridge -/

/-- GIVEN C2: `H_0 z = 0 ↔ xi(1/2 + i z/2) = 0`, because `1/8 ≠ 0`. -/
theorem H_zero_eq_zero_iff_of_H0_eq_xi
    (hC2 : ∀ z : ℂ, DBN.H 0 z = (1 / 8 : ℂ) * LiCriterion.riemannXi (1 / 2 + Complex.I * z / 2))
    (z : ℂ) :
    DBN.H 0 z = 0 ↔ LiCriterion.riemannXi (1 / 2 + Complex.I * z / 2) = 0 := by
  rw [hC2 z]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h8 | hxi
    · norm_num at h8
    · exact hxi
  · intro h
    rw [h, mul_zero]

end DBN

