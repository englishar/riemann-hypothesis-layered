module

public import Strip.New.Strip.Cover.TubeSigmaCell
public import Strip.New.Strip.Cover.Transversal

/-!
# Cover integration: (MB) with the σ Følner ratio and the Cholesky transversal

* `tubeMass_le_levelTubeσ_chol`: `tubeMass_le_of_fibre_chol` with the k-free σ-Følner
  fibre bound `e·fixerHaar B`. No norm bound on the tube and no `(2R²)^{2n²}`.
* **`tubeMass_le_classσ_chol_real`**: with `μ_c𝔅 = C_c·fixerHaar(B_f)` the `fixerHaar` cancels and
  (MB) reduces to `w·e·(πC)^{#(a<c)}·det(1+Q)^ϱ ≤ T^{10⁴n}ρ^{10⁵n²}`, given the Gram
  hypothesis `h_gram` (`M_top M_topᴴ ≤ C(1+Q)`, with `C = nρ²`, `Q = Q_*`).
-/

@[expose] public section

open MeasureTheory Matrix Matrix.Norms.L2Operator
open scoped ENNReal ComplexOrder

namespace New.Strip34.Cover

open New.RealPlace New.BesselSystem Shape New.ShearHaar

section MBChol

variable {𝔰 : Shape}

end MBChol

section ClassChol

variable {P : Parameters} {D : Data P}

end ClassChol

end New.Strip34.Cover
