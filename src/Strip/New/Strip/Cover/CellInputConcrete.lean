module

public import Strip.New.Strip.Cover.CellCount

set_option autoImplicit false

/-! # The concrete `CellInputP` at `sliceShearK`

`CellInputP.ofK b hρ hρρ hϱ : CellInputP (sliceShearK b hρ hρρ)`:
* pieces: the η-fine Löwner pieces `pieceSet` (`η = 1/(ϱκ)`), indexed by the non-empty
  `(net element, grid cell)` pairs; centre = a chosen point of the piece;
* `CE = CEk`, `K = Kk`, `A = Ak`, `Q = Qk(Λj) = CFC.sqrt P_{Λj}`;
* `loewner` from **`Pk_le_fine`** (`P_{Λj} ≤ (1 + η)P_Λ ≤ 2P_Λ`), `det_one_add_Q_le` from
  `det_one_add_Qk_le`, `recentre_le` from `recentre_le_k`, `card_J_le` from
  `card_netP_le · card_gridRange_le ≤ T^{2n}ρ^{30n²}`.
* **`CellInputP.ofK_fine`**: on every piece, `P_{Λj} ≤ (1 + 1/(ϱκ))·P_Λ`.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory
open scoped ComplexOrder MatrixOrder

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar New.ShearPartition

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁}

/-- The piece indices of box `k`: non-empty `(net element, grid cell)` pairs. -/
def JP (b : SliceBase D γ) (k : ClassIdx b) : Type :=
  {p : ↥((Finset.univ : Finset (Fin (netP b).card)) ×ˢ gridRange D) //
    (pieceSet b k p.1).Nonempty}

noncomputable instance (b : SliceBase D γ) (k : ClassIdx b) : Fintype (JP b k) := by
  classical unfold JP; infer_instance

lemma card_JP_le (b : SliceBase D γ) (k : ClassIdx b) :
    Fintype.card (JP b k) ≤ (netP b).card * (gridRange D).card := by
  classical
  unfold JP
  refine (Fintype.card_subtype_le _).trans ?_
  rw [Fintype.card_coe, Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-- The centre of a piece. -/
def centreP (b : SliceBase D γ) (k : ClassIdx b) (i : JP b k) : Coord (n D) := i.2.some

lemma centreP_mem (b : SliceBase D γ) (k : ClassIdx b) (i : JP b k) :
    centreP b k i ∈ pieceSet b k i.1.1 := i.2.some_mem

lemma pieceSet_subset_box (b : SliceBase D γ) (k : ClassIdx b) (p) :
    pieceSet b k p ⊆ chartBox (ϱ := n D) b.Z 1 k.1 := fun _ h ↦ h.1.1

variable {ρ' : ℝ}

/-- **The concrete piece input** at `sliceShearK`. -/
def CellInputP.ofK (b : SliceBase D γ) (hρ : 1 ≤ ρ') (hρρ : ρ' ≤ ρ D) (hϱ : 1 ≤ D.shape.ϱ) :
    CellInputP (sliceShearK b hρ hρρ) where
  J := JP b
  fintypeJ k := inferInstance
  piece k i := pieceSet b k i.1.1
  measurableSet_piece k i := measurableSet_pieceSet b k _
  piece_disjoint k i j hij := pieceSet_disjoint b k (fun h ↦ hij (Subtype.ext (Subtype.ext h)))
  iUnion_piece k := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
      exact pieceSet_subset_box b k _ hi
    · intro hx
      obtain ⟨p, hp, hxp⟩ := iUnion_pieceSet b hϱ card_kappa_pos k hx
      exact Set.mem_iUnion.2 ⟨⟨⟨p, Finset.mem_product.2 ⟨Finset.mem_univ _, hp⟩⟩, ⟨x, hxp⟩⟩, hxp⟩
  CE := CEk b
  measurable_CE := measurable_CEk b
  K := Kk b
  A := Ak b
  A_eq := Ak_eq b
  measurable_A := measurable_Ak b
  Λj := centreP b
  Λj_mem k i := centreP_mem b k i
  Q k i := Qk b (centreP b k i)
  Q_posSemidef k i := Qk_posSemidef b _
  Q_mul_self k i := Qk_mul_self b _
  isUnit_CE k i x _ := isUnit_CEk b x
  loewner k i x hx := by
    rw [Qk_gram]
    have h := Pk_le_fine b hϱ card_kappa_pos k i.1.1 hx (centreP_mem b k i)
    have hη : etaP D ≤ 1 := by
      unfold etaP
      have : (1 : ℝ) ≤ D.shape.ϱ := by exact_mod_cast hϱ
      have : (1 : ℝ) ≤ Fintype.card D.shape.κ := by exact_mod_cast card_kappa_pos (D := D)
      rw [div_le_one (by positivity)]; nlinarith
    have h2 : ((1 + etaP D : ℝ) : ℂ) • Pk b x ≤ ((2 : ℝ) : ℂ) • Pk b x :=
      real_smul_le_real_smul (Pk_posDef b x).posSemidef.nonneg (by linarith)
    have h3 := h.trans h2
    rw [Matrix.le_iff] at h3
    simpa using h3
  det_one_add_Q_le k i :=
    det_one_add_Qk_le b k (pieceSet_subset_box b k _ (centreP_mem b k i))
  recentre_le k i x hx z hq := by
    refine recentre_le_k b _ x ?_ z hq
    rw [Qk_gram]
    have h := Pk_le_fine b hϱ card_kappa_pos k i.1.1 hx (centreP_mem b k i)
    have hη : etaP D ≤ 1 := by
      unfold etaP
      have : (1 : ℝ) ≤ D.shape.ϱ := by exact_mod_cast hϱ
      have : (1 : ℝ) ≤ Fintype.card D.shape.κ := by exact_mod_cast card_kappa_pos (D := D)
      rw [div_le_one (by positivity)]; nlinarith
    have h2 : ((1 + etaP D : ℝ) : ℂ) • Pk b x ≤ ((2 : ℝ) : ℂ) • Pk b x :=
      real_smul_le_real_smul (Pk_posDef b x).posSemidef.nonneg (by linarith)
    have h3 := h.trans h2
    rw [Matrix.le_iff] at h3
    simpa using h3
  card_J_le k := by
    have h1 := card_JP_le b k
    have hT := b.one_le_T
    have hρ1 := one_le_ρ D
    calc (Fintype.card (JP b k) : ℝ) ≤ ((netP b).card : ℝ) * (gridRange D).card := by
          exact_mod_cast h1
      _ ≤ (T D γ ^ (2 * n D) * ρ D ^ (20 * n D ^ 2)) * ρ D ^ (10 * n D ^ 2) :=
          mul_le_mul (card_netP_le b hϱ) (card_gridRange_le hϱ) (Nat.cast_nonneg _)
            (by positivity)
      _ = T D γ ^ (2 * n D) * ρ D ^ (30 * n D ^ 2) := by
          rw [mul_assoc, ← pow_add]; ring_nf
      _ ≤ T D γ ^ (2 * n D) * ρ D ^ (900 * n D ^ 2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ1 (by omega)) (by positivity)
  one_le_ρ' := hρ
  ρ'_le := hρρ

/-- **η-fineness of the concrete pieces**: `P_{Λj} ≤ (1 + 1/(ϱκ))·P_Λ` on every piece. -/
theorem CellInputP.ofK_fine (b : SliceBase D γ) (hρ : 1 ≤ ρ') (hρρ : ρ' ≤ ρ D)
    (hϱ : 1 ≤ D.shape.ϱ) (k : ClassIdx b) (i : (CellInputP.ofK b hρ hρρ hϱ).J k) (x : Coord (n D))
    (hx : x ∈ (CellInputP.ofK b hρ hρρ hϱ).piece k i) :
    ((CellInputP.ofK b hρ hρρ hϱ).Q k i)ᴴ * (CellInputP.ofK b hρ hρρ hϱ).Q k i ≤
      ((1 + 1 / ((D.shape.ϱ : ℝ) * Fintype.card D.shape.κ) : ℝ) : ℂ) •
        (((CellInputP.ofK b hρ hρρ hϱ).CE x)ᴴ * (CellInputP.ofK b hρ hρρ hϱ).CE x) := by
  show (Qk b (centreP b k i))ᴴ * Qk b (centreP b k i) ≤ _
  rw [Qk_gram]
  exact Pk_le_fine b hϱ card_kappa_pos k i.1.1 hx (centreP_mem b k i)

end New.Strip34.Cover
