module

public import Strip.New.Derivatives.FormalGroup.Resolution
public import Strip.New.Derivatives.Vacuum.IntegralVacuum
public import Strip.New.Derivatives.Vacuum.Scale

/-! # `Strip.New.Derivatives.Vacuum.Scale`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.New.Derivatives.Vacuum.Scale`, split out of it in the layered
refactor (stage 3). See `Strip.New.Derivatives.Vacuum.Scale` for the overview. -/

@[expose] public section

open NumberField ComplexConjugate MvPolynomial

namespace New

/-- Let `E` be a CM number field with a chosen CM type (`CMType`) and the data of its Weil
representation (`WeilData`). For a homogeneous polynomial `Q` of degree `l` and a vector `f` of
the Weil representation `𝒮 V` of the hermitian space `V` with signs `ε`, the derivative at zero
along `Q` of the series `V.jetSeries a f` is `a ^ l θ(v_Q ⊗ f)`. Here `θ` is the theta functional,
`realSigns E ε` gives each pair (infinite place, coordinate) the sign of the coordinate,
`v_Q = polyVector Q` is the Fock vector of `Q` for these signs, and `⊗` is `V.integrated`, the
bilinear map that integrates the action of the real Heisenberg group on `f` against `v_Q`. The
series `V.jetSeries a f` has one variable for each such pair; its coefficient at the monomial
`z ^ α` is `a ^ |α| / α! * θ(v_{z ^ α} ⊗ f)`. -/
lemma Space.jet_jetSeries_of_isHomogeneous {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space E n ε)
    {Q : MvPolynomial (InfinitePlace E × n) ℂ} {l : ℕ} (hQ : Q.IsHomogeneous l) (a : ℂ) (f : 𝒮 V) :
    jetPairing Q (V.jetSeries a f) =
      a ^ l * V.θ (V.integrated (Fock.polyVector (realSigns E ε) Q) f) := by
  -- Write the scale as `a * 1`, take out `a ^ l` and use the formula at the scale `1`.
  rw [← mul_one a, jetSeries_mul_eq_rescale, jet_rescale hQ, jet_jetSeries_eq_theta, mul_one]
  simp only [one_smul, aeval_X_left_apply]

end New
