# The architecture of the Alpöge–Claude proof of GRH

> **Status: exploratory analysis, AI-assisted, not reviewed by a specialist.** Only statements tagged **[Lean]** are
> machine-checked. This is §§1–8 of our working architecture note as of 29 November 2026 (before the layered refactor;
> paths and sizes refer to Sernau's readable edition at lsernau/grh-lean 72fead1, not to this repository's layout).
> Sections 9–11 (a dated working log of attempts, referee rounds and plans) are not published; the evidence and
> scripts cited as "our working notes" below are not included in this repository.

*Working document, 29 November 2026. Reference edition: Sernau's **readable** Lean edition (lsernau/grh-lean, `grh/`).
The compact edition (`grh-compact/`) is our test bed. Confidence tags: **[Lean]** machine-checked, by the proof or by
our own scratch Lean; **[graph]** computed from the compiled dependency graph; **[source]** read in the source;
**[outline]** agrees with Rubinstein's outline v1.5; **[ours]** our interpretation, cross-checked by independent model
reviews but not by a specialist.*

---

## 1. What is proved

- **The statement:** the Riemann hypothesis and GRH for Dirichlet L-functions, in Lean, from the three standard axioms
  only; Comparator checks the statement against Mathlib's definition. [Lean]
- **The editions:**
  - the original 17M-line archive;
  - Sernau's readable edition (≈ 381k declaration lines);
  - a compact edition (≈ 81k), which has the same theorems as the readable one, written tersely.
- **How it was found:** Alpöge's remark says he found it by combining two ideas from a toy setting, a Stepanov
  determinant and CM divisibility, and making them "natively automorphic". He describes Claude as proposing a chain
  of √X theta lifts for a prime sum of length X, "each mimicking multiplicity". A natural-language version reached
  250,000+ pages, so he presented only the Lean.

## 2. The template: Stepanov's method over ℤ [outline, ours]

The proof is Chebyshev's principle made sharp: *a nonzero number that is divisible by many primes but is not too
large bounds a sum over those primes.*

| Stepanov over F_q | This proof |
|---|---|
| auxiliary polynomial | Gram determinant of many vectors of CM-theta derivatives, lifted along a chain of m theta lifts |
| vanishing to order m at the points | divisibility by each inert prime, repeated once per lift |
| derivatives force vanishing | derivatives of CM theta functions force divisibility by primes inert in K = ℚ(√−d), at rate p/(p²−1) = Σ_{odd e} p^{−e}, exactly the prime-sum weight |
| nonzero polynomial of degree D has ≤ D roots | product formula: a nonzero algebraic number is not small at every place |
| balance at m ≈ √q | balance at m ≈ √x |

**Analytic reduction (classical) [outline].**
- Landau: a one-sided bound on a smoothed prime sum suffices. The proof bounds a sum over odd powers of primes inert
  in K.
- There is no circularity: zeros of the twisted L-functions enter with the opposite sign, and a zero-density
  estimate picks a good d for any proposed zero.

**The squeeze [Lean, outline].** One lattice volume is bounded in two ways, relative to a common, enormous main term h
that is never computed:
- **Theorem A (short forms):** lifts of short integral source forms have squared length ≤ h − m·rem + E at every
  conjugate.
- **Theorem B (enough forms):** few finite-group translates of Poincaré-series images fill all but 4/b² of the target
  space.
- **Theorem C (integral forms are long):** for such a family, D(h − 3E) ≤ covolume + 2·index, via the product formula,
  with a twist chosen per prime ℓ.
h cancels, leaving the **main inequality (M): m·rem ≤ f·a·(log b)⁵**, and with it R(x) ≤ x^(−1/2+ε).

## 3. The error budget has one shape [ours, Lean-checked pieces]

R(x) ≤ polylog(b)·(1/m + m/x).
- **The 1/m term:** every m-independent error must be O(f·a·polylog). This family is tight: index/oversampling,
  divisibility losses, the choice of N, short forms.
- **The m/x term:** the costs that grow like m² must be O(m²·f·b·polylog). This family is tight too. Balancing gives
  m ≈ √x and the exponent ½.
- **A conservation law (from Landau's lemma):** the m-costs cannot all be made subquadratic without a compensating
  error elsewhere.

**Where the m² comes from:**
| Cost | Mechanism | Status |
|---|---|---|
| crystalline loss at ℓ | m low Hodge–Tate weights per lift (`countP_low_weights_descentPair`), each charged a factorial of the gap b = a/x (v_ℓ((2b)!)), at f places | **the count is needed only at a middle range of primes** (about 2b/h³ < ℓ ≤ 10b/h); elsewhere the factor m is a rounding up (`src/Galois/Proof/README.md`, step 9) [ours, AI-refereed]. Its sharp content is rank-independence (charging all jumps fails by k/m ≈ x^4.5) |
| comparison operator at ∞ | the archimedean twin of the same factorial | **an upper bound** (3m carrier coordinates per lift), not shown to be necessary [ours]; Q3 in the slack audit |
| level prime N | fresh N-denominators in each pair of lifts | **quadratic in the proof as written and formalised** (one global N, log N ≍ m log b; Estimates.lean:333–338; agrees with Daniel Rui's Q3.2 on the G.R.H. Polymath Zulip). A stage-specific N would make it linear [paper; two key lemmas in scratch Lean in our working notes, the redesign is not built]; either way it frees no budget (≈ 1/log²b of one error unit) |

So in the proof as written, the ½ is the price of **about m per lift, from the m low weights (at a middle range of primes) and the archimedean comparison**; whether either cost is forced is open. Polylog factors
are free (ε is arbitrary); any fixed power of x is fatal.

## 4. The objects (readable names) [source, outline]

- **Spaces:**
  - X_j = E^{k+j(t+1)} (definite);
  - Y₀ = X₀ ⊕ ϱ hyperbolic planes ⊕ a line of norm −N, rank r = k+m−1;
  - Y_j of rank r + jt, with ⌊(m−j)/2⌋ negative squares; Y_m definite;
  - single lifts W_j (rank r, differing from Y₀ only in signs) → V_j (rank r+t).
- **Forms:** source forms are algebraic modular forms on U(X₀). Target forms are good forms on U(Y₀), meaning the image
  of the good-label idempotent e₀.
- **Maps:**
  - the Poincaré series P (source → target);
  - translates g ∈ G = ∏ GL_r(F_p) at chosen places;
  - the chain of m lifts Θ (Y₀ → Y_m).
- **Seesaw identity:** Θ_ξ(Pφ) = c_ss·L_ξφ, a finite combination of chains of definite lifts X₀ → … → X_m restricted to
  Y_m. This is what makes sizes and divisibility computable.
- **Twists:** anticyclotomic characters of norm-one ideles, tame, of ℓ-power order, with conductor prime to ℓ; one family
  per (ℓ, ι).
- **Scales:**
  - log b = x^ε; m ∈ [√x, 2√x]; r ≈ x⁵; f ≈ x¹¹; a = x·b; M ≈ b²⁰; log N ≈ m·log b;
  - x₁ = exp(x^(ε/6)); separation constants (122, 1001) suffice in compact [Lean].

## 5. Seven ideas and one principle [ours; two independent decompositions agree (working notes)]

1. **I1 Forced divisibility of CM theta jets, with Hecke repair at exceptional primes.** Now readable as a few
   statements each:
   - **Divisibility:**
     - *CM input:* one curve with one inert principal term ψ ≡ u·S^(p+1) (mod π) at the exact scale, and tight frames
       identifying the Frobenius couplings;
     - *elementary algebra:* congruences imposed at determinant cost (pivot elimination), and null couplings
       killing the principal term (Frobenius algebra, valid with nilpotents);
     - *factorial calculus:* p/(p²−1) = 1/(p−1) − 1/(p²−1).
   - **Hecke repair:**
     - *representation input:* Hecke intertwining along the chain, target = Q·(transferred source), Q(0) = 1;
     - *elementary algebra:* division by a unit polynomial;
     - *CM input:* the gain on an operator image plus scalar padding, one lattice serving all twists;
     - **the one substantial remaining argument:** the index bound for that lattice (a Frobenius-cycle approximate
       projector and depth-dimension estimates).
   [Lean: five patches from an independent second-model session, public statements unchanged]
2. **I2 Iterated lifts made computable and comparable.** The seesaw, the exchange identity (Siegel–Weil type), the
   volume factorisation, and transfer between unitary groups via **equal multiplicities proved by a cuspidal trace
   formula** (no Galois input). [Lean, graph]
3. **I3 One twist per prime ℓ, with a product-formula frame.** No single twist has to work at every prime.
4. **I4 Ribet-type congruence control without the even classes.**
5. **I5 Crystalline losses charged only to the few low weights:** cup-orthogonality and few-low-jumps bounds. The radius
   lemma (Dwork's trick) and Kisin's frame theorem are known.
6. **I6 Few translates fill the space** (sharp second moment / near-isometry).
7. **I7 Comparison forms/operators:** an L-value change becomes a negative height; each lift repays the cost of its idle
   directions.

**Principle U ("analog versions of digital theorems").** Every classical input is used in a quantitative form,
uniform over all primes and integral at every place at once, because the product formula sees every place. That is
why the borrowed theorems look bespoke. Conversely, Lib often proves *weaker* versions than the textbook, for
instance Galois representations matching Hecke polynomials for most Frobenii only, or Kisin lattices by existence
alone. [source, ours] For this repository's tree, `ABC.md` ("Principle U") gives three Lean-named examples.

### 5a. Ablation: what breaks without each idea [ours; budget arithmetic Lean-refuted in scratch Lean, working notes]

Every idea is load-bearing; none only saves constants. Without each one, the budget arithmetic fails in Lean
(this rules out the ablated proof, not a cleverer substitute):

| Removed | Fails by | Failure mode |
|---|---|---|
| chain (m = 1) / chain length m = x^θ | R ≤ x^(O(ε)); zero-free Re s > 1 − min(θ, 1−θ) | graceful: sets the exponent |
| Hecke repair, or the level prime N | x^(1/2) (losses paid per lift) | graceful: down to the trivial bound |
| I5 (charge all jumps / share m²/k) | x^4.5 / x^(1/2) | crude charging survives only at θ ≤ 1/10 [spec] |
| I3 twist per place, I7 comparison operators | x^4.5 (main amount lost) | all-or-nothing, power of x |
| I4 (Hadamard / discriminant substitutes) | x^4.5 / exp(x²¹) | all-or-nothing |
| I6 (deficiency ½, 1/b, 1/(b·x₁), or oversampling ×b) | super-polynomial | all-or-nothing |
| seesaw, multiplicity constant exactly 1 | no finite formula / constant deficiency | structural |

The m² shape is tight to within log³b, and lengthening the chain by log³b already breaks the budget, so m ≈ √x is
pinned. Constants-only sub-features: q₀ = 18480, 4/b², t = 5r, h₂ = r⁸, the quadratic level cost, label rigidity
vs trace formula, pivot elimination, probably the exponent 9 in `pow_le_k` (which alone forces r ≈ x⁵).
**Essential core** (any version of the argument): inert-prime reduction, I1, chain + seesaw, I3 frame, I6, and the
single statement TargetA. I4, I5, I7 and the exchange factorisation are this proof's only known proof of TargetA.

### 5b. Principle U in detail: how each classical input is made "analog" [ours; graded by an independent review]

Textbook theorems are typically "digital": finite, vanishing, or true for ℓ large with inexplicit constants. The proof
needs **quantitative, uniform, all-prime, integral** versions, because the product formula sees every place and the
parameters (rank, degree, weights) grow with x. Each borrowed input falls into one of four kinds:
1. **textbook as used**: the standard theorem suffices;
2. **forced strengthening**: Principle U demands a uniform, explicit or all-prime-integral form;
3. **cheaper replacement**: a weaker, more elementary statement than the textbook route, avoiding machinery;
4. **new lemma**: a genuinely new ingredient hiding inside a classical package.

| Borrowed theory (textbook name) | Kind | Grade | How it is modified | Original 17M-line proof (Rubinstein census) |
|---|---|---|---|---|
| Chebotarev density | textbook | A | existence form only | same (existence form) |
| Minkowski class-number bound | textbook | B | only a crude log h bound | same |
| Green's degree formula, GL_n(F_q) | textbook | B | an exact bound for squarefree labels | same |
| Harish-Chandra formal degree | textbook | B | holds for all regular parameters; the gap is analytic padding | same |
| Zero-density for quadratic twists (Heath-Brown) | textbook + adaptation | B | ξχ_d need not be real: the large sieve is adapted to a fixed twist | not checked |
| Chowla–Selberg / CM theta | **forced (U)** | B/C? | the period correction must be a **unit at every place**; integral theta identities at all primes | not checked |
| Odd class groups (Mazur–Wiles, Kolyvagin) | **forced (U)** | C? | **one integer bounding all ℓ** at once, including 2 and bad primes, because the product formula sums over ℓ | **also plus parts** (Sha bound, Vandiver territory; listed as apparently new); readable avoids even classes |
| Siegel–Weil, mass formula | **forced (U)** + one new lemma | B/C | tower identity uniform in the ramified character (constant independent of conductor); Freitag-type vanishing | also Ichino's Siegel–Weil beyond convergence |
| Galois reps of unitary forms | **forced (U)** + one new local lemma | B/C | packaging, plus a depth-zero type dictionary (Green labels ↔ tame inertia); weaker than textbook (most Frobenii only) | same weak forms |
| Kisin / crystalline | forced (U) + **new** | B/C? | the quantitative part. Correction from the readable edition: the radius lemma and frame theorem are known, and the new content is cup-orthogonality and few low jumps (see I5). The Frobenius-orbit saving for weights much larger than ℓ is due to Bartlett (2023); only the length bound looks possibly new (`src/Galois/Proof/README.md`, step 9) | Bhatt–Scholze crystalline lattices, no Kisin |
| Greenberg–Wiles / Taylor–Wiles | **cheaper** | B/C | a count of trivialised cocycles replaces dual Selmer and Poitou–Tate; a numerical local-duality inequality is still used, in the Ribet step. In this tree the relation count serves both: `twisting` through `New.RelationSetting.exists_card_cocycles_le`, and `ribet` through `New.RelationSetting.exists_pow_le_card_reductions` (used in `src/Galois/Proof/New/Congruences/FirstOrder/KummerMaps.lean`, the even-class step of Ribet's method); the duality inequality serves only `ribet` [Lean-read, AI-refereed] | **Poitou–Tate, local Tate duality, Wiles' Selmer quotient, Bloch–Kato H¹_f**; readable's replacement is new |
| Rallis inner product / seesaw | **cheaper** | C | avoids Howe duality and L-function evaluation, in the convergent range | same (convergent range) |
| Period unfolding (Bessel periods) | **cheaper** | C | one-step identity with absolute convergence, not refined GGP / Ichino–Ikeda | not checked |
| Elliptic trace comparison | **cheaper** | C | traces on the good-type operators only (readable proves the cuspidal version Galois-free) | not checked |

**So the "digital → analog" pattern is:**
- 5 inputs are textbook;
- 5 are forced strengthenings, each needing uniformity in ℓ, in the conductor, or integrality at every place;
- 4 are cheaper replacements;
- the genuinely new mathematics inside "classical" packages is small: the depth-zero dictionary, the Freitag-type
  vanishing, and the crystalline cup-orthogonality.

**Original vs readable (from Rubinstein's census of the original's hypotheses, 195 rows; our paraphrase):**
- **Eliminated in readable:** 34 rows of arithmetic and birational geometry feeding the original's covolume input
  (Gillet–Soulé, Moriwaki arithmetic volume, Kawamata–Viehweg, Kollár, Demailly L², Hironaka, Faltings–Chai and Lan
  toroidal compactifications, Messing, Zarhin); plus-part class-group bounds; Poitou–Tate and Bloch–Kato.
- **Inputs our table misses** (candidates to check against readable): uniform decay of cusp forms in the form (forced-U
  candidate); special-value denominators; theta under rational points and proportionality of theta integrals; Ichino's
  Siegel–Weil beyond convergence; Andersen–Jantzen lowest alcove (possibly I5's low weights); Linnik, Brauer induction,
  Bernstein–Zelevinsky, Moy–Prasad, Henniart, Labesse, Deligne–Ribet.
  Name-level grep of readable 72fead1 (files mentioning): Ichino 3, Brauer 18, Zelevinsky 4, Moy–Prasad 2, Labesse 7,
  Deligne 13, Jantzen/alcove 2, proportionality 5; **Linnik 0, Henniart 0**. So most are cited in readable too and belong in
  the table; to be classified per theory.

No input was graded D (new deep theory). Per-theory detail (one page each, with sources and the expected bridge) is in our working
notes. Caveat: the Lean bridges check that each interface reproduces the proof's statement, not that it
follows from the cited publication.

## 6. What is new and what is standard (readable edition) [graph, source]

| Bucket | Own lines |
|---|---:|
| 36 key results, of which **23 new** | 103,291 new; 2,234 standard; 650 assembly |
| 14 classical theories | 84,484 (Galois reps of unitary forms alone: 63,016) |

- Tiers follow the readable edition's own literature notes.
- The largest new pieces:
  - the cost of one lift, 18.9k;
  - divisibility with Hecke repair, 14.1k;
  - crystalline cup-orthogonality, 10.3k;
  - the exchange identity, 9.4k;
  - spanning, 8.9k.
- Caveat: most "related work" citations in the core folders were never compared with their sources (docs/upstream/REFERENCES.md).
- Related work: Askianakis (arXiv 2612.00887) compares 58 selected steps of Alpöge's original Lean archive with
  earlier literature, a step-level counterpart, on the original edition, of the per-theory table in §5b
  (`COMMUNITY.md` §3).

## 7. Where the deep machinery enters: one gateway [graph]

- **In the readable edition, the entire deep stack sits behind one lemma, `exists_isRegularFamily`**, Theorem C's ℓ-adic
  congruence bound. The stack is Galois representations, Shimura varieties, étale cohomology, p-adic Hodge theory and
  Euler systems: about 88k Lib lines plus 31k of congruence argument.
- Theorems A and B reach none of the deep milestones.
- With that lemma blocked, the whole main inequality reaches none of them. Theorem A uses class field theory, which is
  classical.
- The compact edition saves lines by routing two further steps (Theorem B's dimension, Theorem C's factorisation)
  through Galois label rigidity. **Shorter, but more dependent.** An exploratory branch of ours (not published) restores readable's
  structure: the dependency audit confirms the single gateway, and one library lemma, the cuspidal trace comparison,
  remains to port: its five geometric-side inputs (orbital unfolding, convergence, elliptic value, Selberg principle,
  reducible vanishing) are stated with `sorry`, each mapped to a readable lemma. The port is parked; readable already
  proves them. [Lean, graph]

## 8. Theorem B works in two regimes [ours, Lean pieces]

- **Relative accuracy** (the 1 + b⁻ᶜ factors) is free: it comes from 2^(−ϱ) and 1/p₀.
- **Exponent accuracy** (comparisons of size b^(±c·k·f)) is where ≈ 50k lines of Spanning go. The constraints
  k ≥ 1000·m⁹, M ≥ b¹⁹ and p₀ ≥ b¹⁰ pay for crude exponent losses.
- Theorem C needs a deficiency of only ≈ 1/(b·x₁²), against the proved 4/b². But the second-moment method gives
  δ ≈ ε and no better, so no machinery can go; only constants and ≈ 100 lines can.
