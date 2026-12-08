# `Galois/Proof`: proving the Galois input

*Library `GaloisProof` (`src/Galois/Proof/`). Declaration names keep the upstream namespaces. Tags: **[std]** standard, with a reference; **[new]** specific to this proof.*

**In short.** Everything else in the proof assumes five facts about Galois representations; this library proves
them. It is the deep part of the proof (Shimura varieties, étale and p-adic Hodge cohomology, Selmer groups,
Ribet's method) and about a third of the code, all of it used for that one purpose. It is the only part
of the proof that uses Galois representations.

## What this library proves

One theorem, `New.galoisInput : GaloisInput` (`Galois/Proof/New/Interface/Galois/Discharge.lean`). Each field is
filled by one library theorem:

| field | theorem | file (under `Galois/Proof/`) |
|---|---|---|
| `attached` (G1) | `New.Selmer.exists_isMainSummand_descentPair` | `New/Congruences/GaloisRepresentations/RowsFromEigensystems.lean` |
| `attached_mainPair` (G2) | `New.Selmer.exists_isMainSummand_mainPair` | `New/Interface/Galois/Discharge.lean` |
| `twisting` | `New.Selmer.exists_mFoldTwist_hasDivisibleSelmerLengthLe` | `New/Congruences/Selmer/TwistingTheorem.lean` |
| `ribet` | `New.Selmer.denominatorLe_clearingBound` | `New/Congruences/FirstOrder/DenominatorBound.lean` |
| `oddClasses` | `New.exists_length_shaOdd_le` | `Lib/Cyclotomic/OddSha.lean` |

This is the whole deep stack of the proof: Galois representations of unitary eigenforms, Shimura varieties, étale
and Hodge cohomology, p-adic comparison and p-adic Hodge theory, Kisin modules, Selmer groups, Ribet's method, and
an Euler system of Gauss sums. It is used for exactly one statement.

**What `Galois/Interface` needs from it.** For each prime ℓ, *one* anticyclotomic twist that at once (a) makes the twisted Selmer
groups of every lift generator short, (b) keeps the L-value ratios small, and (c) works for all `m` powers
`τ, τ², …, τ^m`, because the `m` lifts use them (`twisting`). Then short Selmer groups must bound the denominators of
projections onto lifts (`ribet`). Nothing in the earlier layers can produce such a twist without Galois cohomology.

**The classical boundary.** `New.galoisInput` is `New.GaloisInput.ofClassical New.Classical.proof`. The library
`GaloisDerivation` (`src/Galois/Derivation/Boundary/`) states six classical theorems, in the weak forms the proof
uses, each as a closed `Prop` ("box") with a docstring saying how it is weaker than the textbook theorem:

| box | statement | proved by |
|---|---|---|
| 2a | `GreenbergWilesBound`: the Greenberg–Wiles count, as a lower bound for relations | `New.RelationSetting.exists_card_cocycles_le` |
| 2b | `CrystallineDualityDivisibility`: one divisibility of crystalline local duality | `New.Period.IsPotentiallyCrystalline.relIndex_dvd_of_orthogonal` |
| 3 | `CrystallineCocycleRank`: the Bloch–Kato rank of the crystalline cocycles | `New.Period.crysCocycles.finrank_eq` |
| 4 | `FrameTheorem`: the frame theorem for Kisin modules | `New.Lift.KummerChart.JumpLattice.frame_theorem` |
| 6 | `OddClasses`: odd class groups of abelian CM fields | `New.exists_length_shaOdd_le` |
| 8 | `HigmanOperator`: Higman's criterion at Taylor–Wiles places | `New.Patching.BaseLevel.exists_higman_operator` |

`New.Classical.ClassicalGaloisInput` bundles them; `New.Classical.proof`
(`New/Interface/Galois/Classical.lean`) proves each box by the library theorem it was copied from. The Congruences
code takes each box as an instance `[Fact New.Classical.X]` in place of that theorem, and
`New.GaloisInput.ofClassical` derives `GaloisInput` from the bundle. So the proof-specific code (`New/`) uses these
six classical theorems only through their statements: none of the six library proofs is in the closure of
`ofClassical`. Not yet boxed: the attached representations (box 1), Chebotarev (box 7, from Tau Ceti) and some
classical helpers of `DenominatorBound`.

## Inputs

`Galois/Interface` (the statement `GaloisInput` and its vocabulary), `Strip` (483 import lines), `Twist` (57) and Tau
Ceti (Chebotarev and many algebraic lemmas).

## The argument in ten steps (reading order)

1. **The discharge.** `New/Interface/Galois/Discharge.lean`, then the statement it fills,
   `Galois/Interface/New/Interface/Galois/Statement.lean`.
2. **Galois representations for definite unitary eigenforms (G1, and the core of G2 and `ribet`).** A definite
   eigenform occurs in the cohomology of a unitary PEL Shimura variety (`Lib/Shimura/Transfer`, trace formula).
   The variety is built as a moduli of theta-nulls with a good-reduction integral model (`Lib/Shimura/ThetaModuli`,
   `IntegralModel`). `New.Variety.Model.exists_galois_rep` (`Lib/Shimura/Eigenspace.lean`) puts a Galois
   representation on an eigen-quotient of ℓ-adic cohomology, with Frobenius killed by the Hecke polynomial through
   the congruence relation and crystalline comparison (`Lib/PadicComparison`, `Lib/Cohomology`). Split case, odd
   rank by base change, and pseudocharacters give all ranks: `New.GaloisRep.sphericalCompat_std`
   (`Lib/GaloisRep/Main/AllRanks.lean`). **[std in content: Kottwitz; Harris–Taylor; Chenevier–Harris. The theta-null
   route and the "most Frobenii" weakening are proof-specific.]**
3. **Main summands.** Iwahori labels and local–global compatibility (`Lib/GaloisRep/LocalGlobal`) give
   `exists_isMainSummand_descentPair` (G1). G2 uses the same route for the trivial character of a main pair.
4. **Selmer groups as cocycles.** A Selmer group is a module of cocycles (unramified outside S, crystalline above ℓ,
   vanishing on one inertia element acting by a scalar), so every argument is linear algebra on functions on the
   Galois group (`New/Congruences/Selmer/SelmerData.lean`, `Lib/PadicHodge/BlochKato.lean`). **[std in content; new
   as packaging]**
5. **The count instead of Poitou–Tate.** The Greenberg–Wiles inequality is proved by counting cocycles at split
   primes with power-residue reciprocity (`Lib/ClassField/GreenbergWiles`), not from global duality. Local terms:
   Bloch–Kato dimension above ℓ, tame terms at the level, and a congruence term. **[std: Wiles 1995 Prop. 1.6; NSW
   8.7.9; the route is proof-specific]**
6. **Ties at auxiliary primes.** Chebotarev primes with a "tie" `z(γ_P) = s·z(φ_P)`; the tilting lemma
   (`Selmer/Descent.lean`, `tilting`) and a reciprocity "mirror" step (`Selmer/Mirror.lean`) show that boundedly
   many primes make the tied Selmer group short (`exists_isTiedPrimes_card_le_and_length_le`). **[new; cf.
   Mazur–Rubin 2018, Fakhruddin–Khare–Patrikis 2021]**
7. **From ties to one twist.** A universal character over the auxiliary primes turns every twisted Selmer length
   and every L-value ratio into the valuation of one polynomial (`OneSystem.lean`, `Line.lean`); a choice of
   ℓ-power roots of unity makes them all barely divisible at once (`RootsOfUnity.lean`), for all powers `j ≤ m`
   (`New.Selmer.exists_anticyclotomic_twist`, `GeneralTheorem.lean`). This gives `twisting`
   (`exists_mFoldTwist_hasDivisibleSelmerLengthLe`). **[new; L-value measures std: Katz 1978, Bertolini–Darmon
   1996, Chida–Hsieh 2018]**
8. **Ribet's method to first order.** Pseudo-representations, Amitsur's formula and Cayley–Hamilton give a Ribet
   element (`FirstOrder/RibetMethod.lean`); trace relations produce Ribet's cocycles; a triangle of Taylor–Wiles
   type primes kills the even classes, so only odd classes cost anything (`FirstOrder/AuxiliaryPrimeTie.lean`,
   `TrianglePrimes.lean`). **[std algebra: Bellaïche–Chenevier 2009, Ribet 1976; new form]**
9. **The local loss above ℓ.** Ribet's cocycles need not be crystalline. A Tate-duality bound
   (`relLength_ribetCocycles_le`, `LocalLoss/TateDualBound.lean`) reduces their defect to a *cup exponent*: one
   power `ℓ^e` that kills every crystalline cocycle against the class, multiplied by a Bloch–Kato rank. Two routes
   give `e`, and the crystalline loss `crystallineLoss h b ℓ` (`Galois/Interface`, `LocalLoss/Basic.lean`) decides
   which one a prime uses.
   - **Few low jumps** (large `ℓ`, roughly `ℓ > 2b/h³`): cup-orthogonality with few low Hodge–Tate jumps
     (`New.Lift.hasCupExponent_of_isTameType`, `Lifting/`, on the Kisin-module frame theorem
     `Lib/PadicHodge/Kisin/FrameTheorem.lean`, used through box 4 below) bounds the defect by the number of low directions, not by the rank
     or the total weight.
   - **Cut exponents** (every other `ℓ`): a rank-free exponent, then multiplied by the rank. A large weight `b` at
     a letter costs only about `b/ℓ^{J+1}` when the next `J` letters along its Frobenius orbit carry small weights,
     because each Frobenius step divides the order at that letter by `ℓ` (`killsCokernel_zero_of_jumps_le`,
     `Lib/PadicHodge/Kisin/CokernelKillers.lean`; the two schemes `KummerChart.hasCupExponent_any_pattern` and
     `KummerChart.hasCupExponent_sparse_thick`, `Lifting/CupOrthogonalityBounds.lean`).

   The crystalline loss is the `ℓ`-adic valuation of `(2b)!` times `(∏ k)^{h³}`, with `k` over the integers within
   `5h³` of `b`. The factor `(2b)!` is the charge: the local argument raises the depth of a Hodge–Tate line step
   by step up to about `b`, and a step at height `n` costs `v_ℓ(n)`. The windowed product is a switch, not a charge.
   The few-low-jumps argument needs `ℓ` to divide no integer near the far Hodge–Tate weights, which lie near `b`;
   if `ℓ` divides an integer in the window, the loss is at least `h³`, and `ℓ` goes to the cut route, which needs
   no such condition. The window adds well under one percent to the loss summed over primes, and changes no exponent;
   upstream shrank it from `30h³` to `5h³` after tightening the gap radius in the few-low-jumps argument.

   This crystalline loss is one of the costs quadratic in `m` that set the exponent ½. The Lean charges it with a
   factor `m` at every prime. That `m` counts low directions only on the few-low-jumps primes that need it (about
   `2b/h³ < ℓ ≤ 10b/h`); at the other primes it is a convenient rounding up, and the exponent is not affected.
   *(Our reading of the Lean, with toy arithmetic, refereed by AI agents.)* **[partly new. The Frobenius-orbit
   saving for weights much larger than `ℓ` is the mechanism of B. Bartlett, *Irreducibility of some crystalline
   loci with irregular Hodge–Tate weights* (2023), used here to bound cup exponents, with small rather than zero
   weights after the large one. The length bound that does not grow with the number of far weights we have not
   found in the literature; this rests on a light search only.]**
10. **The denominator bound and odd classes.** `denominatorLe_clearingBound` (`FirstOrder/DenominatorBound.lean`)
    assembles step 8 and step 9 into `ribet`. The odd-class constant comes from Kolyvagin derivative classes for
    the Euler system of Gauss sums and Stickelberger (`Lib/Cyclotomic/`, `exists_length_shaOdd_le`). **[std: Rubin,
    *Euler Systems* Ch. IV; Washington Thm 15.2]**

## How the fields share code

Measured by **declaration code lines** (blank and comment lines dropped, unioned per module) on a declaration
dump of this edition before the classical boundary above was cut (it moved code without deleting any), which gives
`Galois/Proof` **98.0k**.
The 107.3k in "Size" below counts whole files, including imports, `open`s, section headers and
`variable`s.

| field | closure in `Galois/Proof` | exclusive to it |
|---|---:|---:|
| `attached` (G1) | 66.4k | 0.2k |
| `attached_mainPair` (G2) | 61.0k | 0.07k |
| `twisting` | 13.4k | 6.2k |
| `ribet` | **90.9k** | 19.1k |
| `oddClasses` | 3.1k | **0** |
| union | **97.9k** (all of `Galois/Proof` but ≈ 85 lines) | |

**The fields nest.** `ribet`'s closure contains G1, G2 and `oddClasses` almost entirely: its proof needs the Galois
representations of the lifted forms and the odd-class bound. `twisting` covers the rest, and `ribet ∪ twisting` is
all of the library. `oddClasses` adds nothing here, but `Galois/Interface` needs it as a separate field: it supplies the size
bound that makes the odd-class constant inside `clearingBound` negligible (see the `Galois/Interface` README). The shared core behind G1, G2 and `ribet` (unitary Galois representations: Shimura varieties,
cohomology, p-adic comparison) is 56.7k, 58% of the library.

## Lib vs New

| `Galois/Proof/Lib/` area | topic | reference | code lines |
|---|---|---|---:|
| `Shimura` | unitary PEL Shimura varieties, integral models, Eichler–Shimura congruence relation, Galois representations in cohomology | Kottwitz (1992); Harris–Taylor (2001); Wedhorn (2000) | 19,478 |
| `Cohomology` | étale and Hodge cohomology, proper and smooth base change, Künneth, holomorphic Lefschetz | SGA 4; Milne, *Étale Cohomology*; Atiyah–Bott (1968) | 13,548 |
| `GaloisRep` | Galois representations of unitary eigenforms, pseudocharacters, local–global compatibility, base change | Chenevier–Harris (2013); Harris–Taylor | 12,090 |
| `PadicHodge` | period rings, crystalline representations, Kisin modules and their cokernel killers, Bloch–Kato | Fontaine (Astérisque 223); Kisin (2006); Bloch–Kato (1990); Bartlett (2023) | 11,892 |
| `PadicComparison` | crystalline comparison for p-adic étale cohomology | Faltings (1989); Bhatt–Morrow–Scholze (2018) | 7,947 |
| `General` | algebra, geometry and number theory used only here | — | 7,928 |
| `ClassField` | Galois cohomology, local duality, Greenberg–Wiles counts, Grunwald | Neukirch–Schmidt–Wingberg | 6,428 |
| `LocalGL` | Iwahori–Hecke algebra, Shintani, Green characters | Iwahori–Matsumoto (1965); Green (1955) | 3,841 |
| `Cyclotomic` | Gauss sums, Stickelberger, Kolyvagin's Euler system | Washington; Rubin, *Euler Systems* | 2,591 |
| `Adelic`, `Weil`, `DiscreteSeries`, `Analytic` | parts of split files | — | 863 |
| **total `Lib/`** | 244 files | | **86,606** |

| `Galois/Proof/New/` area | what it does | code lines |
|---|---|---:|
| `Congruences/FirstOrder` | Ribet's method to first order, Taylor–Wiles places, the denominator bound | 7,056 |
| `Congruences/Selmer` | the twisting theorem: auxiliary primes, ties, the count, Stickelberger systems | 5,384 |
| `Congruences/Lifting` | crystalline lifting in large weight: cup-orthogonality, few low jumps | 4,222 |
| `Congruences/GaloisRepresentations` | main summands from eigensystems | 2,083 |
| `Congruences/LocalLoss` | crystalline defects above ℓ | 1,580 |
| `Interface`, `OneLift`, `UpperBound` | the discharge and the classical input (72); parts of split files | 383 |
| **total `New/`** | 57 files | **20,708** |

In declaration lines the split is about 70k textbook to 28k proof-specific. `Lib` often proves
*weaker* or more uniform forms than the textbook (representations matching Hecke polynomials for most Frobenii only;
bounds uniform in ℓ and the conductor, because the product formula sees every place).

**Whose is what.** All the mathematics here is the upstream proof (Alpöge with Claude; Sernau's readable edition).
**None of it is ours.** Our edits are `New/Interface/Galois/Discharge.lean`, which only assembles the five theorems; the
classical boundary above (the statements of `Galois/Derivation/Boundary`, `New/Interface/Galois/Classical.lean`
and the threading of the boxes as `[Fact _]` instances); moving the cokernel killers, with `ExponentLattices` and
`HodgeExpansion`, from `New/Congruences/Lifting` to `Lib/PadicHodge/Kisin`; and mechanical changes (file splits,
imports, fixes for Tau Ceti bumps).

## Size

301 modules, 168,237 physical lines, **107,314 code lines**
counted by file (`Lib` 86,606, `New` 20,708; measured on this tree); **98.0k** counted by
declaration (see above). That is about 30% of the edition's code.

## Notes

- **Parts of split files.** 49 modules are parts of upstream modules that were split between layers; each keeps
  the upstream name (eight have new names), and its header points to the part with the overview.

## Open items

- **Adopt Tau Ceti's ShortGRH pieces as they land.** Tau Ceti's ShortGRH roadmaps follow this library's route
  (Shimura varieties, étale and proper base change, unitary Galois representations, p-adic comparison, Kisin
  modules, Selmer groups). At every Tau Ceti pin bump we swap in what has landed. At the bump to 1fb0789b only
  `MonoidHom.IsGeneratorModKer` was swapped (−30 lines); the Stickelberger family (≈ 150–250 lines) needs an
  adapter from our places of `ℚ̄` to Tau Ceti's height-one primes, and class field theory needs adapters to Tau
  Ceti's absolute Galois group and group cohomology. The field closures are re-measured at each bump.
- **The compact edition.** Sernau's grh-compact proves the same facts in 26.6k declaration lines against 98.0k
  here. Most of the gap is density rather than route: readable ports of sample modules came out at about 2.5–3
  times compact's length, so a full port would save little. A few areas where the compact route is genuinely
  shorter (base change, proper base change, duality in p-adic comparison) are candidates for targeted rewrites.
- **Interface slack.** `oddClasses` adds no lines here, but `Galois/Interface` needs its size bound, so it stays a field
  of `GaloisInput`. G2 pays for the rank-r
  core through one edge (`isLabeledAt_avatar` → `sphericalCompat_of_odd`); a direct rank-one proof from class field
  theory would decouple it (an estimated 3–5k lines).
- **`import all`.** Five `import all` lines reach private declarations of earlier libraries, which break easily
  when imports are rewritten.
- **Open mathematics, not a code issue.** Whether this layer can be replaced by a Galois-free argument is open.
  Nothing in this edition claims it.
