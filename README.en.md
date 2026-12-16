# Infinitary combinatorics in Lean

[中文](README.md) | [English](README.en.md)

The [Apache-2.0 license](LICENSE) covers the project’s original Lean sources in the main library only. Existing terms and attribution are unchanged; see [NOTICE](NOTICE).

This Lean 4 and mathlib library provides reusable definitions and theorems for almost disjoint families, splitting, colorings, disjoint types and ordinal ladders.

The [square and cardinal characteristics guide](docs/SquareCichon.md) covers approachability and the special Aronszajn tree from weak square, the ladder construction for MAD families, scale points on well orders, very good scales from square and local GCH, and the generating inequalities and two equalities of Cichoń’s diagram. The [Jensen](Jensen/README.md) and [Suslin independence](Principles/Suslin/README.md) subprojects check object-language proofs separately against YesMetaZFC. The [countable-support project](Forcing/CountableSupport/README.md) uses its internal model semantics for proper iterations and reading reals.

The [indexed PCF library](docs/PCF.en.md) proves the maximum and pointwise cofinality theorems for progressive products, provides closed generators for the spectrum and transitive generators on the original coordinates, and develops singular cardinal arithmetic and pseudopowers. It also proves local PCF for arbitrary ideals, the cov–pp theorem for uncountable regular σ, and Shelah’s revised GCH.

The [Boolean bridge](docs/BooleanBridge.md) transfers a random forcing preservation estimate to Project satisfaction, verifies top values for every ZFC axiom and transports derivation soundness.

## Formalizations

[Formalizations/](Formalizations/README.md) lists applications with sources, proofs and verification instructions. `lake build` builds both layers. Library users can import just `InfinitaryCombinatorics` or a smaller module. Import isolation is not build isolation: the root Lake target also builds the Boolean bridge, and the root package declares a YesMetaZFC dependency. `CheckFormalizations.lean` checks the expanded application statements, which also enter the common axiom audit.

## Getting started

Clone [EgoFakeFantasy/InfinitaryCombinatorics](https://github.com/EgoFakeFantasy/InfinitaryCombinatorics). Install Lean 4.36.0 as specified in `lean-toolchain`. The manifest pins mathlib v4.36.0 and its dependencies. Use the checked-in lockfile for reproducibility; run `lake exe cache get` and `lake build`. The cache command retrieves Mathlib build artifacts, not a prebuilt release of this library.

```lean
import InfinitaryCombinatorics
open InfinitaryCombinatorics
```

To limit dependencies, import individual modules below. In a neighboring Lake project's `lakefile.toml`, point the path to the directory containing this library's Lake configuration.

```toml
[[require]]
name = "infinitaryCombinatorics"
path = "../infinitary-combinatorics"
```

Run `lake update` there and use the same import. To check this repository locally run

```text
lake build
lake env lean Examples.lean
lake env lean CheckFormalizations.lean
lake env lean Audit.lean
```

Run `./verify.sh` on Linux/macOS or `./verify.ps1` from PowerShell on Windows. Both require PowerShell 7 and run the same build, examples, statement and axiom checks, source scan and module-coverage audit. `./package.ps1` packages verified sources with unchanged hashes, rejects unaudited modules and checks every archive entry.

## Modules under `InfinitaryCombinatorics/`

| Module | Results |
|---|---|
| AlmostContainment | Transitivity, intersections, preservation of infinitude and equivalence to eventual containment |
| MAD constructions | [Proof guide](docs/MAD.md) for completely separable families under 𝔰 ≤ 𝔞, tight families under 𝔟 = 𝔠, van Douwen families, the MAD spectrum and Ψ spaces |
| Ideal | AD families, generated ideals, MAD and nowhere MAD, ideal closure, equivalent maximality criteria and properness for infinite AD families |
| FinIntersection | FI under subfamilies, upward persistence of failure and an obstruction by disjoint infinite traces |
| Transport | Bijection invariance of FI and infinite AD families across base sets |
| CountableSplitting, Characteristics | Unsplit diagonal sets, ℵ₁ ≤ s ≤ c and FI for countable families |
| PairColoring | Symmetric pair colorings, monochromatic cliques, color graphs, pullbacks and equivalence of vertex extension and covering |
| Delta | First differences on well-ordered coordinates, uniqueness, symmetry, triangle inequality and binary branching constraints |
| DisjointType | Interleaving of equal-length increasing sets, complements, minimum depth and realization by order embeddings |
| OrdinalFramework | ω-ladders, common tail bounds for finite sets, C-sequences, type guessing, clubs, stationary sets and HM/regressive noncolorability |
| Directed | Simple directed cycles, short-cycle exclusion, acyclicity, dichromatic colorings, induced restrictions and color fibers |
| StrongColoring | Disjoint blocks of arbitrary order type, separated rectangles, Pr₁ witnesses, surjective recoloring and monotonicity in block bounds |
| Stationary sets and trees | [Approachability, guessing and tree structure](docs/Principles.md) including [Shelah club guessing](InfinitaryCombinatorics/Principles/ClubGuessing.lean), simultaneous reflection, saturation of NS under diamond, diamond variants, antichain partitions, products, Suslin tree normalization, weak Kurepa trees, the [Suslin tree from diamond](InfinitaryCombinatorics/Principles/DiamondSuslin.lean) and [independence of the Suslin hypothesis](Principles/Suslin/README.md) |
| Filters and ideals | [Reductions, operations and ultrafilters](docs/Filters.md) including Katětov–Blass, Rudin–Blass, maximum Tukey type, P-points, Q-points, Ramsey ultrafilters, Fubini products, submeasures, summable ideals and the density zero ideal |
| Cardinal characteristics | [Relational systems and comparisons](docs/Invariants.md) for Tukey reductions, towers, distributivity, groupwise density, localization, independence, permutations and regular-cardinal extensions |
| Partition | [Notation and proofs](docs/Partition.md) for finite-arity Ramsey and Erdős–Rado, Erdős–Dushnik–Miller, Sierpiński, Specker, Shelah’s cardinal sum, delta systems, free sets and polarized arrows |
| Separability | Positive families of finite sets, SS, almost strong separability, elementary implications and preservation of FI failure under MAD extension |

## Verification

The audit permits only `propext`, `Classical.choice` and `Quot.sound` across all declarations. See [verification evidence](verification/README.md) for the current checkout or a specific CI commit. The checked-in 4.30 manifest is a historical snapshot, not a report for current main. See the [semantic review](docs/SEMANTIC_REVIEW.md) for hypotheses, the [roadmap](docs/ROADMAP.md) for entry points, [Examples.lean](Examples.lean) for compiled examples and [Formalizations/](Formalizations/README.md) for applications.
