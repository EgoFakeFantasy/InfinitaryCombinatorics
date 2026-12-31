# Infinitary combinatorics in Lean

[中文](README.md) | [English](README.en.md)

A Lean 4 and mathlib library for infinitary combinatorics and combinatorial set theory. Use the native results on sets, ordinals and cardinals, or follow the YesMetaZFC proofs in the language of membership through forcing extensions and relative consistency.

[Main library](InfinitaryCombinatorics.lean) · [Boolean semantics](docs/BooleanBridge.md) · [Iterations and models](Forcing/CountableSupport/README.md) · [Constructibility](Jensen/README.md) · [Suslin’s hypothesis](Principles/Suslin/README.md) · [Applications](Formalizations/README.md)

## Theorems and proof entry points

| Result | Proofs |
|---|---|
| **Dodd–Jensen covering** | If there is no inner model with a measurable, [weak square □*κ](InfinitaryCombinatorics/InnerModel/Lists/Hulls/SingularWeak.lean) and pp(κ) = κ⁺ hold at every singular κ, and SCH follows. For every χ > ℵ₁ we also obtain [coherent lists](InfinitaryCombinatorics/InnerModel/Lists/Hulls/NativeLists.lean), [W(χ), G(χ) and Pr(χ⁺, ℵ₁)](InfinitaryCombinatorics/InnerModel/Lists/Hulls/NativeSuccessor.lean). See [spectra, initial generators, scales and covers](docs/InnerModel.md). A [single progressive PCF size counterexample](InfinitaryCombinatorics/InnerModel/Spectrum/ReadSize.lean) implies an inner model with a measurable. |
| **Ψ-spaces and finite tables** | Under the same inner-model hypothesis, when the cardinality of an AD family has uncountable cofinality, the thresholds for [star-Menger and star-Hurewicz](InfinitaryCombinatorics/InnerModel/NativeStars.lean) are 𝔡 and 𝔟 respectively. [Tsaban's Theorem 3.2](InfinitaryCombinatorics/InnerModel/Tables/Native.lean) characterizes when cof(Fin(κ)^ω) = 𝔡 · κ for every infinite κ ≤ 𝔠. |
| **𝔭 = 𝔱** | The [native proof](InfinitaryCombinatorics/Invariants/PseudoTower.lean) builds a strictly decreasing tower of length 𝔭 modulo finite sets and combines 𝔱 ≤ 𝔭 with the previous reverse bound. The [object-language proof](Forcing/CountableSupport/TowerEquality.lean) gives `derives_pseudoTower`, including existence and equality of both minima. |
| **Cichoń’s diagram** | The [native comparisons](InfinitaryCombinatorics/Invariants/Cichon.lean) and [ZFC derivation](InfinitaryCombinatorics/Forcing/Boolean/CichonDiagram.lean) include add(ℳ) = min(𝔟, cov(ℳ)) and cof(ℳ) = max(𝔡, non(ℳ)). The model table below gives joint values of all ten characteristics. |
| **Independence of Suslin’s hypothesis** | The [tree proof](Principles/Suslin/Independence.lean) obtains opposite models from the constructible universe and an extension satisfying MA₍ℵ₁₎. The [line–tree equivalence](Principles/Suslin/Equivalence.lean) transfers independence to the line formulation inside the same proof system. |
| **Combinatorics in L** | [Jensen’s square theorem](Jensen/SquareConstructible.lean) gives **ZF ⊢ (∀ infinite κ, □κ)ᴸ** and weak square, including singular κ. The proof constructs the [hierarchy and collapse maps](Jensen/CondenseLevels.lean) internally and passes from [arbitrary model semantics](Jensen/SquareStatement.lean) to object derivations. [Diamond](Jensen/Jensen.lean) gives ZF ⊢ (◇ω₁)ᴸ. |

### Square in L for every infinite cardinal

The [object proof](Jensen/SquareConstructible.lean) constructs the sequence in ZF + V=L and relativizes the entire sentence to L. The [proof guide](Jensen/README.md) traces condensation, parameter selection, coherence and order-type reduction.

The [native interface](InfinitaryCombinatorics/Constructible.lean) computes θ = (κ⁺)ᴸ using the injections in L. The entire graph of the coherent club sequence belongs to L. If θ = κ⁺ this gives the original `JensenSquare κ`. If □κ fails in the ambient universe then κ < θ < κ⁺ and every ambient bijection from θ to κ has a nonconstructible graph. See the [tree, MAD and scale examples](CheckConstructible.lean).

The [successor comparison](Jensen/SquareInheritance.lean) is itself a ZF derivation. The [ordinal version](Jensen/SquareOrdinal.lean) uses the Hartogs number for the length and gives the empty system at finite cardinals.

### Simplified (κ,1)-morasses in L

The [object derivation](Jensen/MorassExistence.lean) proves in **ZF that in L every regular uncountable κ admits a simplified (κ,1)-morass**. One narrow diagram realizes all comparison maps and its terminal level has order type (κ⁺)ᴸ.

The [two-way bridge](InfinitaryCombinatorics/Constructible/MorassInL.lean) preserves a single code in L. If the two successors agree, the [native theorem](InfinitaryCombinatorics/Constructible/MorassDimensions.lean) gives `N.Simplified κ` and a Kurepa tree. Under V=L use [`simplified_morass_of_all`](CheckConstructible.lean) directly.

### A width constraint on simplified (κ,2)-morasses

[Width separation](docs/MorassTwo.md) shows that on a club the lower diagram of a full system is strictly narrower than any simplified gap-one diagram of height κ and terminal width κ⁺. The library includes a native proof and an object-level derivation in ZFC. General gap-two existence in L is still open in this development.

### Cichoń’s maximum

The [mixed finite-support iteration](Forcing/CountableSupport/MixedInputs.lean) accepts eight nondecreasing regular uncountable targets in the order below, allowing ties. The continuum target γ is at least the last target and satisfies γ^ω = γ. Taking γ to be the ground value of 2^ℵ₉, [the construction](Forcing/CountableSupport/MaximumBuild.lean) gives a ccc forcing that simultaneously forces

> ℵ₁ < **add(𝒩)** = ℵ₂ < **cov(𝒩)** = ℵ₃ < **𝔟** = **add(ℳ)** = ℵ₄ < **non(ℳ)** = ℵ₅ < **cov(ℳ)** = ℵ₆ < **𝔡** = **cof(ℳ)** = ℵ₇ < **non(𝒩)** = ℵ₈ < **cof(𝒩)** = ℵ₉ < **𝔠**.

`derives_maximumAleph` proves the existence of the forcing in ZFC without CH, GCH or large cardinals. The [relative consistency theorem](Forcing/CountableSupport/CichonMaximum.lean) `maximumAleph_relative` takes Con(ZFC) to consistency of ZFC with these values.

### Classical forcing models

Each row gives simultaneous values in one extension, using the ω₂ construction over a CH ground. **1 means ℵ₁ and 2 means ℵ₂ = 𝔠**. Both the null ideal 𝒩 and the meager ideal ℳ use the order **add, cov, non, cof**. Follow the forcing names to the constructions, models and consistency proofs.

| Forcing | Support or construction | 𝒩 | ℳ | 𝔟 | 𝔡 |
|---|---|---|---|---|---|
| [Cohen](InfinitaryCombinatorics/Forcing/Boolean/ConcreteCohenDiagram.lean) | Matrix | 1, 1, 2, 2 | 1, 2, 1, 2 | 1 | 2 |
| [Hechler](InfinitaryCombinatorics/Forcing/Boolean/ConcreteStemDiagrams.lean) | Finite | 1, 1, 2, 2 | 2, 2, 2, 2 | 2 | 2 |
| [Eventually different](InfinitaryCombinatorics/Forcing/Boolean/ConcreteStemDiagrams.lean) | Finite | 1, 1, 2, 2 | 1, 2, 2, 2 | 1 | 2 |
| [Anti-localization](InfinitaryCombinatorics/Forcing/Boolean/ConcreteStemDiagrams.lean) | Finite | 1, 1, 2, 2 | 1, 2, 2, 2 | 1 | 2 |
| [Localization](InfinitaryCombinatorics/Forcing/Boolean/ConcreteDiagrams.lean) | Finite | 2, 2, 2, 2 | 2, 2, 2, 2 | 2 | 2 |
| [Miller](InfinitaryCombinatorics/Forcing/Boolean/ConcreteTreeDiagrams.lean) | Countable | 1, 1, 1, 2 | 1, 1, 1, 2 | 1 | 2 |
| [Laver](InfinitaryCombinatorics/Forcing/Boolean/ConcreteTreeDiagrams.lean) | Countable | 1, 1, 1, 2 | 1, 1, 2, 2 | 2 | 2 |
| [Mathias](InfinitaryCombinatorics/Forcing/Boolean/ConcreteNullCovers.lean) | Countable | 1, 1, 2, 2 | 1, 1, 2, 2 | 2 | 2 |
| [Sacks](InfinitaryCombinatorics/Forcing/Boolean/ConcreteDiagrams.lean) | Countable | 1, 1, 1, 1 | 1, 1, 1, 1 | 1 | 1 |
| [Silver](InfinitaryCombinatorics/Forcing/Boolean/ConcreteDiagrams.lean) | Countable | 1, 1, 1, 1 | 1, 1, 1, 1 | 1 | 1 |

For example, Miller and Laver both have non(𝒩) = ℵ₁. Of these two rows only Miller has 𝔟 = non(ℳ) = ℵ₁. The Miller model also satisfies 𝔟 = 𝔰 = 𝔯 = ℵ₁ < 𝔤 = 𝔠. See the [iteration guide](Forcing/CountableSupport/README.md) for 𝔞, 𝔥, 𝔲, 𝔦, 𝔰ω and localization numbers.

Under CH, fix one tight MAD family and its check name in the ground model. [Two iterations using the same name](Forcing/CountableSupport/MadCommonGround.lean) show that the Miller iteration preserves tightness and minimum size, while the Mathias iteration destroys maximality. Both have length ω₂ of the ground model.

### Reusing the forcing proofs

- [Forcing and preservation](docs/InvariantForcing.md) covers relational systems, names, support control, goodness, measure algebras and products. The [Cohen matrix](Forcing/CountableSupport/MatrixOutcome.lean) gives the ground value of κ^ℵ₀ as the continuum for every infinite index cardinal κ, including singular κ.
- [Boolean semantics](docs/BooleanBridge.md) interprets object formulas over an external complete Boolean algebra, assigns top to every ZFC axiom and proves soundness. For κ > ℵ₁ with κ^ℵ₀ = κ, [random and Cohen products](InfinitaryCombinatorics/Forcing/Boolean/OmegaModels.lean) each give ℵ₁ = 𝔰 = 𝔰ω < 𝔯 = 𝔲 = 𝔦 = 𝔠. See also [preservation by a single random forcing](InfinitaryCombinatorics/Forcing/Boolean/RandomComparisons.lean).
- `Derives ZFC φ` proves the closed sentence φ in the object theory. Model existence gives a structure satisfying the target theory. `Consistent T` expresses syntactic consistency. Each theorem specifies its ground model or relative consistency hypothesis.

## Topics

| Subject | Lean entry and proof guide |
|---|---|
| PCF | [English quick start](docs/PCF.en.md) · [Native core](InfinitaryCombinatorics/PCF/Core.lean) · [Spectra, generators, scales and pseudopowers](docs/PCF.md) · [Opt-in Sh:805 research](Papers/Research/Sh805/README.md) |
| MAD | [Subject entry](InfinitaryCombinatorics/MAD.lean) · [Constructions and preservation](docs/MAD.md) · [Finite intersections](InfinitaryCombinatorics/MAD/FinIntersection.lean) |
| Cardinal invariants | [Subject entry](InfinitaryCombinatorics/Invariants.lean) · [Comparisons and 𝔭 = 𝔱](docs/Invariants.md) · [Native Cichoń diagram](InfinitaryCombinatorics/Invariants/Cichon.lean) · [Object-language maximum](Forcing/CountableSupport/CichonMaximum.lean) |
| Filters and ideals | [Subject entry](InfinitaryCombinatorics/Filters.lean) · [Ultrafilters, reductions, sums, products and submeasures](docs/Filters.md) |
| Partition calculus | [Subject entry](InfinitaryCombinatorics/Partitions.lean) · [Arrow notation, Ramsey and Erdős–Rado](docs/Partition.md) |
| Combinatorial principles | [Subject entry](InfinitaryCombinatorics/Principles.lean) · [Stationarity, coherence and guessing](docs/Principles.md) · [Object-language constructible universe](Jensen/README.md) |
| Trees | [Subject entry](InfinitaryCombinatorics/Trees.lean) · [Level trees and Aronszajn, Kurepa and Suslin trees](docs/Trees.md) · [Object-language Suslin independence](Principles/Suslin/README.md) |

See [architecture and compatibility](docs/ARCHITECTURE.md) for dependency boundaries and historical imports. Forcing and Boolean semantics are shared tools; their object-language results are not identified with native theorems.

## Formalizations

[Formalizations/](Formalizations/README.md) lists applications with sources, proofs and verification instructions. `lake build` builds both layers. You can import just `InfinitaryCombinatorics` or an individual module. The root Lake package depends on YesMetaZFC, and `lake build InfinitaryCombinatorics` also builds the Boolean, constructible and inner-model bridges. `CheckFormalizations.lean` checks the expanded application statements, which also enter the common axiom audit.

## Getting started

Clone [EgoFakeFantasy/InfinitaryCombinatorics](https://github.com/EgoFakeFantasy/InfinitaryCombinatorics). Install Lean 4.37.1 as specified in `lean-toolchain`. The manifest pins mathlib v4.37.1 and its dependencies. Keep the lockfile, run `lake exe cache get` to fetch the mathlib build cache, then run `lake build` to compile this library.

```lean
import InfinitaryCombinatorics
open InfinitaryCombinatorics.Invariants

#check pseudoIntersectionNumber_eq_towerNumber
```

Use `import InfinitaryCombinatorics.InnerModel` for the [inner-model and PCF bridge](docs/InnerModel.md). Use `import InfinitaryCombinatorics.Constructible` for square in L. Use `import InfinitaryCombinatorics.Forcing.Boolean` for the Boolean bridge. Import individual modules to limit dependencies. In a neighboring Lake project's `lakefile.toml`, point the path to the directory containing this library's Lake configuration.

```toml
[[require]]
name = "infinitaryCombinatorics"
path = "../infinitary-combinatorics"
```

Run `lake update` there and use the same import. To check this repository locally run

```text
lake build
lake env lean CheckArchitecture.lean
lake env lean CheckCompatibility.lean
lake env lean Examples.lean
lake env lean CheckBoolean.lean
lake env lean CheckConstructible.lean
lake env lean CheckInnerModel.lean
lake env lean CheckFormalizations.lean
lake env lean Audit.lean
```

Run `./verify.sh` on Linux or macOS, or `./verify.ps1` on Windows. Both require PowerShell 7 and Python 3.9+ and check the library, examples, statements, axioms, module coverage, documentation links and an independent R0 replay. The checked-in Lean 4.30 manifest is a historical snapshot. See [verification evidence](verification/README.md) for the tested commit and source hashes. Before packaging with `./package.ps1`, run the root checks and `./Jensen/verify.ps1` on the same sources. Packaging rejects unverified changes and checks every archive entry.

## Verification

PRs select checks by [changed paths](tools/ci_scope.py). Jensen and CountableSupport include the Constructible and Boolean bridge checks respectively, with examples and an axiom audit of the imported code. The separate Suslin check also runs when the shared `Jensen/Jensen.lean` changes. Other native Lean changes still run the full root check. All PRs check sources, pins, import boundaries and documentation links. Dependency changes, workflow changes, uncertain scope, pushes to `main` and manual runs trigger all checks. Scoped checks produce no release report.

The audit permits only `propext`, `Classical.choice` and `Quot.sound` across all declarations. For a specific commit download the `lean-verification` artifact from its [verification run](https://github.com/EgoFakeFantasy/InfinitaryCombinatorics/actions/workflows/lean.yml). It contains the main library manifest, source hashes and logs. Suslin, CountableSupport and Jensen run their own checks in the same workflow. All four projects pin Lean 4.37.1 and [YesMetaZFC 7c3c00a3](https://github.com/lanxinge/YesMetaZFC/tree/7c3c00a3e12d30cc6026a53c7613f764ed708cc8). See the [semantic review](docs/SEMANTIC_REVIEW.md) for hypotheses, the [roadmap](docs/ROADMAP.md) for entry points, [Examples.lean](Examples.lean) for compiled examples and [Formalizations/](Formalizations/README.md) for applications.

The [Apache-2.0 license](LICENSE) covers the project’s original Lean sources in the main library only. Existing terms and attribution are unchanged; see [NOTICE](NOTICE).
