# Infinitary combinatorics in Lean

[中文](README.md) | [English](README.en.md)

A Lean 4 and mathlib library for infinitary combinatorics and combinatorial set theory. Use the native results on sets, ordinals and cardinals, or follow the YesMetaZFC proofs in the language of membership through forcing extensions and relative consistency.

[Main library](InfinitaryCombinatorics.lean) · [Boolean semantics](docs/BooleanBridge.md) · [Iterations and models](Forcing/CountableSupport/README.md) · [Constructibility](Jensen/README.md) · [Suslin’s hypothesis](Principles/Suslin/README.md) · [Applications](Formalizations/README.md)

## Theorems and proof entry points

| Result | Proofs |
|---|---|
| **𝔭 = 𝔱** | The [native proof](InfinitaryCombinatorics/Invariants/PseudoTower.lean) builds a strictly decreasing tower of length 𝔭 modulo finite sets and combines 𝔱 ≤ 𝔭 with the previous reverse bound. The [object-language proof](Forcing/CountableSupport/TowerEquality.lean) gives `derives_pseudoTower`, including existence and equality of both minima. |
| **Cichoń’s diagram** | The [native comparisons](InfinitaryCombinatorics/Invariants/Cichon.lean) and [ZFC derivation](InfinitaryCombinatorics/Forcing/Boolean/CichonDiagram.lean) include add(ℳ) = min(𝔟, cov(ℳ)) and cof(ℳ) = max(𝔡, non(ℳ)). The model table below gives joint values of all ten characteristics. |
| **Independence of Suslin’s hypothesis** | The [tree proof](Principles/Suslin/Independence.lean) obtains opposite models from the constructible universe and an extension satisfying MA₍ℵ₁₎. The [line–tree equivalence](Principles/Suslin/Equivalence.lean) transfers independence to the line formulation inside the same proof system. |
| **Combinatorics in L** | [Jensen’s square theorem](Jensen/SquareConstructible.lean) gives **ZF ⊢ (∀ infinite κ, □κ)ᴸ** and weak square, including singular κ. The proof constructs the [hierarchy and collapse maps](Jensen/CondenseLevels.lean) internally and passes from [arbitrary model semantics](Jensen/SquareStatement.lean) to object derivations. [Diamond](Jensen/Jensen.lean) gives ZF ⊢ (◇ω₁)ᴸ. |

### Square in L for every infinite cardinal

The [object proof](Jensen/SquareConstructible.lean) constructs the sequence in ZF + V=L and relativizes the entire sentence to L. The [proof guide](Jensen/README.md) traces condensation, parameter selection, coherence and order-type reduction.

The [native interface](InfinitaryCombinatorics/Constructible.lean) computes θ = (κ⁺)ᴸ using the injections in L. The entire graph of the coherent club sequence belongs to L. If θ = κ⁺ this gives the original `JensenSquare κ`. If □κ fails in the ambient universe then κ < θ < κ⁺ and every ambient bijection from θ to κ has a nonconstructible graph. See the [tree, MAD and scale examples](CheckConstructible.lean).

The [successor comparison](Jensen/SquareInheritance.lean) is itself a ZF derivation. The [ordinal version](Jensen/SquareOrdinal.lean) uses the Hartogs number for the length and gives the empty system at finite cardinals.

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

### Reusing the forcing proofs

- [Forcing and preservation](docs/InvariantForcing.md) covers relational systems, names, support control, goodness, measure algebras and products. The [Cohen matrix](Forcing/CountableSupport/MatrixOutcome.lean) gives the ground value of κ^ℵ₀ as the continuum for every infinite index cardinal κ, including singular κ.
- [Boolean semantics](docs/BooleanBridge.md) interprets object formulas over an external complete Boolean algebra, assigns top to every ZFC axiom and proves soundness. For κ > ℵ₁ with κ^ℵ₀ = κ, [random and Cohen products](InfinitaryCombinatorics/Forcing/Boolean/OmegaModels.lean) each give ℵ₁ = 𝔰 = 𝔰ω < 𝔯 = 𝔲 = 𝔦 = 𝔠. See also [preservation by a single random forcing](InfinitaryCombinatorics/Forcing/Boolean/RandomComparisons.lean).
- `Derives ZFC φ` proves the closed sentence φ in the object theory. Model existence gives a structure satisfying the target theory. `Consistent T` expresses syntactic consistency. Each theorem specifies its ground model or relative consistency hypothesis.

## Topics

| Topic | Guide and results |
|---|---|
| [PCF](docs/PCF.md) | Progressive products, maximum and pointwise cofinalities, closed and transitive generators, pseudopowers, local PCF for arbitrary ideals, cov–pp for uncountable regular σ and revised GCH |
| [MAD families](docs/MAD.md) | Completely separable families under 𝔰 ≤ 𝔞, tight families under 𝔟 = 𝔠, van Douwen families, the MAD spectrum and Ψ spaces |
| [Cardinal characteristics](docs/Invariants.md) | Relational systems, Tukey reductions, towers, distributivity, groupwise density, localization, eventual difference and cofinality bounds |
| [Filters and ideals](docs/Filters.md) | Katětov–Blass and Rudin–Blass reductions, ultrafilters, Fubini products, submeasures, summable ideals and density zero |
| [Partition calculus](docs/Partition.md) | Ramsey and Erdős–Rado in finite arity, Erdős–Dushnik–Miller, Specker, polarized arrows, free sets and strong colorings |
| [Stationary sets and trees](docs/Principles.md) | Club guessing, reflection, diamond variants, Suslin and Kurepa trees, [simplified morasses](InfinitaryCombinatorics/Principles/SimplifiedMorass.lean) and [minimal walks](InfinitaryCombinatorics/Principles/MinimalWalk.lean) with upper and lower traces |
| [Square and scales](docs/SquareCichon.md) | □κ implies □*κ, which yields a special κ⁺-Aronszajn tree and approachability. Applications include ladder systems for MAD families, good points of scales and stationary bad points from two-cardinal reflection. |
| [Topology by Example](docs/TopologyByExample.md) | Bridges for MAD families, stationary systems and binary trees |

## Formalizations

[Formalizations/](Formalizations/README.md) lists applications with sources, proofs and verification instructions. `lake build` builds both layers. Library users can import just `InfinitaryCombinatorics`. `CheckFormalizations.lean` checks the expanded application statements, which also enter the common axiom audit.

## Getting started

Clone [EgoFakeFantasy/InfinitaryCombinatorics](https://github.com/EgoFakeFantasy/InfinitaryCombinatorics). Install Lean 4.36.0 as specified in `lean-toolchain`. The manifest pins mathlib v4.36.0 and its dependencies. Keep the lockfile and run `lake exe cache get` and `lake build`.

```lean
import InfinitaryCombinatorics
open InfinitaryCombinatorics.Invariants

#check pseudoIntersectionNumber_eq_towerNumber
```

Use `import InfinitaryCombinatorics.Constructible` for square in L. Use `import InfinitaryCombinatorics.Forcing.Boolean` for the Boolean bridge. Import individual modules to limit dependencies. In a neighboring Lake project's `lakefile.toml`, point the path to the directory containing this library's Lake configuration.

```toml
[[require]]
name = "infinitaryCombinatorics"
path = "../infinitary-combinatorics"
```

Run `lake update` there and use the same import. To check this repository locally run

```text
lake build
lake env lean Examples.lean
lake env lean CheckBoolean.lean
lake env lean CheckConstructible.lean
lake env lean CheckFormalizations.lean
lake env lean Audit.lean
```

On Windows, `./verify.ps1` checks the build, examples, main statements, axioms, proof gaps and module coverage. Reports in `verification/` include source hashes. `./package.ps1` packages verified sources with unchanged hashes, rejects unaudited modules and checks every archive entry.

## Modules under `InfinitaryCombinatorics/`

| Module | Results |
|---|---|
| AlmostContainment | Transitivity, intersections, preservation of infinitude and equivalence to eventual containment |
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
| Separability | Positive families of finite sets, SS, almost strong separability, elementary implications and preservation of FI failure under MAD extension |

## Verification

The audit permits only `propext`, `Classical.choice` and `Quot.sound` across all declarations. For a specific commit download the `lean-verification` artifact from its [verification run](https://github.com/EgoFakeFantasy/InfinitaryCombinatorics/actions/workflows/lean.yml). It contains the main library manifest, source hashes and logs. Suslin, CountableSupport and Jensen run their own checks in the same workflow. All four projects pin Lean 4.36.0 and [YesMetaZFC cce4b97](https://github.com/lanxinge/YesMetaZFC/tree/cce4b9748698ad67a1250d1e823a7f2bcf89574d). See the [semantic review](docs/SEMANTIC_REVIEW.md) for hypotheses, the [roadmap](docs/ROADMAP.md) for entry points, [Examples.lean](Examples.lean) for compiled examples and [Formalizations/](Formalizations/README.md) for applications.

The [Apache-2.0 license](LICENSE) covers the project’s original Lean sources in the main library only. Existing terms and attribution are unchanged; see [NOTICE](NOTICE).
