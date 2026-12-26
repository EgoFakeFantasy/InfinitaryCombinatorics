# 导入层次与旧路径 · Import layers and compatibility

## Native subjects · 原生专题

`import InfinitaryCombinatorics` loads the native core, including the seven entries below. Each entry is also independently importable. `Foundations/` provides shared leaves, not an additional mathematical subject.

- [PCF.Core](../InfinitaryCombinatorics/PCF/Core.lean), [MAD](../InfinitaryCombinatorics/MAD.lean), [Invariants](../InfinitaryCombinatorics/Invariants.lean), [Filters](../InfinitaryCombinatorics/Filters.lean), [Partitions](../InfinitaryCombinatorics/Partitions.lean), [Principles](../InfinitaryCombinatorics/Principles.lean), [Trees](../InfinitaryCombinatorics/Trees.lean).
- [Forcing.Base](../InfinitaryCombinatorics/Forcing/Base.lean) contains native shared forcing tools. [Forcing.Boolean](BooleanBridge.md) is deliberately opt-in and can also import object-theory results.

## Object language and papers · 对象语言与论文

三个专题入口分别介绍 [L 中的猜测原则](StrongGuessing.md)、[Shelah 猜测与 ccc 保持](ShelahGuessing.md) 和[简化二阶 morass 的阶段构造](MorassTwo.md)。二阶 morass 在 L 中的完整存在性仍待证明。

The three guides cover [guessing in L](StrongGuessing.md), [Shelah guessing and ccc preservation](ShelahGuessing.md), and [stages of a simplified gap-two morass](MorassTwo.md). The full existence theorem for a gap-two morass in L remains open in this formalization.

[InnerModel](InnerModel.md) is an opt-in consumer of the small-graph universe, PCF and Ψ-spaces. It derives the Dodd–Jensen covering consequences in the object theory and compares them with the native API. [内模型桥](InnerModel.md)按需导入。纯 PCF、MAD 与基数不变量入口均不导入对象理论。

[CountableSupport](../Forcing/CountableSupport/README.md), [Jensen/constructibility](../Jensen/README.md) and [Suslin](../Principles/Suslin/README.md) remain separately pinned Lake packages. In particular, [the native Cichoń diagram](../InfinitaryCombinatorics/Invariants/Cichon.lean), [the object ZFC ccc construction](../Forcing/CountableSupport/MaximumBuild.lean) and [its model and consistency statements](../Forcing/CountableSupport/CichonMaximum.lean) are three different entry points. [Jensen’s square theorem](../Jensen/SquareConstructible.lean) proves in the object language that L satisfies square at every infinite cardinal, including singular cardinals. The opt-in [Constructible bridge](../InfinitaryCombinatorics/Constructible.lean) compares the object result with native square using the successor calculated in L. The native [square tools](../InfinitaryCombinatorics/Principles/Square.lean) do not import the bridge. See the [square and Cichoń navigation](SquareCichon.md) for the respective proof routes.

[Formalizations](../Formalizations/README.md) depends on the native theory.
[Sh:805](../Papers/Research/Sh805/README.md) has a separate physical Lake source root and keeps the established module names. These intermediate results are not imported by the native root. Similarly, the original [R0 snapshot](../Papers/Formalizations/R0/Snapshot/) is archive-only in the live graph. Its proofs are replayed separately from the live native declaration owners.

## Compatibility · 兼容

Old flat imports including `InfinitaryCombinatorics.FinIntersection`, `InfinitaryCombinatorics.Ideal`, `InfinitaryCombinatorics.OrdinalFramework` and `InfinitaryCombinatorics.Principles.Trees` remain forwarding modules. Use their subject entries in new code. Retained historical declaration names such as `R0.FinIntersecting` have a single native owner; an explicit `import R0` still provides the paper. Explicit `import InfinitaryCombinatorics.PCF` remains the older umbrella that also loads Sh:805; prefer `InfinitaryCombinatorics.PCF.Core` for reusable PCF.

The unified verifier checks the real native load, [historical imports](../CheckCompatibility.lean), the source graph, [public cases](../Examples.lean), all live declaration axioms, and the original R0 statements both with the live owners and in the isolated frozen replay. Use the [README](../README.md#统一验收) to find CI evidence for the exact commit.
