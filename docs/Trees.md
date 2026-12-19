# 树 · Trees

Native Lean entry: `import InfinitaryCombinatorics.Trees`. 原生结构只使用 Mathlib 层；对象语言证明保留在独立 Lake 工程。

| 结果 / Result | 入口 / Source |
|---|---|
| 层树、截断、分支 / level trees, restrictions and branches | [Trees.Core](../InfinitaryCombinatorics/Trees/Core.lean) |
| 特殊 Aronszajn 树 / special Aronszajn trees | [Trees.Special](../InfinitaryCombinatorics/Trees/Special.lean), with [square and scale context](SquareCichon.md) |
| 树积、嵌入以及 Kurepa 型 / products, level embeddings and Kurepa variants | [Trees.Structure](../InfinitaryCombinatorics/Trees/Structure.lean) |
| 修剪、Suslin 正规化 / pruning and Suslin normalization | [Pruning](../InfinitaryCombinatorics/Principles/Pruning.lean) |
| 从钻石构造 Suslin 树 / a Suslin tree from diamond | [DiamondSuslin](../InfinitaryCombinatorics/Principles/DiamondSuslin.lean) |
| 对象语言 Suslin 独立性 / object-language Suslin independence | [Subproject and exact theorem statements](../Principles/Suslin/README.md) |

See [combinatorial principles](Principles.md) for the stationary-set and square inputs.
