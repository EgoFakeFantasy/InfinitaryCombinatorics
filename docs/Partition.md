# 基数划分 · Partition calculus

[中文](#中文) | [English](#english) | [Sources](#sources)

## 中文

导入 `InfinitaryCombinatorics`，打开同名命名空间。[用例](../Examples.lean) 覆盖任意 universe 的箭头陈述。

| 接口 | 意义与范围 |
|---|---|
| [Arrow κ μ θ](../InfinitaryCombinatorics/Partitions/Calculus.lean) | κ → (μ)²_θ。参数顺序固定为底集大小、目标大小、颜色数。`PairPartition V K μ` 保留给定底集和色集，要求对称，只检查相异点。 |
| [BracketArrow κ μ θ](../InfinitaryCombinatorics/Partitions/Bracket.lean) | κ → [μ]²_θ。在恰有 μ 个点的子集上至少遗漏一种颜色。否定等价于存在一个 `AllColors` 染色。相异点、[递增对与二元有限集](../InfinitaryCombinatorics/Partitions/BracketPairs.lean)、[Sym2 与二色情形](../InfinitaryCombinatorics/Partitions/BracketExamples.lean) 可互译。 |
| [FiniteArrow V K n μ](../InfinitaryCombinatorics/Partitions/ErdosRado.lean) | 在有限子集上着色，只读大小为 n 的项。`finiteArrow_two_iff` 与对染色互译，颜色类型非空。 |
| [CardinalPartition κ σ ρ targets](../InfinitaryCombinatorics/Partitions/Classical.lean) | σ 可以是无限基数。颜色 a 对应目标 targets a。定义要求 ρ ≠ 0，且 1 ≤ σ ≤ targets a ≤ κ。等目标有限指数情形由 `cardinalPartition_iff_finiteArrow` 连接。 |
| [MixedArrow α β γ k](../InfinitaryCombinatorics/Partitions/Classical.lean) | 第 0 色要求序型 β，其余 k 色只要求基数 γ。通过 `PairColoring.sym2Equiv` 转换无序对，再以 `mixedArrow_one_iff` 转到互补图。 |
| [Asymmetric、Polarized、AllColors](../InfinitaryCombinatorics/Partitions/Calculus.lean) | 分色指定大小、矩形齐性、每个指定大小集合见到所有颜色。最后一项是负方括号关系。 |

### 定理

- [Ramsey 与 Erdős–Rado](../InfinitaryCombinatorics/Partitions/ErdosRado.lean)。`FiniteArrow.ramsey` 允许任意有限元与有限色，含零元。对无限 κ，令 T₀ = κ，Tₙ₊₁ = 2^Tₙ。`FiniteArrow.erdosRado` 给出 Tₙ⁺ → (κ⁺)ⁿ⁺¹_κ。`erdosRado_simultaneous` 给出同一齐性集，适用于任意预先固定的有限元数上界，各元数的颜色可不同。
- [Erdős–Dushnik–Miller](../InfinitaryCombinatorics/Partitions/DushnikMiller.lean)。所有无限 κ 满足 κ → (κ,ℵ₀)²。奇异情形在 [稀疏子集](../InfinitaryCombinatorics/Partitions/Sparse.lean) 中递归选择共尾增长的块。
- [Sierpiński](../InfinitaryCombinatorics/Partitions/Sierpinski.lean) 与 [其他界](../InfinitaryCombinatorics/Partitions/Bounds.lean)。无限 κ 满足 2^κ ↛ (κ⁺)²₂。κ ≠ 0 时 2^κ ↛ (3)²_κ。任何无限基数的方阵都存在没有满大小单色矩形的二染色。
- [Erdős 590](https://www.erdosproblems.com/590)。Specker 的 ω² → (ω²,3)² 与每个有限 n ≥ 3 的 ωⁿ ↛ (ωⁿ,3)² 由 `MixedArrow.specker` 和 `MixedArrow.specker_negative` 给出。
- [Erdős 1219](https://www.erdosproblems.com/1219)。`Arrow.shelah_sum` 要求 nₖ 和 2^ℵₙₖ 均严格递增，且第一项幂集基数严格大于 ℵω。该序列的基数和满足到 ℵω 的二元二色正划分关系。本项沿用上游的 universe 0。
- [Δ 系统及自由集](../InfinitaryCombinatorics/Bridges/PaperLib/FreeSet.lean)。`delta_system` 对有限支撑抽取大小 ℵ₁ 的子族。`PairColoring.avoid` 在正则 κ 上由统一的邻域上界 μ < κ 得到大小 κ 的避色集。

## English

Import `InfinitaryCombinatorics`. The table above links each interface to its defining file. `Arrow κ μ θ` means κ → (μ)²_θ. Use `PairPartition V K μ` to keep the vertex and colour types. Symmetry is required and diagonal values are ignored. `FiniteArrow` reads only the specified finite arity. `CardinalPartition` also supports infinite exponents with explicit admissibility guards and colour-specific targets. In `MixedArrow`, colour zero specifies order type and all other colours specify cardinality. The bridges prove equivalences with finite sets, unordered pairs and complementary graphs.

- Ramsey covers every finite arity. For infinite κ, set T₀ = κ and Tₙ₊₁ = 2^Tₙ. The simultaneous Erdős–Rado theorem finds one κ⁺-sized set for arities at most n+1 starting from Tₙ⁺ vertices. Each arity can use its own palette of size at most κ.
- Erdős–Dushnik–Miller includes singular cardinals. The proofs of sharpness use first differences for 2^κ ↛ (κ⁺)²₂ and separating coordinates for 2^κ ↛ (3)²_κ. The order colouring rules out a full monochromatic square on any infinite cardinal.
- Specker gives the positive relation for ω² against a triangle and the negative relation for each ωⁿ with finite n ≥ 3. Shelah’s theorem for problem 1219 retains both strict growth assumptions and the strict lower bound on the first power. This last result uses universe zero.
- The uncountable delta-system lemma works on indexed finite supports. The regular-cardinal free-set theorem yields colour avoidance for uniformly small neighbourhoods.

[Square brackets](../InfinitaryCombinatorics/Partitions/Bracket.lean) use the same parameter order. A witness to the negation hits all colours on every set of the target size. [Pair inputs](../InfinitaryCombinatorics/Partitions/BracketPairs.lean) include increasing pairs and two-element finite sets. [Applications](../InfinitaryCombinatorics/Partitions/BracketExamples.lean) cover Sym2, the two-colour Sierpiński obstruction and the countable-colour positive relation under CH. Diagonal entries never count.

## Sources

Selected Lean proofs are adapted under [Apache 2.0](PCF-LICENSE). File headers record authorship and modifications. No external Lake target was added.

| Upstream · 固定版本 | Local adaptation · 本库改动 |
|---|---|
| [Cameron Freer, Palomar](https://github.com/cameronfreer/vaught-conjecture-palomar/tree/c69ad137438e2f656dc057db7ec29c30d481f7b4/InfinitaryLogic/Combinatorics) | [Palomar](../InfinitaryCombinatorics/Bridges/Palomar/) selects common lemmas from PairErdosRadoGeneral and the end-homogeneity argument from EndHomogeneousErdosRado. FiniteArityErdosRadoInduction is generalized to universe u with a single successor after the power tower. |
| [Meta Platforms, ATLAS](https://github.com/facebookresearch/atlas-lean/tree/9adadb3a7e944e15c57a2cd7ec6b425f05250466/MathlibExt) · [license](Atlas-LICENSE) | [Atlas](../InfinitaryCombinatorics/Bridges/Atlas/) adapts InfiniteRamsey, PartitionCalculus, PartitionRelation, Cardinal/SimpleGraph, both Erdős 590 proofs and AlephOmegaPartitionSumErdosProblem1219. Local proofs use Lean 4.37.1 cardinal, lexicographic and graph APIs. |
| [The Formal Conjectures Authors](https://github.com/google-deepmind/formal-conjectures/blob/c89aff535104632dcb4d9c0f53f182e8823b98fa/FormalConjecturesForMathlib/SetTheory/Ordinal/PartitionRelation.lean) | [Ordinal](../InfinitaryCombinatorics/Bridges/Atlas/Ordinal.lean) includes the ordinal and mixed targets and the graph equivalence. |
| [Google DeepMind, PaperLib](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/SetTheory/Cardinal) | [FreeSet](../InfinitaryCombinatorics/Bridges/PaperLib/FreeSet.lean) selects the delta-system and free-set parts of PartitionCalculus and uses the local stationarity and cofinality proofs. [Independent](../InfinitaryCombinatorics/Bridges/PaperLib/Independent.lean) selects the definitions and Hausdorff construction from IndependentFamily. |
