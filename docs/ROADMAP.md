# 基础工具导航

按数学对象查找当前已实现的接口和定理。各定理的精确假设以 Lean 陈述为准。

| 工具 | 模块与接口 | 已有定理 |
|---|---|---|
| 交错类型与深度 | `DisjointType` | `depth_spec`、`depth_swap`、`Realizes.disjoint` |
| 良序坐标首次分歧 | `Branch`、`delta`、`DeltaRegressive` | `delta_spec`、`delta_symm`、`delta_triangle` |
| 梯列与序数图 | `Ladder`、`CSequence`、`HajnalMate` | `eventually_above_finite` 与 club 交保持 |
| 对染色与顶点扩张 | `PairColoring` | `triangleFree_extend_iff`、`blocksExtensions_iff` |
| 强染色见证 | `UniformDisjoint`、`Separated`、`Pr1Witness` | `Separated.disjoint`、`pr1Witness_recolor`、`pr1Witness_mono_bound` |
| 有向圈与二色染色 | `Directed` | `noShortCycles_pullback`、`isDicoloring_iff_fibers` |
| AD 族与生成理想 | `ADFamily`、`MAD`、`InIdeal` | `mad_iff_maximal`、`nowhereMAD_not_MAD` 与理想封闭性 |
| 有限交性质 | `FinIntersection`、`Transport` | 子族保持、非 FI 向上保持与双射搬运 |
| 可数不分裂与基数界 | `CountableSplitting`、`Characteristics` | `exists_unsplit_of_countable`、`aleph0_lt_splittingNumber` |
| 可分离性 | `PositiveFinFamily`、`SS`、`AlmostStronglySeparable` | `almostStronglySeparable_implies_SS` |

## 0.2 的入口与迁移

| 需要什么 | 模块 | 入口 |
|---|---|---|
| 模任意理想的 AD、无限迹 | MAD.Modulo | `ADMod.extend`、`maximalMod_iff`、`restrict_maximal` |
| Zorn 扩张与可数补全 | MAD.Extension、MAD.Completion | `exists_mad_extension`、`countable_infinite_mad_extension` |
| 有限修改与分割 | MAD.Partition | `finite_change_mad`、`exists_equiv_almostMatching` |
| MAD 与生成理想 | MAD.Ideal | `mad_iff_tall`、`nowhereMAD_iff_frechet`、`WeaklyTight.mad` |
| 对偶、正集与正规性 | Filters.Duality | `positive_iff_ultra`、`product_ultra`、`pressing_down` |
| 归约 | Filters.Reductions | `Katetov.rudinKeisler_of_ultra`、`Katetov.non_le`、`Katetov.cov_le` |
| 理想不变量 | Invariants.Ideal | `minimum_basis`、`completeBelow_iff_add` |
| 实数上的不变量 | Invariants.Classical、Invariants.PseudoIntersection | `pseudo_bounds`、`bounding_le_dominating`、`almostDisjointness_bounds`、`aleph0_lt_reaping` |
| 划分 | Partitions.Calculus、Partitions.Ramsey、Partitions.Normal | `arrow_iff`、`polarized_of_small_rows`、`pairPartition_aleph0`、`normal_pairPartition` |
| 驻集与猜测 | Principles.Stationary、Principles.Coherence | `Stationary.ns_normal`、`DiamondOn.power_bound`、`Threads.unique`、`BinaryTree.branch_of_cofinal` |
| PCF | PCF.LocalScale、PCF.PointwiseCover、PCF.GeneratorSystem、PCF.TransitiveGenerators | `progressive_fundamental`、`pointwise_cof`、`progressive_enumeration`、`transitive_generators` |
| 奇异基数 | PCF.Singular、PCF.Pseudopower | `singular_spectrum`、`ppAt_bounds`、`pseudopower_of_sch` |

导入路径加前缀 `InfinitaryCombinatorics.`。MAD 通用工具使用子命名空间 `MADTheory`，实数上的不变量使用 `Invariants`，理想的工具和不变量使用 `SetIdeal`，PCF 的新接口使用 `PCF`。原论文的通用声明经 `export` 保留在旧名称下。依赖原 R0 论文主定理的脚本需要显式 `import R0`。老的项目入口 `import Formalizations` 继续可用。

## 上游复用位置

- 序数、序数区间的标准小类型、序数基数：`Mathlib/SetTheory/Ordinal/Basic.lean`。`Ordinal.ToType.mk` 将 `Iio κ` 与 `κ.ToType` 连接；跨 universe 比较基数时应显式用 `Cardinal.lift`，不要把 Lean 的 universe 差异当成数学额外基数。
- 共尾数：`Mathlib/SetTheory/Cardinal/Cofinality/Basic.lean` 与 `.../Ordinal.lean`。
- Club：`Mathlib/SetTheory/Cardinal/Cofinality/Club.lean` 中 `IsClub`、`IsClub.inter`、`IsClub.sInter`。交保持有共尾数条件，应原样保留。
- 共尾数鸽巢：`Mathlib/SetTheory/Cardinal/Pigeonhole.lean` 中 `Cardinal.infinite_pigeonhole`、`infinite_pigeonhole_set`。本库的 `full_size_fiber` 保留原假设。
- 正常图染色：`Mathlib/Combinatorics/SimpleGraph/Coloring/VertexColoring.lean`。其 `chromaticNumber : ℕ∞` 不区分不同无限基数；本库通过颜色类型和基数下界定义 `HasChromaticNumber`。
- 有向图：`Mathlib/Combinatorics/Digraph/Basic.lean`。其 `Digraph` 允许自环，本库明确将自环计作长度一的有向圈。
- 序上的最小值：`Mathlib/Order/WellFounded.lean` 中 `WellFounded.min`。Δ 直接用良基最小元，不枚举有限前缀冒充不可数坐标。

## 扩展约定

基础库新文件放在 `InfinitaryCombinatorics/`，新声明进入同名 namespace，根入口增加相应 import。先写文献陈述及参数解释，再实现小引理。每个存在性假设都要在文档中标清是已证来源还是尚缺输入。优先证明适配/等价定理；不要静默改变已有定义。最终运行 `verify.ps1`，新的私有声明同样会接受公理审计。

具体问题的形式化放入 `Formalizations/<项目名>/`，并在项目文档说明结论、来源与验收方法。

## 0.3 的主要证明链

- [PCF](PCF.md) 的生成元、无跳跃与谱插值按实际大小前提分开使用。
- `Stationary.split_successor` 在后继基数初始序的任意驻集上给出全高个两两不交的驻集，且并恰为原集合。`DiamondMinusOn.diamond` 使用对角 club 同时编码所有列的反例。`DiamondOn.stationary_antichain` 给出幂集大小的驻集族，两两交有界。
- `LevelTree` 的节点是层和标签的有序对。严格祖先关系、每一低层的唯一前驱是结构公理。非空窄层、特殊化、分裂、逐层延伸分别单列。`special_aronszajn`、`special_not_cc` 和 `splitting_suslin` 给出三个常用判据。
- `MorassDiagram` 使用 gap-one 简化 morass 中的映射条件，保留合成、分解、后继分裂、极限共同分解及覆盖。前驱唯一性由归纳证明，未作为前提。`kurepa` 需要顶层为非零极限层、下面各层窄且顶层标签多于树高。参照 [Irrgang 的定义与引理 2.1](https://www.math.uni-bonn.de/ag/logik/members/irrgang/Forcings.pdf#page=5)。
- `cc_of_sealing` 通过延长反链和两个闭包 club 将局部封反链提升为全局链条件。`DiamondOn.suslin` 用 ω₁ 上的 ◇(S) 逐层构造分裂树并证明封闭条件，再调用 `suslin_of_sealing`。`MartinFor X N` 把条件限制在 N 的非空子集，通过向上有向集与 X 个稠密集相交表述。`not_suslin_of_martin` 只需树逐层可延伸。
- 组合原则到外部模型及 Suslin 假设的对应范围见 [TBE 接口](TopologyByExample.md)。

## 0.4 的主要证明链

- [PCF](PCF.md) 的同层实现使用 Exact、Trichotomy、Ultra、Generators、Spectrum、Profile、Transfer 和 NoHoles。例子检查重复标签以及各递归类型所在的 universe。
- [Jensen](../Jensen/README.md) 有单独的对象语言入口。通过 Σ₁ 壳、凝聚、编号和反例对角化得到 ω₁ 上的钻石闭句及其 L 相对化的推导。
- [MorassMaps](../InfinitaryCombinatorics/Principles/MorassMaps.lean) 在各层为初段的前提下证明一致性。沿边的 π 在坐标上方延拓为终点，所有映射结论限制在源初段。`Edge.pi_comp`、`Edge.pi_restrict` 和 `pi_cover` 分别对应复合、限制和极限层覆盖。后者可任意提高源层的下界。
- [SimplifiedMorass](../InfinitaryCombinatorics/Principles/SimplifiedMorass.lean) 的 `Simplified` 在原图上补足高度、首末层、正则不可数、宽度、限制后映射数、恒等映射和分裂点要求。`mixed` 和 `finite_cover` 推出异源有向性和有限支撑的共同覆盖。`Simplified.kurepa` 从简化 (κ,1)-morass 得出 Kurepa 树。定义和结论参照 [Irrgang 第 2 节](https://www.math.uni-bonn.de/ag/logik/members/irrgang/Forcings.pdf#page=4)。[MorassDimensions](../InfinitaryCombinatorics/Constructible/MorassDimensions.lean) 在内外 κ⁺ 一致时从 L 中的图得到 `Simplified` 及其 Kurepa 树。
- [Roitman 应用](../Formalizations/Roitman/README.md) 把支配数、几乎不交数与非 FI MAD 见证连起来。

## 0.5 的主要证明链

- [构造宇宙桥](../InfinitaryCombinatorics/Constructible.lean)双向转换相干序列、序型界、L 内基数与后继参数。[调用示例](../CheckConstructible.lean)把同一对象推导接到树、MAD 与尺度上。
- [平方及尺度](SquareCichon.md) 从带序型界的相干系统构造特殊树、驻集梯列族，并比较同一乘积上的好坏尺度。
- [Cichoń 图](../InfinitaryCombinatorics/Invariants/Cichon.lean) 以 Cantor 空间的两个具体理想给出图中不等式及两条依赖等式。
- [Jensen 子项目](../Jensen/README.md) 在内部模型中构造 κ⁺ 以下的坍塌截点函数、club、抽稀序列和壳间转移图。[SquareConstructible](../Jensen/SquareConstructible.lean) 证明 ZF ⊢ (∀κ 无限基数，□κ)ᴸ 和相应的弱平方。[Width](../Jensen/Width.lean) 从弱平方选取聚点迹有界的单列。[MorassExistence](../Jensen/MorassExistence.lean) 在 ZF 中证明 L 中每个不可数正则 κ 上都存在简化 (κ,1)-morass。[MorassInL](../InfinitaryCombinatorics/Constructible/MorassInL.lean) 保留同一份编码，双向翻译该图。
- [对角控制与尺度构造](SquareCichon.md#从因子构造尺度) 在局部 GCH 下按给定乘积构造尺度，并分别研究平方和双基数反射的后果。
