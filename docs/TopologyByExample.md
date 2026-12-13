# Topology by Example 接口

固定 [DRMacIver/topology-by-example 的 8250eba](https://github.com/DRMacIver/topology-by-example/tree/8250ebac0e4db4ca3422f12315ae3654041d5ff5/lean/TopologyByExample)。上游 [许可说明](https://github.com/DRMacIver/topology-by-example/blob/8250ebac0e4db4ca3422f12315ae3654041d5ff5/LICENSING.md) 将这里使用的 Lean 代码列为 Apache-2.0。Copyright (c) 2026 David R. MacIver。改编文件保留原署名和修改说明，[Apache 2.0 文本](PCF-LICENSE) 随包提供。未复制上游数据库、专著或第三方目录。

## 本地编译的桥接

`import InfinitaryCombinatorics.Bridges.TopologyByExample`。本库用 Lean 4.30.0，上游用 4.37.0-rc1。只移植所需的证明及定义，以 `InfinitaryCombinatorics.TBE` 隔离，根 Lake 依赖不变。下表的上游路径相对于 lean/TopologyByExample。

| 本地文件 | 上游源 | 迁移和新证明 |
|---|---|---|
| [MAD](../InfinitaryCombinatorics/Bridges/TopologyByExample/MAD.lean) | Theorems/AlmostDisjointFamily、MADDiagonal、MADPositive、MADPCollection、MADRestriction、MADSplitting、MADSlicing | 复用本库的有限误差包含，合并计数对角化、正伪交与反复二分。证明 `ad_iff`、`mad_iff`、`MADSlicing.positive_iff`，对外提供 `MADTheory.slicing`。 |
| [Psi](../InfinitaryCombinatorics/Bridges/TopologyByExample/Psi.lean) | Spaces/PsiSpace、Theorems/SplittingNumber | [PsiTopology](../InfinitaryCombinatorics/Bridges/TopologyByExample/PsiTopology.lean) 在已有的点类型上移植拓扑、分离性、紧开邻域和附加点闭集。两种表示互逆，[mad_iff_open_cluster](../Formalizations/Classics/Psi.lean) 用实际拓扑表述伪紧性。分裂数定义相等。 |
| [Guessing](../InfinitaryCombinatorics/Bridges/TopologyByExample/Guessing.lean) | Theorems/CompactHausdorffBatch13WatsonFleissner 第一节 | 将驻集系统改写成固定良序上的谓词。以两值编码得到随目标变化的子集猜测，常驻集系统给出 ◇(S)。另证 ◇* 经小列表推出 ◇(S)。 |
| [Souslin](../InfinitaryCombinatorics/Bridges/TopologyByExample/Souslin.lean) | Axioms/BinarySouslinTree | 去掉环境上的词典序，保留前缀、±1、零填充和逐层延伸。证明同高可比节点相等，从而得到各层可数。把不可比族的可数性转到公共层树上，证明 Suslin 性及与相应 Martin 公理的不相容性。 |

**分片定理**　对每个无限 MAD 族 A，存在 Y ∉ I(A) 以及 A 的可数着色。每个不在 I(A) 中的 S ⊆ Y 都和每一种颜色的无穷多个成员有无穷交。正性等价的证明使用极大性。上游的极大约定允许有限族，本库的 MAD 要求族本身无限，单元素族 {ℕ} 的测试为 `TBE.singleton_maximal`。

## 外部证明与模型范围

上游提供了下列证明。此次核对了声明、证明调用和[固定版本的上游 Lean 检查](https://github.com/DRMacIver/topology-by-example/actions/runs/49105507973/job/151053087133)。它们没有进入本地 4.30 的审计结果。

1. [Condensation](https://github.com/DRMacIver/topology-by-example/blob/8250ebac0e4db4ca3422f12315ae3654041d5ff5/lean/TopologyByExample/Forcing/Constructible/Condensation.lean#L3372) 给出 `satisfies_axL_constructibleClass`，并有构造类的 TransitiveModel 实例。
2. [Axioms](https://github.com/DRMacIver/topology-by-example/blob/8250ebac0e4db4ca3422f12315ae3654041d5ff5/lean/TopologyByExample/Forcing/Constructible/Axioms.lean#L3865) 从 axL 推出 DiamondStarIn，再转到 DiamondIn。[DiamondStat](https://github.com/DRMacIver/topology-by-example/blob/8250ebac0e4db4ca3422f12315ae3654041d5ff5/lean/TopologyByExample/Forcing/Constructible/DiamondStat.lean#L2783) 另给出正则不可数基数上的 Fleissner 驻集系统猜测及其闭句。
3. [SouslinTree](https://github.com/DRMacIver/topology-by-example/blob/8250ebac0e4db4ca3422f12315ae3654041d5ff5/lean/TopologyByExample/Forcing/Internal/SouslinTree.lean) 将模型内部的 DiamondIn 转为二叉树存在性。[BinarySouslinTree](https://github.com/DRMacIver/topology-by-example/blob/8250ebac0e4db4ca3422f12315ae3654041d5ff5/lean/TopologyByExample/Axioms/Independence/BinarySouslinTree.lean) 给出特定一阶句子的正反可数传递模型和它在环境宇宙的对应。该文件作者为 Lucas Wiman。
4. 本库要完成 Suslin 假设独立性的展示，还需在所选对象语言内连通无 Suslin 线、无 Suslin 树和二叉树版本，并把正反模型接到同一句子。单靠环境 Lean 的蕴涵不能传递独立性。TBE 的 ZFSet 传递模型与 [YesMetaZFC 的任意结构](../Jensen/README.md) 也不能直接认同。

## 复核方式

主库执行 `./verify.ps1`。对于单独检出的固定版上游，`./tools/Check-TopologyByExample.ps1 -Root <上游目录> -SourceOnly` 只核对声明位置。去掉该开关会在上游自己的工具链构建两项依赖并实例化构造类结论，打印公理依赖。此次只执行了前者。外部检查不改变本库的依赖。
