# 无穷组合 Lean 基础库

[中文](README.md) | [English](README.en.md)

Lean 4 与 mathlib 上的无穷组合与组合集合论基础库。可以直接使用集合、序数和基数上的定理，也可以通过 YesMetaZFC 读取纯隶属语言中的证明、力迫扩张及相对一致性结论。

[主库](InfinitaryCombinatorics.lean) · [布尔值语义](docs/BooleanBridge.md) · [迭代与模型](Forcing/CountableSupport/README.md) · [构造宇宙](Jensen/README.md) · [Suslin 假设](Principles/Suslin/README.md) · [问题形式化](Formalizations/README.md)

## 主要定理与证明入口

| 结果 | 从哪里读起 |
|---|---|
| **𝔭 = 𝔱** | [原生证明](InfinitaryCombinatorics/Invariants/PseudoTower.lean)从伪交数构造严格递降的塔，证明 𝔱 ≤ 𝔭，再合并已有的反向界。[对象语言证明](Forcing/CountableSupport/TowerEquality.lean)给出 `derives_pseudoTower`，包括两个最小基数的存在和相等。 |
| **Cichoń 图** | [原生比较](InfinitaryCombinatorics/Invariants/Cichon.lean)与[对象 ZFC 推导](InfinitaryCombinatorics/Forcing/Boolean/CichonDiagram.lean)包括 add(ℳ) = min(𝔟, cov(ℳ)) 和 cof(ℳ) = max(𝔡, non(ℳ))。下表按模型列出十个数的联合取值。 |
| **Suslin 假设独立性** | [树版本](Principles/Suslin/Independence.lean)从可构造宇宙与满足 MA₍ℵ₁₎ 的扩张得到两侧模型。[线与树](Principles/Suslin/Equivalence.lean)在对象 ZFC 中证明两种表述等价，并转移独立性。 |
| **L 中的组合原则** | [Jensen 平方定理](Jensen/SquareConstructible.lean)给出 **ZF ⊢ (∀κ 无限基数，□κ)ᴸ** 及弱平方，包含奇异 κ。证明在模型内构造[层级与凝聚映射](Jensen/CondenseLevels.lean)，由[任意模型语义](Jensen/SquareStatement.lean)回到对象推导。[钻石](Jensen/Jensen.lean)给出 ZF ⊢ (◇ω₁)ᴸ。 |

### L 中任意无限基数的平方

[对象证明](Jensen/SquareConstructible.lean)先在 ZF + V=L 中构造平方序列，再把包含全部量词的闭句相对化到 L。[双语证明导航](Jensen/README.md)给出了凝聚、参数选择、相干性和序型压缩的推导顺序。

[主库接口](InfinitaryCombinatorics/Constructible.lean)按 L 自己的单射计算 θ = (κ⁺)ᴸ，并证明整张相干 club 序列图属于 L。若 θ = κ⁺，可直接使用原有的 `JensenSquare κ`。若外界 □κ 失败，则 κ < θ < κ⁺，外界有 θ 到 κ 的双射，但它的图不属于 L。见[树、MAD 与尺度示例](CheckConstructible.lean)。

[后继比较](Jensen/SquareInheritance.lean)本身也有 ZF 对象推导。[任意序数版本](Jensen/SquareOrdinal.lean)取 Hartogs 数为长度，并在有限基数处给出空系统。

### Cichoń 最大分离

[混合有限支撑迭代](Forcing/CountableSupport/MixedInputs.lean)适用于任意八个按下列顺序非递减的不可数正则目标基数，允许相邻取值相同。连续统目标 γ 至少为最后一个目标且满足 γ^ω = γ。取 γ 为地模型的 2^ℵ₉，[具体构造](Forcing/CountableSupport/MaximumBuild.lean)给出一个 ccc 力迫，同时强制

> ℵ₁ < **add(𝒩)** = ℵ₂ < **cov(𝒩)** = ℵ₃ < **𝔟** = **add(ℳ)** = ℵ₄ < **non(ℳ)** = ℵ₅ < **cov(ℳ)** = ℵ₆ < **𝔡** = **cof(ℳ)** = ℵ₇ < **non(𝒩)** = ℵ₈ < **cof(𝒩)** = ℵ₉ < **𝔠**.

`derives_maximumAleph` 在 ZFC 中证明力迫的存在，无需 CH、GCH 或大基数假设。[相对一致性证明](Forcing/CountableSupport/CichonMaximum.lean) `maximumAleph_relative` 由 Con(ZFC) 推出 ZFC 加上这组取值的一致性。

### 经典力迫模型

下表从 CH 地模型出发，取 ω₂ 长度的构造。每行在同一个扩张中成立，**1 表示 ℵ₁，2 表示 ℵ₂ = 𝔠**。𝒩 为零测理想，ℳ 为第一纲理想。两列四元组的次序都是 **add、cov、non、cof**。点击力迫名可查构造、模型与一致性定理。

| 力迫 | 支撑或构造 | 𝒩 | ℳ | 𝔟 | 𝔡 |
|---|---|---|---|---|---|
| [Cohen](InfinitaryCombinatorics/Forcing/Boolean/ConcreteCohenDiagram.lean) | 矩阵 | 1, 1, 2, 2 | 1, 2, 1, 2 | 1 | 2 |
| [Hechler](InfinitaryCombinatorics/Forcing/Boolean/ConcreteStemDiagrams.lean) | 有限 | 1, 1, 2, 2 | 2, 2, 2, 2 | 2 | 2 |
| [Eventually different](InfinitaryCombinatorics/Forcing/Boolean/ConcreteStemDiagrams.lean) | 有限 | 1, 1, 2, 2 | 1, 2, 2, 2 | 1 | 2 |
| [Anti-localization](InfinitaryCombinatorics/Forcing/Boolean/ConcreteStemDiagrams.lean) | 有限 | 1, 1, 2, 2 | 1, 2, 2, 2 | 1 | 2 |
| [Localization](InfinitaryCombinatorics/Forcing/Boolean/ConcreteDiagrams.lean) | 有限 | 2, 2, 2, 2 | 2, 2, 2, 2 | 2 | 2 |
| [Miller](InfinitaryCombinatorics/Forcing/Boolean/ConcreteTreeDiagrams.lean) | 可数 | 1, 1, 1, 2 | 1, 1, 1, 2 | 1 | 2 |
| [Laver](InfinitaryCombinatorics/Forcing/Boolean/ConcreteTreeDiagrams.lean) | 可数 | 1, 1, 1, 2 | 1, 1, 2, 2 | 2 | 2 |
| [Mathias](InfinitaryCombinatorics/Forcing/Boolean/ConcreteNullCovers.lean) | 可数 | 1, 1, 2, 2 | 1, 1, 2, 2 | 2 | 2 |
| [Sacks](InfinitaryCombinatorics/Forcing/Boolean/ConcreteDiagrams.lean) | 可数 | 1, 1, 1, 1 | 1, 1, 1, 1 | 1 | 1 |
| [Silver](InfinitaryCombinatorics/Forcing/Boolean/ConcreteDiagrams.lean) | 可数 | 1, 1, 1, 1 | 1, 1, 1, 1 | 1 | 1 |

例如，Miller 和 Laver 都有 non(𝒩) = ℵ₁，只有前者在这两行中满足 𝔟 = non(ℳ) = ℵ₁。Miller 还满足 𝔟 = 𝔰 = 𝔯 = ℵ₁ < 𝔤 = 𝔠。更多关于 𝔞、𝔥、𝔲、𝔦、𝔰ω 和定位数的取值见[迭代证明导航](Forcing/CountableSupport/README.md)。

### 如何复用力迫证明

- [力迫和保持](docs/InvariantForcing.md)从关系系统和名称出发，涵盖支撑控制、goodness、测度代数及乘积。[Cohen 矩阵](Forcing/CountableSupport/MatrixOutcome.lean)对任意无限指标基数 κ 给出扩张中 𝔠 等于地模型的 κ^ℵ₀，允许 κ 奇异。
- [布尔值桥](docs/BooleanBridge.md)在外部完备布尔代数上解释对象公式，证明 ZFC 的逐公理赋顶和推导可靠性。[随机与 Cohen 乘积](InfinitaryCombinatorics/Forcing/Boolean/OmegaModels.lean)对 κ > ℵ₁、κ^ℵ₀ = κ 分别得到 ℵ₁ = 𝔰 = 𝔰ω < 𝔯 = 𝔲 = 𝔦 = 𝔠。另见[单次随机力迫的保持](InfinitaryCombinatorics/Forcing/Boolean/RandomComparisons.lean)。
- `Derives ZFC φ` 表示对象理论可推导闭句 φ。模型存在定理给出满足目标理论的结构，`Consistent T` 表示 T 的语法一致性。各构造的地模型假设与相对一致性前提见对应定理。

## 分主题查找

| 方向 | 建议从这里读起 | 可以直接使用的结论 |
|---|---|---|
| 滤子与理想 | [对偶](InfinitaryCombinatorics/Filters/Duality.lean)、[归约](InfinitaryCombinatorics/Filters/Reductions.lean) | 理想与 mathlib 滤子互逆，正集的超滤子刻画，局部化、Fubini 积、Katětov 和 Rudin–Keisler 归约 |
| MAD 构造 | [定理与证明导航](docs/MAD.md) | 𝔰 ≤ 𝔞 下的完全可分族、𝔟 = 𝔠 下的 tight 族、van Douwen 族、MAD 谱与 Ψ 空间 |
| MAD 族 | [扩张](InfinitaryCombinatorics/MAD/Extension.lean)、[可数补全](InfinitaryCombinatorics/MAD/Completion.lean)、[生成理想](InfinitaryCombinatorics/MAD/Ideal.lean)、[模理想](InfinitaryCombinatorics/MAD/Modulo.lean) | 极大扩张、细分、有限修改、正交类、生成理想的 tall 性与 MAD 的等价、弱紧性推出极大性 |
| 基数不变量 | [经典不变量](InfinitaryCombinatorics/Invariants/Classical.lean)、[伪交](InfinitaryCombinatorics/Invariants/PseudoIntersection.lean)、[理想不变量](InfinitaryCombinatorics/Invariants/Ideal.lean) | ℵ₁ ≤ 𝔭 ≤ 𝔰 ≤ 𝔰ω ≤ 𝔠，𝔟 ≤ 𝔞，𝔟 ≤ 𝔡，ℵ₁ ≤ 𝔯 ≤ 𝔠，add、cov、non、cof 的极小见证和比较 |
| Cichoń 图 | [图的统一陈述](InfinitaryCombinatorics/Invariants/Cichon.lean)、[证明导航](docs/SquareCichon.md) | Cantor 空间的零测理想和第一纲理想，15 条生成不等式及 add(ℳ)、cof(ℳ) 两条等式 |
| 平方、反射与尺度 | [平方](InfinitaryCombinatorics/Principles/Square.lean)、[树](InfinitaryCombinatorics/Principles/SpecialTree.lean)、[好坏点](InfinitaryCombinatorics/PCF/Reflection.lean) | □κ ⇒ □*κ ⇒ 特殊 κ⁺-Aronszajn 树，平方下的梯列与 MAD，□*κ ⇒ APκ，AP 给出尺度的 club 好点，双基数反射给出指定共尾数的驻集坏点，[局部 GCH 下的尺度构造](docs/SquareCichon.md#从因子构造尺度) |
| 驻集与树 | [可达理想、猜测与树结构](docs/Principles.md) | 正规性、[Shelah 的 club 猜测](InfinitaryCombinatorics/Principles/ClubGuessing.lean)、同时反射、◇ 下的非驻理想饱和度、◇⁺ 与 ◇*、特殊化、树积、Suslin 树正规化、弱 Kurepa 树与 [Suslin 假设独立性](Principles/Suslin/README.md) |
| 滤子与理想 | [归约、运算与超滤子](docs/Filters.md) | Katětov–Blass、Rudin–Blass、最大 Tukey 型、P 点、Q 点、Ramsey 超滤子、Fubini 积、次测度、可和理想和密度零理想 |
| 基数不变量 | [关系系统与经典比较](docs/Invariants.md) | Tukey 归约、塔数、分配数、群式稠密数、定位、最终不同族、独立数、置换族与正则基数推广 |
| 基数划分 | [统一记号与证明导航](docs/Partition.md)、[箭头演算](InfinitaryCombinatorics/Partitions/Calculus.lean) | 有限元 Ramsey 与 Erdős–Rado、Erdős–Dushnik–Miller、Sierpiński、Specker、Shelah 的幂集基数和、Δ 系统、自由集、极化与正规超滤子 |
| 组合原则 | [驻集](InfinitaryCombinatorics/Principles/Stationary.lean)、[相干性](InfinitaryCombinatorics/Principles/Coherence.lean) | 非驻理想、Fodor、[后继基数驻集分拆](InfinitaryCombinatorics/Principles/Splitting.lean)、[◇⁻ 推出 ◇](InfinitaryCombinatorics/Principles/Diamond.lean)、贯穿唯一性 |
| 序数行走 | [最小行走](InfinitaryCombinatorics/Principles/MinimalWalk.lean)、[下迹](InfinitaryCombinatorics/Principles/LowerTrace.lean)、[树上的编码](InfinitaryCombinatorics/Principles/WalkTraces.lean) | 一般 C 序列上的唯一下降路径、上迹与下迹、特殊树构造中的路径编码 |
| 树与 morass | [层树](InfinitaryCombinatorics/Principles/Trees.lean)、[简化 morass](InfinitaryCombinatorics/Principles/SimplifiedMorass.lean)、[反链封闭](InfinitaryCombinatorics/Principles/Sealing.lean)、[Martin 公理](InfinitaryCombinatorics/Principles/Martin.lean) | 特殊树、分裂树、morass 转移映射、有限支撑覆盖与 Kurepa 分支、[◇(S) 推出 Suslin 树](InfinitaryCombinatorics/Principles/DiamondSuslin.lean)、逐层可延伸的树在相应 MA 下有分支 |
| 外部接口 | [Topology by Example](docs/TopologyByExample.md)、[Jensen](Jensen/README.md) | MAD 分片、驻集系统、补零二叉树，以及同一工具链下单独验收的 ZF ⊢ (◇ω₁)ᴸ、ZF+V=L ⊢ ◇ω₁、ZF ⊢ (∀κ 无限基数，□κ ∧ □κ*)ᴸ 和 L 中 κ⁺ 以下的 J 层坍塌截点与 club |
| PCF | [同层 PCF 使用说明](docs/PCF.md)、[模块入口](InfinitaryCombinatorics/PCF.lean) | 一般 progressive 乘积的谱最大元与逐点共尾数、闭生成元、传递生成元、有限覆盖、奇异基数与伪幂、幂集界下的谱插值、任意理想上的局部 PCF、cov–pp 定理（不可数正则 σ）与修正 GCH |

## 问题形式化项目

[Formalizations/](Formalizations/README.md) 专门收录基于本仓库基础工具完成的无穷组合相关问题形式化，按问题分别提供证明入口、来源和验收说明。

`lake build` 同时构建基础库与已收录项目。基础库使用者仍可只导入 `InfinitaryCombinatorics`；应用层的展开陈述由 `CheckFormalizations.lean` 检查，并纳入统一公理审计。

## 使用

Lean `4.36.0`，mathlib `v4.36.0`；精确依赖见 `lean-toolchain` 与 `lake-manifest.json`。

公开仓库：[EgoFakeFantasy/InfinitaryCombinatorics](https://github.com/EgoFakeFantasy/InfinitaryCombinatorics)。克隆后安装 `lean-toolchain` 指定的工具链，再运行 `lake exe cache get` 与 `lake build`。

```lean
import InfinitaryCombinatorics
open InfinitaryCombinatorics.Invariants

#check pseudoIntersectionNumber_eq_towerNumber
```

构造宇宙桥使用 `import InfinitaryCombinatorics.Constructible`。布尔值桥使用 `import InfinitaryCombinatorics.Forcing.Boolean`。也可以只导入具体模块，避免不必要的依赖。在另一个相邻 Lake 项目中，可先在 `lakefile.toml` 加入本地依赖：

```toml
[[require]]
name = "infinitaryCombinatorics"
path = "../infinitary-combinatorics"
```

然后运行 `lake update`，即可使用相同的 import。调整路径时应指向包含本库 `lakefile.toml` 的目录。

已有工具链时，在本目录运行：

```text
lake build
lake env lean Examples.lean
lake env lean CheckBoolean.lean
lake env lean CheckConstructible.lean
lake env lean CheckFormalizations.lean
lake env lean Audit.lean
```

运行 `./package.ps1` 可将通过验收且哈希未变化的版本打成源码包；脚本拒绝未审计的新模块，并逐文件核对压缩包内容。

Windows 的 `./verify.ps1` 会完成构建、使用示例、主定理陈述检查、公理审计、缺口扫描和模块覆盖检查，并在 `verification/` 保存带源文件哈希的报告。新环境保留仓库的依赖锁，先运行 `lake exe cache get`。

## 其他基础模块

| 模块（均在 InfinitaryCombinatorics/） | 可复用内容 |
|---|---|
| AlmostContainment | 模有限包含的传递、交封闭、无限性传递；与最终包含等价 |
| Ideal | 一般 AD 族、生成理想、MAD、nowhere MAD；理想封闭性、MAD 极大性等价、无限 AD 理想适当性 |
| FinIntersection | FI 的子族封闭、非 FI 的向上保持、两个不交无限迹的阻碍准则 |
| Transport | FI 与无限 AD 的双射不变性；跨底集编码复用 |
| CountableSplitting、Characteristics | 可数族的不分裂对角集；ℵ₁ ≤ s ≤ c；任意可数集合族都是 FI |
| PairColoring | 对称无序对染色、单色团、颜色图；拉回；新顶点扩张和覆盖条件的等价 |
| Delta | 任意良序坐标上的首次分歧；存在、唯一、对称、三角不等式；二叉三分支限制 |
| DisjointType | 两个等长递增集的交错类型、补类型、精确最小深度、序嵌入实现 |
| OrdinalFramework | ω 梯列、有限集的统一尾界、C 序列、类型猜测、club/驻集接口、HM/回归不可染色 |
| Directed | 简单有向圈、无短圈、无圈、二色染色；诱导限制保持性和颜色纤维刻画 |
| StrongColoring | 任意序型块的两两不交族、分离矩形、Pr₁ 见证；满射重着色、块界单调性 |
| Partition | 基数版对分割关系、基数色数；无限单色集产生有限团；共尾数鸽巢原理 |
| Separability | 正有限集族、SS、almost strongly separable；容易方向和非 FI 的 MAD 扩张保持 |

## 统一验收

主库统一验收检查完整构建、公共接口示例、主定理陈述、全声明公理依赖及源码缺口；允许的公理仅为 `propext`、`Classical.choice`、`Quot.sound`。请在[对应提交的验证记录](https://github.com/EgoFakeFantasy/InfinitaryCombinatorics/actions/workflows/lean.yml)下载 `lean-verification`，其中包含主库清单、源哈希与日志。Jensen、Suslin 和 CountableSupport 在同一工作流中分别验收。四个工程统一固定 Lean 4.36.0 与 [YesMetaZFC cce4b97](https://github.com/lanxinge/YesMetaZFC/tree/cce4b9748698ad67a1250d1e823a7f2bcf89574d)。

定义和定理的适用条件见 [语义审查](docs/SEMANTIC_REVIEW.md)，模块入口见 [工具导航](docs/ROADMAP.md)。[Examples.lean](Examples.lean) 提供实际编译的使用示例；各问题的成果说明见 [Formalizations/](Formalizations/README.md)。

[LICENSE](LICENSE) 中的 Apache-2.0 仅适用于本库原创 Lean 主库源码；现有授权及署名不变，详见 [NOTICE](NOTICE)。
