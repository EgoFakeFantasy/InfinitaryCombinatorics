# 无穷组合 Lean 基础库

[中文](README.md) | [English](README.en.md)

A Lean 4 and mathlib library for infinitary combinatorics and combinatorial set theory. The main library covers PCF theory and pseudopowers, MAD families, cardinal invariants and Cichoń’s diagram (Cichon), ultrafilters and Katětov–Blass (Katetov–Blass) reductions, partition calculus, stationary sets and trees. Separate subprojects cover countable-support forcing with YesMetaZFC, Suslin’s hypothesis, and Jensen’s constructible hierarchy.

[LICENSE](LICENSE) 中的 Apache-2.0 仅适用于本库原创 Lean 主库源码；现有授权及署名不变，详见 [NOTICE](NOTICE)。

公共库以 Lean 4 和 mathlib 表述无穷组合。只需浅层定理时，可以仅导入 `InfinitaryCombinatorics` 或更小的模块；这不等于只构建浅层目标。当前根 Lake 配置把布尔桥纳入 `lake build InfinitaryCombinatorics`，并声明 YesMetaZFC 为包级依赖。

[布尔值桥](docs/BooleanBridge.md) 将外部完备布尔代数上的随机力迫保持估计接到 YesMetaZFC 的公式语义，并验证对象 ZFC 的逐公理赋顶与推导可靠性。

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
| 树与 morass | [层树](InfinitaryCombinatorics/Principles/Trees.lean)、[简化 morass](InfinitaryCombinatorics/Principles/SimplifiedMorass.lean)、[反链封闭](InfinitaryCombinatorics/Principles/Sealing.lean)、[Martin 公理](InfinitaryCombinatorics/Principles/Martin.lean) | 特殊树、分裂树、morass 转移映射、有限支撑覆盖与 Kurepa 分支、[◇(S) 推出 Suslin 树](InfinitaryCombinatorics/Principles/DiamondSuslin.lean)、逐层可延伸的树在相应 MA 下有分支 |
| 外部接口 | [Topology by Example](docs/TopologyByExample.md)、[Jensen](Jensen/README.md) | MAD 分片、驻集系统、补零二叉树，以及独立工具链上的 ZF ⊢ (◇ω₁)ᴸ、ZF+V=L ⊢ ◇ω₁、ZF ⊢ (□κ → □κ*)ᴸ 和 L 中 κ⁺ 以下的 J 层坍塌截点与 club |
| PCF | [同层 PCF 使用说明](docs/PCF.md)、[英文入门](docs/PCF.en.md)、[模块入口](InfinitaryCombinatorics/PCF.lean) | 一般 progressive 乘积的谱最大元与逐点共尾数、闭生成元、传递生成元、有限覆盖、奇异基数与伪幂、幂集界下的谱插值、任意理想上的局部 PCF、cov–pp 定理（不可数正则 σ）与修正 GCH |

## 问题形式化项目

[Formalizations/](Formalizations/README.md) 专门收录基于本仓库基础工具完成的无穷组合相关问题形式化，按问题分别提供证明入口、来源和验收说明。

`lake build` 同时构建基础库与已收录项目。基础库使用者仍可只导入 `InfinitaryCombinatorics`；应用层的展开陈述由 `CheckFormalizations.lean` 检查，并纳入统一公理审计。

## 使用

Lean `4.36.0`，mathlib `v4.36.0`；精确依赖见 `lean-toolchain` 与 `lake-manifest.json`。

公开仓库：[EgoFakeFantasy/InfinitaryCombinatorics](https://github.com/EgoFakeFantasy/InfinitaryCombinatorics)。克隆后安装 `lean-toolchain` 指定的工具链，再运行 `lake exe cache get` 与 `lake build`。

```lean
import InfinitaryCombinatorics
open InfinitaryCombinatorics
```

也可只导入下表中的具体模块，避免不必要的依赖。在另一个相邻 Lake 项目中，可先在 `lakefile.toml` 加入本地依赖：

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
lake env lean CheckFormalizations.lean
lake env lean Audit.lean
```

运行 `./package.ps1` 可将通过验收且哈希未变化的版本打成源码包；脚本拒绝未审计的新模块，并逐文件核对压缩包内容。

Linux/macOS 可运行 `./verify.sh`，Windows 可在 PowerShell 7 中运行 `./verify.ps1`。两者走同一套验证，均需要 PowerShell 7（`pwsh`），会检查构建、使用示例、主定理陈述、公理依赖、源码缺口和模块覆盖。用已签入的锁文件复现，不必先运行 `lake update` 刷新依赖。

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

主库统一验收检查完整构建、公共接口示例、主定理陈述、全声明公理依赖及源码缺口；允许的公理仅为 `propext`、`Classical.choice`、`Quot.sound`。当前提交的检查结果见对应 CI artifact 或本地新生成的报告，详见 [验收证据](verification/README.md)。Git 中的 4.30 清单只是历史快照。Jensen、Suslin、[可数支撑迭代](Forcing/CountableSupport/README.md) 子项目和外部仓库原生检查各自独立，均不计入主库清单。

定义和定理的适用条件见 [语义审查](docs/SEMANTIC_REVIEW.md)，模块入口见 [工具导航](docs/ROADMAP.md)。[Examples.lean](Examples.lean) 提供实际编译的使用示例；各问题的成果说明见 [Formalizations/](Formalizations/README.md)。
