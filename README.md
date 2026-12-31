# 无穷组合 Lean 基础库

[中文](README.md) | [English](README.en.md)

Lean 4 与 mathlib 上的无穷组合与组合集合论基础库。可以直接使用集合、序数和基数上的定理，也可以通过 YesMetaZFC 读取纯隶属语言中的证明、力迫扩张及相对一致性结论。

[主库](InfinitaryCombinatorics.lean) · [布尔值语义](docs/BooleanBridge.md) · [迭代与模型](Forcing/CountableSupport/README.md) · [构造宇宙](Jensen/README.md) · [Suslin 假设](Principles/Suslin/README.md) · [问题形式化](Formalizations/README.md)

## 主要定理与证明入口

| 结果 | 从哪里读起 |
|---|---|
| **Dodd–Jensen 覆盖** | 若不存在含可测基数的内模型，则所有奇异 κ 都有[弱平方 □*κ](InfinitaryCombinatorics/InnerModel/Lists/Hulls/SingularWeak.lean) 和 pp(κ) = κ⁺，从而 SCH 成立。对每个 χ > ℵ₁ 还有[相干列表](InfinitaryCombinatorics/InnerModel/Lists/Hulls/NativeLists.lean)、[W(χ)、G(χ) 与 Pr(χ⁺, ℵ₁)](InfinitaryCombinatorics/InnerModel/Lists/Hulls/NativeSuccessor.lean)。[谱、初段生成元、尺度与覆盖数](docs/InnerModel.md)可从对象闭句读回。[一个 progressive 谱大小反例](InfinitaryCombinatorics/InnerModel/Spectrum/ReadSize.lean)就推出含可测基数的内模型。 |
| **Ψ 空间与有限表** | 在同一内模型假设下，对大小具有不可数共尾度的 AD 族，[star-Menger 和 star-Hurewicz](InfinitaryCombinatorics/InnerModel/NativeStars.lean) 的阈值分别为 𝔡 和 𝔟。[Tsaban 定理 3.2](InfinitaryCombinatorics/InnerModel/Tables/Native.lean) 判定何时对所有无限 κ ≤ 𝔠 有 cof(Fin(κ)^ω) = 𝔡 · κ。 |
| **𝔭 = 𝔱** | [原生证明](InfinitaryCombinatorics/Invariants/PseudoTower.lean)从伪交数构造严格递降的塔，证明 𝔱 ≤ 𝔭，再合并已有的反向界。[对象语言证明](Forcing/CountableSupport/TowerEquality.lean)给出 `derives_pseudoTower`，包括两个最小基数的存在和相等。 |
| **Cichoń 图** | [原生比较](InfinitaryCombinatorics/Invariants/Cichon.lean)与[对象 ZFC 推导](InfinitaryCombinatorics/Forcing/Boolean/CichonDiagram.lean)包括 add(ℳ) = min(𝔟, cov(ℳ)) 和 cof(ℳ) = max(𝔡, non(ℳ))。下表按模型列出十个数的联合取值。 |
| **Suslin 假设独立性** | [树版本](Principles/Suslin/Independence.lean)从可构造宇宙与满足 MA₍ℵ₁₎ 的扩张得到两侧模型。[线与树](Principles/Suslin/Equivalence.lean)在对象 ZFC 中证明两种表述等价，并转移独立性。 |
| **L 中的组合原则** | [Jensen 平方定理](Jensen/SquareConstructible.lean)给出 **ZF ⊢ (∀κ 无限基数，□κ)ᴸ** 及弱平方，包含奇异 κ。证明在模型内构造[层级与凝聚映射](Jensen/CondenseLevels.lean)，由[任意模型语义](Jensen/SquareStatement.lean)回到对象推导。[钻石](Jensen/Jensen.lean)给出 ZF ⊢ (◇ω₁)ᴸ。 |

### L 中任意无限基数的平方

[对象证明](Jensen/SquareConstructible.lean)先在 ZF + V=L 中构造平方序列，再把包含全部量词的闭句相对化到 L。[双语证明导航](Jensen/README.md)给出了凝聚、参数选择、相干性和序型压缩的推导顺序。

[主库接口](InfinitaryCombinatorics/Constructible.lean)按 L 自己的单射计算 θ = (κ⁺)ᴸ，并证明整张相干 club 序列图属于 L。若 θ = κ⁺，可直接使用原有的 `JensenSquare κ`。若外界 □κ 失败，则 κ < θ < κ⁺，外界有 θ 到 κ 的双射，但它的图不属于 L。见[树、MAD 与尺度示例](CheckConstructible.lean)。

[后继比较](Jensen/SquareInheritance.lean)本身也有 ZF 对象推导。[任意序数版本](Jensen/SquareOrdinal.lean)取 Hartogs 数为长度，并在有限基数处给出空系统。

### L 中的简化 (κ,1)-morass

[对象推导](Jensen/MorassExistence.lean)证明 **ZF ⊢ “L 中每个不可数正则基数 κ 上都存在简化 (κ,1)-morass”**。构造把全部比较映射放进同一张窄图，顶层序型为 (κ⁺)ᴸ。

[双向桥接](InfinitaryCombinatorics/Constructible/MorassInL.lean)保留同一份 L 内编码。若内外 κ⁺ 一致，[原生定理](InfinitaryCombinatorics/Constructible/MorassDimensions.lean)给出 `N.Simplified κ` 和一棵 Kurepa 树。在 V=L 下可直接使用 [`simplified_morass_of_all`](CheckConstructible.lean)。

### 简化 (κ,2)-morass 的行宽限制

[行宽分离定理](docs/MorassTwo.md)证明，若一张下图可以承载完整上层，则在一个 club 上，其行宽严格小于任意高为 κ、顶宽 κ⁺ 的简化 gap-one 图的对应行宽。ZFC 对象推导与原生证明都已给出。L 中 gap-two 的一般存在性仍待证明。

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

在满足 CH 的地模中，选定一个 tight MAD 和它的检查名。[同一名字的两套迭代](Forcing/CountableSupport/MadCommonGround.lean)证明 Miller 迭代保持其 tight 性和最小大小，Mathias 迭代使它失去极大性。两套迭代都取地模中的 ω₂ 步。

### 如何复用力迫证明

- [力迫和保持](docs/InvariantForcing.md)从关系系统和名称出发，涵盖支撑控制、goodness、测度代数及乘积。[Cohen 矩阵](Forcing/CountableSupport/MatrixOutcome.lean)对任意无限指标基数 κ 给出扩张中 𝔠 等于地模型的 κ^ℵ₀，允许 κ 奇异。
- [布尔值桥](docs/BooleanBridge.md)在外部完备布尔代数上解释对象公式，证明 ZFC 的逐公理赋顶和推导可靠性。[随机与 Cohen 乘积](InfinitaryCombinatorics/Forcing/Boolean/OmegaModels.lean)对 κ > ℵ₁、κ^ℵ₀ = κ 分别得到 ℵ₁ = 𝔰 = 𝔰ω < 𝔯 = 𝔲 = 𝔦 = 𝔠。另见[单次随机力迫的保持](InfinitaryCombinatorics/Forcing/Boolean/RandomComparisons.lean)。
- `Derives ZFC φ` 表示对象理论可推导闭句 φ。模型存在定理给出满足目标理论的结构，`Consistent T` 表示 T 的语法一致性。各构造的地模型假设与相对一致性前提见对应定理。

## 分主题查找

| 学科 | Lean 入口和证明导航 |
|---|---|
| PCF | [英文入门](docs/PCF.en.md) · [原生核心](InfinitaryCombinatorics/PCF/Core.lean) · [谱、生成元、尺度与伪幂](docs/PCF.md) · [Sh:805 论文研究](Papers/Research/Sh805/README.md)（按需导入） |
| MAD | [专题入口](InfinitaryCombinatorics/MAD.lean) · [构造与保持](docs/MAD.md) · [有限相交性](InfinitaryCombinatorics/MAD/FinIntersection.lean) |
| 基数不变量 | [专题入口](InfinitaryCombinatorics/Invariants.lean) · [比较与 𝔭 = 𝔱](docs/Invariants.md) · [原生 Cichoń 图](InfinitaryCombinatorics/Invariants/Cichon.lean) · [对象语言最大分离](Forcing/CountableSupport/CichonMaximum.lean) |
| 滤子与理想 | [专题入口](InfinitaryCombinatorics/Filters.lean) · [超滤子、归约、和积及次测度](docs/Filters.md) |
| 基数划分 | [专题入口](InfinitaryCombinatorics/Partitions.lean) · [箭头记号、Ramsey 与 Erdős–Rado](docs/Partition.md) |
| 组合原则 | [专题入口](InfinitaryCombinatorics/Principles.lean) · [驻集、相干性与猜测](docs/Principles.md) · [构造宇宙中的对象语言结果](Jensen/README.md) |
| 树 | [专题入口](InfinitaryCombinatorics/Trees.lean) · [层树、Aronszajn、Kurepa 和 Suslin](docs/Trees.md) · [对象语言 Suslin 独立性](Principles/Suslin/README.md) |

[架构与兼容](docs/ARCHITECTURE.md)说明公共入口、旧导入、辅助平台与论文的依赖方向。力迫与布尔值语义作为跨学科工具单独查阅，不会把对象语言证明混同为原生定理。

## 问题形式化项目

[Formalizations/](Formalizations/README.md) 专门收录基于本仓库基础工具完成的无穷组合相关问题形式化，按问题分别提供证明入口、来源和验收说明。

`lake build` 同时构建基础库与已收录项目。使用时可只导入 `InfinitaryCombinatorics` 或其中的单个模块。根 Lake 包依赖 YesMetaZFC，`lake build InfinitaryCombinatorics` 也构建布尔值桥、构造宇宙桥和内模型桥。应用层的展开陈述由 `CheckFormalizations.lean` 检查，并纳入统一公理审计。

## 使用

Lean `4.37.1`，mathlib `v4.37.1`；精确依赖见 `lean-toolchain` 与 `lake-manifest.json`。

公开仓库：[EgoFakeFantasy/InfinitaryCombinatorics](https://github.com/EgoFakeFantasy/InfinitaryCombinatorics)。克隆后安装 `lean-toolchain` 指定的工具链，保留仓库的依赖锁，运行 `lake exe cache get` 下载 mathlib 构建缓存，再运行 `lake build` 编译本库。

```lean
import InfinitaryCombinatorics
open InfinitaryCombinatorics.Invariants

#check pseudoIntersectionNumber_eq_towerNumber
```

[内模型与 PCF 桥](docs/InnerModel.md)使用 `import InfinitaryCombinatorics.InnerModel`。构造宇宙桥使用 `import InfinitaryCombinatorics.Constructible`。布尔值桥使用 `import InfinitaryCombinatorics.Forcing.Boolean`。也可以只导入具体模块，避免不必要的依赖。在另一个相邻 Lake 项目中，可先在 `lakefile.toml` 加入本地依赖：

```toml
[[require]]
name = "infinitaryCombinatorics"
path = "../infinitary-combinatorics"
```

然后运行 `lake update`，即可使用相同的 import。调整路径时应指向包含本库 `lakefile.toml` 的目录。

已有工具链时，在本目录运行：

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

打包前运行 `./verify.ps1` 和 `./Jensen/verify.ps1`，或使用同一提交的 CI 验收报告。然后运行 `./package.ps1`；脚本要求源码哈希未变，拒绝未审计的新模块，并逐文件核对压缩包。

Linux 和 macOS 可运行 `./verify.sh`，Windows 可运行 `./verify.ps1`。两者都需要 PowerShell 7 和 Python 3.9+，执行同一套示例、陈述、公理、模块覆盖和文档链接检查，并独立重演 R0 快照。Git 中的 4.30 清单是历史快照。详见[如何核对当前提交的验收证据](verification/README.md)。

## 统一验收

PR 按[改动范围](tools/ci_scope.py)选择检查。Jensen 和 CountableSupport 分别带上 Constructible 和 Boolean 桥接示例及导入范围内的公理审计。Suslin 单独检查，改动共享的 `Jensen/Jensen.lean` 时也会运行。其他主库 Lean 改动仍跑完整主库，所有 PR 都检查源码、版本锁、导入边界与文档链接。依赖变更、工作流变更、范围不明、推送到 `main` 和手动运行均触发全量验收。局部检查不生成发布报告。

主库统一验收检查完整构建、公共接口示例、主定理陈述、全声明公理依赖及源码缺口；允许的公理仅为 `propext`、`Classical.choice`、`Quot.sound`。请在[对应提交的验证记录](https://github.com/EgoFakeFantasy/InfinitaryCombinatorics/actions/workflows/lean.yml)下载 `lean-verification`，其中包含主库清单、源哈希与日志。Jensen、Suslin 和 CountableSupport 在同一工作流中分别验收。四个工程统一固定 Lean 4.37.1 与 [YesMetaZFC 7c3c00a3](https://github.com/lanxinge/YesMetaZFC/tree/7c3c00a3e12d30cc6026a53c7613f764ed708cc8)。

定义和定理的适用条件见 [语义审查](docs/SEMANTIC_REVIEW.md)，模块入口见 [工具导航](docs/ROADMAP.md)。[Examples.lean](Examples.lean) 提供实际编译的使用示例；各问题的成果说明见 [Formalizations/](Formalizations/README.md)。

[LICENSE](LICENSE) 中的 Apache-2.0 仅适用于本库原创 Lean 主库源码；现有授权及署名不变，详见 [NOTICE](NOTICE)。
