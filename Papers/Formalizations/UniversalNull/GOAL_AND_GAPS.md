# 普遍零测集的加性 · 总目标与剩余缺口

**本次停在相对森林的构造、不动代数识别和第一层随机压缩。相对 ZFC 的一致性证明尚未完成。** 中文稿第 5、6、8 节都有已形式化的局部结论，三节均未整体闭合。下文的章节号按[中文稿](Manuscript/separation-zh.pdf)排列，[英文稿](Manuscript/separation-en.pdf)将相关论证分在 §§2、4–9。

## 1. 最终要证明什么

[Goto 的 Question 6.3](https://arxiv.org/abs/2607.12936v4) 询问能否分离两个理想的加性。本项目走严格分离路线。设 $\mathcal N$ 为 Cantor 空间上的 Haar 零测理想。对任意集合 $X\subseteq 2^\omega$，要求

$$
X\in\mathcal{UN}\quad\Longleftrightarrow\quad
\forall \nu\;(\nu\text{ 是无原子 Borel 概率}\ \Longrightarrow\quad
\exists H\text{ Borel}\ (X\subseteq H\land \nu(H)=0)).
$$

这里量化终模型中的**全部**无原子 Borel 概率，零测包络 $H$ 可以依赖于 $\nu$，也不要求 $X$ 是 Borel 集。$\operatorname{add}(\mathcal I)$ 是并集离开理想的子族的最小基数。目标是

$$
\operatorname{Con}(\mathrm{ZFC})\ \Longrightarrow\
\operatorname{Con}\bigl(\mathrm{ZFC}+\operatorname{add}(\mathcal N)
<\operatorname{add}(\mathcal{UN})\bigr).
$$

[`measureSeparation`](MeasureSeparation.lean) 选择了更具体的基数取值，所有等式都在**同一个终模型**里成立。

$$
\begin{aligned}
\operatorname{add}(\mathcal N)&=\aleph_1,\\
\operatorname{add}(\mathcal{UN})=\operatorname{non}(\mathcal N)&=\aleph_2,\\
\operatorname{cov}(\mathcal{UN})=\operatorname{cof}(\mathcal N)=\mathfrak d=\mathfrak c&=\aleph_3.
\end{aligned}
$$

尤其要在这个模型中证明任意 $\aleph_1$ 个普遍零测集的并仍普遍零测，同时给出 $\aleph_1$ 个普通零测集的反例。仅使某一批旧实数重新变成零测集达不到这一目标。

## 2. 从最终定理倒推

对象语言是 YesMetaZFC 的一阶集合论语言，背景理论为 ZFC，采用库中的 `kpair_convention_l`。`Derives` 表示正式推导。相对一致性转移在 Lean 中陈述为两个 `Consistent` 命题之间的蕴涵。下表按结论向前提追溯，省略共同命名空间 `InfinitaryCombinatorics.Formalizations.UniversalNull`。

| 位置 | 现有结论 | 尚需输入 |
| --- | --- | --- |
| [MeasureSeparation](MeasureSeparation.lean) | `measure_consistency` 把图编码版 `separation` 的一致性转为测度量化版 `measureSeparation` 的一致性。 | `Consistent (Values.withSentence separation)` |
| [Ground](Ground.lean) | `Ground.countable_ground` 从 ZFC 的一致性取得可数的 ZFC + GCH 模型。`Ground.relative_over_gch` 可在该起点应用强迫见证。 | 除 `Consistent ZFC` 以外，还需下方的 `build`。 |
| [Forcing](Forcing.lean) | `witness` 是一个闭句，要求存在非空条件偏序，使其强迫整个 `configuration`。`lift_calculation` 允许在同一偏序上转移结论。 | 必须证明见证存在。单独证明从配置到分离的蕴涵不提供见证。 |
| [FinalTests](FinalTests.lean) 和 [Endgame](Endgame.lean) | `final_tests_iff` 与 `witness_of_final_tests` 给出等价测试和同一偏序上的见证转移。`endgame_tests` 给出另一组充分条件。 | 必须在同一扩张同时满足基数窗口、小迹、大集取样、逃逸和支配数下界。 |
| [DiagramWitness](DiagramWitness.lean) | `Preparation.diagram_witness` 从图系统及其装配性质取得 `Witness_d configuration`。 | 仍有 `ready`、`supply` 等实质前提，尤其需要对所有允许的布局给出相容的箭头系统和末段性质。 |

**尚缺的对象层推导**是下面这行的实参。

```lean
build : Derives (ZFC_GCH kpair_convention_l) witness
```

若取得 `build`，给定 `h : Consistent ZFC`，现有最后两步可以写为

```lean
measure_consistency (Ground.relative_over_gch build h)
```

这是依赖关系说明。`build` 仍未构造。`Ground.countable_ground` 不假定地模传递或自然数外部标准。通过可数模型完备性取得该推导时，构造也须覆盖内部有限对象与内部自然数。

## 3. 哪些步骤已经落实

**任意无原子测度。** [BorelLaw](BorelLaw.lean)、[BorelIsomorphism](BorelIsomorphism.lean)、[CoinLaw](CoinLaw.lean) 和 [AllProbabilities](AllProbabilities.lean) 已把测度、余零集上的双向图和公平硬币概率放进对象理论。`Laws.derives_allProbabilities` 给出 `Universal_d` 与 `OuterZero_d` 的等价。后者直接量化模型内每个无原子 Borel 概率。独立的 mathlib 证明见 [Transport](Transport.lean)。这条测度表示不再是主缺口。

**相对森林。** 下表用 $R$ 表示前缀代数，$T$ 表示带投影的标签代数，$Y$ 表示相对森林的完备化，$B$ 表示在 $Y$ 上添加取样随机点后的代数。符号以数学角色为准，Lean 文件内的局部变量名有所不同。

| 已有对象 ZFC 推导 | 前提和实际结论 |
| --- | --- |
| [`Preparation.derives_forestInstallation`](ForestInstallation.lean) | 给定分割数据、前缀与标签代数、投影和截面以及 `Fa` 条件，构造相对二步森林、正规开完备化、前缀嵌入和[取样数据](ForestSampling.lean)。 |
| [`Preparation.derives_forestFixed`](ForestFixed.lean) | 在指定的森林表示和前缀作用下，构造诱导作用，证明 $\operatorname{Fix}(Y)$ 恰为 $R$ 的像，并识别其正部。 |
| [`Preparation.derives_mountedCompression`](MountedCompression.lean) | 对满足 `RandomStage_d` 的第一层全随机扩张推出 `Compresses_d` 与 `CompressedBase_d`。该定理给出压缩性质，结论中没有 $\operatorname{Fix}(B)$ 的等式。 |

## 4. 三个仍未闭合的环节

### 中文 §5 · 全随机输入和不动代数

[FiniteFixed](FiniteFixed.lean) 处理初始森林的有限输入情形。[RandomFast](RandomFast.lean) 与 [ColumnAction](ColumnAction.lean) 处理随机扩张中的作用与列映射。相对情形还需要把这些结论落实到同一批具体代数及其指定嵌入。

1. 取相对积的完备化 $A=Y\times_R T$。需要证明 $\operatorname{Fix}(A)$ 正好是右列的 $T$ 的像。可从 [ProductStage](ProductStage.lean) 和 [TileAction](TileAction.lean) 构造作用，用 [TileSaturation](TileSaturation.lean) 与 [Cylinder](Cylinder.lean) 将不动正规开集沿第二投影降下去，再验证与指定列映射相等。
2. 对 $B$ 还要证明 $\operatorname{Fix}(B)=\nu[T]$，其中 $\nu$ 是实际取样嵌入。必须排除额外不动事件。只证明标签像逐点不动，只给出了一个包含方向。
3. 对每个内部 $n\in\omega$，给 $Y,A,B$ 再加 $n$ 个全随机输入。需要相容的满同构 $j_n:\operatorname{Fix}(B_n)\to\operatorname{Fix}(A_n)$，并验证它在共同的 $\operatorname{Fix}(Y_n)$ 上与两条嵌入相符。在极限处还要覆盖新出现的随机截面。

**已排除的用法。** [LaneTheorem](LaneTheorem.lean) 一类局部坐标测试不能直接充当全空间的不动代数识别。单标签、单输入时，留出未作用的第三条通道，或保留一元编码之后的尾部，都会留下概率 $1/2$ 的额外不动事件。核对完整取样作用时须检查编码穷尽实际随机因子。此反例针对该局部布局。

### 中文 §6 · 两个方向的状态和商

[ReverseState](ReverseState.lean)、[ReverseOverPrefix](ReverseOverPrefix.lean)、[ForwardBook](ForwardBook.lean) 与 [CellQuotients](CellQuotients.lean) 提供反向状态、正向读法以及从相容数据推出商性质的步骤。[DoubleLift](DoubleLift.lean)、[MixedLift](MixedLift.lean)、[SharedRandomTruth](SharedRandomTruth.lean) 和 [SharedForwardTruth](SharedForwardTruth.lean) 给出带前提的提升与真值保持结论。

剩下的是在 §5 的同一组 $Y,A,B$ 上同时实例化这些前提。对每个非空有限表 $D$ 构造一个辅助代数 $W_D$，其列 $e_i:A\to W_D$ 在 $Y$ 上相同并完全生成 $W_D$。选出反向的 $\tau_0$ 和正向的 $\rho_{D,0}$，核实所需的严格正性。随后在每一层验证两种真值读法。

- 反向读法在 $\operatorname{Fix}(A_n)$ 上由 $j_n^{-1}$ 给出。
- 正向读法先按指定的取样随机坐标在单元 $D_i$ 上取条件平均，再由 $e_i\circ j_n$ 读取 $\operatorname{Fix}(B_n)$ 上的真值。

只在分开的模型或各自重新选择的概率名字下证明这两条，无法得到后续箭头所需的相容性。

### 中文 §8 · 插入、复合、极限与末段强迫

[MarkedAssembly](MarkedAssembly.lean)、[SpliceFromBirth](SpliceFromBirth.lean)、[ReadingLimit](ReadingLimit.lean) 与 [DiagramClosure](DiagramClosure.lean) 给出了局部装配、插入和闭包工具。还须把它们用在一套实际的图上。

- 逐一处理指定副本插入、公共积、公共随机输入和对角激活。验证所有完全嵌入、投影、群作用及已选概率名字沿不同路径相容。
- 在极限处验证闭包与真值保持。不能直接假定旧随机完备化的并在新随机完备化中稠密。
- 对准备强迫证明所需链条件、捕获与支撑性质，解除 `diagram_witness` 对布局和箭头的前提。最后给出一个非空偏序强迫全部测试，并用原推导核取得 `build`。

## 5. 复核与续接

建议从 §5 的 $A$ 上的固定部分开始，随后检查 $B$ 的反向包含和两种读法，再处理保存和总见证。判断主目标是否完成时，先检查 `Ground.relative_over_gch` 的第一个参数由谁构造。不能用命题定义、额外公理、附加假设或局部构建成功代替该参数。

在仓库根目录用 PowerShell 7 运行

```powershell
lake build Formalizations.UniversalNull
./verify.ps1
```

[项目入口](../UniversalNull.lean) · [展开陈述检查](../../../CheckFormalizations.lean) · [整库公理审计](../../../Audit.lean) · [模块和手稿对应表](README.md)

## English summary

The target is relative consistency over ZFC of a strict separation of the two additivities in a single extension. Universal nullity quantifies over every atomless Borel probability in that extension. The object theory now proves the representation theorem, constructs the relative forest under its stated input hypotheses, identifies its fixed algebra and establishes compression for the first full random layer.

The missing argument is `build : Derives (ZFC_GCH kpair_convention_l) witness`. It must supply one nonempty forcing satisfying the joint configuration. The remaining work includes identifying the fixed algebras after sampling and further random inputs, realizing both compatible states on the same system, and preserving the chosen embeddings and states through insertions and limits. The final preparation and capture arguments must discharge the hypotheses of `Preparation.diagram_witness`. The manuscript's relative consistency claim remains unverified by Lean.
