# 普遍零测集的加性 · 总目标与剩余缺口

针对 [Goto, Question 6.3](https://arxiv.org/abs/2607.12936v4)，从 [mathlib 证明导读](MATHLIB_SEPARATION.md) 和 [ProjectConclusion](ProjectConclusion.lean) 开始。`project_extension` 在同一个泛型扩张中给出 `CantorMass.Add_d` 和 `MeasureAdd_d` 的见证，普通零测理想的加性严格较小。普遍零测使用这个扩张里的所有无原子 Borel 概率测度。`set_project_top` 证明原有定义写成的一阶闭句在具体集合强迫上取真值一。`project_consistency` 在 Lean 元理论中证明扩充理论一致。[ProjectCalibration](ProjectCalibration.lean) 核对该句的普通两值解释。下文另列一阶 ZFC 内部推导的范围。

**同一终模型中的完整基数配置。** [乘积强迫证明](PRODUCT.md) 不需要地模 CH 或其他基数算术假设。[full_spectrum_extension](SpectrumExtension.lean) 在同一个良基泛型扩张中给出

$$
\operatorname{add}(\mathcal N)=\aleph_1
<\operatorname{add}(\mathcal{UN})=\operatorname{non}(\mathcal N)=\aleph_2
<\operatorname{cov}(\mathcal{UN})=\operatorname{cof}(\mathcal N)=\mathfrak d=\mathfrak c=\aleph_3.
$$

定理同时给出普通零测集并的反例、普遍零测集并的全称结论和稿件的 [性质 (S)](SmallTrace.lean)。[两个模型表示的比较](GenericComparison.lean) 用同一个泛型滤子把名字商与求值所得的传递模型逐点对应。所有集合、族、大小界和无原子 Borel 概率都在这个扩张里解释。

`full_spectrum_consistency` 在 Lean 元理论中证明扩充理论一致。[一阶强迫见证](SpectrumCertificate.lean) 在小图模型及其反映所得的地模中成立。把见证的存在写成 `Derives ZFC spectrumAnchor` 还需覆盖任意可数 ZFC 模型。这里保留下文旧对象语言路线的边界。

**只用第一个强迫坐标时的结果。** [基数计算](SPECTRUM.md)记录较短路线的假设。[HighExtension](HighExtension.lean) 无需地模基数算术假设就得到 $\mathrm{cov}(\mathcal{UN})=\mathfrak c\ge\aleph_3$。地模满足 CH 时，[SecondMinimum](SecondMinimum.lean) 得到普通加性为 $\aleph_1$，普遍加性和普通非零测数都为 $\aleph_2$。再假设地模的 $2^{\aleph_1}=\aleph_2$，[PaperExtension](PaperExtension.lean) 的 `paper_extension` 在同一个良基泛型扩张中证明稿件主定理的全部七个数值。地模算术在 Lean 中是显式参数。下文的一阶对象语言路线还缺 `Derives (ZFC_GCH kpair_convention_l) witness`。

下文的章节号按[中文稿](Manuscript/separation-zh.pdf)排列，[英文稿](Manuscript/separation-en.pdf)将相关论证分在 §§2、4–9。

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

## 2. 对象层路线的前提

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

## 4. 第 5、6、8 节的实现记录

下列记录按模块和开发阶段列出。早期段落中的待办内容只描述该阶段，当前证明范围与逻辑层次见[乘积证明导读](PRODUCT.md)。

### 中文 §5 · 全随机输入和不动代数

**mathlib 路线的进展。** [固定随机坐标](FixedSections.lean) 和[单个移动输入](ForestLaw.lean) 分别处理固定截面和对角作用。后者在紧标签空间的具体森林中已无抽象拼接、搬运或滤过假设。仍需证明实际相对森林及其指定嵌入与这里的语义对应。

[FiniteFixed](FiniteFixed.lean) 处理初始森林的有限输入情形。[RandomFast](RandomFast.lean) 与 [ColumnAction](ColumnAction.lean) 处理随机扩张中的作用与列映射。相对情形还需要把这些结论落实到同一批具体代数及其指定嵌入。

1. 用 `Relative.relative_fixed` 在给定共同底上识别右列后，还须把所得自同构与后续各图的指定自同构逐一对应。
2. 初始取样的反向包含已由 `forest_column` 给出。还要验证恢复前缀后指定的取样像，并在每次操作后证明相应的取样代数结论。
3. 对每个内部 $n\in\omega$，给 $Y,A,B$ 再加 $n$ 个全随机输入。需要相容的满同构 $j_n:\operatorname{Fix}(B_n)\to\operatorname{Fix}(A_n)$，并验证它在共同的 $\operatorname{Fix}(Y_n)$ 上与两条嵌入相符。在极限处还要覆盖新出现的随机截面。

**强迫完备化。** [ForestSuprema](ForestSuprema.lean) 与 [ForestEvents](ForestEvents.lean) 在余稠后几乎处处的序下构造任意上确界及布尔商。[ForestStepForcing](ForestStepForcing.lean) 的 `forcing_fixed` 比较仓库的两套 `Forcing.Completion`。源偏序是有限元组的非空闭开标签，目标条件是有限森林盒及在盒内余稠地有正测度的截面名字。名字由每个有限输入柱对应的森林开集编码。`open_name` 证明每个联合可测事件均有这种表示。取样序嵌入保持任意上确界，像恰为对角搬运的不动部分。[StoneLabels](StoneLabels.lean) 用有限可加概率积分的同一个布尔点空间作 Stone 表示。[PreorderForest](PreorderForest.lean) 与 [ForestProjection](ForestProjection.lean) 对任意非空预序 `P` 和有限 `ι` 直接给出从 `Completion (ι → P)` 出发的完全嵌入、投影和轨道公式。[RelativeFixedProduct](RelativeFixedProduct.lean) 对以不动代数为共同底的相对积证明不动部分就是右列。

**商与读法。** [StrictFiberCharge](StrictFiberCharge.lean) 在旧条件中存活者的完备化上构造严格正概率，要求原概率严格为正恰好刻画存活。[QuotientTruth](QuotientTruth.lean) 证明可数混合的局部支持判据，按每个旧事件分别取稠密细化。[DirectedSqueeze](DirectedSqueeze.lean) 与 [JointReadings](JointReadings.lean) 证明夹逼引理。对任意可测测试盒，若两种单调且满足补公式的读法在稠密子代数上与同一个保持任意上确界的截面嵌入相符，则它们对每个联合事件在余稠集上相等。例外集可以依赖事件和测试盒。还须在实际图上证明这些稠密测试与存活判据。

**初始状态。** [BirthReverse](BirthReverse.lean) 的 `reverse_forest` 在初始森林与取样代数上构造混合反向状态。每个旧事件的正值判据在稠密细化后等于投影的真值。这里没有选择一个同时满足所有判据的普通超滤子。[BirthForward](BirthForward.lean) 的 `forward_hit` 对每张表已选的同一状态族证明任意正森林元素的命中。[TableDecisions](TableDecisions.lean) 的 `Installed.forward_mass` 在稠密细化上验证有限标签测试的正向积分，输入需落在指定紧集内，旧积分的切集需可测。

**公共积与路径。** [CommonProductCharge](CommonProductCharge.lean) 通过有限交延拓旧概率。[BaireReading](BaireReading.lean) 和 [ReadableCharge](ReadableCharge.lean) 为任意逐点延拓给出逐事件的 Borel 代表，保留原来可读的值。[AlignedProduct](AlignedProduct.lean) 的 `aligned_product` 只要求公共代数上逐事件余贫相容。它在投影及矩形相容假设下构造同一族有限可加概率，保留旧值及新因子的真值。[RectangleSqueeze](RectangleSqueeze.lean) 与 [ChargePath](ChargePath.lean) 的 `charge_path` 把固定测试下的矩形公式推广到所有联合事件。仍须在实际图中验证截面嵌入保任意上确界、矩形族稠密且对交封闭、测试总质量正确及矩形公式，并辨认概率的正支撑。

**初始相对积的双向正性。** [BothQuotients](BothQuotients.lean) 的 `Birth.both_quotients` 假设非空预序的完备化带严格正有限可加概率，且各键、各位取值有正概率。在没有额外前缀的初始构造中，它给出同一个具体相对积及两侧的 `StrictName`。[StoneNames](StoneNames.lean) 将旧事件的布尔值等同于 Stone 空间中模贫的 Borel 事件。[StrictName](StrictName.lean) 要求逐点有限可加，逐事件有 Borel 读数且正值的布尔值等于投影。`StrictName.completion` 给出逐点存活条件完备化上的严格正延拓。与投影一致的余贫集可以依赖旧事件，未假定有一个同时适用的地模超滤子。

[TileProjection](TileProjection.lean) 验证实际矩形的两个投影。[RelativeStrict](RelativeStrict.lean) 用 [StrictSquare](StrictSquare.lean) 证明任意旧严格状态名字沿相对积方块保存。[BirthQuotient](BirthQuotient.lean) 单独给出无需旧严格概率的反向构造。另一方向用 [SlotCharge](SlotCharge.lean) 和 [SliceHit](SliceHit.lean) 在每张表上使用同一个超滤极限选出正槽位，再由 [MountedPoints](MountedPoints.lean)、[ForwardColumn](ForwardColumn.lean) 对其余标签作有限次积分。[RegularSupport](RegularSupport.lean) 和 [PairOrbit](PairOrbit.lean) 证明混合后的正支撑等于投影。

**保存与路径。** [NameLimit](NameLimit.lean) 将逐事件相容的名字延拓到有向稠密并的完备化。`strict_name_limit` 需要两侧稠密和投影相容。[CommonPath](CommonPath.lean) 对实际相对积先选出同一个延拓，再对任意测试盒和联合事件使用矩形上的积分等式。[LimitPath](LimitPath.lean) 的 `limit_path_of_name` 对预先选好的极限名字给出相应结论。两条路径定理都要求核实给定嵌入和旧事件的积分等式。

[EventReading](EventReading.lean) 和 [ReadingSupport](ReadingSupport.lean) 把逐条成立的有限可加等式提升为同一族逐点状态，使用可数个阈值识别正支撑。[NameIntegral](NameIntegral.lean) 和 [StateComposition](StateComposition.lean) 证明严格状态可沿完全嵌入合成和限制。

**追加同一个全随机点。** [FullRandomStep](FullRandomStep.lean) 的 `RandomColumn.random_square` 在有限输入空间上给出两个完整随机步之间的完全嵌入、交换、投影相容及保留旧值的严格状态。输入律是每个基本矩形上为正的概率。[RandomEvents](RandomEvents.lean) 使用联合 Borel 事件模先余贫后几乎处处相等。[RandomPreservation](RandomPreservation.lean) 对任意可数生成的概率空间及已给的完备表示证明相应的保存结论。[JointKernel](JointKernel.lean) 调用 mathlib 的 `Kernel.rnDeriv`。[MovingKernel](MovingKernel.lean) 用可数生成族同时识别有限测度，因而能代入随底参数而变的截面。[DerivativeProjection](DerivativeProjection.lean) 对所有联合事件证明投影刻画。

**对角加入随机点。** [RekeyDensity](RekeyDensity.lean) 对非奇异映射写出新状态，证明每个联合事件的积分恒等式与旧状态相容。[RekeyForward](RekeyForward.lean) 和 [TransportedReverse](TransportedReverse.lean) 分别保持正向和反向的可能正性。正向的表在给定非零事件、规定区域及误差后选择，同一张表只用一个状态。

**完备性与多步随机扩张。** [RandomFunctor](RandomFunctor.lean) 在可数生成的概率空间上构造完整随机扩张及换底完全嵌入。[FixedRandomColumn](FixedRandomColumn.lean) 处理群固定新增输入时的不动代数。[CoupledStep](CoupledStep.lean) 通过共用可测代表将事件代数同构搬到完整随机步。[IteratedRandom](IteratedRandom.lean) 与 [FlattenNaturality](FlattenNaturality.lean) 证明两步随机扩张同构于积律的一步扩张，合并与换底对每个联合事件交换。

**任意阶段的两侧商概率。** [GeneralQuotients](GeneralQuotients.lean) 中的 `both_directions` 同时给出同一 `Relative.ProductBA` 的两侧严格状态名字。它假设两列的像分别是不动代数、每个表位置有严格商状态，并使用正反两向的单位置等式和可能正性。[SlotHit](SlotHit.lean) 用同一积分计算给定表的所有位置，证明任一非零联合事件能在某个位置取正。[FamilyOrbit](FamilyOrbit.lean) 把可能正性提升到精确的投影支撑。构造并保持上述前提仍是独立的任务。

**有界名字与四种状态操作。** [MassOperators](MassOperators.lean) 用有限切分控制逼近误差。[BoundedDensity](BoundedDensity.lean) 的 `rn_bounded` 把重排后的积分等式推广到任意有界非负实数名字。[CoupledValues](CoupledValues.lean) 用 mathlib 的 Doob–Dynkin 分解得到另一表示下的可测版本。[RestrictUnique](RestrictUnique.lean) 用固定测试集上的积分确定整个名字。[CompleteRekey](CompleteRekey.lean) 不要求满射，利用限制核的推前密度证明重排保持任意上确界。[InputNaturality](InputNaturality.lean) 处理两侧同时重排。

[StepIdentities](StepIdentities.lean) 在旧恒等式和同一个提升状态下分别证明公共随机点和对角输入的恒等式。[DenseIdentities](DenseIdentities.lean) 把稠密交封闭族上的等式推广到所有联合事件。[ProductState](ProductState.lean) 与 [ProductIdentity](ProductIdentity.lean) 在给定公共基相容性和列交换的前提下构造相对积状态并证明积分恒等式。[LimitIdentity](LimitIdentity.lean) 只使用源不动代数的稠密并来推广恒等式。这里尚未证明涉及额外输入的不动代数满足所需稠密性，也尚未完成全部取样器和插入图。

[ConeCompression](ConeCompression.lean) 在森林开集强迫的实际完备化和它与固定因子的积上证明单区域同步压缩。证明按行预留任意小的目标区域，使源柱集和目标柱集互不相交，继而作有限个交换。[RandomCompression](RandomCompression.lean) 对新随机截面的完整可测代表证明固定与对角两种保存。[CompressionTransfer](CompressionTransfer.lean) 处理给定等变嵌入的相对积与稠密并。[CopiesAvoidance](CopiesAvoidance.lean) 和 [RegionalBound](RegionalBound.lean) 把同一输入的有限次复制归约为单坐标测试。这里的压缩只针对一个区域，多个互不相交区域要逐个处理。

[LocalRefinement](LocalRefinement.lean) 给出简化的局部归纳。旧坐标的群固定新区域，新区域的群与旧群对易。先在旧坐标中取不动的正质量下界，再用单区域压缩。每个复制坐标的阈值测试仍是旧矩形，若它落入待证事件，就在底代数上用归纳假设抽出正的旧细化。[OptionLocalMoves](OptionLocalMoves.lean) 对有限指标集完成归纳，[DiagonalOldDensity](DiagonalOldDensity.lean) 利用几乎处处无碰撞和轨道饱和得到全局不动矩形的稠密性。[ProductFixedInputs](ProductFixedInputs.lean) 在等变和共同底代数条件下构造相对积的完备嵌入，像恰为不动代数。[FixedLimitColumn](FixedLimitColumn.lean) 从压缩与原有向并稠密性推出新增有限输入后不动代数的稠密性。

[FixedPresentation](FixedPresentation.lean) 取正不动元的强迫完备化，给出标准嵌入和轨道投影。[FixedFunctor](FixedFunctor.lean) 证明等变映射诱导的限制保持复合。[ProductReading](ProductReading.lean) 证明相对积的读法由两列唯一确定。[DirectedFixedInputs](DirectedFixedInputs.lean) 在压缩的有向系统上构造旧读法的唯一延拓，并由逐阶段相容的概率名字推出任意联合事件的积分等式。这里仍要求各阶段满足相容性。

[PinMassMeasurable](PinMassMeasurable.lean) 证明有限标签和任意布尔测试的带限制抽样积分可测。

[OpenPresentation](OpenPresentation.lean) 把森林开集强迫的完备化与模第一纲的 Borel 事件同构。[PresentationMass](PresentationMass.lean) 和 [PresentationMaps](PresentationMaps.lean) 搬运条件质量和同时的底空间与输入变换。[InitialSampling](InitialSampling.lean) 在同一森林作用下，将各有限行强迫的完备化完全嵌入相应的随机扩张，像恰好为对角不动代数。[BooleanState](BooleanState.lean) 给出布尔值状态的严格支撑和有界连续名字的积分公式。

[FreeColumns](FreeColumns.lean) 复用仓库的乘积投影，证明两列可用同一个布尔值状态在目标中关联。[FreeInputs](FreeInputs.lean) 给出独立固定因子下的压缩和有限输入不动列。[FreeDynamics](FreeDynamics.lean) 从森林的轨道饱和推出乘积作用的不动代数恰为固定因子。

[RowInjections](RowInjections.lean) 与 [MountedColumns](MountedColumns.lean) 给出所有位置单射的投影和等变完备嵌入，保持恒等与复合。[MountedReadings](MountedReadings.lean) 构造初始读法，由指定位置和额外输入两列唯一确定，并对两组单射同时自然。[PinLaw](PinLaw.lean) 证明指定圆柱的归一化乘积律公式以及与多输入换键合并后的绝对连续性。[RowIdentity](RowIdentity.lean) 将对基本行条件的积分等式提升到任意行完备化事件。

[InitialForward](InitialForward.lean) 对每个安装状态证明初始前向等式，允许任意有限指定位置、有限额外输入、固定圆柱盒和任意行完备化事件。[InitialReverse](InitialReverse.lean) 在同一强迫体系中构造反向状态，证明任意 Borel 限制集的反向等式和正值命中性质。[PositionQuotient](PositionQuotient.lean) 由单射的补位置构造每个位置嵌入的严格正商概率名字。[ForestStrictCharge](ForestStrictCharge.lean) 混合有限宽度和深度网格的状态，得到整个森林及其有限乘积的严格正有限可加概率。这里的标签空间是带严格正概率的完备布尔代数的 Stone 空间。

[SinglePin](SinglePin.lean) 将安装条件下各指定位置的命中概率一推广到所有完备化事件。[InitialBoth](InitialBoth.lean) 的 `initial_both` 从严格正标签概率出发，在同一实际相对积上构造两个方向的严格正商概率名字。此处起点的公共前缀平凡。

[SingleRow](SingleRow.lean) 证明单位置完备化与标签代数本身同构，包含零元。[RealSeparation](RealSeparation.lean) 从两份独立名字强迫不同推出稠密的二元区别测试。[ForestReal](ForestReal.lean) 用 `hit_distinct` 证明对每个这样的名字，在一个余瘦森林集上同时对所有不同输入读出不同实数。[RealReading](RealReading.lean) 在连续映射空间内给出 Borel 名字，零号键上与抽样嵌入逐位相等，推前概率无原子。余瘦集允许依赖名字。

[BorelMasks](BorelMasks.lean) 由截面测度唯一性把前向公式扩展到所有 Borel 限制集。[SamplerFrame](SamplerFrame.lean) 与 [SamplerData](SamplerData.lean) 记录同一系统中的有限位置嵌入、群作用、压缩、指定的商概率及双向状态等式。[InitialData](InitialData.lean) 在平凡前缀实现全部这些条件。[DataBoth](DataBoth.lean) 从一般数据的两个等式推出单位置条件，然后在同一实际相对积上导出两个严格正商概率名字，不再要求位置独立。

[SamplerArrow](SamplerArrow.lean) 证明指定映射在复合下保持四类状态名字与读取相容性。[RandomExt](RandomExt.lean) 用 σ 代数证明旧代数和所有输入测试决定整条完备映射。[SplitExchange](SplitExchange.lean) 在三重随机扩张上验证先拆分和先交换的路径一致性。[FixedSamplerData](FixedSamplerData.lean) 的 `SamplerData.addFixed` 与 `fixed_preserves` 实现抽样引理的操作 (a)，包含任意联合事件的两式、两个命中条件及指定商概率。

[DiagonalSamplerData](DiagonalSamplerData.lean) 的 `SamplerData.addDiagonal` 和 `diag_preserves` 实现抽样引理的操作 (c)。[PinPaths](PinPaths.lean) 验证前向重编号和插入指定坐标可以换序，[TripleReading](TripleReading.lean) 处理反向的三组输入交换，[DiagonalPossible](DiagonalPossible.lean) 在新输入上选择表并保留正性。两条积分恒等式均量化任意有限组额外输入及其可测事件。

[ProductMap](ProductMap.lean) 在同一公共底上逐条件投影，构造相对积间的完备嵌入和严格商概率。[ProductSamplerData](ProductSamplerData.lean) 的 `ProductRoot.data` 与 `preserves` 实现操作 (b)，保留两组指定状态和任意联合事件上的等式。[SamplerActivation](SamplerActivation.lean) 把 (c) 和 (b) 接起来。新底为同一个实际的 $B\times_U A$，右边的 $A$ 恰为整个不动代数，两列都有严格正商概率，旧 $Y$ 经由 $B$ 嵌入。该构造以任意完整的 `SamplerData` 为输入。

[BooleanChain](BooleanChain.lean) 至 [ChainProbability](ChainProbability.lean) 构造有向系统的正则开完备化、投影、作用和指定概率的相容延拓。[ChainSamplerData](ChainSamplerData.lean) 的 `SamplerChain.data`、`preserves` 实现操作 (d)，输入为非空有向系统的指定映射。反向目标取最终的完整随机扩张，密度仅在所需的不动代数上使用。由此 (a)–(d) 的抽样数据保存均有构造。仍须验证任意公共前缀上的初生数据、尺寸、整张有序图与制备强迫及最终模型结论。

[ExpandedEndpoint](ExpandedEndpoint.lean) 至 [InsertionPath](InsertionPath.lean) 将激活延至标记上方整个端点 H。[EndpointSquares](EndpointSquares.lean) 的 `EndpointMap.compare` 给出可复合端点之间的相容正方形，指定的相对概率在任意联合事件上相容。[StrictCopy](StrictCopy.lean) 给出复制端点的两个严格正概率。这里仍需由整张图的递归验证每次换位所需的前提。

[PrefixForest](PrefixForest.lean) 在给定的完全嵌入上构造具有公共前缀的标签森林。[GroveAction](GroveAction.lean) 证明其不动代数等于前缀，并给出压缩。[ObservationDensity](ObservationDensity.lean) 用有限布尔测试和每个前缀处可取的全部颜色形成有向系统。每个非零不动联合事件都包含一个来自某个有限层的非零不动联合事件。

[GroveSampling](GroveSampling.lean) 的 `grove_sampling` 对任意完全嵌入 R → T、任意有限输入集 I 构造公共前缀元组完备代数到完整随机扩张的完全嵌入，像恰为对角作用的不动代数。`sample_pairs` 以共享前缀的实际元组刻画相容性。[GroveNaturality](GroveNaturality.lean) 和 [TupleSingle](TupleSingle.lean) 给出所有坐标单射的自然性及前缀上的单坐标同构。

[TupleAmalgam](TupleAmalgam.lean) 把拼接元组识别为前缀上的完备相对积。[GroveFrame](GroveFrame.lean) 在任意完全嵌入上构造同一套森林、独立位置及联合抽样的框架。给定 T/R 上严格正的概率名字，[TupleProbability](TupleProbability.lean) 和 [GroveProbability](GroveProbability.lean) 分别给出所有增加位置的商概率和 Y/R 的商概率。后者用留有一个同纤维备用标签的可数族有限网格，并验证其并支撑恰为投影。

[GroveData](GroveData.lean) 在任意完全嵌入 f 和给定的 T/R 严格正概率名字上构造完整的 `SamplerData`。[GroveTau](GroveTau.lean) 和 [GroveRho](GroveRho.lean) 分别处理逆向和正向恒等式，允许任意有限附加位置、Borel 掩码和完备化中的任意联合事件。[GrovePositive](GrovePositive.lean) 通过保留同一前缀获得任意细的正向见证。`grove_activation` 在同一激活相对积上给出两侧严格正商概率及保存。这里尚未构造整张迭代图或最终模型。

[RelativePair](RelativePair.lean)、[GroveSeparation](GroveSeparation.lean) 和 [GroveName](GroveName.lean) 从 T 的两个相对独立副本强迫实数不等，推出同一前缀森林上的连续函数名字在余稠集上单射，故其推前概率无原子。[BirthCode](BirthCode.lean) 在起始时固定一个连续函数编码。`Tracks.up` 和 `Tracks.insert` 把键零下每一位的布尔等式沿任意指定箭头搬入新端点。这里只使用两个副本不等的假设，未假定任意前缀的标签纤维都无原子。

[TreeSupport](TreeSupport.lean) 给出旧条件强迫紧集正测与键零测试事件投影之间的等价。[GroveCopy](GroveCopy.lean) 把乘上森林的副本识别为固定标签代数。[GroveProbes](GroveProbes.lean) 先选定无原子测度编码，再量化所有后续指定箭头、端点、紧集树名字和非零条件，在实际插入积中得到命中该紧集的非零加强。这是局部命中结论。全局应用尚需产生相应的图、箭头与可用的花瓣，并把紧集名字捕获到端点。

[ChargedJoins](ChargedJoins.lean) 证明全局严格正有限可加概率沿商概率扩张，并推出可数子并和 ccc。[SizeBounds](SizeBounds.lean)、[GroveSize](GroveSize.lean) 和 [SamplerSize](SamplerSize.lean) 分别控制完备化、相对森林以及四种取样操作的代数基数。需要时以端点严格正概率作为前提。此处尚未统计整个图及其同构类型。

[PathThread](PathThread.lean) 从任意旧阶段指定的严格正概率出发，在连续良序链上构造相容延拓。[PathLimit](PathLimit.lean) 给出完成后对每个旧阶段的保存方块。[PathConstant](PathConstant.lean) 和 [AbsolutePath](AbsolutePath.lean) 覆盖不变下代数、二元代数及端点的 ccc 与大小界。假设给定路径的两条链连续，且旧方块逐个保状态。仍需为整个有标记图构造这些链和共同的箭头。

[NullPromise](NullPromise.lean) 采用加强的逐层覆盖条件。每个正的上层条件在任意晚的某一层，都有同一个正的下层条件允许所有有限近似分别实现。[NullProduct](NullProduct.lean)、[NullLimit](NullLimit.lean)、[NullRandom](NullRandom.lean) 证明正确稠密矩形、直接极限、完整随机扩张下的保存。随机情形使用递减截面测度从上的连续性。[GroveDigits](GroveDigits.lean) 在任意前缀上复用森林实现一列数字。这条路线针对最终的逐点覆盖应用。

[HullCoding](HullCoding.lean)、[HullReading](HullReading.lean) 验证任意外零测集的开集包络及其布尔名字，含 Borel 读法和单点情形。[WindowNull](WindowNull.lean) 把覆盖码解释成实际的 Borel 零测集。[NullTests](NullTests.lean) 与 [NullThreads](NullThreads.lean) 证明同一列数字的无界性和对任意下层点名的覆盖蕴含，以及完整随机扩张、公共积和极限下的保存。这里使用逐层投影条件，最终应用直接取点名，无需假设下层点来自地模。

[CutMark](CutMark.lean) 以森林统一两类标记。附带非空清单的标记保留数字和覆盖承诺，只在空清单处激活。[CutBirth](CutBirth.lean)、[CutMoves](CutMoves.lean)、[CutChain](CutChain.lean) 和 [CutSize](CutSize.lean) 给出局部构造、映射、极限与大小控制。由轨道公式推出下代数的正确方块，并证明极限的指定下代数正好是不动代数。

[MarkedDiagram](MarkedDiagram.lean) 把所有标记连同子图标记放在同一指标集上，记录通往外顶和各个子顶的路径及穿过下截面的相容等式。[DiagramRandom](DiagramRandom.lean)、[DiagramFactor](DiagramFactor.lean) 实现整图的共同随机与相对积操作。[PetalBase](PetalBase.lean) 同时处理首标记复制对所有端点的影响。[CombinePetals](CombinePetals.lean) 和 [PetalArrows](PetalArrows.lean) 给出花瓣合并和两个嵌入。[TwinSample](TwinSample.lean) 从两个实际嵌入上的名字分离推出单一无原子测度的跟踪。此处以两份名字的分离为前提，尚需在准备强迫中得到相应的模板。

[WrapMark](WrapMark.lean) 和 [ChildDiagram](ChildDiagram.lean) 处理标记下的整份子图和后续箭头在子图上的限制。[EmptyDiagram](EmptyDiagram.lean) 可向外层追加零测清单。[PlantedChild](PlantedChild.lean) 用固定两列的同构把复制后的花瓣顶换成单位置代数。[PlantedSample](PlantedSample.lean) 验证原图到子图的箭头保持前段，且每个布尔元素的钉住读法等于该箭头的像。

[BridgeBase](BridgeBase.lean) 把中间基代数的整个相对积保留为新基，沿所有端点提升概率。[RetainedChild](RetainedChild.lean) 和 [ExpandedTail](ExpandedTail.lean) 同步扩张保留的子图与后段。[FullInsertion](FullInsertion.lean) 在任意前段之后插入原子图，给出原图与替换图到同一新顶的两条箭头及前段一致性。[ReplacementMap](ReplacementMap.lean) 处理后继箭头。[FullHit](FullHit.lean) 在新图顶为整个旧顶读出的正测紧树找到非零命中条件。应用仍需准备强迫提供跟踪模板、标记及标签位置。

[GrowingDiagram](GrowingDiagram.lean) 和 [GrowingLimit](GrowingLimit.lean) 给出允许标记在不同阶段加入的良序图链极限。[GrowingMaps](GrowingMaps.lean) 在子顶消去上方映射得到各条下截面路径的投影相容性。[GrowingArrows](GrowingArrows.lean)、[GrowingGood](GrowingGood.lean) 和 [GrowingCompatible](GrowingCompatible.lean) 在外顶、各上截面及单位置代数连续时给出相容的极限箭头和严格正路径概率，链大小至多为连续统。[GrowingDensity](GrowingDensity.lean) 验证所得极限在所有列上的稠密性。

[RouteMap](RouteMap.lean) 至 [PlacedInsertion](PlacedInsertion.lean) 处理保留顶映射的重编号和两个副本在同一张图上的放置。[JoinedTwins](JoinedTwins.lean) 给出带任意公共前段的双花瓣合并。[PrefixBirth](PrefixBirth.lean) 从复制箭头向下限制得到原条件在安装时的箭头。[ForwardTemplate](ForwardTemplate.lean)、[PlacedHit](PlacedHit.lean) 处理安装后的任意保标记箭头及其正测紧树检验。[PetalRanges](PetalRanges.lean) 和 [ArrivalAgreement](ArrivalAgreement.lean) 验证标签所需的下截面归属与公共值等式，尚不包含按序数稠密选位的论证。

[TagBook](TagBook.lean)、[TagSupply](TagSupply.lean) 和 [TagLimit](TagLimit.lean) 处理满标签、合并、补全和增长链极限。[TwinTags](TwinTags.lean)、[BirthTags](BirthTags.lean)、[InsertionTags](InsertionTags.lean) 证明相应位置假设下的标签保留。[MarkSupport](MarkSupport.lean) 固定每个外标记及其后代的地址。[PreparationOrder](PreparationOrder.lean) 与 [PreparationZero](PreparationZero.lean) 定义严格分离所用的标签预序，构造初始条件并证明顶映射唯一。这一预序暂不加入用于计算精确非零数的随机守卫。

[PreparationChain](PreparationChain.lean) 至 [PreparationLimit](PreparationLimit.lean) 把相容连续链的极限构造成共同加强条件，同时保留顶、各上代数和正输入端的稠密性。[HistoryChoice](HistoryChoice.lean) 与 [PreparationMeet](PreparationMeet.lean) 在至多连续统长的任意良序上实现逐步选择，包括依赖前一条件的要求。[PreparationStable](PreparationStable.lean) 给出准备强迫完备化的同时决定定理，并利用共同顶的严格正概率证明任意随加强单调增长的布尔值赋值在稠密多的条件下稳定。

[JointOrder](JointOrder.lean) 和 [JointEmbedding](JointEmbedding.lean) 在同一强迫完备化中实现准备条件与当前顶代数正元的二阶段强迫，证明每个局部代数在其条件以下保任意并，且沿指定转移相容。[JointReading](JointReading.lean) 证明终代数的任意至多连续统多个布尔值可稠密地在共同小顶读出。[ReadPoints](ReadPoints.lean)、[ReadWindows](ReadWindows.lean)、[ReadHulls](ReadHulls.lean) 和 [ReadDigits](ReadDigits.lean) 将此用于实数、紧树、整族零测壳及其精确成员真值。

[FreshDigits](FreshDigits.lean) 证明新数字序列在任何正条件下都不等于下方实数。[EscapingCut](EscapingCut.lean) 与 [FreshEscape](FreshEscape.lean) 对落在所列壳的并中却逃出切口测试的点证明同样的局部排斥，在补集上用数字序列拼接。[EscapeSample](EscapeSample.lean) 从一次逃逸推出抽样器所需的双副本分离。[NameFamily](NameFamily.lean)、[LocalWitness](LocalWitness.lean) 及 [CountableSelection](CountableSelection.lean) 证明，若整族的并在给定条件下逃出每个数字测试，则经过已列出其零测壳的切口后，可以选出一份属于某个地模可数子族之并的拼接名字。这里的归属限于该条件，双副本分离在单位上成立。

[AlgebraColours](AlgebraColours.lean) 至 [DiagramColours](DiagramColours.lean) 给出固定标签上的图编码。编码包含所有有限输入、随机截面和指定的概率名字。相同编码给出逐点满射的图箭头，沿途每个概率名字均可搬运。[RouteEquivalence](RouteEquivalence.lean) 处理标记重编号和依赖位置的名单类型。编码的类型位于 `Type (max 1 u)`，计数时须相应选择位置宇宙。

[SupportSplit](SupportSplit.lean)、[Address](Address.lean) 与 [AddressInstall](AddressInstall.lean) 在抽象图和实际准备条件间来回搬运，证明位置、标签和顶映射的相容性。[HighListing](HighListing.lean) 在任意给定位置之上安置指定的全部名单。[UnboundedWitness](UnboundedWitness.lean) 由此证明，如果所列族的并能逃出每个数字测试，则在原条件下任意高处都能得到带有可数子族和新实数的扩张。

[WideOrder](WideOrder.lean)、[TemplateSpace](TemplateSpace.lean) 和 [Cohort](Cohort.lean) 从一族任意高的见证中同时固定共同前缀、整幅图的编码、实数名字和可数子族，所需的指标序在 ZFC 中构造。[ExhibitLink](ExhibitLink.lean) 把相同编码还原成图映射，逐位保留见证及全部共同标签。[SamplerStage](SamplerStage.lean) 在同一准备偏序中安置抽样条件并证明它延伸原条件。

[SamplerSplit](SamplerSplit.lean)、[PetalRoutes](PetalRoutes.lean) 与 [PetalInsertion](PetalInsertion.lean) 在任意后续条件中拆出抽样位置，插入一个同型副本，得到同时延伸双方的实际准备条件。[SamplerCapture](SamplerCapture.lean) 与 [CaptureCriterion](CaptureCriterion.lean) 证明，如果并集能逃出所列测试，则有一个固定的可数子族和一个无原子抽样测度，对每个后续条件、每个正测紧集名字和每个局部非零条件，都有命中的更强条件。

[WindowBound](WindowBound.lean) 与 [BoundedCover](BoundedCover.lean) 允许每个开闭集的测度上界判定本身是布尔名字。[BoundTests](BoundTests.lean) 证明带这些判定的测试经随机扩张、相对积和有向极限保存。[BoundedReading](BoundedReading.lean) 同时读取这些判定和开集逼近。由此，捕获判据可对任意共同的布尔上界表使用，无需将目标测度先换成地模测度。

[DiffuseBounds](DiffuseBounds.lean) 和 [ZoneMeasure](ZoneMeasure.lean) 给出抽样测度的比较表并将它延拓到终代数。[CaptureObstruction](CaptureObstruction.lean) 从可数子族的外包各删去一层，保留正测紧集，推出与捕获相矛盾。[UniversalUnions](UniversalUnions.lean) 对任意条件、任意由地模实数标号的集合族，以及终代数上的所有弥散比较表证明并集封闭。

[IndependentWindows](IndependentWindows.lean)、[DenseWindows](DenseWindows.lean) 和 [WindowPath](WindowPath.lean) 为任意给定的普通零测外包构造一个逃出它的实数名字。[OrdinaryUnion](OrdinaryUnion.lean) 证明同一族地模开闭集序列的上极限在任何非零条件下都没有共同的 Haar 零测外包。[FairProduct](FairProduct.lean) 验证等概率乘积的平移不变性。[BooleanSeparation](BooleanSeparation.lean) 在同一具体非平凡强迫完备化中合并普通反例与普遍封闭性。指标集取地模实数，无需预设三个后继基数的取值。

[ProbabilityCuts](ProbabilityCuts.lean)、[FairUniqueness](FairUniqueness.lean) 和 [ClopenCovers](ClopenCovers.lean) 用开闭集上的有理上截口刻画全部无原子概率、Haar 概率及任意子集的外零测性。[OrdinaryIdeals](OrdinaryIdeals.lean) 接到库中的加性定义。[NullValues](NullValues.lean) 对每个布尔条件读取全部测度名字。[FinalFamilies](FinalFamilies.lean) 处理混合指标及内部的任意集合族。[InternalAdditivity](InternalAdditivity.lean) 在对象层从共同指标见证及前缀小室的存在推出两个最小基数的比较。[CardinalConclusion](CardinalConclusion.lean) 在 Lean 元理论中推得闭句的布尔值为一、同一模型和扩充理论的一致性。

[PinSet](PinSet.lean) 给出包含单点、全部有限序数且对不交并封闭的输入系统。[SmallTables](SmallTables.lean) 分开记录每个输入和每个单射指定的概率。[ConditionCode](ConditionCode.lean) 与 [CodedCompletion](CodedCompletion.lean) 把实际条件和完备化编码到 `Type 0`。[RenameNull](RenameNull.lean) 在两个表示之间拉回任意测度名字并送回覆盖。[SetConclusion](SetConclusion.lean) 给出同一个集合强迫、同一模型及一致性结论。

[ClassicalConclusion](ClassicalConclusion.lean) 在两值解释中证明闭句与库里的两个理想的加性比较等价。反向从任意见证出发，[RigidWindows](RigidWindows.lean) 恢复全部开闭集，[ScaleRecover](ScaleRecover.lean) 和 [ScaleBudgets](ScaleBudgets.lean) 恢复有理刻度及其预算序列，[RigidIdeals](RigidIdeals.lean) 确定两个理想。[FamilyTrace](FamilyTrace.lean) 与 [FamilyLift](FamilyLift.lean) 在两个方向上处理任意集合族。

[GenericConclusion](GenericConclusion.lean) 通过对参数取可数初等子结构，在 Lean 元理论中得到一个真正的泛型和严格扩大的传递模型。[ModelGap](ModelGap.lean) 对外部良基的任意 ZFC 模型验证闭句与测度解释等价。[NaturalCodes](NaturalCodes.lean) 用开闭集概率的有理数比较表刻画测度编码。[OpenTraceMass](OpenTraceMass.lean) 证明内部 Cantor 空间的实数迹对每个概率都有内部外测度一。[HaarLibraryNull](HaarLibraryNull.lean) 和 [LibraryConclusion](LibraryConclusion.lean) 将下方的最小基数与库中原有的 Haar 加性定义对齐。

[WriteBorelLaw](WriteBorelLaw.lean) 从一个内部开闭集概率表构造全体内部 Borel 集上的概率。[LawAgreement](LawAgreement.lean) 从任意内部概率反向恢复，并证明在每个内部 Borel 集上取值一致。[LawDiffuse](LawDiffuse.lean) 通过内部有限子覆盖排除外部点原子。[ProjectLaws](ProjectLaws.lean) 将 `Laws.OuterZero_d`、`Universal_d`、`MeasureAdd_d` 与同一扩张中的外测度检验及加性定义对齐。`MeasureSeparation.lean` 的四个基础谓词改为允许任意 universe 的模型，原有一阶公式保持不变。

[SeparationExtension](SeparationExtension.lean) 给出内部基数界 `ℵ₁ ≤ add(𝒩) < add(𝒰𝒩) ≤ non(𝒩)` 和 `ℵ₂ ≤ add(𝒰𝒩)`，以及对任意不超过 `ℵ₁` 大小的普遍零测集族取并仍普遍零测。[FirstConclusion](FirstConclusion.lean) 另在地模 CH 假设下证明终模型的 `add(𝒩) = ℵ₁`。严格比较本身不需要 CH。完整的三后继基数配置见[乘积扩张](SpectrumExtension.lean)。

[WitnessReduction](WitnessReduction.lean) 中，`relative_to_gapWitness` 对任意可数地模使用含强迫存在句 `gapWitness` 的理论来转移一致性，允许外部非良基的地模。`witness_derivation_iff` 给出了在一阶 ZFC 中消去这个额外前提的判据。对小图模型和它的初等子结构成立的定理没有覆盖所有可数地模。

**归纳要点。** [ForestOutside](ForestOutside.lean) 去掉固定柱以外的约束。[ForestChoice](ForestChoice.lean) 逐次加强共享坐标。[ForestStep](ForestStep.lean) 用有限加权平均、搬运及鞅收敛补足局部提取的后继步。[ForestOption](ForestOption.lean) 在选定森林后拆出一个随机输入，未交换余贫与几乎处处量词。仍需把初始无前缀构造搬到任意前缀上的商。

**已排除的用法。** [LaneTheorem](LaneTheorem.lean) 一类局部坐标测试不能直接充当全空间的不动代数识别。单标签、单输入时，留出未作用的第三条通道，或保留一元编码之后的尾部，都会留下概率 $1/2$ 的额外不动事件。核对完整取样作用时须检查编码穷尽实际随机因子。此反例针对该局部布局。

### 中文 §6 · 两个方向的状态和商

**mathlib 路线。** [SamplerState](SamplerState.lean) 在完备布尔代数中同时延拓相容要求，得到保持有限运算的布尔同态。[StateSupports](StateSupports.lean) 的 `reverse_support` 从矩形独立性、稠密性、轨道覆盖和不动代数识别推出同一个反向状态的双重轨道支撑等于指定投影。[RandomState](RandomState.lean) 的 `forward_positive` 对同一个正可加积分证明有限表格至少有一个正条件平均。

[TableShift](TableShift.lean) 给出到表格补集的可测双射及双向零测性。[TableInstallation](TableInstallation.lean) 对有限柱并及正森林条件给出精确覆盖、任意小网格、与条件相容的安装和正矩形。正反向测试在点态读法上成立。下一步要把这些读法提升到强迫完备化上的同一对状态名字，验证稠密子代数上的积分等式如何扩展到所有事件。

[ReverseState](ReverseState.lean)、[ReverseOverPrefix](ReverseOverPrefix.lean)、[ForwardBook](ForwardBook.lean) 与 [CellQuotients](CellQuotients.lean) 提供反向状态、正向读法以及从相容数据推出商性质的步骤。[DoubleLift](DoubleLift.lean)、[MixedLift](MixedLift.lean)、[SharedRandomTruth](SharedRandomTruth.lean) 和 [SharedForwardTruth](SharedForwardTruth.lean) 给出带前提的提升与真值保持结论。

初始构造的双向商正性已在上述 mathlib 表示中落实。为迭代使用，还要在共同的前缀上统一构造全部有限列和额外随机输入的嵌入，并对同一批状态验证以下两种读法在每次延拓后保持。

- 反向读法在 $\operatorname{Fix}(A_n)$ 上由 $j_n^{-1}$ 给出。
- 正向读法先按指定的取样随机坐标在单元 $D_i$ 上取条件平均，再由 $e_i\circ j_n$ 读取 $\operatorname{Fix}(B_n)$ 上的真值。

只在分开的模型或各自重新选择的概率名字下证明这两条，无法得到后续箭头所需的相容性。

### 中文 §8 · 插入、复合、极限与末段强迫

**mathlib 路线。** [ChargeIntegral](ChargeIntegral.lean) 从任意布尔代数的有限可加概率构造一个函数积分，并证明任意嵌入的延拓及稠密嵌入的严格正延拓。[DirectedChargeExtension](DirectedChargeExtension.lean) 在相容完整布尔阶段上用同一个超滤极限保留全部旧值。严格正性要求每个非零事件包含一个早期正值事件，不能自动用于额外的随机完备化。

[RandomState](RandomState.lean) 通过补事件证明输入侧的可数可加性并构造 Radon–Nikodym 导数。[ChargeRandomSections](ChargeRandomSections.lean) 的 `Charge.lift_sections` 对给定相容截面同时核验旧值保持、有限可加性、积分公式与正性传递。这里假设对每个旧代数超滤子都给出了满足模零布尔关系的截面。一般超滤子未必可数完备，不能把这个假设当成任意强迫名字的自动性质。`lift_natural` 需要有界测试相容，`diagonal_read` 需要旧联合恒等式。[SamplerState](SamplerState.lean) 的 `lift_square` 和 `lift_limit` 处理布尔值选择，单凭它们不能推出任意严格正状态的保存。

[表的搬运](TableShift.lean)和[安装](TableInstallation.lean)给出前缀搬运、细网格及双向测试。[联合概率分解](ChargeDisintegration.lean)用交值构造输入侧测度。[独立扩张](IndependentCharge.lean)从两个布尔代数上的有限可加概率出发，在任意两个非零因子的像相交非零时构造满足乘积矩形公式的共同延拓。输入边缘来自概率测度时，逐事件几乎处处读回旧常数，无需逐超滤子解释名字。

一般延拓可能在联合事件上不同。`joint_path` 给出了从稠密测试到所有联合事件的充分条件。应用时需核对两条路径确实具有同一个右侧完全嵌入，并在每个测试盒验证稠密事件的等式。

[MarkedAssembly](MarkedAssembly.lean)、[SpliceFromBirth](SpliceFromBirth.lean)、[ReadingLimit](ReadingLimit.lean) 与 [DiagramClosure](DiagramClosure.lean) 给出了局部装配、插入和闭包工具。还须把它们用在一套实际的图上。

- 逐一处理指定副本插入、公共积、公共随机输入和对角激活。验证所有完全嵌入、投影、群作用及已选概率名字沿不同路径相容。
- 在极限处验证闭包与真值保持。不能直接假定旧随机完备化的并在新随机完备化中稠密。
- 对准备强迫证明所需链条件、捕获与支撑性质，解除 `diagram_witness` 对布局和箭头的前提。最后给出一个非空偏序强迫全部测试，并用原推导核取得 `build`。

## 5. 复核与续接

完整的基数配置可从 [SpectrumExtension](SpectrumExtension.lean) 经 [SpectrumProduct](SpectrumProduct.lean) 回溯。严格分离可从 `cardinalGap_top` 沿 `IndexedSeparation.cardinal_values`、`final_indexed` 和 `boolean_separation` 回溯到同一个强迫。`Ground.relative_over_gch` 另外需要原稿中整个基数配置的对象层见证。

在仓库根目录用 PowerShell 7 运行。只检查最终定理时使用第一行即可。

```powershell
lake build Formalizations.UniversalNull.SpectrumExtension
lake build Formalizations.UniversalNull
./verify.ps1
```

[项目入口](../UniversalNull.lean) · [展开陈述检查](../../../CheckFormalizations.lean) · [整库公理审计](../../../Audit.lean) · [模块和手稿对应表](README.md)

## English summary

**All seven values in one extension.** The [product proof](PRODUCT.md) uses no ambient cardinal arithmetic assumptions. [full_spectrum_extension](SpectrumExtension.lean) gives the first three uncountable cardinals and the seven values, property [(S)](SmallTrace.lean), the ordinary null counterexample and the universal union theorem. The [membership isomorphism](GenericComparison.lean) identifies the name quotient with the transitive range of evaluation for the same generic. The consistency statement uses Lean's metatheory. The [ground certificate](SpectrumCertificate.lean) holds in the small-graph model and the reflected ground. A derivation of the certificate in first-order ZFC remains a separate question.

For [Goto's Question 6.3](https://arxiv.org/abs/2607.12936v4), start with the [mathlib proof guide](MATHLIB_SEPARATION.md) and [ProjectConclusion](ProjectConclusion.lean). The theorem `project_extension` realizes `CantorMass.Add_d` and `MeasureAdd_d` in one generic extension, with the Haar additivity strictly smaller. Universal nullity quantifies over all atomless Borel probabilities there. The theorem `set_project_top` gives value one for the closed sentence using the original predicates on an explicit set forcing. The theorem `project_consistency` proves consistency of the extended theory in Lean's metatheory. [ProjectCalibration](ProjectCalibration.lean) checks the ordinary two-valued interpretation. The scope of the separate first-order derivations is described below.

The entries below describe individual stages, including their local hypotheses at the time. The [proof guide](MATHLIB_SEPARATION.md) records which dependencies are discharged by later constructions.

[ForestStepForcing](ForestStepForcing.lean) proves `forcing_fixed` between the library completions of the finite product of clopen labels and the finite forest with open-coded section names. [ForestSuprema](ForestSuprema.lean) constructs arbitrary joins, and `open_name` represents every measurable joint event. [StrictFiberCharge](StrictFiberCharge.lean) constructs a strict probability on the completion of the surviving conditions when survival is exactly positive mass. [QuotientTruth](QuotientTruth.lean) tests the support of a double mixture by dense refinements separately for each old event. [JointReadings](JointReadings.lean) proves agreement on every joint event from dense agreement with the same complete section embedding, monotonicity and the complement identity. Exceptional sets may depend on the event and test box. [PreorderForest](PreorderForest.lean) and [ForestProjection](ForestProjection.lean) use an arbitrary nonempty preorder as source, with the projection computed by orbit joins. [RelativeFixedProduct](RelativeFixedProduct.lean) identifies the fixed range in the relative product over the fixed algebra. [BirthReverse](BirthReverse.lean) constructs the initial mixed reverse state with local support equal to the sampled projection, separately for each old event. [BirthForward](BirthForward.lean) and [TableDecisions](TableDecisions.lean) give simultaneous table states, positive hits and the forward mass test for finitely many labels over a compact input region. The initial and preserved diagram still needs compatible codes, all required dense tests and quotient identifications.

[CommonProductCharge](CommonProductCharge.lean) extends charges by finite intersections. [BaireReading](BaireReading.lean) and [ReadableCharge](ReadableCharge.lean) give eventwise Borel representatives while retaining the previously readable values modulo meagre sets. In [AlignedProduct](AlignedProduct.lean), `aligned_product` only requires residual agreement separately for each common-base event, given the projection and rectangle compatibility. [RectangleSqueeze](RectangleSqueeze.lean) and [ChargePath](ChargePath.lean) extend a fixed test identity to arbitrary joint events. Applications still require a join-preserving section map, a dense meet-closed rectangle family, the total and rectangle identities, and identification of positive support.

[BothQuotients](BothQuotients.lean) proves `Birth.both_quotients` at birth without an additional forcing prefix. It assumes positive key and bit weights and a strictly positive charge on the completion of the nonempty label preorder. The two [strict names](StrictName.lean) use the very same completed relative product. Each is a pointwise charge, with a Borel representative for each old event and Boolean support equal to its projection. The residual set may depend on the event. The pointwise completion theorem uses the surviving conditions of that representative.

[TileProjection](TileProjection.lean) computes both projections and [RelativeStrict](RelativeStrict.lean) proves preservation of arbitrary old strict names across these squares. [BirthQuotient](BirthQuotient.lean) gives the reverse construction without an old strictly positive charge. For the other direction, [SlotCharge](SlotCharge.lean) and [SliceHit](SliceHit.lean) use one ultrafilter limit for all slots of a table. [MountedPoints](MountedPoints.lean) and [ForwardColumn](ForwardColumn.lean) integrate the other labels. [RegularSupport](RegularSupport.lean) and [PairOrbit](PairOrbit.lean) identify the support after mixing.

**Preservation and paths.** [NameLimit](NameLimit.lean) extends eventwise coherent names through a dense directed union. Strictness requires density on both sides and compatible projections. [CommonPath](CommonPath.lean) selects a single extension on the completed relative product before testing arbitrary boxes and joint events. [LimitPath](LimitPath.lean) proves the corresponding assertion for a previously chosen limit name. Both arguments require the specified embeddings and integral identities on the old events.

[EventReading](EventReading.lean) and [ReadingSupport](ReadingSupport.lean) lift separate finite equations to one family of pointwise charges and identify positive support using countably many thresholds. [NameIntegral](NameIntegral.lean) and [StateComposition](StateComposition.lean) prove composition and restriction of strict names.

**Appending the same full random point.** [FullRandomStep](FullRandomStep.lean) proves `RandomColumn.random_square` for a finite tuple of inputs with positive mass on every basic rectangle. It constructs the complete embedding between the two full steps, proves commutation and projection correctness and extends the old strict name. [RandomEvents](RandomEvents.lean) uses joint Borel events modulo residual then almost-everywhere equality. [RandomPreservation](RandomPreservation.lean) works with any countably generated probability space given complete presentations. [JointKernel](JointKernel.lean) uses mathlib’s `Kernel.rnDeriv`. [MovingKernel](MovingKernel.lean) synchronizes a countable determining family of finite measures, so the test section can depend on the base point. [DerivativeProjection](DerivativeProjection.lean) identifies the projection on all joint events.

**Diagonal random extensions.** [RekeyDensity](RekeyDensity.lean) constructs a new state for a nonsingular input map and proves the integral identity for each joint event together with agreement on old events. [RekeyForward](RekeyForward.lean) and [TransportedReverse](TransportedReverse.lean) preserve possible positivity in each direction. In the forward direction the event, region and tolerance precede the table choice. A single state is used for each table.

**Complete algebras and iterated random extensions.** [RandomFunctor](RandomFunctor.lean) constructs the full extension and complete change of base over countably generated probability spaces. [FixedRandomColumn](FixedRandomColumn.lean) treats actions fixing the fresh input. [CoupledStep](CoupledStep.lean) lifts isomorphisms of event algebras to full random steps by common measurable representatives. [IteratedRandom](IteratedRandom.lean) and [FlattenNaturality](FlattenNaturality.lean) identify two successive random steps with one product-law step. The identification commutes with change of base on every joint event.

**Both quotients at an arbitrary stage.** In [GeneralQuotients](GeneralQuotients.lean), `both_directions` gives both strict state names on the same `Relative.ProductBA`. It assumes the columns have fixed ranges, a strict quotient state is available for each table position, and both directions satisfy the single-position identities and possible positivity. [SlotHit](SlotHit.lean) uses the same integral at all slots of each table and proves that every nonzero joint event can be positive at some slot. [FamilyOrbit](FamilyOrbit.lean) turns possible positivity into exact projected support. Constructing and preserving the data are separate obligations.

**Bounded names and the four state operations.** [MassOperators](MassOperators.lean) bounds approximation errors by finite subdivision. In [BoundedDensity](BoundedDensity.lean), `rn_bounded` extends the integral identity under reindexing to arbitrary bounded nonnegative real names. [CoupledValues](CoupledValues.lean) uses mathlib’s Doob–Dynkin factorization to obtain measurable versions across presentations. [RestrictUnique](RestrictUnique.lean) determines the name by its integrals on fixed tests. [CompleteRekey](CompleteRekey.lean) uses the density of a pushed restricted kernel to show that even nonsurjective reindexing preserves arbitrary joins. [InputNaturality](InputNaturality.lean) handles simultaneous reindexing.

[StepIdentities](StepIdentities.lean) proves the common random and diagonal identities from the earlier ones and a single lifted state. [DenseIdentities](DenseIdentities.lean) passes from a dense meet-closed family to all joint events. [ProductState](ProductState.lean) and [ProductIdentity](ProductIdentity.lean) construct a product state and establish the integral identity under common-base agreement and commuting column maps. [LimitIdentity](LimitIdentity.lean) uses density only in the source fixed algebra to extend the identity at a limit. The required density of fixed algebras with extra inputs, the full sampler data and the insertion diagrams remain to be established.

[ConeCompression](ConeCompression.lean) proves single-region synchronous compression for the actual completion of the open forest and its product with a fixed factor. Reserving a small target region for every row allows disjoint exchanges. [RandomCompression](RandomCompression.lean) treats both fixed and diagonal extension by a full random input with arbitrary joint measurable representatives. [CompressionTransfer](CompressionTransfer.lean) treats relative products and dense unions with equivariant embeddings. [CopiesAvoidance](CopiesAvoidance.lean) and [RegionalBound](RegionalBound.lean) reduce finitely many copies of one input to one-coordinate tests. The compression assertion here concerns one region. Disjoint regions are to be treated successively.

[LocalRefinement](LocalRefinement.lean) uses a shorter local induction. The older subgroup fixes the new region and commutes with the new local moves. An invariant positive lower bound on section mass allows compression in the new region alone. Threshold tests on each copy are old rectangles. When such a test lies in the proposed event, the induction hypothesis yields a positive old refinement on the base. [OptionLocalMoves](OptionLocalMoves.lean) completes the induction over finite index sets. [DiagonalOldDensity](DiagonalOldDensity.lean) uses almost sure absence of collisions and orbit saturation to obtain global density of fixed rectangles. Under equivariance and common-base agreement, [ProductFixedInputs](ProductFixedInputs.lean) constructs the complete product embedding with precisely the fixed range. [FixedLimitColumn](FixedLimitColumn.lean) proves fixed density after adjoining a finite tuple from compression and density of the underlying directed union.

[FixedPresentation](FixedPresentation.lean) completes the positive fixed elements and constructs the canonical inclusion and orbit projection. [FixedFunctor](FixedFunctor.lean) proves that restricting equivariant maps preserves composition. [ProductReading](ProductReading.lean) shows that the two columns uniquely determine the reading of a relative product. [DirectedFixedInputs](DirectedFixedInputs.lean) extends coherent readings uniquely over a directed system with compression. Given compatible stage probabilities it transfers the integral identity to arbitrary joint events. The coherence of the stages is still required.

[PinMassMeasurable](PinMassMeasurable.lean) establishes measurability of masked sampling integrals for arbitrary Boolean tests on finitely many labels.

[OpenPresentation](OpenPresentation.lean) identifies the completed open forest forcing with Borel events modulo meagreness. [PresentationMass](PresentationMass.lean) and [PresentationMaps](PresentationMaps.lean) transport conditional mass and simultaneous changes of base and input. For one forest action, [InitialSampling](InitialSampling.lean) embeds each completed finite row forcing into the corresponding full random extension with exactly the diagonal fixed range. [BooleanState](BooleanState.lean) provides strict support and an evaluation formula for integrals of bounded continuous names under Boolean-valued states.

[FreeColumns](FreeColumns.lean) uses the library product projections and gives a single Boolean-valued state correlating two independent columns in a target. [FreeInputs](FreeInputs.lean) proves compression and identifies the fixed column for finite inputs after adjoining an independent fixed factor. [FreeDynamics](FreeDynamics.lean) uses orbit saturation on the forest to identify the fixed algebra of the product with the stationary factor.

[RowInjections](RowInjections.lean) and [MountedColumns](MountedColumns.lean) give projections and equivariant complete embeddings for all injections of positions, preserving identities and composition. [MountedReadings](MountedReadings.lean) constructs the initial readings, uniquely specified by the pinned and extra columns and natural in both sets of positions at once. [PinLaw](PinLaw.lean) proves the normalized cylinder product formula and absolute continuity under simultaneous tuple rekeying. [RowIdentity](RowIdentity.lean) extends an integral identity on basic row conditions to arbitrary events in the row completion.

[InitialForward](InitialForward.lean) proves the initial forward identity for each installed state, arbitrary finite pinned and extra tuples, a cylinder box and any event of the row completion. [InitialReverse](InitialReverse.lean) constructs the reverse state in the same system, proves the reverse identity for all Borel masks and proves positive hits. [PositionQuotient](PositionQuotient.lean) uses the unused positions to construct strictly positive probability names for the quotients of all position embeddings. [ForestStrictCharge](ForestStrictCharge.lean) mixes finite grids to give strictly positive finitely additive probabilities on the entire forest and the mounted products. The labels here are the Stone space of a complete Boolean algebra carrying a strictly positive charge.

[SinglePin](SinglePin.lean) extends the probability-one constraint for each installed slot to all events of the completion. In [InitialBoth](InitialBoth.lean), `initial_both` starts with a strictly positive charge on the labels and supplies both strictly positive quotient names on the same actual relative product. This initial construction has trivial common prefix.

[SingleRow](SingleRow.lean) identifies the one-slot completion with the original label algebra, including zero. [RealSeparation](RealSeparation.lean) turns forced inequality of independent copies into dense two-row tests. [ForestReal](ForestReal.lean) uses `hit_distinct` to separate all distinct inputs simultaneously on a residual set of forests for each such name. [RealReading](RealReading.lean) supplies a Borel name in the space of continuous functions, agrees bit by bit with sampling at key zero, and gives an atomless pushforward. The residual set can depend on the name.

[BorelMasks](BorelMasks.lean) extends the forward formula to every Borel mask by uniqueness of section measures. [SamplerFrame](SamplerFrame.lean) and [SamplerData](SamplerData.lean) specify the finite-position embeddings, actions, compression, assigned quotient probabilities and both state identities in one system. [InitialData](InitialData.lean) realizes them at the trivial prefix. [DataBoth](DataBoth.lean) deduces the single-slot conditions from the general identities, then obtains both strictly positive quotient names on one actual relative product without assuming independence of the positions.

[SamplerArrow](SamplerArrow.lean) checks composition of specified maps for the readings and four families of state names. [RandomExt](RandomExt.lean) uses a sigma algebra to show that the base and all input tests determine a complete map. [SplitExchange](SplitExchange.lean) proves path equality for splitting and swapping three successive random coordinates. [FixedSamplerData](FixedSamplerData.lean) implements operation (a) of the sampling lemma by `SamplerData.addFixed` and `fixed_preserves`, including both identities on arbitrary joint events, the two positivity tests and the specified quotient probabilities.

[DiagonalSamplerData](DiagonalSamplerData.lean) implements operation (c) of the sampling lemma via `SamplerData.addDiagonal` and `diag_preserves`. [PinPaths](PinPaths.lean) commutes the forward rekeying with insertion of the specified coordinates, [TripleReading](TripleReading.lean) exchanges three input blocks in the reverse direction, and [DiagonalPossible](DiagonalPossible.lean) chooses the table for the new input with positive support. Both integral identities quantify over arbitrary finite sets of extra inputs and their measurable events.

[ProductMap](ProductMap.lean) constructs the complete embeddings of relative products by projecting forcing conditions and carries the strict quotient probabilities. [ProductSamplerData](ProductSamplerData.lean) implements (b) by `ProductRoot.data` and `preserves`, retaining the two specified states and the identities on arbitrary joint events. [SamplerActivation](SamplerActivation.lean) combines (c) and (b). For any `SamplerData` the new ground is the actual $B\times_U A$, its right copy of $A$ is exactly the fixed algebra, both columns have strict quotient probabilities, and the old $Y$ embeds through $B$.

[BooleanChain](BooleanChain.lean) through [ChainProbability](ChainProbability.lean) construct the regular-open completion of a directed system, the projections, the action and coherent extensions of specified probabilities. [ChainSamplerData](ChainSamplerData.lean) implements (d) via `SamplerChain.data` and `preserves` for nonempty directed systems of specified maps. The reverse target is the final full random extension. Only the required fixed algebras need the fixed-event density argument. Operations (a)–(d) now have sampler preservation constructions. Birth over arbitrary prefixes, size bounds, the ordered diagram and preparation forcing, and the final model conclusions remain.

[ExpandedEndpoint](ExpandedEndpoint.lean) through [InsertionPath](InsertionPath.lean) extend activation to an entire endpoint H above the marker. In [EndpointSquares](EndpointSquares.lean), `EndpointMap.compare` gives a compatible square between endpoints with agreement of the specified relative states on arbitrary joint events. [StrictCopy](StrictCopy.lean) supplies both strictly positive probabilities for a copy. The diagram recursion must still furnish the hypotheses for every exchange.

[PrefixForest](PrefixForest.lean) constructs a forest over a given complete embedding with all labels above one common prefix. [GroveAction](GroveAction.lean) identifies the fixed algebra with the prefix and proves compression. [ObservationDensity](ObservationDensity.lean) uses the finite Boolean tests and all their available colours at each prefix to form a directed system. Every nonzero fixed joint event contains a nonzero fixed joint event from a finite stage.

[GroveSampling](GroveSampling.lean) proves `grove_sampling` for an arbitrary complete embedding R → T and every finite set of inputs I. The complete embedding of the common-prefix tuple algebra into the full random extension has exactly the diagonal fixed algebra as its image. `sample_pairs` tests compatibility using actual tuples over the same prefix point. [GroveNaturality](GroveNaturality.lean) and [TupleSingle](TupleSingle.lean) give naturality for all injections and a one-coordinate isomorphism over the prefix.

[TupleAmalgam](TupleAmalgam.lean) identifies concatenated tuples with the completed relative product over the prefix. [GroveFrame](GroveFrame.lean) constructs all forests, pinned positions and joint readings in a single frame over an arbitrary complete embedding. Given a strictly positive probability name on T/R, [TupleProbability](TupleProbability.lean) and [GroveProbability](GroveProbability.lean) supply strict quotient probabilities for adding positions and for Y/R. The latter uses countably many finite grids, each with one extra label in the same fibre. Their combined support is the projection.

[GroveData](GroveData.lean) constructs `SamplerData` over an arbitrary complete embedding f with a given strictly positive probability name on T/R. [GroveTau](GroveTau.lean) and [GroveRho](GroveRho.lean) give both identities for arbitrary finite extra positions, Borel masks and joint events in the completion. [GrovePositive](GrovePositive.lean) keeps the prefix fixed to obtain arbitrarily fine positive witnesses. The theorem `grove_activation` gives both strict quotient names on the same activated relative product and proves preservation. This does not yet construct the entire iteration diagram or the final model.

[RelativePair](RelativePair.lean), [GroveSeparation](GroveSeparation.lean) and [GroveName](GroveName.lean) use forced inequality in the two-copy relative product to obtain a continuous map name that is injective on a residual set of forests and has atomless pushforward there. [BirthCode](BirthCode.lean) fixes the code at birth. The theorems `Tracks.up` and `Tracks.insert` transport the Boolean equality of each bit on key zero through any specified arrow into an expanded endpoint. This argument does not assume atomlessness in every individual fibre.

[TreeSupport](TreeSupport.lean) identifies positivity of a compact name below an old condition with a projection of the key-zero test. [GroveCopy](GroveCopy.lean) identifies the multiplied copy with the pinned algebra. [GroveProbes](GroveProbes.lean) fixes one atomless probability code before quantifying over subsequent arrows, endpoints, compact tree names and nonzero conditions. It gives a nonzero strengthening hitting the compact name in the actual expanded product. The global application still needs the diagrams, arrows, available petals and capture of arbitrary compact names at an endpoint.

[ChargedJoins](ChargedJoins.lean) extends an absolute strictly positive charge across a quotient probability and proves countable reduction of joins and ccc. [SizeBounds](SizeBounds.lean), [GroveSize](GroveSize.lean) and [SamplerSize](SamplerSize.lean) bound the cardinalities of the completions, relative forests and algebras in all four sampler operations, assuming absolute charges on endpoints where needed. Counting isomorphism types of whole diagrams remains separate.

[PathThread](PathThread.lean) constructs a coherent thread from an arbitrary prescribed stage probability along a continuous well-order. [PathLimit](PathLimit.lean) proves preservation for every stage in the completion. [PathConstant](PathConstant.lean) and [AbsolutePath](AbsolutePath.lean) handle constant lower algebras, the two-element algebra, ccc and endpoint size. The two chains of the path must be continuous and the earlier squares state preserving. The simultaneous construction for marked diagrams is a separate obligation.

[NullPromise](NullPromise.lean) uses a stronger level-by-level covering requirement. Below every positive upper condition there are arbitrarily late levels with one positive lower condition allowing every finite approximation separately. [NullProduct](NullProduct.lean), [NullLimit](NullLimit.lean) and [NullRandom](NullRandom.lean) prove preservation for correct dense rectangles, direct limits and full random extensions, using continuity from above on decreasing sections. [GroveDigits](GroveDigits.lean) supplies the digits by reusing the forest over any prefix. This route targets the final pointwise covering application.

[HullCoding](HullCoding.lean) and [HullReading](HullReading.lean) verify open hulls of arbitrary outer null sets and their Boolean names, including Borel readings and singleton names. [WindowNull](WindowNull.lean) interprets the cover as a Borel null set. [NullTests](NullTests.lean) and [NullThreads](NullThreads.lean) prove unboundedness and the covering implication for arbitrary lower real names with the same digits, including preservation under full random extension, common product and direct limit. The levelwise projection condition works directly for point names without any ground-model restriction.

[CutMark](CutMark.lean) uses a forest at both types of mark. A nonempty list retains the digit and covering obligations. Activation is used only at empty lists. [CutBirth](CutBirth.lean), [CutMoves](CutMoves.lean), [CutChain](CutChain.lean) and [CutSize](CutSize.lean) implement the local constructions, maps, limits and size bounds. The orbit formula gives correctness of the lower square and the specified limit subalgebra is exactly the fixed algebra.

[MarkedDiagram](MarkedDiagram.lean) indexes all marks including descendants together, with paths to the outer top and all child tops and compatibility through lower cuts. [DiagramRandom](DiagramRandom.lean) and [DiagramFactor](DiagramFactor.lean) implement common random and relative product operations on the entire incidence diagram. [PetalBase](PetalBase.lean) performs the first-mark copy on all endpoints. [CombinePetals](CombinePetals.lean) and [PetalArrows](PetalArrows.lean) give the common extension and both arrows. [TwinSample](TwinSample.lean) extracts the tracking probability from separation of the two actual images. The preparation must still supply such templates and the separation hypothesis.

[WrapMark](WrapMark.lean) and [ChildDiagram](ChildDiagram.lean) treat a whole diagram as a child and restrict later arrows to it. [EmptyDiagram](EmptyDiagram.lean) appends a null list. [PlantedChild](PlantedChild.lean) identifies the copied petal top with the single-position algebra by the isomorphism on the two columns. [PlantedSample](PlantedSample.lean) proves that the arrow from the original template fixes the prefix and realizes the pinned reading of every Boolean element.

[BridgeBase](BridgeBase.lean) retains the relative product of an intermediate base and lifts the path probabilities. [RetainedChild](RetainedChild.lean) and [ExpandedTail](ExpandedTail.lean) use the same expansion on the retained child and the suffix. [FullInsertion](FullInsertion.lean) reinstates an arbitrary prefix, constructs both arrows to the same new top and proves agreement there. [ReplacementMap](ReplacementMap.lean) handles later arrows. [FullHit](FullHit.lean) realizes a positive test at this top for a compact tree read in the full old algebra. The preparation must still provide the tracking template and the placements of marks and tags.

[GrowingDiagram](GrowingDiagram.lean) and [GrowingLimit](GrowingLimit.lean) construct the limit of a well-ordered chain where marks may appear at different stages. [GrowingMaps](GrowingMaps.lean) proves projection compatibility on the lower legs by cancelling the upper maps at a child endpoint. [GrowingArrows](GrowingArrows.lean), [GrowingGood](GrowingGood.lean) and [GrowingCompatible](GrowingCompatible.lean) give coherent limit arrows and strict path probabilities for chains of size at most the continuum, assuming continuity of the outer tops, the upper cuts and the single-position algebras. [GrowingDensity](GrowingDensity.lean) verifies density on all columns of that limit.

[RouteMap](RouteMap.lean) through [PlacedInsertion](PlacedInsertion.lean) put both arrows in one diagram with prescribed top maps. [JoinedTwins](JoinedTwins.lean) combines petals over an arbitrary prefix. [PrefixBirth](PrefixBirth.lean) shrinks the copied arrow to obtain the arrow from the old condition at installation. [ForwardTemplate](ForwardTemplate.lean) and [PlacedHit](PlacedHit.lean) treat later arrows preserving the mark and the positive compact tests. [PetalRanges](PetalRanges.lean) and [ArrivalAgreement](ArrivalAgreement.lean) establish the lower-cut and agreement facts required by tags. The ordinal placement argument is separate.

[TagBook](TagBook.lean), [TagSupply](TagSupply.lean) and [TagLimit](TagLimit.lean) treat surjective tagging, merging, fresh names and limits. [TwinTags](TwinTags.lean), [BirthTags](BirthTags.lean) and [InsertionTags](InsertionTags.lean) keep all required tags under their respective position hypotheses. [MarkSupport](MarkSupport.lean) fixes addresses for each outer mark and its descendants. [PreparationOrder](PreparationOrder.lean) and [PreparationZero](PreparationZero.lean) define the tag preorder for strict separation, construct initial conditions and prove uniqueness on tops. This preorder omits the random guards used for the exact value of the uniformity number.

[PreparationChain](PreparationChain.lean) through [PreparationLimit](PreparationLimit.lean) turn coherent continuous histories into common extensions with density at the top, the upper algebras and the positive input endpoints. [HistoryChoice](HistoryChoice.lean) and [PreparationMeet](PreparationMeet.lean) handle successive requirements depending on the previous condition in any well-order of cardinality at most the continuum. [PreparationStable](PreparationStable.lean) proves simultaneous decision in the completion of the preparation and uses a strictly positive charge on a common top to stabilize any increasing assignment of Boolean values on a dense set of conditions.

[JointOrder](JointOrder.lean) and [JointEmbedding](JointEmbedding.lean) present the two stages as a single forcing completion. Each local top preserves arbitrary joins below its zone and commutes with the specified transitions. [JointReading](JointReading.lean) captures any family of at most continuum many final Boolean values on a common small top, densely in the preparation. [ReadPoints](ReadPoints.lean), [ReadWindows](ReadWindows.lean), [ReadHulls](ReadHulls.lean) and [ReadDigits](ReadDigits.lean) apply this to reals, compact trees, whole families of null codes and their precise Boolean membership values.

[FreshDigits](FreshDigits.lean) excludes local equality of the new digits with a lower real. [EscapingCut](EscapingCut.lean) and [FreshEscape](FreshEscape.lean) establish the same exclusion for a point of the listed union outside the cut test and use the digits on the complementary event. [EscapeSample](EscapeSample.lean) derives the sampler’s two-copy separation from one escape. [NameFamily](NameFamily.lean), [LocalWitness](LocalWitness.lean) and [CountableSelection](CountableSelection.lean) select such a mixed name from a ground-model countable subfamily when the union evades every digit test below a condition and a cut lists its null hulls. Membership is local to that condition. Two-copy separation holds on the unit.

[AlgebraColours](AlgebraColours.lean) through [DiagramColours](DiagramColours.lean) encode diagrams on fixed labels, including all finite inputs, random sections and specified probability names. Equal tables induce diagram arrows onto at each vertex and transport all probability names along the paths. [RouteEquivalence](RouteEquivalence.lean) handles reindexing with position-dependent promise types. The table type lives in `Type (max 1 u)`, which matters in choosing the universe of positions.

[SupportSplit](SupportSplit.lean), [Address](Address.lean) and [AddressInstall](AddressInstall.lean) pass between abstract diagrams and actual preparation conditions with compatible positions, tags and top maps. [HighListing](HighListing.lean) places a prescribed full list above an arbitrary bound. [UnboundedWitness](UnboundedWitness.lean) consequently supplies extensions with a countable subfamily and a new real arbitrarily high over the original condition, assuming the union evades every digit test.

[WideOrder](WideOrder.lean), [TemplateSpace](TemplateSpace.lean) and [Cohort](Cohort.lean) fix the prefix, diagram table, real name and countable subfamily simultaneously from unbounded witnesses. The index order is constructed in ZFC. [ExhibitLink](ExhibitLink.lean) recovers a map from equal tables and transports every bit and common tag. [SamplerStage](SamplerStage.lean) installs the sampler in the same preparation order and proves that it extends the original condition.

[SamplerSplit](SamplerSplit.lean), [PetalRoutes](PetalRoutes.lean) and [PetalInsertion](PetalInsertion.lean) split an arbitrary later condition at the sampler and insert a copy extending both sides. [SamplerCapture](SamplerCapture.lean) and [CaptureCriterion](CaptureCriterion.lean) fix one countable subfamily and one diffuse sampler before the subsequent extension, positive compact tree name and nonzero local condition are chosen. If the union evades the tests then a stronger condition realizes a hit for every such choice.

[WindowBound](WindowBound.lean) and [BoundedCover](BoundedCover.lean) allow the clopen mass comparisons themselves to be Boolean names. [BoundTests](BoundTests.lean) preserves these tests through random extensions, relative products and directed limits. [BoundedReading](BoundedReading.lean) reads the comparisons together with the open approximations. The capture criterion now works with an arbitrary common Boolean table of bounds.

[DiffuseBounds](DiffuseBounds.lean) and [ZoneMeasure](ZoneMeasure.lean) extend the sampler comparisons to the final algebra. [CaptureObstruction](CaptureObstruction.lean) removes one open level for each member of the countable subfamily. The positive compact remainder contradicts capture. [UniversalUnions](UniversalUnions.lean) proves closure under unions indexed by the ground reals below every condition, for all diffuse comparison tables on the final algebra.

[IndependentWindows](IndependentWindows.lean), [DenseWindows](DenseWindows.lean) and [WindowPath](WindowPath.lean) construct a real name escaping any given ordinary null hull. [OrdinaryUnion](OrdinaryUnion.lean) proves that the ground family of limsup sets admits no common Haar null hull below any nonzero condition. [FairProduct](FairProduct.lean) verifies translation invariance of the fair product. [BooleanSeparation](BooleanSeparation.lean) places this witness and universal closure in the same nontrivial forcing completion with the ground reals as the common index set. The result does not prescribe three successor cardinals.

[ProbabilityCuts](ProbabilityCuts.lean), [FairUniqueness](FairUniqueness.lean) and [ClopenCovers](ClopenCovers.lean) characterize all atomless probabilities, Haar probability and outer nullity of arbitrary sets by upper rational cuts on the clopens. [OrdinaryIdeals](OrdinaryIdeals.lean) uses the library's additivity invariant. [NullValues](NullValues.lean) reads all law names under every condition. [FinalFamilies](FinalFamilies.lean) handles mixed indices and arbitrary internal relations. [InternalAdditivity](InternalAdditivity.lean) proves the implication from a common index with prefix cells to the comparison of minima in the object calculus. [CardinalConclusion](CardinalConclusion.lean) gives Boolean truth one, a common model and syntactic consistency of the extended theory in Lean's metatheory.

[PinSet](PinSet.lean) supplies finite inputs closed under disjoint sums, including a singleton and every finite ordinal. [SmallTables](SmallTables.lean) keeps the prescribed probabilities for each input and injection separate. [ConditionCode](ConditionCode.lean) and [CodedCompletion](CodedCompletion.lean) code the actual conditions and the completion in `Type 0`. [RenameNull](RenameNull.lean) pulls back arbitrary law names and sends their covers forward. [SetConclusion](SetConclusion.lean) gives one set forcing, a common model and a consistency conclusion.

[ClassicalConclusion](ClassicalConclusion.lean) proves the equivalence of the closed sentence in the two-valued interpretation with strict inequality of the additivities in the library. Starting with arbitrary witnesses, [RigidWindows](RigidWindows.lean) recovers all clopens, [ScaleRecover](ScaleRecover.lean) and [ScaleBudgets](ScaleBudgets.lean) recover the rational scale and its budgets, and [RigidIdeals](RigidIdeals.lean) identifies both ideals. [FamilyTrace](FamilyTrace.lean) and [FamilyLift](FamilyLift.lean) handle arbitrary families in both directions.

[GenericConclusion](GenericConclusion.lean) takes a countable elementary substructure with parameters and obtains an actual generic and a strictly larger transitive model in Lean's metatheory. [ModelGap](ModelGap.lean) identifies the closed sentence with its measure interpretation in any externally well-founded ZFC model. [NaturalCodes](NaturalCodes.lean) uses tables of rational comparisons for clopen probabilities. [OpenTraceMass](OpenTraceMass.lean) proves that the trace of the internal Cantor space has internal outer mass one for every probability. [HaarLibraryNull](HaarLibraryNull.lean) and [LibraryConclusion](LibraryConclusion.lean) identify the lower minimum with the library's existing Haar additivity predicate.

[WriteBorelLaw](WriteBorelLaw.lean) builds an internal Borel law from a clopen table. [LawAgreement](LawAgreement.lean) reverses this construction for any internal law and proves agreement on every internal Borel set. [LawDiffuse](LawDiffuse.lean) uses internal finite subcovers to exclude atoms even outside the trace. [ProjectLaws](ProjectLaws.lean) identifies `Laws.OuterZero_d`, `Universal_d` and `MeasureAdd_d` with the outer measure and additivity tests in that same extension. The four basic predicates in `MeasureSeparation.lean` accept models in any universe with unchanged first-order formulas.

[SeparationExtension](SeparationExtension.lean) gives the internal bounds `ℵ₁ ≤ add(𝒩) < add(𝒰𝒩) ≤ non(𝒩)` and `ℵ₂ ≤ add(𝒰𝒩)` and proves closure of universal nullity under unions of size at most `ℵ₁`. [FirstConclusion](FirstConclusion.lean) separately proves `add(𝒩) = ℵ₁` in the final model under ground CH. The strict inequality uses no CH assumption. See [SpectrumExtension](SpectrumExtension.lean) for the three successor cardinals in the product extension.

In [WitnessReduction](WitnessReduction.lean), `relative_to_gapWitness` transfers consistency from ZFC with the extra forcing-existence sentence `gapWitness`. This step allows externally ill-founded countable grounds. The theorem `witness_derivation_iff` states the criterion for deriving that extra premise in first-order ZFC. The results about the small-graph model and its elementary substructures do not cover every countable ground.

For the strict inequality, universal nullity quantifies over every atomless probability in the final model. The internal sets tested for nullity range over arbitrary subsets of Cantor space. The indexing set is the same for both statements about unions.

For the first coordinate alone, the [spectrum proof](SPECTRUM.md) has the following hypotheses. [HighExtension](HighExtension.lean) gives $\mathrm{cov}(\mathcal{UN})=\mathfrak c\ge\aleph_3$ without ground arithmetic hypotheses. Under ground CH, [SecondMinimum](SecondMinimum.lean) gives the first two levels. Assuming also $2^{\aleph_1}=\aleph_2$ in the ground, [paper_extension](PaperExtension.lean) proves all seven values of the main theorem in one well-founded generic extension. These arithmetic hypotheses are explicit parameters. The separate first-order program still requires `Derives (ZFC_GCH kpair_convention_l) witness`.
