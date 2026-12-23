# 普遍零测集的加性 · Additivity of universal nullity

[中文稿](Manuscript/separation-zh.pdf) · [中文源码](Manuscript/separation-zh.tex) · [English manuscript](Manuscript/separation-en.pdf) · [English source](Manuscript/separation-en.tex) · [Lean](../UniversalNull.lean)

[论文采用的 Lean 版本 · Lean revision cited in the paper](https://github.com/EgoFakeFantasy/InfinitaryCombinatorics/tree/5feef89d0edbfb3d9f6185696c25d3050620042c/Papers/Formalizations/UniversalNull)（`5feef89d0edb`） · [构造与编译 · Proof and build guide](PRODUCT.md) · [主定理 · Main result](https://github.com/EgoFakeFantasy/InfinitaryCombinatorics/blob/5feef89d0edbfb3d9f6185696c25d3050620042c/Papers/Formalizations/UniversalNull/SpectrumExtension.lean#L29-L88)

**[总目标、已证结论与剩余缺口 · Goal and remaining obligations](GOAL_AND_GAPS.md)**

## 中文

**形式化范围。** 中英文稿末尾均列出逐项代码链接。Lean 在同一个扩张中证明了七个基数值和性质 (S)。它直接分析覆盖，绕过了尚未形式化的性质 (L)。对于普通零集族，已验证的是并的外测度为正，原稿还给出外测度为一的结论。一致性结论使用 Lean 元理论。[仅从一阶 ZFC 出发的句法归约](SpectrumCertificate.lean) 尚缺地模强迫见证的推导。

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

下列记录按模块和开发阶段列出。早期段落中的待办内容只描述该阶段，当前证明范围与逻辑层次见[乘积证明导读](PRODUCT.md)。

### 稿件中更强的基数配置

在 YesMetaZFC 的一阶集合论语言中，令 $w=\omega$，$P=\mathcal P(w)$，以特征函数识别 Cantor 空间。$a,k,c$ 依次是 $w$ 的前三个后继基数，且 $|P|=c$。句子 `separation` 要求在同一模型中

$$
\operatorname{add}(\mathcal N)=a
<\operatorname{add}(\mathcal U_{\rm chart})=\operatorname{non}(\mathcal N)=k
<\operatorname{cov}(\mathcal U_{\rm chart})=\operatorname{cof}(\mathcal N)=\mathfrak d=c.
$$

这里明确写出图编码。每个 `Chart_d` 是从 Haar 余零 Borel 域到 $P$ 的单射，要求 Borel 集的像和原像均为 Borel 集。每个模型对自己的全部这类图量化。`Universal_d` 要求 Haar 零测，且每张图下的原像均 Haar 零测。Haar 零测沿用库中 `CantorMass.Null_d` 的任意小开覆盖定义。

| 稿件位置 | Lean 证明 | 范围 |
|---|---|---|
| 中文 §12，英文 §1 | [Main](Main.lean) · `derives_reduction` | 用 (S)、大集检测、一个至多 $k$ 的正测集和一个至多 $a$ 的无界零集族推出两项加性、均匀数和覆盖数。内部构造原像族并控制其大小。 |
| 中文 §§10、12，英文 §§1、5 | [Hulls](Hulls.lean) · `derives_hullLaw` | 为任意 Haar 零测集构造 Borel 零测外包。证明图判据等价于每张图各有一个 Borel 外包，其原像 Haar 零测。集合自身无需可测。 |
| 中文 §§9–11，英文 §5 | [Tests](Tests.lean) · `tag_bound`、`trace_of_cuts`、`ordinary_break` | 至多 $k$ 个点的标签在 $c$ 中有共同上界。由切点承诺推出 (S)，由开集测试推出正测和大集检测，由逃逸函数族推出普通零集族无界。 |
| 中文 §§10–12，英文 §§1、5 | [Calculation](Calculation.lean) · `derives_calculation` | 在模型内统一选择 Borel 外包，消除切点承诺中的 Borel 限制。用支配数下界及库中零测理想的比较定理推出余终数。证明 `configuration → separation`。 |
| 强迫转移 | [Forcing](Forcing.lean) · `derives_forcingStep`、`relative_of_witness` | 若同一偏序强制上述配置，则它强制分离句子。由强迫见证的对象证明和 ZFC 一致性推出扩充理论的一致性。 |
| 中文 §9 的起点 | [Ground](Ground.lean) · `countable_ground`、`relative_over_gch` | 从 ZFC 一致性经可构造宇宙和完备性得到可数 GCH 地模。证明所需的起始基数算术，允许在 ZFC + GCH 中构造强迫见证。 |
| 中文 §5，英文 §§6–7 的森林压缩 | [PrefixGroup](PrefixGroup.lean) · [PrefixSections](PrefixSections.lean) · [PrefixUniformForest](PrefixUniformForest.lean) · [PrefixJoin](PrefixJoin.lean) · [PrefixRuns](PrefixRuns.lean) | 构造全部有界分片前缀代换在森林完备化上的可数作用，证明双向保持逐键零测。对全随机代数中的有限柱细分计算布尔上确界，给出同步压缩尾测试。 |
| 中文 §5，英文 §7 | [Fatou](Fatou.lean) · [Preservation](Preservation.lean) · [Density](Density.lean) | 对象 ZFC 中证明可测截面的正测上极限、相对积和极限处的尾段保存、从局部上确界到全局不动矩形稠密性的推导。 |
| 中文 §6，英文 §§8–9 | [Support](Support.lean) · [Mixture](Mixture.lean) | 在模型内先逐点取支撑的并，再取轨道并。只须每个非零事件分别有检测它的支撑映射。证明所得值是到公共不动代数的投影。 |
| 中文 §6 初生状态 | [Birth](Birth.lean) · [Reverse](Reverse.lean) | 在对象 ZFC 内将两族交叉相容的有向约束同时扩为超滤子。对保持交和公共真值的布尔值映射，由稠密矩形和纯森林轨道覆盖推出反向正性，构造全部平移组成的支撑族并计算投影。 |
| 中文 §8，英文 §4 | [Rectangles](Rectangles.lean) · [Fixed](Fixed.lean) · [Insertion](Insertion.lean) · [Amalgam](Amalgam.lean) · [Generic](Generic.lean) | 对象 ZFC 中构造正部投影、同投影矩形偏序和插入的序同构。在模型语义下从嵌套矩形泛型恢复两侧泛型及其公共投影。 |
| 中文 §5，英文 §7 的截面论证 | [SectionApprox](SectionApprox.lean) · [FixedList](FixedList.lean) · [OldSections](OldSections.lean) · [ProjectionTest](ProjectionTest.lean) | 在模型内部先固定误差精度，再在正外测底集上固定一份允许的开闭近似清单。若单项误差测试及旧阈值测试均为旧事件的上确界，可在正截面事件下找到正测旧事件。 |
| 中文 §6 的森林与状态 | [AtBirth](AtBirth.lean) · [Branch](Branch.lean) · [Evaluation](Evaluation.lean) · [ReverseBirth](ReverseBirth.lean) | 在普通积构造森林作用并算出不动代数。由相容规则构造保持交和补的真值映射。对后续模型任意分支的泛型性为模型语义定理。 |
| 随机输入 | [FullRandom](FullRandom.lean) · [RandomName](RandomName.lean) · [CompactValue](CompactValue.lean) | 构造全随机偏序和完备化。单个正规名字逃逸全部旧零集测试，对每个旧闭集的树计算精确正则开真值。 |
| 中文 §6，英文 §§2、8 | [SampleChain](SampleChain.lean) · [SampleProduct](SampleProduct.lean) · [SampleMixture](SampleMixture.lean) · [FiniteState](FiniteState.lean) · [DenseState](DenseState.lean) | 用二值态的有限样本证明 ccc、独立矩形下的乘积和可数混合。由同一个内部超滤子构造严格正有限可加概率。稠密嵌入下保持给定样本极限的全部实数编码。 |
| 中文 §6，英文 §8 的反向商 | [KeyCount](KeyCount.lean) · [Detection](Detection.lean) · [ReverseQuotient](ReverseQuotient.lean) · [PanelToGrid](PanelToGrid.lean) | 初生森林乘积中数出可数作用。给定符合比较条件的第二个代数，证明它强制相对积在该坐标上的商完备化带有严格正有限可加概率。 |
| 中文 §8 的完备化 | [Square](Square.lean) · [CompletedInsertion](CompletedInsertion.lean) · [CorrectSquare](CorrectSquare.lean) · [Fibre](Fibre.lean) · [FibreState](FibreState.lean) | 单次插入的重结合布尔同构与两个外侧坐标的嵌入交换，相关方块保持投影。由忘却坐标映射构造两种商序的完备化同构，沿它搬运概率。 |

[PrefixReplacement](PrefixReplacement.lean) 允许源柱和目标柱深度不同。通过有界规则表数出全部分片代换，按共同的中间深度细分以证明复合封闭。森林上的两次逆像给出正向群作用。对任意选中的深度 $j$ 小胞，保留一个深度 $j+s$ 的柱，其余同深度柱全部作为源柱。每个目标点在对应保留柱中分配互异的尾部。把目标盒加深一次后，对其中所有元组、所有更深的共同层数，同时对调源柱与目标柱。下方有一个先于选区和目标而固定的正则开元。

[PrefixTests](PrefixTests.lean) 用同一层的有限字表、同一个群元和全随机代数中的实际柱事件构造每个尾段。[PrefixRuns](PrefixRuns.lean) 给出两个独立完备同态适用的计算。[RandomStep](RandomStep.lean) 构造实际两步偏序，在第一步扩张中重算全随机偏序，并把第一坐标的完备化完全嵌入。旧开闭集按前缀树延拓到扩张中的全部实数。[RandomRect](RandomRect.lean) 保持第一条件不变选取矩形。[RandomRectCover](RandomRectCover.lean) 在第一步泛型中取固定前缀，再把正子条件提升回地模两步序，得到有限覆盖律。[RandomSampling](RandomSampling.lean) 的 `RandomInput.derives_sampling` 在同一个完备化内给出所有开闭事件的取值图及与柱集的独立性。

[PrefixClopen](PrefixClopen.lean) 将旧随机代数的开闭部分接到上述取值图。[PrefixSampledForest](PrefixSampledForest.lean) 的 `Prefix.derives_sampledForest` 在实际两步完备化内构造非零交并证明 `Runs_d`，给出嵌入后的森林子代数上的具体移动图，同时允许将移动延拓到更大定义域。这里仅用旧开闭事件的有限覆盖律，不要求普通积稠密。[RandomFast](RandomFast.lean) 与 [ColumnAction](ColumnAction.lean) 另行处理任意随机截面上的作用。后续仍须在同一强迫图中保持取样名字和回避事件的对应。

[ForestRow](ForestRow.lean) 在深度 $n$ 用 $n\times\mathcal P(n)$ 记录并还原标签，证明逐槽比较等价于该层的森林序。[ForestProductTrials](ForestProductTrials.lean) 在对象模型内部对有限槽位集归纳。[ForestLevelState](ForestLevelState.lean) 把每组有向选择扩为整个森林完备化上的二值态。固定层的每个条件所在的正则开元都有正的频率下界。[ForestSamplingChain](ForestSamplingChain.lean) 的 `Forest.derives_samplingChain` 从带正频率样本的非平凡完备布尔代数出发，对其正部构造森林并证明森林和两步随机迭代的 ccc。各层目前允许使用不同的样本滤子。

[SampleMarginal](SampleMarginal.lean) 证明合并样本不降低各坐标的原频率下界。[SampleSchedule](SampleSchedule.lean) 先为各层固定下界，再对有限多层同步抽样。[SampleSelector](SampleSelector.lean) 用独立二进制输入的首个缺位选择一层。[SampleCopies](SampleCopies.lean) 为重复出现的二值态加自然数标号，使所有有限实验都能在同一集合上实现。[SampleCountable](SampleCountable.lean) 给出一般的可数合并定理。[ForestProbability](ForestProbability.lean) 将它用于森林，证明带正频率有向样本的标签偏序所生成的森林完备化有一个严格正有限可加概率，且保留正频率样本表示。

在 [Preservation](Preservation.lean) 中，`Q` 是加入目标随机输入之前的条件所在的子代数，`B` 是加入输入后的旧代数。压缩只要求对非零的 `Q` 元成立。`Runs_d` 用每个尾段的所有上界刻画落在该尾段的并以下。相对积情形从完备性构造不动因子到 `B` 的投影，使用投影可在 `Q` 中计算的条件来归一化矩形。极限情形允许旧阶段随条件变化。[MountedCompression](MountedCompression.lean) 已在相对森林的第一层全随机输入上验证压缩。应用到整个图时还须给出各个步骤相容的作用、输入事件与完全嵌入。

[RandomUniformCells](RandomUniformCells.lean) 在一个任意小开误差集外同时判定任意内部有限族的可测测试。[RandomResidualRate](RandomResidualRate.lean) 控制保留下来的正柱集余部中落入指定条件的比例。[RandomProbability](RandomProbability.lean) 给出完整随机代数上带样本表示的严格正有限可加概率。[RandomFibreGraph](RandomFibreGraph.lean) 复用 `ng_graph_l`，在第一步扩张内对幸存条件 $(p,s)$ 读取 $s^G$。[RandomQuotient](RandomQuotient.lean) 的 `RandomInput.derives_randomQuotient` 证明第一步强制实际二步商序的完备化具有这样的严格正概率，保留沿同构对应的实数编码。这里处理的是添加完整随机输入的商，未处理相对积在两个方向上的全部积分要求。

[EquivariantInsertion](EquivariantInsertion.lean) 在给定投影的条件下先固定插入图。对每组与投影相容的自同构，[GridMotion](GridMotion.lean) 在相对积上逐坐标作用，[RebracketMotion](RebracketMotion.lean) 证明两种结合次序及其完备化之间的等变性。公共因子可以有非平凡作用。这里没有要求不同标记的群彼此交换。完整图式的路径归纳和商状态保存仍须验证。

输入数依赖所选条件时，应先在原上层取共同底座投影并归一化矩形，再选定源柱和输入数，最后对这批输入使用 `extension_in_model`。`Works_d` 对抽象测试族的保存无法单独保证测试有压缩含义。例如只有恒等动作和全集事件的单个尾段即可平凡满足。具体测试必须编码所有下界之后的共同层数和同步代换。

`Birth.joint` 在取状态的模型内不要求旧布尔代数仍然完备。[StateName](StateName.lean) 通过最大原理选出一个正规名字，在任一强制约束相容的条件下给出联合超滤子。[StateTruth](StateTruth.lean) 用单元素集合的命中事件构造正则开真值图。`choose_and_read` 在所有含指定条件的泛型中读回同一个名字及真值图，允许约束族为新集合。

`Forest.atBirth` 的 `Compare_d` 在前缀扩张内要求第二个代数与第一个代数实际共用森林和标签子代数，并保持指定的上确界。需要在具体随机代数中实现这些条件，验证双向状态的积分等式。`Birth.evaluate` 使用两族相容规则，未断言所得映射保持任意上确界。

`Forest.derives_reverseQuotient` 的第一个代数 $A$ 是森林与标签偏序的普通积的完备化。第二个代数 $B$ 须满足上述共用和保并条件，并给出可数作用，其不动代数为 $U$。在这些前提下，[TwoTranslates](TwoTranslates.lean) 和 [PullbackState](PullbackState.lean) 把两次平移变成同一扩张中的二值态。[DrawPanel](DrawPanel.lean) 用互不相交的柱集给每个映射分配正权重。[SampledQuotient](SampledQuotient.lean) 在 $B$ 的泛型扩张中完成 $Q=\{a\in A:\pi_U(a)\in G_B\}$ 的正则开代数。[CheckedGrid](CheckedGrid.lean) 和 [GridState](GridState.lean) 把该结论转到地模相对积 $A\times_U B$ 的实际商序。这个商使用有限键置换作用。[ForestInstallation](ForestInstallation.lean) 和 [ForestSampling](ForestSampling.lean) 构造了相对森林和取样嵌入。仍须在同一组代数上同时实现双向状态并验证后续保存。

[UnitInterval](UnitInterval.lean) 用闭区间给出单位区间实数编码。对每个正整数 $n$，第 $n$ 项 $k$ 表示 $[k/n,(k+1)/n]\cap[0,1]$。任意两项有共同有理点，区间长度趋零。加法要求在每一精度用同一有限分母的两个不交部分及其并同时见证三个区间。第零项没有精度要求。[SumLimit](SumLimit.lean) 通过同一超滤子中的有限交给出这些见证。[PositiveLimit](PositiveLimit.lean) 证明零、单位和严格正性。[DenseProbability](DenseProbability.lean) 的 `Samples.derives_representation` 从满足其中概率条件的状态构造样本表示，`Samples.derives_denseProbability` 给出沿稠密嵌入的概率延拓。

`Compression.projectionTest` 的底和截面各使用一个内部 Cantor 空间。候选清单可逐项受限，使用时须证明可在规定坐标上任意精度近似。结论是在正截面事件以下模零找到正测旧事件。应用到带前缀的各层时，仍须证明这些截面计算给出的不动代数就是指定嵌入的像。

以下三个证明使用 Lean 的 mathlib 测度空间。它们不调用模型内部的自然数或 Borel 码。

* [Transport](Transport.lean) 的 `conull_chart` 对任意两个无原子标准 Borel 概率空间构造余零单射图，保持任意子集的外测度。`universal_iff_charts` 证明全部无原子概率与全部图测试的等价。`recode_sampler` 由零测纤维给出一张在所有测试之前固定的图。
* [Synchronous](Synchronous.lean) 的 `no_escape` 从源柱覆盖、逐柱条件概率搬运和任意晚的同步代换推出同时回避事件为零。读出映射只需保持零集的原像。应在指定盒的原始 Borel 空间上取正测分割和事件的 Borel 代表。柱分割未必生成完备化后的 σ 代数。
* [RandomExtension](RandomExtension.lean) 的 `extend_state` 从生成环上的相容有限可加数据构造测度与 Radon–Nikodym 密度。各个等式分别几乎处处成立。

### 任意无原子测度与末段计算

[BorelLaw](BorelLaw.lean) 在模型内部用可加性、从下连续性及单点零测刻画无原子 Borel 概率。实数用闭区间编码，比较时允许编码不同。[CutMass](CutMass.lean) 把测度小于给定值的开闭初段取并，利用分离性和单点零测证明所得开集的测度恰为该值。[InverseQuantile](InverseQuantile.lean) 给出余零 Borel 集上的双向保测图。[CoinLaw](CoinLaw.lean) 从全随机代数构造公平硬币概率，验证每个有限层的柱集质量和开覆盖零测判据。[AllProbabilities](AllProbabilities.lean) 的 `Laws.derives_allProbabilities` 证明 `Universal_d` 等价于对模型中每个无原子 Borel 概率存在 Borel 零测上包络，包络可以依赖于测度。[MeasureSeparation](MeasureSeparation.lean) 将这些量词直接写入了最终的加性和覆盖数陈述。

[FiniteFixed](FiniteFixed.lean) 处理初始森林和有限多个输入的不动代数。[RandomSquare](RandomSquare.lean) 在公共底扩张中处理给同一个强迫追加全随机点的方块，旧随机代数的映射先于第一坐标概率选定。该结论包含严格正状态的商延拓。[Endgame](Endgame.lean) 将最终要求缩减至基数窗口、小迹、可分离取样器的命中、支配数下界及一族旧函数的逃逸。

### 合并强迫与标记

[PreparationWindow](PreparationWindow.lean) 在同一扩张中把基数保存、名字计数和旧函数族逃逸接到末段计算。[PetalDelta](PetalDelta.lean) 给出有序 Δ 系统所需的有界支持选择定理。[PetalChain](PetalChain.lean) 据此将链条件化为两片同型支持的相容性。

[CohenSymmetric](CohenSymmetric.lean) 在同一个乘积完备化中构造可数自同构群、无界函数和零测标记。群的不动代数恰是旧坐标的像。[CombinedTrace](CombinedTrace.lean) 在满足捕获与标记假设的合并强迫中证明小迹结论。它使用开集的逐层闭开近似，允许各点在不同深度才被覆盖。[FastPreservation](FastPreservation.lean) 处理有稠密矩形的延拓与有稠密旧层的直接极限。

[RandomFast](RandomFast.lean) 给所有旧标记构造同一个完整随机扩张。提升后的群作用固定随机输入，作用于任意截面的名字。[ColumnAction](ColumnAction.lean) 证明它与实际嵌入交换且反映不动点。新正条件的编号保留全部旧编号。[RandomMark](RandomMark.lean) 在新不动代数的任意回答表下证明无界性保存。

### mathlib 中的不动事件

[FixedSections](FixedSections.lean) 用可数生成代数、对称差逼近和 Borel–Cantelli 引理恢复随机截面。若群只作用在底上，`fixed_fibres` 证明不动事件恰好可以由底的不动 σ 代数与随机坐标共同表示。底层只需一个对可数交封闭的滤子，因而可先按余稠集判断底点，再按概率零集判断截面。这里的余稠集指可数多个稠密开集之交的超集。

[DiagonalDensity](DiagonalDensity.lean) 的 `single_input` 允许群同时移动一个输入和底点。它从柱的拼接、归一化概率搬运、标签细分和生成滤过等条件，证明不动事件是其下所有取样事件在商序中的最小上界。标签集可以不可数。[ForestCategory](ForestCategory.lean) 的 `placement_of_basis` 将 Baire 空间里的拼接要求归约到基本开条件。具体森林的几何条件和迭代商与强迫完备化的对应仍待验证。

[具体森林](ForestBoxes.lean) 以紧空间的开闭集为标签。由[前缀交换](KeyExchange.lean) 生成的可数群同时作用于森林和输入。[有限拼接](ForestGluing.lean) 和[条件概率搬运](ForestLaw.lean) 解除 `KeyFiltration.fixed_one` 中剩余的几何假设。`ConcreteForest.fixed_forest` 对任意严格正的键分布和独立同分布的严格正二值位成立。

[有限元组](ForestTuples.lean) 实现联合搬运、排除碰撞及从一个不交柱盒推广零性。[取样](ForestGrid.lean) 证明每个给定的稠密标签族在余稠多的森林上被所有互异输入元组命中，指定键允许重复。[有限输入定理](ForestFinite.lean) 的 `fixed_many` 给出任意有限个输入的不动事件与标签生成事件的等价。证明用[带固定柱的提取](ForestExtract.lean) 做归纳，始终在选定森林之后拆分随机输入。

[布尔值状态](SamplerState.lean) 与[正性支撑](StateSupports.lean) 给出相容要求的共同延拓和两次群平移的支撑计算。[有向极限](DirectedChargeExtension.lean) 处理一般有限可加概率。[积分](ChargeIntegral.lean) 从旧布尔代数的有限可加概率构造同一个函数积分。[随机输入扩张](ChargeRandomSections.lean) 在给定相容截面表示时保持全部旧值，[对角读法](RandomState.lean) 用 Radon–Nikodym 导数核对测试积分。

[表的搬运](TableShift.lean)和[安装](TableInstallation.lean)给出前缀搬运、细网格及双向测试。[联合概率分解](ChargeDisintegration.lean)用交值构造输入侧测度。[独立扩张](IndependentCharge.lean)从两个布尔代数上的有限可加概率出发，在任意两个非零因子的像相交非零时构造满足乘积矩形公式的共同延拓。输入边缘来自概率测度时，逐事件几乎处处读回旧常数，无需逐超滤子解释名字。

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

undefined

undefined

undefined

undefined

undefined

undefined

undefined

undefined

undefined

undefined

undefined

undefined

undefined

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

### 两个目标的边界

[强迫构造](MATHLIB_SEPARATION.md#the-forcing-argument)中的不动代数、商概率、路径一致性和捕获均用于 `cardinalGap_top`。这个推导只比较两个理想的加性。

若另走原稿的对象层推导路线，还需在对象理论中构造满足配置要求的强迫，并完成 `Derives (ZFC_GCH kpair_convention_l) witness`。

`consistency_transfer` 的前提是 ZFC 加配置的一致性。`relative_of_witness` 的首个参数仍需构造。二者都没有单独给出从 ZFC 一致性到论文主定理的一致性证明。

## English

**Scope of verification.** The closing note in each manuscript links to the checked statements. Lean proves all seven values and (S) in one extension. The proof uses a direct covering argument and leaves (L) unformalized. The verified Haar null family has a union of positive outer measure. The paper also gives a family whose union has outer measure one. Consistency is proved in Lean's metatheory. The [syntactic reduction](SpectrumCertificate.lean) still requires a first-order ZFC derivation of the ground forcing witness.

For [Goto's Question 6.3](https://arxiv.org/abs/2607.12936v4), start with the [mathlib proof guide](MATHLIB_SEPARATION.md) and [ProjectConclusion](ProjectConclusion.lean). The theorem `project_extension` realizes `CantorMass.Add_d` and `MeasureAdd_d` in one generic extension, with the Haar additivity strictly smaller. Universal nullity quantifies over all atomless Borel probabilities there. The theorem `set_project_top` gives value one for the closed sentence using the original predicates on an explicit set forcing. The theorem `project_consistency` proves consistency of the extended theory in Lean's metatheory. [ProjectCalibration](ProjectCalibration.lean) checks the ordinary two-valued interpretation. The scope of the separate first-order derivations is described below.

**All seven values in one extension.** The [product proof](PRODUCT.md) uses no ambient cardinal arithmetic assumptions. [full_spectrum_extension](SpectrumExtension.lean) gives the first three uncountable cardinals and the seven values, property [(S)](SmallTrace.lean), the ordinary null counterexample and the universal union theorem. The [membership isomorphism](GenericComparison.lean) identifies the name quotient with the transitive range of evaluation for the same generic. The consistency statement uses Lean's metatheory. The [ground certificate](SpectrumCertificate.lean) holds in the small-graph model and the reflected ground. A derivation of the certificate in first-order ZFC remains a separate question.

For the first coordinate alone, the [spectrum proof](SPECTRUM.md) has the following hypotheses. [HighExtension](HighExtension.lean) gives $\mathrm{cov}(\mathcal{UN})=\mathfrak c\ge\aleph_3$ without ground arithmetic hypotheses. Under ground CH, [SecondMinimum](SecondMinimum.lean) gives the first two levels. Assuming also $2^{\aleph_1}=\aleph_2$ in the ground, [paper_extension](PaperExtension.lean) proves all seven values of the main theorem in one well-founded generic extension. These arithmetic hypotheses are explicit parameters. The separate first-order program still requires `Derives (ZFC_GCH kpair_convention_l) witness`.

The entries below describe individual stages, including their local hypotheses at the time. The [proof guide](MATHLIB_SEPARATION.md) records which dependencies are discharged by later constructions.

[SamplerState](SamplerState.lean) extends compatible Boolean-valued requirements. [StateSupports](StateSupports.lean) computes the support of the reverse reading under the two group actions. [DirectedChargeExtension](DirectedChargeExtension.lean) extends coherent charges across a directed limit. [ChargeIntegral](ChargeIntegral.lean) realizes each charge as one additive integral on functions of ultrafilters. [ChargeRandomSections](ChargeRandomSections.lean) uses that integral and [RandomState](RandomState.lean) to extend old values given a compatible section presentation. Such a presentation for the actual forcing names is still required.

[TableShift](TableShift.lean) and [TableInstallation](TableInstallation.lean) implement prefix transport, fine partitions and tests in both directions. [ChargeDisintegration](ChargeDisintegration.lean) derives a measure on input tests for each joint event. [IndependentCharge](IndependentCharge.lean) constructs a joint charge with product rectangle values when every pair of nonzero factors has nonzero intersection in the target. With a probability input marginal each old event reads back as its original constant almost everywhere. Exceptional sets can depend on the event.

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

[ForestLaw](ForestLaw.lean) proves `ConcreteForest.fixed_forest` for the concrete clopen-labelled forest over a compact space. The countable group acts simultaneously on the forest and one random input. The key and bit laws have full support and the bits are independent and identically distributed. [ForestGluing](ForestGluing.lean) and the conditional distribution of the tail discharge the hypotheses of [KeyFiltration](KeyFiltration.lean).

[ForestTuples](ForestTuples.lean) proves joint transport on disjoint cylinders and the local-to-global nullity theorem. [ForestGrid](ForestGrid.lean) proves dense-family meeting and positivity with prescribed, possibly repeated keys. [ForestFinite](ForestFinite.lean) proves `ConcreteForest.fixed_many` for arbitrary finite tuples. The result concerns measurable events in the iterated category and probability order. The identification with the actual relative forcing completion remains open.

### How the finite-input argument works

The Lean proof uses induction on the number of inputs. It keeps a finite union of protected cylinders throughout the induction. The stabilizer fixes them pointwise. A local event on the tuple rectangle is required to be invariant only when both the tuple and its image lie on that rectangle. A basic witness consists of forest constraints on the protected region and a tuple of nonempty labels read by the moving inputs.

1. With no inputs, move a condition away from any other condition outside the protected region. The Baire property then removes the exterior constraints.
2. Separate the last input by Fubini inside each fixed forest. Some positive threshold is exceeded on a positive set of earlier inputs. Protect the last cylinder and apply the induction hypothesis to this event. Partition that cylinder at the terminal level of the resulting forest condition.
3. Suppose every terminal piece admits a low average under every strengthening of the shared constraints. For each piece in turn, apply the induction hypothesis with just that piece added to the protected region. Keep the stronger shared requirements for the next step. Save the local requirements separately. The pieces are disjoint, so these saved requirements can all be imposed together. The finite weighted average then contradicts the original strict lower bound.
4. Transport the surviving lower bound to all subcylinders while fixing the older input rectangle and the protected region. Martingale convergence yields membership almost everywhere wherever the surviving label is read. This gives the successor step.
5. A single disjoint rectangle suffices. The tuple action preserves null sets, and countably many translates cover distinct inputs. The collision set is null. The order used here has the residual quantifier outside the probability quantifier throughout.

The mathlib development treats the two actions separately. [FixedSections](FixedSections.lean) recovers sections over the invariant σ-algebra when the random coordinate stays fixed. [DiagonalDensity](DiagonalDensity.lean) characterizes the invariant events for one moving input, conditional on the stated cylinder geometry. [ForestCategory](ForestCategory.lean) reduces the placement condition to basic opens in a Baire presentation. Identifying the actual forest forcing with this presentation remains open.

The current milestone constructs the [relative forest](ForestInstallation.lean), identifies the [fixed algebra](ForestFixed.lean) of its completion $Y$ and proves [compression](MountedCompression.lean) for the first full random layer. The [remaining obligations](GOAL_AND_GAPS.md) include identifying the fixed algebra after adjoining the sampling point and preserving the two readings in a single diagram.

This is a partial object-theory formalization of the manuscript addressing [Goto, Question 6.3](https://arxiv.org/abs/2607.12936v4). The displayed formula above is the target of the calculation. All parameters, families, covers and maps belong to one model. The paper's two editions order the material differently.

* [Main](Main.lean) formalizes the cardinal argument in English §1 under the trace and detection hypotheses and two ordinary null-ideal witnesses.
* [Hulls](Hulls.lean) constructs Borel null supersets by internal choice and proves the equivalence of the preimage test and the Borel hull test for charts. A chart is an injective Borel transport on a Haar-conull Borel domain with Borel images.
* [Tests](Tests.lean) and [Calculation](Calculation.lean) handle consequences of the final-model tests in English §5. They bound tags, uniformize the hulls of the entire family, convert localization failure to an unbounded null family and calculate the dominating number and null cofinality. The sample and its chart are fixed before the open test.
* [Forcing](Forcing.lean) transfers the calculation through the same forcing order. The conditional consistency theorem requires a derivation of a nonempty order forcing all the hypotheses together.

* [Ground](Ground.lean) obtains a countable GCH ground from consistency of ZFC. The construction can therefore start from GCH.
* [Fatou](Fatou.lean), [Preservation](Preservation.lean) and [Density](Density.lean) prove recurrence, Boolean preservation through fixed factors and limits, and the passage from local joins to density. Compression is required on the upper algebra before adjoining the target inputs. For a fixed factor its projection to the old algebra must be computable there before adding those inputs.
* [Support](Support.lean) and [Mixture](Mixture.lean) identify the projection obtained by joining a family of supports and then saturating under the action. [Rectangles](Rectangles.lean), [Fixed](Fixed.lean), [Insertion](Insertion.lean) and [Amalgam](Amalgam.lean) construct positive parts, relative products and the insertion isomorphism. [Generic](Generic.lean) recovers the two generic filters semantically.

* [Birth](Birth.lean) builds a two-valued state containing two directed families with positive cross meets. The old algebra need not remain complete. [StateName](StateName.lean) selects a single normalized name by the maximum principle. [StateTruth](StateTruth.lean) constructs its graph of regular open membership values and reads it in every generic extension through the specified condition.
* [AtBirth](AtBirth.lean) constructs the ordinary forest product and computes its fixed algebra. [Branch](Branch.lean) proves genericity at arbitrary later branches at the model level. [Evaluation](Evaluation.lean) produces a Boolean homomorphism from compatible rules. [ReverseBirth](ReverseBirth.lean) obtains the reverse support calculation under shared-subalgebra and join hypotheses. The comparison with the random algebra still needs these hypotheses and the integral identities.
* [FullRandom](FullRandom.lean) realizes the full random order and completion. [CompactValue](CompactValue.lean) computes the regular open value of membership in every old closed tree for a single normalized name escaping all old null tests.
* [PrefixReplacement](PrefixReplacement.lean), [PrefixGroup](PrefixGroup.lean) and [PrefixSections](PrefixSections.lean) construct the countable action of bounded piecewise prefix replacements on the forest completion. Prefix lengths may change. The maps preserve sectionwise nullity of arbitrary subsets in both directions.
* [PrefixUniformForest](PrefixUniformForest.lean) fixes a positive forest lower bound before the choice of regions. Reserve one deep cylinder per selected cell. Put distinct target centres in the reserved cylinders and exchange the source and target cylinders simultaneously. One threshold works for the entire resulting box.
* [RandomStep](RandomStep.lean) and [RandomSampling](RandomSampling.lean) append full random forcing recomputed in the first extension. The first coordinate embeds completely. An old clopen is interpreted on all new reals by its prefix tree. [RandomRect](RandomRect.lean) imposes a nonempty clopen at any given first condition. [RandomRectCover](RandomRectCover.lean) lifts a refinement in one member of a finite cover back to the two-step order.
* [PrefixJoin](PrefixJoin.lean) computes finite pattern joins. [PrefixRuns](PrefixRuns.lean) treats independent complete homomorphisms. [PrefixSampledForest](PrefixSampledForest.lean) proves the base compression inequality in the actual two-step completion using only the clopen evaluation relation. It constructs the moves on the image of the forest algebra. [RandomFast](RandomFast.lean) and [ColumnAction](ColumnAction.lean) handle arbitrary random sections. The remaining task is to preserve the sampling names and avoidance events throughout one diagram.
* [ForestRow](ForestRow.lean) identifies each level with a finite product of labels. [ForestProductTrials](ForestProductTrials.lean) uses internal finite induction to sample all slots. [ForestLevelState](ForestLevelState.lean) produces a panel of two-valued states on the completion for each format. [ForestSamplingChain](ForestSamplingChain.lean) proves ccc of the forest and its two-step random iteration given positive sample frequencies on the label algebra.
* [SampleCountable](SampleCountable.lean) blends countably many panels with different filters, using fixed lower bounds, an independent selector and tagged copies of states. [ForestProbability](ForestProbability.lean) constructs one strictly positive finitely additive probability on the forest completion given positive-frequency trials of directed label sets. The output includes a sample representation.
* [RandomProbability](RandomProbability.lean) constructs a strictly positive finitely additive probability with a sample representation on the full random completion. [RandomFibreMap](RandomFibreMap.lean) uses the internal evaluation graph on the surviving two-step conditions. The map is onto and reflects compatibility. [RandomQuotient](RandomQuotient.lean) proves that the first forcing forces a strictly positive probability on the recompleted fibre, with exact codes transferred along the Boolean isomorphism.
* [ProjectionTest](ProjectionTest.lean) finds a positive old event below the event of positive sections, modulo null sets, for an internal Cantor base and Cantor fibres. [FixedList](FixedList.lean) allows separate restrictions on each clopen choice. The application needs density of the allowed approximants, the old joins for single tests, the old threshold tests and the identification of the section projection in the forcing product.
* [CompletedInsertion](CompletedInsertion.lean) proves that the Boolean isomorphism of the two completions commutes with the embeddings of both outer coordinates in one insertion. [EquivariantInsertion](EquivariantInsertion.lean) lifts compatible automorphisms to the relative products. The rebracketing isomorphism and the intermediate embedding intertwine the induced motions on the completions. The diagram is chosen before the motions.
* [CorrectSquare](CorrectSquare.lean) verifies preservation of projections in the associated squares. [Fibre](Fibre.lean) proves the dense map between quotient orders. [FibreState](FibreState.lean) transports a probability along the resulting isomorphism of completions in the model containing the filter.
* [FiniteState](FiniteState.lean) turns positive finite sample frequencies into a strictly positive finitely additive probability using one internal ultrafilter. [UnitInterval](UnitInterval.lean) encodes values by compatible closed rational intervals of mesh $1/n$. For addition, a common finite denominator witnesses all three intervals at each precision. [DenseState](DenseState.lean) preserves the exact codes of a given sample limit along a dense inclusion. This requires a representation of the initial state.
* [ReverseQuotient](ReverseQuotient.lean) constructs the ordinary forest product $A$ with a countable action from finite key permutations. Under the shared-factor and join conditions on a second algebra $B$ with a countable action fixing precisely $U$, [Detection](Detection.lean) and [SampledQuotient](SampledQuotient.lean) identify the surviving conditions using a single family of maps. [PanelToGrid](PanelToGrid.lean) proves that $B$ forces a strictly positive finitely additive probability on the completion of the actual fibre of $A\times_U B$. [ForestSampling](ForestSampling.lean) specifies the sampling embedding. Both states must still be realized on the same system and preserved by later operations.

The mathlib results cover chart representation of arbitrary atomless standard Borel probabilities on all subsets and recoding of many-to-one samplers with null fibres ([Transport](Transport.lean)), synchronous compression with source weights ([Synchronous](Synchronous.lean)) and extension of compatible contents to densities, with each identity holding almost everywhere ([RandomExtension](RandomExtension.lean)).

[AllProbabilities](AllProbabilities.lean) proves the representation in object ZFC. It uses [CutMass](CutMass.lean) and [InverseQuantile](InverseQuantile.lean) for arbitrary atomless Borel probabilities and [CoinLaw](CoinLaw.lean) to identify the fair-coin null ideal. [MeasureSeparation](MeasureSeparation.lean) states additivity and covering with the full outer measure quantifier. [FiniteFixed](FiniteFixed.lean) gives the initial fixed algebras for finite lists of inputs. [RandomSquare](RandomSquare.lean) extends each strictly positive state over a common full random coordinate after passing to the common base.

[PreparationWindow](PreparationWindow.lean) combines cardinal preservation, name counting and escape by ground-model functions in one extension. [PetalDelta](PetalDelta.lean) and [PetalChain](PetalChain.lean) reduce the chain condition to compatibility for two ordered petals of the same type. [CohenSymmetric](CohenSymmetric.lean) constructs the countable action, the unbounded function and the null markers on one product completion. The fixed algebra is exactly the old coordinate. [CombinedTrace](CombinedTrace.lean) proves the small-trace conclusion from capture and the marker hypotheses, using clopen layers of open sets. [FastPreservation](FastPreservation.lean) preserves the required unboundedness at dense rectangle extensions and direct limits.

[RandomFast](RandomFast.lean) constructs one full random step for all old marks. The action fixes the random input and acts on names for arbitrary sections. [ColumnAction](ColumnAction.lean) proves commutation with the actual embedding and reflection of fixed points. The new positive labels keep all old names. [RandomMark](RandomMark.lean) proves preservation against all response tables from the new fixed algebra.

For the first-order proof reduction, `relative_of_witness` still takes an argument of type `Derives (ZFC_GCH kpair_convention_l) witness`. The [Boolean proof](MATHLIB_SEPARATION.md) of the inequality alone needs no such premise.

## 验收 · Verification

在仓库根目录运行。第一条单独构建主定理，后两条用于项目和整库验收。
Run at the repository root. The first command builds the final theorem. The remaining commands cover the project and full repository.

```powershell
lake build Formalizations.UniversalNull.SpectrumExtension
lake build Formalizations.UniversalNull
./verify.ps1
```

[展开陈述 · Expanded checks](../../../CheckFormalizations.lean) · [公理审计 · Axiom audit](../../../Audit.lean)
