# 普遍零测集的加性 · Additivity of universal nullity

[中文稿](Manuscript/separation-zh.pdf) · [中文源码](Manuscript/separation-zh.tex) · [English manuscript](Manuscript/separation-en.pdf) · [English source](Manuscript/separation-en.tex) · [Lean](../UniversalNull.lean)

**[总目标、已证结论与剩余缺口 · Goal and remaining obligations](GOAL_AND_GAPS.md)**

## 中文

本项目部分形式化了针对 [Goto, Question 6.3](https://arxiv.org/abs/2607.12936v4) 的分离稿。论文中的主定理仍有未形式化的证明义务。两种语言的稿件章节顺序不同。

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

### 仍需证明

[相对森林](ForestInstallation.lean) 已与给定前缀连接。[不动代数定理](ForestFixed.lean) 确定的是森林完备化 $Y$ 的不动部分。[压缩定理](MountedCompression.lean) 适用于其上的第一层全随机输入。加入取样随机点后还要识别新的不动代数，详见[第 5、6、8 节的缺口](GOAL_AND_GAPS.md)。

主缺口是 `Derives (ZFC_GCH kpair_convention_l) witness`。需贯通取样数据在后续对角步骤、公共积和极限处的保存，完成两个方向的状态恒等式及指定副本的插入，并构造满足链条件与捕获要求的准备强迫和同一个末段强迫。

`consistency_transfer` 的前提是 ZFC 加配置的一致性。`relative_of_witness` 的首个参数仍需构造。二者都没有单独给出从 ZFC 一致性到论文主定理的一致性证明。

## English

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

The outstanding derivation is `Derives (ZFC_GCH kpair_convention_l) witness`. It requires preservation of the sampler and both state identities under the later operations, insertion of the prescribed copy, and the preparation and final order forcing all tests together. Relative consistency remains conditional.

## 验收 · Verification

在仓库根目录运行下列命令。Run at the repository root.

```powershell
lake build Formalizations.UniversalNull
./verify.ps1
```

[展开陈述 · Expanded checks](../../../CheckFormalizations.lean) · [公理审计 · Axiom audit](../../../Audit.lean)
