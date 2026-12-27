# 连续统与方括号划分 / The continuum and square-bracket partitions

**Haoxuan Ye**

[中文论文](Manuscript/bracket-zh.pdf) · [中文源码](Manuscript/bracket-zh.tex) · [English paper](Manuscript/bracket-en.pdf) · [English source](Manuscript/bracket-en.tex) · [Lean](../CHBracket.lean)

## 中文

**强 Ramsey 版入口** · [StrongQuestion.lean](StrongQuestion.lean) 的 `question_10_1_from_embeddings` 只假设 ZFC 加上“存在一个 strongly Ramsey 基数”的一致性，采用 Gitman 的初等嵌入定义。`question_10_1_expanded` 直接列出原题及其否定在 ZFC 上的两个一致性和两个不可导结论。`question_10_1_counterexample` 给出连续统为 $\aleph_2$ 时的反例和最优两色界。

### 与公开稿的对应

[《A Two-Color Bound for Pairs at the Second Uncountable Cardinal》](https://hexagonmath.org/2612.08403v1) 的定理 1.1 从可测基数出发。这里收录该版本的 Lean 证明和中英文稿，覆盖论文所述迭代、所有有限着色名字的两色界和可数着色的模三遗漏。Lean 附录进一步形式化了公开稿第 9 节中从 strongly Ramsey 基数出发和只要求可数封闭性的两个版本。

原问题见 Todorčević 与 Zhang 的 [Stepping up to higher dimensions](https://arxiv.org/abs/2611.35292) 第 10 节，问题 10.1。用 $R$（论文中记为 $S$）表示存在一个着色 $c:[\omega_2]^2\to\omega$，使每个势为 $\aleph_1$ 的子集都出现所有自然数颜色。问题问 $\neg\mathrm{CH}\Rightarrow R$ 是否成立。

[Independence.lean](Independence.lean) 的 `Object.independence` 在 Lean 的环境宇宙中假设存在一个不可数基数 $\kappa$，其初始序数上有非主的 $\kappa$ 完备超滤子。结论同时包含以下三项。每项都给出正反两种扩展的一致性，以及对应句子及其否定均不可导。

| YesMetaZFC 中的理论 | 未决定的句子 |
| --- | --- |
| $\mathrm{ZFC}+2^{\aleph_0}=\aleph_2$ | $R$ |
| $\mathrm{ZFC}+\neg\mathrm{CH}$ | $R$ |
| $\mathrm{ZFC}$ | $\neg\mathrm{CH}\Rightarrow R$ |

[QuestionSentence.lean](QuestionSentence.lean) 用纯集合论语言写出 `strong`、`ch` 和 `question`。颜色关系在不同顶点上对称且唯一，子集和颜色均在模型内量化。[Statement.lean](Statement.lean) 的 `question_iff` 另行核对基础库的方括号记号。下节从 strongly Ramsey 理论的句法一致性出发，处理无序对上的函数。

### 原稿的句法一致性归约

原稿附录中列为待形式化的相对一致性公式现已由 [MeasurableRelative](MeasurableRelative.lean) 的 `Object.Joint.measurable_con` 证明。它只假设 $\mathrm{Con}(\mathsf{ZFC}+\text{存在可测基数})$，结论为 $\mathrm{Con}(T+R)\land\mathrm{Con}(T+\neg R)$，其中 $T=\mathsf{ZFC}+2^{\aleph_0}=\aleph_2$。`measurable_independence` 同时给出上表三项。

### 只假设强 Ramsey 理论一致

[StrongRelative](StrongRelative.lean) 是第 9 节相对一致性证明的入口。记 $T=\mathsf{ZFC}+$“存在 strongly Ramsey 基数”。[StrongSentence](StrongSentence.lean) 定义了单个一阶句子 `hasStronglyRamsey`，并在完整小图宇宙中核对其与 Gitman 嵌入定义的等价性。

| `Object.Joint` 下的定理 | 结论 |
| --- | --- |
| `strong_derivation` | $T$ 证明存在一个集合力迫，使 $2^{\aleph_0}=\aleph_2$ 且每个有限着色都有 $\aleph_1$ 大小的至多两色集。 |
| `relative_extension` | 从 $\mathrm{Con}(T)$ 得到一个可枚举的 $T$ 模型和满足 `negative` 的泛型扩张。 |
| `relative_independence` | 从 $\mathrm{Con}(T)$ 得到正反理论各自的一致性、固定连续统时 $R$ 的独立性，以及原题蕴涵在 ZFC 上的独立性。 |
| `strong_alternatives` | $T$ 证明两种答案各自可以通过集合力迫得到。 |
| `relative_fork` | 从 $\mathrm{Con}(T)$ 得到同一可枚举地模型上的正反两个泛型扩张。 |
| `relative_diagram` | 从 $\mathrm{Con}(T)$ 得到连续两次扩张，复合嵌入对应于原地模型的一次力迫，三条嵌入都不增加序数。 |

`Consistent` 和 `Derives` 是 YesMetaZFC 的一阶句法谓词。[StrongAlternatives](StrongAlternatives.lean) 和 [StrongDiagram](StrongDiagram.lean) 允许地模型外部非良基，读名、有限历史和融合均按模型自己的自然数进行。要得到传递地模型，见下文从实际大基数出发的 `ground_and_extensions`。

按依赖逆向阅读，可从 `strong_derivation` 到 `graded_selection`，再看 [MixedSelection](MixedSelection.lean) 的 `selection_fronts` 和 [MixedRegisters](MixedRegisters.lean) 的 `registers`。仓库根目录的 `CheckFormalizations.lean` 单独检查这些声明的类型与公理依赖。

### 原题的函数写法

从 [PairResult](PairResult.lean) 的 `Object.Unordered.independence` 可以直接读出上表三项，第二项使用 YesMetaZFC 自带的 `ZFC_not_CH`。在这一写法中，着色是模型内的集合函数 $F:E\to d$，其中 $E$ 恰好由 $\omega_2$ 的二元子集组成。$A$ 见到颜色 $n$ 的条件是存在 $u\in E$ 使 $u\subseteq A$ 且 $F(u)=n$。

* [PairSpace](PairSpace.lean) 和 [FunctionGraph](FunctionGraph.lean) 由对称关系得到该函数。[OrderedGraph](OrderedGraph.lean) 反向构造关系，给对角线填入任意指定颜色。[PairSpectrum](PairSpectrum.lean) 证明两种构造在每个子集上保留全部实际出现的颜色。[PairSentences](PairSentences.lean) 在 ZF 中推导出相应语句的等价性。
* [PairIteration](PairIteration.lean) 的 `Object.Unordered.iteration` 在同一布尔代数中固定地模型 $\omega_1$ 和 $\kappa$ 的名字，处理所有有限着色函数、二色全谱和可数全谱的失败。
* [GraphSpectrum](GraphSpectrum.lean) 的 `Native.literal` 将原题语句在 YesMetaZFC 完整小图宇宙中的真值与 [Statement](Statement.lean) 的 `Question` 对应。[GraphFinite](GraphFinite.lean) 覆盖所有 `Fin n`，[GraphStatements](GraphStatements.lean) 检查连续统和二色版本。这里用的是所有子集和所有图，见 [GraphPaint](GraphPaint.lean)。
* [GraphMeasure](GraphMeasure.lean) 的 `Native.measurable_iff` 在同一宇宙中把 `MeasureAt` 的存在性与 YesMetaZFC 的 `Measurable_d` 逐个基数对应。`Native.independence` 可直接接受该宇宙满足“存在可测基数”的证明。
* [RemainderMap](RemainderMap.lean) 和 [MissingClass](MissingClass.lean) 在 ZF 中对着色函数逐值取余。先固定一个 $A$ 和 $r<3$，再对模型中的每个 $q\in\omega$ 证明 $3q+r$ 没有出现。[GraphResidues](GraphResidues.lean) 的 `Native.literal_residues` 核对这个量词次序。[ExactCounterexample](ExactCounterexample.lean) 的 `Object.Unordered.counterexample` 汇总同一模型中的连续统、二色全谱、有限着色两色界、模三遗漏和可数全谱的失败。

### 直接核对原题和两个模型

[EdgeImages](EdgeImages.lean) 将 $[X]^2$ 写成 `{p : Set X // p.encard = 2}`，$[A]^2$ 是其中满足 $p\subseteq A$ 的元素。用 `EdgeImages.question_on_pairs` 可以直接读出 $f[[A]^2]=\omega$。`uncountable_iff` 对同一个 $f$ 证明，只检验大小为 $\aleph_1$ 的集合等价于检验全部不可数集合。`finite_on_pairs` 将两色界写成像集的扩展基数不超过 $2$。

[JointModels](JointModels.lean) 的 `Object.Joint.measurable` 用同一对模型证明独立性。两边都满足 YesMetaZFC 内置的非 CH 和 $2^{\aleph_0}=\aleph_2$。负面模型同时满足两色上界、二色全谱、可数全谱的失败以及模三遗漏。`Object.Joint.all_presentations` 将这些语句全部赋值为布尔代数的顶元。给定任一非零条件，可取包含它的布尔点，所得商模型满足整个负面理论。

### CH 的反向推导与两色界的最优性

[HartogsCH](HartogsCH.lean) 在 ZF 中证明本项目的 CH 与 YesMetaZFC 用 Hartogs 数定义的 CH 等价。可直接用 `Object.native_notCH_splits` 得到 `ZFC_not_CH kpair_convention_l` 上的独立性。

* [HomogeneousSet](HomogeneousSet.lean) 在模型内证明 Erdős–Rado 定理的所需实例。对每个终点递归选取此前与它颜色相符的点。如果每份记录都可数，[HistoryRigid](HistoryRigid.lean) 证明终点由一个实数编码唯一确定。在 CH 下编码数不够，于是有一份不可数记录。固定朝向终点的颜色并选出恰好 $\aleph_1$ 个点便得到齐性集。
* [ReverseCH](ReverseCH.lean) 的 `Object.strong_imp_notCH` 给出 $\mathrm{ZFC}\vdash R\Rightarrow\neg\mathrm{CH}$。`Object.equivalence_splits` 在可测基数假设下给出 $\neg\mathrm{CH}\Leftrightarrow R$ 在 ZFC 上的独立性。
* 若将颜色限制为两个，结论改变。[BinarySpectrum](BinarySpectrum.lean) 的 `Object.binary_iff_notCH` 在 ZFC 中证明 $\omega_2\nrightarrow[\omega_1]^2_2$ 等价于 $\neg\mathrm{CH}$。着色比较两个二进制序列的字典序。[CutCounts](CutCounts.lean) 用有限前缀证明每个单调集可数。因此 [Object.measurable_sharp](Sharpness.lean) 在同一模型中得到二色全谱、任意有限着色的两色界及可数全谱的失败。

[OverZFC](OverZFC.lean) 的 `Object.over_zfc` 只用 YesMetaZFC 的 CH 模型与本项目的乘积力迫模型，就能分别证明 $R$、有限着色的两色界和二色全谱在 ZFC 上的独立性。上表前两行额外固定了连续统的条件，此时 CH 模型不再适用。`Object.positive_background` 和 `Object.positive_question` 单列了无需大基数的结论。

### 在模型内量化所有有限着色

令 $F$ 表示对每个非零 $d\in\omega$，每个 $[\omega_2]^2\to d$ 的着色都有一个势为 $\aleph_1$ 的集合，其边至多使用两种颜色。

* [TwoSentence](TwoSentence.lean) 的 `Object.twoColors` 用同一条纯成员关系语句表达 $F$。两个颜色可以相等。[TwoInternal](TwoInternal.lean) 先逐个验证标准数词，再用布尔值语义的全称量词规则处理内部自然数，包括可能的非标准元素。
* [TwoModel](TwoModel.lean) 的 `Object.measurable_full` 在上述可测基数假设下给出 $\mathrm{ZFC}+2^{\aleph_0}=\aleph_2+F+\neg R$ 的一致性。
* [Compress](Compress.lean) 和 [ThreeColors](ThreeColors.lean) 在任意 ZF 模型中用分离公理构造三色着色。原来的前三色保持不变，其余颜色都送到零。每个原先见到所有颜色的大集仍见到三色。[Consequences](Consequences.lean) 的 `Object.finite_imp_zf` 由完备性得到 $\mathrm{ZF}\vdash F\Rightarrow\neg R$。 `Object.measurable_finite_splits` 给出 $F$ 在表中三个理论下的独立性。

### 论文第 2 节的迭代

[IterationResult](IterationResult.lean) 的 `Object.iteration_result` 给出论文定理 1.1 的布尔值结论。参数是可测基数上的测度和任意满足下列递归规则的系统。`Object.iteration_exists` 同时给出一个实际满足规则的系统。

| 截点 | 所用规则 | 比较定理 |
| --- | --- | --- |
| 初始 | 平凡力迫 | [CS.charts](NamedIteration.lean) |
| $\gamma+1$ | 先取完美树名字，再取从 $\omega_1$ 到 $\gamma+1$ 的可数部分函数名字 | [Plan.nextIso 和 next_commutes](NextEquivalence.lean) |
| 可数共尾的非零极限 | 取所有在正则投影下相容的非零布尔值列 | [Plan.limitIso 和 limit_projects](LimitEquivalence.lean) |
| 其余非零极限 | 仅取来自某个有界初段的列 | [Plan.Threads](CutThreads.lean) |

* [SacksComparison](SacksComparison.lean) 允许完美树随早先泛型变化。[CollapseComparison](CollapseComparison.lean) 也允许可数定义域是新集合。先在加强条件下逐项读取覆盖定义域的枚举，再用紧性把所有可能的值合成地模型里的一个可数集。
* [IterationIso](IterationIso.lean) 的 `CS.compatibleIso` 同时比较所有截点的布尔完备化，保持初段的完全嵌入。[PinnedOrdinals](PinnedOrdinals.lean) 用两个固定参数核对原来的 $\omega_1$ 与 $\kappa$ 在扩张中分别成为 $\omega_1$ 和 $\omega_2$，并且 $2^{\aleph_0}=\kappa$。形式化采用布尔名字和正则投影来比较布尔完备化。

### 从 strongly Ramsey 基数出发

本节对应公开稿第 9 节。采用 Gitman 的 [Ramsey-like cardinals](https://arxiv.org/abs/0801.4723) 定义 1.4 的单参数表述。[RamseyEmbedding](RamseyEmbedding.lean) 对每一个 $A\subseteq\kappa$ 要求一个包含 $A$ 的传递 $\kappa$ 模型和一个临界点为 $\kappa$、保持 $\kappa$ 的幂集的初等嵌入。源模型在外部对长度小于 $\kappa$ 的序列封闭。[World](World.lean) 列出不含幂集的公理和收集模式，源模型另有良序原则。

[RamseyParameter](RamseyParameter.lean) 和 [RamseyGraphs](RamseyGraphs.lean) 把所需函数图统一编码到一个子集里。[RamseyTrace](RamseyTrace.lean) 用幂集保持取回测度的迹。[RamseyHulls](RamseyHulls.lean) 得到足够多的局部测度。对每个具体着色名字，[FiniteColors](FiniteColors.lean) 选取能同时处理所需测试的一个模型。模型可以随名字变化。

[RamseyResult](RamseyResult.lean) 的 `Object.ramsey_independence` 证明上表中的三项结论。`Object.ramsey_iteration`、`Object.ramsey_full` 和 `Object.ramsey_finite_splits` 分别给出迭代定理、联合反例的一致性和两色界的独立性。[RamseySharpness](RamseySharpness.lean) 同时证明了反例中的两色界最优，并给出等价式和内置 CH 语句下的独立性。

[RamseySharpness](RamseySharpness.lean) 的 `Object.Unordered.ramsey_independence`、`Object.Unordered.ramsey_counterexample` 和 `Object.Unordered.ramsey_iteration` 直接处理无序对上的函数，并在同一扩张中给出整类模三遗漏。

### 同一地模型的两个泛型扩张

[StrongSentence](StrongSentence.lean) 中的 `Object.Joint.ground_and_extensions` 从一个 strongly Ramsey 基数构造三个可数传递集合模型。地模型 $G$ 满足 $\mathsf{ZFC}$ 和单个句子 `hasStronglyRamsey`。两个扩张分别满足 [JointModels](JointModels.lean) 的 `positive` 和 `negative`。三者有完全相同的序数。两个扩张都满足 $2^{\aleph_0}=\aleph_2$。正侧存在全谱着色，反侧有最优的两色界，并在一个大集上同时遗漏整个模三剩余类。所有基数和着色都在各自模型中解释。

[CountablePosets](CountablePosets.lean) 中的 `SetForcing.Extends` 要求偏序的载体与序关系属于地模型，滤子交到地模型里的每个稠密子集，扩张恰为地模型中所有遗传力迫名字的求值所成的集合。[CountableEdges](CountableEdges.lean) 对每对名字加入一个稠密集，保证真隶属可以沿名字树的一条边见证。[SameOrdinals](SameOrdinals.lean) 用删去权值的树给出秩上界。[GenericValuation](GenericValuation.lean) 核对一般名字和布尔名字的求值。[GenericSeparation](GenericSeparation.lean) 允许在两个代数中分别预先指定非零条件。

[WorldSentence](WorldSentence.lean) 的 `model_iff` 用一阶公式识别本文的传递模型。七条固定公理由 YesMetaZFC 的相对化给出。分离和收集用两个外部集合编码，分别存放可定义的一元谓词和偏函数图。[CertificateTruth](CertificateTruth.lean) 对对象语言公式归纳，验证带任意参数的实例。[SetSequences](SetSequences.lean) 和 [MeasureSentence](MeasureSentence.lean) 核对短序列封闭性、内部正规性、完备性和弱顺从性。`Object.Joint.stronglyRamsey_sentence` 证明新句子在完整小图宇宙中的真值与原嵌入定义等价。

[TwoCritical](TwoCritical.lean)、[ProductPower](ProductPower.lean)、[ProductRange](ProductRange.lean) 和 [ProductMeasure](ProductMeasure.lean) 计算两次超幂、两个临界点、二重测度的 Łoś 定理和两个种子。[FailureTable](FailureTable.lean) 允许第二个测试的参数只在 $M_1$ 中。[HullOrdinals](HullOrdinals.lean) 把力迫所用的坐标对应到 $j(\kappa)$ 以下的序数。[SharedSource](SharedSource.lean) 的 `Supply.shared` 允许至多 $\kappa$ 个有限着色名字共用一个源模型。各名字可以有不同的调色板、加强条件和见证集。

`Object.Joint.strong_answer` 以完整小图宇宙满足大基数句子为前提，给出上述泛型扩张、一致性和不可导性。从 $\mathrm{Con}(\mathsf{ZFC}+\mathrm{SR})$ 出发的 `relative_extension` 允许地模型外部非良基、自然数非标准。

### 与 YesMetaZFC 内部力迫的比较

[ForcingAgreement](ForcingAgreement.lean) 的 `SetForcing.force_iff` 适用于每个完备布尔代数 $A$、非零条件 $p$ 和纯集合论句子 $s$。在完整集合宇宙中，把 $A$ 的正锥编码为集合偏序后，YesMetaZFC 定义的 $p\Vdash s$ 等价于 $p\le\lVert s\rVert_A$。[InternalFilter](InternalFilter.lean) 把全局稠密集条件转成局部条件，[InternalNames](InternalNames.lean) 识别内部支撑所定义的名字，[InternalComparison](InternalComparison.lean) 把名字商与普通泛型扩张对应起来。再用 [CollapseForce](CollapseForce.lean) 反射带条件参数的力迫公式。

[ForceableSentence](ForceableSentence.lean) 的 `forceable s` 是一个纯集合论句子，要求存在非空条件序，其每个条件都力迫 $s$。[StrongForcing](StrongForcing.lean) 的 `strong_forces` 证明完整小图宇宙满足从 strongly Ramsey 假设到两侧可力迫性的蕴涵。证明针对原迭代和正侧乘积的正锥，分别给出整个理论的同一个偏序见证。

[ArbitraryGround](ArbitraryGround.lean) 证明 $\mathrm{Con}(\mathsf{ZFC}+\texttt{forceable}(s))\Rightarrow\mathrm{Con}(\mathsf{ZFC}+s)$。这里允许非标准地模型。[JointGoals](JointGoals.lean) 把反侧全部结论归结为 $2^{\aleph_0}=\aleph_2$ 和有限着色两色界的合取。[SyntacticTransfer](SyntacticTransfer.lean) 的 `syntactic` 只要求 $\mathsf{ZFC}$ 加上该合取的可力迫性一致。[StrongRelative](StrongRelative.lean) 的 `strong_derivation` 从强 Ramsey 理论推出上述可力迫性。

### 第九节的大基数归约在 ZFC 中的推导

[SupplyConsistency](SupplyConsistency.lean) 的 `Object.Joint.derive_supply` 在一阶推导演算中证明 $\mathsf{ZFC}+\mathrm{SR}\vdash\texttt{hasSupply}$。`consistent_supply` 给出对应的纯句法一致性转移。这里的模型可以非良基、自然数可以非标准。[RelativeSupply](RelativeSupply.lean) 的 `derive_reduction` 在同一个基数上先证明子集参数形式与任意 $H_{\kappa^+}$ 参数形式等价，再把短序列封闭性减弱为可数封闭性。

* [RelativeRegular](RelativeRegular.lean) 和 [RelativeRectangle](RelativeRectangle.lean) 处理尾集和短序列交。[RelativeCoding](RelativeCoding.lean) 用规范序数配对把二元关系带入源模型。在假想的单射 $\kappa\to\mathcal P(\alpha)$ 的关联矩阵里，两行将完全相同。这给出 [RelativeInaccessible](RelativeInaccessible.lean) 的不可达性推导。
* [RelativeParameters](RelativeParameters.lean) 把传递集上的成员关系搬到 $\kappa$，用内部 Mostowski 坍塌识别原来的每个值。[RelativeRank](RelativeRank.lean) 将 $V_\kappa$ 与指定参数一并放进源模型。
* [StandardSupply](StandardSupply.lean) 把新句子与原来的 `SectionNine` 双向对应。在完整宇宙中，带任意参数的局部测度已经蕴含不可达性。[SupplyModels](SupplyModels.lean) 的 `same_ground` 在同一个可数传递地模型中同时保留两个大基数句子和两侧的可力迫性。

因此，若要继续证明纯句法推论，`via_supply` 给出一个具体的充分步骤。在 $\mathsf{ZFC}+\texttt{hasSupply}$ 中推出 `forceable noGoal` 即可。现有 `supply_forces` 证明的是该蕴涵在完整小图宇宙中成立。

### 任意地模型中的二重超幂

[DiagramModels](DiagramModels.lean) 的 `Object.Joint.consistent_diagrams` 从 $\mathrm{Con}(\mathsf{ZFC}+\mathrm{SR})$ 得到一个可枚举的一阶模型。它保留两个大基数句子。对其中每个 $H_{\kappa^+}$ 参数，它自身都能构造第九节的两个传递超幂、坍塌图以及四张初等映射图。较弱假设对应 `countable_diagrams`。

* [RelativeTowerSentence](RelativeTowerSentence.lean) 的 `derive_towers` 是一条 ZFC 推导。它对每个可数封闭源模型及其测度断言两次坍塌存在，指定代表集合、成员关系、坐标和映射图，并断言交换性、临界点和 $\mathcal P(\kappa)$ 的保存。另由 [RelativeDiagram](RelativeDiagram.lean) 对所有实际公式及任意参数证明初等性。
* [RelativeChoice](RelativeChoice.lean) 只用源模型自己的收集、分离和良序选出见证图。[RelativeComplete](RelativeComplete.lean) 和 [RelativeWellFounded](RelativeWellFounded.lean) 在地模型中排除长度为其自身 $\omega$ 的下降序列，因而允许非标准自然数。良基性在地模型内部解释。
* [RelativeProductLos](RelativeProductLos.lean) 按先行内、再行间的次序读取二重测度。[RelativeWideTrace](RelativeWideTrace.lean) 压缩二元测试的指标，[RelativeRowChoice](RelativeRowChoice.lean) 在源模型中同时选出回归行的值。[RelativeCritical](RelativeCritical.lean) 由此识别第二坐标 $j(\kappa)$，证明 $k$ 固定其下的每个序数并移动它，且 $\sigma(\kappa)=j(\kappa)$。[RelativeSubsets](RelativeSubsets.lean) 则通过转置关系证明 $M_0$ 与 $M_1$ 有完全相同的 $\kappa$ 子集。

### 可数封闭、失败表与有界交的一阶推导

[PreparedModels](PreparedModels.lean) 的 `Object.Joint.strong_preparation` 证明 $\mathsf{ZFC}+\mathrm{SR}\vdash\texttt{hasReady}$，并由 `consistent_ready` 得到一致性转移。这个句子把不可达性、两次超幂、可数封闭、共用的二元关系、测度一集合的有界交和失败表转移都列出。由 [RelativePrepared](RelativePrepared.lean) 的 `derive_ready_iff`，在 ZFC 中它对每个固定基数等价于原来的可数封闭局部测度假设。

* [RelativeWeakCardinal](RelativeWeakCardinal.lean) 用短共尾映射的图和幂集单射的关联矩阵，在较弱假设下也推出强不可达性。
* [RelativeClosure](RelativeClosure.lean) 把一列代表转置为一个代表。对角嵌入逐点固定的长度，只要源模型对这种序列封闭，超幂也对它们封闭。两次超幂都覆盖地模型的全部可数序列。
* [RelativeArrays](RelativeArrays.lean) 把 $M_1$ 中整列 $\kappa$ 子集读回 $M_0$。[RelativeIntersection](RelativeIntersection.lean) 的 `bounded_array` 只对界以下被测度接受的行取交。哪几行入选也由同一个模型中的集合编码。
* [RelativeTestTransfer](RelativeTestTransfer.lean) 的 `test_collision` 对两个任意公式给出双向判定。把条件编号到 $\kappa$，第一个测试的参数在 $M_0$，第二个只要求在 $M_1$。测度一多个指标有共同见证，当且仅当提升后的测试在 $\kappa$ 处有同一个小于 $j(\kappa)$ 的见证。`test_transfer` 给出精确的失败投影补集。

`via_prepared` 把准备好的局部测度与力迫步骤分开。以下各节在可枚举模型中构造迭代。[StrongRelative](StrongRelative.lean) 用同一个强 Ramsey 基数处理迭代和所有着色。

### 在可枚举地模型中构造原迭代

[MixedModels](MixedModels.lean) 的 `Object.Joint.consistent_mixed` 以 $\mathrm{Con}(\mathsf{ZFC}+\mathrm{SR})$ 为前提，给出同一个可枚举地模型、准备好的局部测度、迭代及其实际泛型扩张。`countable_mixed` 只需第九节可数封闭假设的一致性。这里允许地模型的自然数和序数对外部而言非标准。

* [AlternatingRule](AlternatingRule.lean) 和 [AlternatingSteps](AlternatingSteps.lean) 实现原文的两个连续坐标。$2\gamma$ 处加 Sacks 实数，$2\gamma+1$ 处在刚得到的模型里重新取从旧 $\omega_1$ 到 $\gamma+1$ 的可数部分函数。[AlternatingDerivation](AlternatingDerivation.lean) 在一阶 ZFC 中推导可数支撑迭代存在及逐阶段 proper 性。
* [AlternatingExtension](AlternatingExtension.lean) 证明检查映射保持 $\omega_1$，并与前段嵌入交换。[AlternatingReal](AlternatingReal.lean) 给出每个严格前段都遗漏的 Baire 实数。每个终段实数都有严格前段的名称，连续统至少达到旧长度在终段中的共尾数。
* [AlternatingCollapse](AlternatingCollapse.lean) 从终段泛型恢复中间模型上的坍缩泛型。[AlternatingUnion](AlternatingUnion.lean) 在终段取并，得到真正的满射。[AlternatingCardinal](AlternatingCardinal.lean) 证明旧长度以下各序数都至多有 $\aleph_1$ 大小。

`Run.second` 的前提包括旧长度仍为基数，`Run.continuum` 还需要正则性和连续统上界。`via_mixed` 将纯句法的一致性问题归约到这个具体泛型扩张满足 `noGoal`。

### 连续统与链条件的一阶证明

[IterationZFC](IterationZFC.lean) 的 `Alternating.derives_iteration` 是纯一阶 ZFC 的推导。在每个强不可达长度 $\kappa$，上面的混合迭代存在，所有这样的迭代都满足 $\kappa$-链条件，并且每个条件都力迫 $2^{\aleph_0}=\aleph_2$。`Run.every_generic` 在每个实际泛型扩张中还辨认出原长度的像为正则的 $\omega_2$。无需假设 CH 或地模型外部良基。

* [RowInduction](RowInduction.lean) 在地模型内归纳，证明每个严格前段按互相加强取商后大小小于 $\kappa$。向单点的坍缩并不可分离。[RowLimitBound](RowLimitBound.lean) 用较早的代表元测试限制，[RowStepOrder](RowStepOrder.lean) 用稠密集上的成员判定确定名称的值。
* [RowChain](RowChain.lean) 把整条反链反射进一个严格前段。各前段的稠密度界可以不同。[RowCover](RowCover.lean) 用地模型的小集覆盖短函数的值域，[RowPreservation](RowPreservation.lean) 由此证明正则性。
* [RowRealCodes](RowRealCodes.lean) 取早期代表元集 $E$ 对应的旧幂集 $\mathcal P(E\times\omega)$ 的并。[RowReadCode](RowReadCode.lean) 只用终段泛型解码实数。[RowContinuum](RowContinuum.lean) 给出完整的连续统等式。

[MixedContinuum](MixedContinuum.lean) 的 `consistent_continuum` 从 $\mathrm{Con}(\mathsf{ZFC}+\mathrm{SR})$ 构造满足共同背景的具体泛型扩张。`Mixed.strong_colors` 为同一扩张的每个内部有限非空调色板给出 $\aleph_1$ 大小的至多两色集。

### 同一迭代的两次像与公共根乘积

[MixedCuts](MixedCuts.lean) 的 `consistent_cuts` 在上述同一个地模型中实现第 3 节的偏序构造。任给一个遗传大小至多 $\kappa$ 的额外参数，都能在选取局部测度时把它和原迭代的编码、$V_\kappa$ 一起放进 $M_0$。

* [OrdinalCodes](OrdinalCodes.lean) 按互相加强取商，以序数编码条件。[OrdinalProjections](OrdinalProjections.lean) 验证限制和拼接，[OrdinalSupports](OrdinalSupports.lean) 从原支撑提取可数序列。[OrdinalCritical](OrdinalCritical.lean) 用各前段的统一界及临界点处的可数有界性证明初段相等。
* [LiftedCuts](LiftedCuts.lean) 证明 $P^1_\kappa=P$ 和 $P^2_{\kappa_1}=P^1$，同时保留原序。[LiftedSigma](LiftedSigma.lean) 证明 $\sigma(s)\restriction\kappa_1=s\restriction\kappa$，这里使用与 $k$ 不同的第二张映射。
* [CutTables](CutTables.lean) 给出地模型中的乘积、层次及标记映射图。[CutMarking](CutMarking.lean) 证明 $d=(r,s)\mapsto r\wedge\sigma(s)$ 保序，与各截面的投影交换，且在首个截面是序同构。

### 相容的布尔同态

[MixedHom](MixedHom.lean) 的 `consistent_homomorphisms` 实现第 3 节的初段同态引理。两个完备化都用地模型内部的正则开集。单张函数图 $\pi$ 从 $\mathrm{RO}(P^2)$ 映到 $\mathrm{RO}(\mathbb D)$，保持顶、底、补和二元交，限制到各初段，满足 $d\le\pi(\widehat d)$，在首个初段与自然同构一致。这里不假定 $\pi$ 保持无穷并。

* [InternalMaximal](InternalMaximal.lean) 用内部序数递归构造极大链。[MarkedExtension](MarkedExtension.lean) 将新决定加入与标记相容的滤子。[MarkedDecision](MarkedDecision.lean) 将阻碍投影到当前截面，导出补运算的精确等式。
* [MarkedSequence](MarkedSequence.lean) 在地模型内同时选取相容的决定表，包括极限截面。[MarkedHom](MarkedHom.lean) 由其各列构造函数图。
* [CutSubalgebra](CutSubalgebra.lean) 以取迹和逆像辨认初段子代数。[CutProjection](CutProjection.lean) 给出最小上投影的有界公式。[CutRestrictions](CutRestrictions.lean) 证明 $\mathrm{pr}(\pi(b))\le\pi(\mathrm{pr}(b))$，并给出向首个截面转移的判据。

### 同一较早泛型上的有限赋值

[MixedAssignments](MixedAssignments.lean) 将第 3 节同时延续论证的布尔部分接入相对一致性构造。树、后继集和有限交都在地模型中解释，允许模型内部有限而外部无限的赋值树。`CutBackward` 与 `CutSmaller` 证明反向归纳及所得值对第二个超幂模型的封闭性，`CutCommonGeneric` 在同一较早泛型上为每个子节点取得满足要求的延续。根节点的第一坐标也有相应结论。[MixedCombine](MixedCombine.lean) 和 [GradeAssemble](GradeAssemble.lean) 处理分支合并与分裂层保护。

### 从扩张内的染色到乘积上的布尔分割

[MixedPalette](MixedPalette.lean) 的 `consistent_palettes` 从强 Ramsey 理论的一致性出发，在同一个满足连续统等式的泛型扩张中处理每个内部有限非空调色板和每个对称染色。`ColorNormalize` 将任意名字化为地模型中的小决定表，并在原泛型上逐边恢复染色。`ColorSeed` 在双超幂的 $(\kappa,\kappa_1)$ 处取值。`ColorFiniteJoin` 只用内部有限交及补证明投影保持有限并。`ColorFamily` 把乘积分割编码为一个集合，`ColorContinuations` 对选中的终端赋值施加颜色约束。

[ColorReduction](ColorReduction.lean) 的 `via_selection` 解释如何在该扩张内部选出 $\aleph_1$ 个顶点。最终证明对带有分级表的源模型使用 [GradedReduction](GradedReduction.lean)。

### 实际扩张中的商乘积

[MixedQuotient](MixedQuotient.lean) 用根限制落在泛型中的地条件表示商。同步根的条件在两个独立商的乘积中稠密，并反映相容性。`QuotientInside` 和 `QuotientActual` 在扩张内部构造乘积、分割和任意颜色子集的布尔并，`QuotientFinite` 将扩张中新选取的内部有限参数拉回地模型。`Product.comparison` 对每族由地集合给出的矩形给出充要条件，可用同一个泛型根条件同时作地模型比较。尾段上的分裂和融合见 [MixedSplit](MixedSplit.lean) 和 [MixedTailFusion](MixedTailFusion.lean)。

### 同时转移有限组约束

[MixedTransfer](MixedTransfer.lean) 把两个超幂上的公式检验用于商乘积里的颜色并。每个第一超幂标签都可在源模型中用一张表表示。固定这个表示后，在实际扩张里选颜色子集和有限的分支要求，得到对整组要求通用的一个基模型测度一集。对其中命中标签的每个顶点，第一超幂内都有一张延续表。子节点的延续可以在同一个早期泛型上取得，指定的叶节点满足颜色限制。无保护坐标时，`Product.one` 直接给出商中的加强条件。有保护坐标时，下面的有限前沿构造同时处理所有分支。

### 扩张中的共同测度一集

[MixedMeasure](MixedMeasure.lean) 在同一个 strongly Ramsey 基数上选取迭代和每个着色的源模型，并保留源模型及两个超幂对长度小于 \(\kappa\) 的序列的封闭性。[MeasureAbove](MeasureAbove.lean) 在扩张中证明第 4 节 (iii)。至多 \(\aleph_1\) 个旧测度一集组成的新族，有一个共同的旧测度一子集，且能要求它高于至多 \(\aleph_1\) 个先前顶点。基模型测度不必测量所有新子集。若只假设可数封闭，`Mixed.array_bound` 仍适用于第一超幂同一数组中的条目。`Joint.derive_closed` 给出从选点假设到可迫性语句的推导。

### 在扩张里反射开放测试

[MixedReflection](MixedReflection.lean) 证明第 7 节反射所需的同时选点原理。每个源模型表给出按顶点和测试编号索引的开放条件。要求满足的测试清单可以在扩张里新选，大小至多为第一不可数基数。若在种子处有一个尾部条件对每个测试都给出稠密的见证，便能在实际泛型中找到一个满足整张清单的顶点。`Product.select` 还允许同时指定测度一集和顶点下界。[ShortReading](ShortReading.lean) 证明新参数可以用有界的根条件编号读取。[ReflectGround](ReflectGround.lean) 将反射失败化为一个根条件，再由 [ReflectRoot](ReflectRoot.lean) 在同一个泛型上导出矛盾。

### 反射包含实际边颜色的要求

[MixedClauses](MixedClauses.lean) 同时处理一整族标签测试。给定第一超幂中任意测试关系，一张源模型表就能在种子处逐列恢复它。每一列都可用于有限约束的转移。在扩张中，每一项开放要求都可以是任意多个备选项的析取，每个备选项指定一个标签测试、一个先前顶点和一种边颜色。[ClauseReflection](ClauseReflection.lean) 的 `Product.vertex` 在同一实际着色上同步反射这些要求，同时满足共同测度和顶点下界。后文用融合和完美集构造给出见证。

### 扩张中新选的开集与有界阶段

[MixedOpenTests](MixedOpenTests.lean) 处理第 5 节 (c) 中以条件生成的开集族。商乘积和分割给定后，在扩张里选择总数至多为第一不可数基数的带编号生成元。一个第一超幂中的关系同时给出各个开集的稠密细化。[OpenColumns](OpenColumns.lean) 将标签、实际着色的反射及矩形转移统一起来。此处不要求把扩张中的任意新子集当作旧名字。

[PrefixCapture](PrefixCapture.lean) 给出第 8 节的阶段界。任意小于迭代长度的基模型集合的新子集，都出现在某个有界阶段及其后的每个阶段。对大基模型集合的新子集，若在扩张中大小至多为第一不可数基数，也有相同结论。

### 最后一个 Sacks 坐标与双色子集

[MixedLast](MixedLast.lean) 把第 8 节归结到第 2 节的基模型测试引理和第 7 节的带符号序列。正号要求整层落入测试，负号要求树避开该测试。对于由同一长度的有限字组成的测试，这正是相应的两种柱集约束。序列中每一行的测试都来自某一个目标测试族，且每个目标无界次出现。若两个不同指标没有要求相反的答案，实际边色须在所选两色内。

[LastCut](LastCut.lean) 同时捕获正负要求和允许边的逆像。由 [LastAbsolute](LastAbsolute.lean) 的有界公式把这些性质带回较早模型。[LastPerfect](LastPerfect.lean) 在其中证明稠密性和兼容性，再由 [LastSelection](LastSelection.lean) 在最终模型内部用分离得到无界指标集，证明顶点像的基数与颜色结论。这里使用 [PrefixSacks](PrefixSacks.lean) 给出的实际迭代泛型。此步保留 `GroundTests` 和 `Signed` 两项输入，顶点序列本身无需提前出现。

### 混合迭代的 Sacks 性质

[RowSacksProperty](RowSacksProperty.lean) 对每一个阶段证明 Sacks 性质，允许预先指定趋于无穷的正宽度。扩张中的每个自然数函数都逐点落入一个符合宽度的地模型窄集序列。[RowFactorization](RowFactorization.lean) 和 [RowTransport](RowTransport.lean) 在后继步证明保持原地模型参数的二步分解。Sacks 步使用库中的二叉树局部化证明，坍缩步使用可数闭性与不增加可数序列。极限步调用可变因子的可数支撑保持定理。

### 基模型测试与直接构造的完美子树

[MixedGroundTests](MixedGroundTests.lean) 消去第 8 节的基模型测试输入。给定原迭代任意有界初段扩张中的完美树，得到一个地模型中的无限测试族。对初段扩张中任意指定的正负答案，都存在实现所有答案的完美子树。测试是同一层的有限字集，因而定义开闭集。测试族由集合表示，所选各层的高度严格增加。

这里给出第 2 节测试引理的另一种证明。[FanWide](FanWide.lean) 在模型自身的自然数上归纳，使旧层每个节点的后继数超过有限任务数。[FanTrace](FanTrace.lean) 用逐点上界固定新层高度，再用 Sacks 性质同时捕获实际层的编码。[FanSplit](FanSplit.lean) 对每个旧节点和每个足够大的候选，给每个符号各留两个后继，所有选择互异。[FanOrbit](FanOrbit.lean) 从零开始依次使用上一轮输出高度。[FanPerfect](FanPerfect.lean) 取满足此前要求的节点的全部初段，逐点验证完美性和每项答案。

[GroundTestReduction](GroundTestReduction.lean) 的 `consistent_tests` 只以强 Ramsey 理论的一致性为前提。`SignedSelection` 表述两个符号表与顶点序列所需的性质。最终证明使用 `Product.signed_of_fronts` 逐个着色构造它们。

### 第 7 节的顶点递归

[MixedPools](MixedPools.lean) 在任意 ZFC 模型中从 [Pool.Inputs](PoolConstruction.lean) 构造带符号的递增序列。这里使用一个只需沿 $\omega$ 融合的变体。

1. 每一步保存至多 $\aleph_1$ 个条件。对初始条件或任一更早步的条件以及每个保护等级，本步都保存一个达到该等级的加强。每个保留的条件都满足截至本步的全部顶点要求。
2. 给定一个可数初段，[PoolDensity](PoolDensity.lean) 在旧条件的并中验证每个旧要求都能在任意保护等级上达到。[PoolFusion](PoolFusion.lean) 沿模型的自然数一次融合所有旧要求。[PoolResponse](PoolResponse.lean) 再以单顶点引理为每个请求选大集，取共同大集后才反射出新顶点。
3. [PoolSchedule](PoolSchedule.lean) 让每族测试无界多次出现。[PoolConstruction](PoolConstruction.lean) 用超限依赖选择建立整个序列。[PoolSigns](PoolSigns.lean) 沿顶点枚举拉回符号。给定分级融合、单顶点引理和反射等输入，$\omega_1$ 长递归和第 8 节的选取都已证明。

### 第 7 节的反射引理

[ColumnSeparation](ColumnSeparation.lean) 从根泛型中取得排除两个互斥标签的条件。若源模型的冲突集合属于测度，它在第一超幂中的像就会包含临界点，和该条件矛盾。[OpenSeparation](OpenSeparation.lean) 在同一张表上同时给出正的开放测试反射和这种互斥性。

[PoolCoherence](PoolCoherence.lean) 对所有标签对取一个共同大集。[PoolDemands](PoolDemands.lean) 把种子标签、地址测试和先前顶点分别编入三类互不相交的行。[PoolReflection](PoolReflection.lean) 反射出一个满足所有要求的顶点，并证明它的符号适配指定的地模型测试族。

[MixedStates](MixedStates.lean) 对实际商强迫验证反射所需的颜色稠密性并给出全部反射输入。中间条件 `StateSelection` 要求构造带保护的条件、相应标签以及满足单个新顶点约束的加强。

### 有限树上的逆向归纳与单顶点约束

[TransferReturn](TransferReturn.lean) 保留第一超幂中每个节点的稠密延伸条件。[PackingLocal](PackingLocal.lean) 同步所有子节点的较早部分。[PackingBuild](PackingBuild.lean) 在模型内部用最高失败层作逆向归纳。[PackingTarget](PackingTarget.lean) 证明命中终端要求的条件组成正则开集。[PackingRoot](PackingRoot.lean) 用原始泛型得到商中的共同加强。此处所需的局部操作是改变已完成子树的公共初段以及合并公共初段一致的子树。

[PoolFaces](PoolFaces.lean) 在终端节点处理两种情形。符号冲突允许任意颜色，其余节点使用乘积上的双色并。[PoolCharts](PoolCharts.lean) 把每个相容地址上的局部结果交给 [PoolLocal](PoolLocal.lean)，按标签选择大集，先于顶点取交。这样无需对所有顶点作枚举。

[MixedFronts](MixedFronts.lean) 的 `signed_of_fronts` 给出从上述局部合并规则和带符号的双色矩形到递增序列的证明。[MixedSelection](MixedSelection.lean) 的 `selection_fronts` 对带分级表的迭代构造所需的前沿。

**在交替迭代中合并两条分支。** [RowAmalgamation](RowAmalgamation.lean) 的 `Blend.amalgamate` 从指定切口下互不相容且预稠密的两个前缀出发，在原名字库中混合后继坐标，并在极限阶段取模型内相容前缀图的并。整条递归的支撑限制在三个原支撑的并中。新条件的限制恰为指定前缀，两条分支在其下预稠密，切回任一前缀即可恢复对应分支。[MixedCombine](MixedCombine.lean) 将有界的合并命题传至两份超幂，证明切口处给定的分支上确界可提升到整个条件的上确界。该引理以切口处的上确界作为输入。

**首个新坐标上的同时加强。** [TreeBranches](TreeBranches.lean) 在 Sacks 因子中用树并证明预稠密性和上确界性质。[FactorJoin](FactorJoin.lean) 和 [FactorSplit](FactorSplit.lean) 通过泛型扩张中的检验与模型内最大值原理把分裂和合并带回原后继行。[CutFirstSplit](CutFirstSplit.lean) 沿初等嵌入将极限指标处的有界规律用于临界点。[MixedBranches](MixedBranches.lean) 证明在首个新坐标已分开的两分支上，可将任意两个指定加强同时嵌入一个实际商条件。分级状态的代表按商的可分离化比较，[MixedRootOrder](MixedRootOrder.lean) 证明沿泛型根作限制保持这个等价类。

**模型内的 Sacks 融合。** [TreeProtection](TreeProtection.lean) 用至多 $m$ 个标签覆盖到某个分裂点为止的分裂祖先（含自身），据此定义保留前 $m$ 级分裂。[TreeStable](TreeStable.lean) 证明逐级稳定的下降序列的交仍是完美树，且保留每个已经稳定的级数。这里的有限长度和序列都取自模型自己的 $ω$。[TreeSide](TreeSide.lean) 在第一个分裂点给出唯一的有序二分。[TreeGrades](TreeGrades.lean) 和 [TreeGradesTop](TreeGradesTop.lean) 证明对左右子树分别保留 $m$ 级再取上确界，等价于对原树保留 $m+1$ 级。

**后继行的分级关系。** [FactorGrades](FactorGrades.lean) 中的 `Duo_d` 和 `Guard_d` 是原模型的两个公式。[FactorLocal](FactorLocal.lean) 证明它们等价于在每个经过指定前缀的泛型扩张中检查规范二分和保护级数。[FactorOrdered](FactorOrdered.lean) 选择前缀不变的两个实际子条件。[FactorAscend](FactorAscend.lean) 给出双向递推和指定子条件的合并，[FactorCover](FactorCover.lean) 证明替换前缀保留每个级数，也可在两个投影预稠密的分支上分别检验。[FactorIdentity](FactorIdentity.lean) 从原始迭代记录中唯一恢复这些公式使用的顶元名。

**分级关系随超幂转移。** [GradeTables](GradeTables.lean) 把标记的 Sacks 指标集、规范子条件和分级保护存为三个遗传大小至多 $κ$ 的集合。[GradeChildren](GradeChildren.lean) 和 [GradePrefix](GradePrefix.lean) 在序数编码上证明唯一性、合并和前缀规律。[GradeLift](GradeLift.lean) 与 [MixedGrading](MixedGrading.lean) 把这些有界公式转至两个超幂和原迭代扩张，其中临界点是标记指标。[MixedGradeSource](MixedGradeSource.lean) 证明可以同时捕获颜色表与分级表。[GradedReduction](GradedReduction.lean) 的 `consistent_graded` 只以原理论的一致性为前提，结论提供带这些表与读名的模型。[StrongRelative](StrongRelative.lean) 的 `graded_selection` 实现 `GradedSelection`，由 `derive_graded` 推出反侧可力迫性。

**原模型中的分级融合。** [SequenceNames](SequenceNames.lean) 至 [SequenceFusion](SequenceFusion.lean) 在共同前缀下读出整条序列，用 Sacks 树交或塌缩的可数封闭性构造后继行下界。[FusionChanges](FusionChanges.lean) 与 [FusionUnion](FusionUnion.lean) 为所有发生变化的坐标给出共同的可数支撑界。[FusionRecursion](FusionRecursion.lean) 递归得到整条迭代的下界，并逐项保留从该项起稳定的每个分裂级数。[FusionTop](FusionTop.lean) 的 `fusing` 对原序和两个超幂序均成立。扩张中的新序列由下文的商融合处理。

**有限保护与判定。** [GradeFork](GradeFork.lean) 将单行的规范二分沿投影拉回完整条件。[GradePeel](GradePeel.lean) 以最小内部基数排除反例，允许每次在最早的受保护坐标删除一级。[GradeAssemble](GradeAssemble.lean) 在两支之间双向传递任意有限保护。[GradeRectangle](GradeRectangle.lean) 的 `decide` 证明给定有限个坐标和深度，可以保留这些分裂级数，同时使稠密集中的一个有限子族在新条件下预稠密。[MixedGradePatch](MixedGradePatch.lean) 中 `patch_root` 还可保留指定的尾部级数，并把依赖根部的局部选择合并进一个条件。

**商序列的融合。** [StageFusion](StageFusion.lean) 在地模型内递归安排保护集，覆盖每一步条件的所有变化坐标。[StageUniform](StageUniform.lean) 用地模型内可分离的集合统一读出泛型序列的下降和逐坐标稳定性。[StageTop](StageTop.lean) 的 `RootFilter.fuse` 证明，由任意地模型表读出的这种商序列有共同下界，且下界在原序中保留指定一项的有限尾部保护。证明允许模型内部的非标准自然数。

**扩张中的商融合。** [TailComposition](TailComposition.lean) 验证了商序和保级关系的复合与区间性质。[MixedTailRead](MixedTailRead.lean) 给扩张里的新序列取地模型读名表，并将有限保护集拉回地模型。[MixedTailFusion](MixedTailFusion.lean) 的 `Product.quotient_fusion` 由编码的迭代历史推出 `P.system.Fusion g.actual`，适用于扩张内任意满足下降和稳定条件的序列。

**选点所用的分级序。** [TailGraded](TailGraded.lean) 以商条件和逐行有限的保护表为状态，证明分级序的融合公理。每行在相应步数后固定，极限条件的新增坐标可安排在指定行之后。[MixedTailBoard](MixedTailBoard.lean) 将状态任意一步的保护要求化为地模型的有限集合。[TailReduction](TailReduction.lean) 给出以单个根为起点的充分条件 `FiniteSelection`。

**有限前沿与逐点稠密性。** [FrontGather](FrontGather.lean) 把同一坐标的连续二分合并，使 [FrontPattern](FrontPattern.lean) 中的传递图式沿边严格增大截断序数。[FrontDecision](FrontDecision.lean) 对商中任意向下封闭的稠密要求同时加强所有保护分支。[FrontNeighborhoods](FrontNeighborhoods.lean) 合并有限多个邻域，[FrontPullback](FrontPullback.lean) 把扩张里的有限树拉回地模型。[FrontDensity](FrontDensity.lean) 的 `DenseSelection` 以共同根下的逐点稠密性为充分条件。最终证明对满足深度请求的状态逐一应用 [FrontOpen](FrontOpen.lean) 的 `resolve`。

[ArrayReading](ArrayReading.lean) 证明乘积着色在任一内部有限层上的同时读名。每条历史是一组取值为 1 的位置，同一坐标允许重复出现。若两个历史在某阶段以前相同，对应条件在该阶段的投影也相同。`refine_pair` 先在泛滤子中统一两个指定加强条件的根，再按最早分歧坐标传播每次修改。由此 `read_level` 对首坐标上取值不同的全部有序历史对同时决定颜色。归纳在模型内部进行，因而也适用于外部非标准的有限层。

[MixedReadingTree](MixedReadingTree.lean) 在混合迭代的扩张内，从商乘积的划分构造一棵二叉树和一个连续着色。每层在指定坐标作规范分裂并同时决定颜色。模型内部的调度使首坐标、所有已用坐标以及各节点支撑中的每个活跃尾坐标都无界次出现。相容节点的历史按前缀可比。有序地址对的定义域恰为首坐标不同的部分，每个颜色都有一对决定它的有限前缀，在矩形内任意加深两个节点仍落在同一格中。此处验证了第 5 节的连续读名部分。剪枝实现与双色选择见 [MixedPruning](MixedPruning.lean) 和 [MixedGoodTree](MixedGoodTree.lean)。

[MixedArrayFusion](MixedArrayFusion.lean) 证明 `SplittingTree` 的所有有限层在同一个商条件以下预稠密。允许子节点落在任意共同规范分裂的两侧以下。先按前缀构造每个有限叶族的最小上界，用投影相容性把兄弟上界合并。对重复出现的坐标，每次回访可多保护一级。对从未出现的坐标，从叶子向根反向归纳，证明任意级别均保留。最后应用商融合，并把合并条件的预稠密性转入实际的商序。此结果适用于读名树自身，也适用于满足相同分裂及支撑条件的子树。

[MixedPruning](MixedPruning.lean) 将连续读名与剪枝实现合并为 `product_reading`。剪枝映射按层把历史送到更深的历史，保留前缀、每个序数截面以前的一致性，以及第一个不同坐标上两支的次序。允许两次剪枝通过不同的中间调度复合。即使更大的坐标先在时间上分开，`divergence` 仍从共同投影读出指定坐标上的分裂。对每个回到原调度的内部剪枝，`force_image` 构造一个条件，使所有像层在它以下预稠密。这里用像层的预稠密性表达落入闭集。

[MixedUniform](MixedUniform.lean) 将全部尾地址分成可数覆盖中的类。每类固定一个首地址邻域和一对有向颜色。在这个邻域的任一基本子邻域内，对于类中任意内部有限多个尾地址，都能选到同一对首地址，沿两个方向同时实现这两个颜色。证明直接在有序首地址对上取与每个基本邻域相交的极大滤子基，用有限归纳处理整个调色板。`Selection.rectangles` 再选取一个统一深度，使每对颜色都由读名树上的有限矩形决定。

[MixedConfigurations](MixedConfigurations.lean) 在读名树固定之后，对任一输入调度选出一个非空的尾地址类。在该类保留共同首坐标分裂的同时，任意内部有限的同步配置若在某个活跃尾坐标及以前都一致，就能选出第二份配置，保留指定长度的各自前缀及所有同步要求，在该坐标前与原配置一致，在该坐标上取另一个共同值。证明用极大链为任意两条删除记录提供可比较的见证。给定较早坐标后，每个类和有限规格至多排除一个值，沿坐标递归对可数多个规格作对角化即可保住一个点。

[MixedGoodTree](MixedGoodTree.lean) 在混合扩张里构造了有序的双色子树。输入调度可以在读名树选定后指定，只要各坐标都在原调度中出现过。若两段等长的输入历史按时间首次不同的那一位分配给首坐标，则对应的两个有向矩形在输出层已经决定颜色，分别取固定的 $a,b$，允许二者相同。同步配置按截至当前坐标的历史分组，每组统一确定两份副本的方向。模型内部的递归同时保持所有旧前缀、逐坐标次序和先前的颜色决定。任意从原调度到输入调度的有序剪枝再与此子树复合，都可用商强迫融合得到相应条件。

[MixedSeeds](MixedSeeds.lean) 为每个原位置和测试预留任意晚的配对位置，前一位作为首坐标上的开关。从任意无限测试集取互异测试，按原顺序选择配对位置，开启相应开关并写入数据。这给出有序剪枝及其融合条件。每个与该条件相容的有限历史只启用指定集合中的测试。两个不可比较的合法历史或者有同一测试上的相反符号，或者对应矩形的颜色落入固定的双色集合。整个构造在混合扩张内部进行，树和颜色先于无限测试集选定。

[MixedEscape](MixedEscape.lean) 证明首个活跃坐标上的高度界。每次向 Sacks 树的任一侧分裂，最短分裂长度至少增加一。若一棵树同时与两侧相交，原树的分裂点也是它的分裂点。在 κ 模型内用分离构造高度表，借助实际的 Sacks 名字验证有界公式表达的避开性质，再沿第一次嵌入转移。在商偏序中给定任意条件，可以先固定一个高度界，之后对每个达到该高度的首坐标限制分别加强原条件使二者不相容。

[MixedRegisters](MixedRegisters.lean) 在混合扩张内构造开集表、深度请求表和两张符号表。用自然数标记普通历史的长度，保留 ω 这一标记给测试族中的种子，合计至多 ω₁ 个标签。相容的普通历史按初段排列，符号相容。读名树的内部归纳保证每个给定高度最终在整层达到。从地址中取足够深的普通历史，先避开它，再响应一个更深的请求。由此得到相反符号或双色矩形，经有限前沿融合对整个地址统一选出一个标签。

**完成相对一致性推导。** [GradedFocus](GradedFocus.lean) 把状态限制到投影能响应全部深度请求的部分。每个种子都有起始状态。分离序中的加强保留这一性质，融合下界也留在该部分。[MixedSelection](MixedSelection.lean) 在每个这样的状态上使用有限请求，将保护前沿拉回地模型。这样得到 `HasFronts`，不必要求所有种子共享一个满足全部深度请求的根。[StrongRelative](StrongRelative.lean) 据此证明 `graded_selection` 并推出 `strong_derivation` 与 `relative_independence`。

[StrongWitness](StrongWitness.lean) 的 `counter_in_zfc` 将大基数假设移入公式，在 ZFC 的一阶推导关系中证明存在能同时力迫反侧全部结论的偏序。`uniform_negative` 对同一个可枚举地模型的同一偏序，给出每条反侧公理的力迫见证，并核对所有泛型扩张。[StrongSplits](StrongSplits.lean) 仅从原理论的一致性推出无序对和对称关系两种写法的独立性。即使固定连续统为第二不可数基数，所有有限着色的两色界与整类模三遗漏也分别独立。

### 固定连续统后改变答案

[CohenStep](CohenStep.lean) 的 `continuum_positive` 在 ZFC 加 $2^\omega=\aleph_2$ 中证明正侧可以力迫得到。特别地，`relative_chain` 从强 Ramsey 理论的一致性给出三个可枚举模型 $G\subseteq N\subseteq Y$（沿标准地模型嵌入）。$N$ 是 $G$ 的反例扩张，$Y$ 又是 $N$ 的正侧扩张，两者中连续统都是 $\aleph_2$。

在 $\omega_2\times\omega_2$ 上添加 Cohen 实数，按递增方向读第一个 1 的位置。[CohenFreePair](CohenFreePair.lean) 在扩张内部为任意新出现的不可数集选取自由对。[CohenCertificates](CohenCertificates.lean) 用名字的成员关系表回到地模型选取相容条件。[CohenWord](CohenWord.lean) 在模型内部写出任意指定长度的零串再补一个 1。[CohenHits](CohenHits.lean) 借助泛性得到所需的边，[CohenPositive](CohenPositive.lean) 验证无序对语句。

### 同一地模型上的两种力迫

[CohenFactors](CohenFactors.lean) 将两步力迫的泛型分解。[MixedCohen](MixedCohen.lean) 把这一步接在原混合迭代之后。在每个可枚举的 $T$ 模型里，`uniform_fork` 同时给出两种偏序。第二种偏序的每个泛型都投影到第一种偏序的泛型。对应的第一步扩张满足反侧，合成扩张满足正侧。[StrongDiagram](StrongDiagram.lean) 证明两步扩张与合成扩张在原地模型上同构，且两条路径都没有新增序数。

### 从模型内部的初等嵌入出发

[EmbeddingSource](EmbeddingSource.lean) 的 `hasEmbedding` 对每个 $A\subseteq\kappa$ 要求一个含 $A$ 的传递 $\kappa$ 模型、一个传递目标和一个临界点为 $\kappa$、保持 $\mathcal P(\kappa)$ 的初等嵌入。这里用 YesMetaZFC 的 `Smap_d` 在地模型内部量化全部公式码和赋值。[EmbeddingFilter](EmbeddingFilter.lean) 由 $\kappa\in j(X)$ 定义测度。[EmbeddingCompleteness](EmbeddingCompleteness.lean) 和 [EmbeddingMeasure](EmbeddingMeasure.lean) 证明完备性、正规性和弱顺从性。因此 ZFC 证明这个句子推出 `hasStronglyRamsey`。[EmbeddingAlternatives](EmbeddingAlternatives.lean) 从嵌入版理论的一致性得到同一地模型的两个扩张和原题的独立性。

### ZFC 内逐个基数的等价性

[ProgramLos](ProgramLos.lean) 在地模型中对公式程序的行作归纳，证明内部 Łoś 定理。这个归纳包含可能非标准的程序长度。[ProgramTests](ProgramTests.lean) 将每一行的真值表示为源模型中可分离的关系。[ProgramChoice](ProgramChoice.lean) 和 [ProgramWitness](ProgramWitness.lean) 在源模型中收集并选取存在量词的见证。[ProgramMap](ProgramMap.lean) 把定理应用于常值代表元，得到对角嵌入满足完整的 `Smap_d`。

[EmbeddingEquivalence](EmbeddingEquivalence.lean) 的 `derive_equivalence` 证明 ZFC 可推出 $\forall\kappa\,(\mathrm{Gitman}(\kappa)\leftrightarrow\mathrm{StrongAt}(\kappa))$。两个方向均保留源模型及指定的 $A\subseteq\kappa$。[StrongEquivalence](StrongEquivalence.lean) 给出两个理论对任意句子的推导等价性及等一致性，`common_diagram_iff` 同时在同一个地模型中实现两种表述。

### 从可测基数到同一个强 Ramsey 基数

[MeasurableImplication](MeasurableImplication.lean) 证明 ZFC 可推出每个可测基数同时满足两个强 Ramsey 谓词。输入使用 [GraphMeasure](GraphMeasure.lean) 的 `Native.hasMeasure` 与 YesMetaZFC 的 `Measurable_d`。

* [HullChain](HullChain.lean) 和 [HullLimit](HullLimit.lean) 在地模型中递归构造长度为 $\kappa$ 的链。每一层加入先前的短子集及指定的运算结果。不可达性控制大小，正则性控制短序列的出现阶段。
* [HullSlice](HullSlice.lean) 将所得参数集与 $H(\kappa^+)$ 相交，得到含给定 $A\subseteq\kappa$ 的传递部分。[HullCertificate](HullCertificate.lean) 同时给出分离和收集公理模式的见证。
* [HullAmenability](HullAmenability.lean) 将正规测度限制到传递部分。在建链时要求对每个 $\kappa$ 长的集合序列收进测度一项的索引集，由此得到弱顺从性。[MeasurableSource](MeasurableSource.lean) 完成两个强 Ramsey 结论。

[StrongPointwise](StrongPointwise.lean) 的 `Object.Joint.derive_pointwise` 将指定基数与完整迭代写入同一句 ZFC 定理。对每个满足嵌入版、局部测度版强 Ramsey 条件或可测条件的 $\kappa$，[MixedPresentations](MixedPresentations.lean) 给出的可数支撑递归有解。对任意满足递归的表示，所有阶段的 proper 性和末阶段的强迫结论都是推论。[MixedPositions](MixedPositions.lean) 在同一强迫关系中用旧 $\omega_1$ 与该 $\kappa$ 的检查名代入 `AtCardinals_d`。旧 $\omega_1$ 保持不变，$\kappa=\omega_2=2^{\aleph_0}$，有限调色板的两色上界成立，且不存在见证负方括号关系的可数染色。`prescribed_extension` 适用于任意有相应泛型的基模型。

### 正面方向和共同基模型的判据

[PositiveZFC](PositiveZFC.lean) 的 `positive_in_zfc` 证明 ZFC 自身可以推出正面结论的可强迫性，其中包含 $2^{\aleph_0}=\aleph_2$。[CohenPreparation](CohenPreparation.lean) 先强迫 CH，再决定哪个旧序数将成为第二不可数基数。[CohenCapacity](CohenCapacity.lean) 在这个序数的有序对上添加 Cohen 实数。CH 给出 $(\aleph_2)^{\aleph_0}=\aleph_2$，读名编码控制新连续统的上界，对角线上的新实数给出下界。

[ForkCriterion](ForkCriterion.lean) 的 `fork_iff` 证明，对任意扩张 ZFC 的理论 $T$，存在满足 $T$ 的可数基模型及其正反两个泛型扩张，当且仅当 $T$ 加上反面结论的可强迫性是一致的。[CohenEmpty](CohenEmpty.lean) 用空指标集上的单点强迫在给定条件以下作第二步，把该条件强迫的句子变成整个偏序强迫的句子。一般判据允许平凡扩张。强 Ramsey 情形另外有上文指定迭代和两个检查名的结论。这里没有从反面结论推出强 Ramsey 基数的一致性。

### 反射步骤所用的封闭性

[RankedTests](RankedTests.lean) 的 `countable_ranked` 假设含可数封闭源模型的供给理论一致。在相应混合扩张中，对每个新有限染色，同一个源模型给出两个超幂、全部分级表和前沿，并能同时处理下列两种反射请求。

* [RankedReadings](RankedReadings.lean) 将顶点请求与选项表的名字压到 $V_\kappa$。对扩张中的可数生成族，[IndexedNames](IndexedNames.lean) 用 proper 性找到旧可数覆盖。
* 对至多 $\aleph_1$ 个生成元，只要它们都来自第一次超幂里一张以 $\kappa$ 为指标的表，[IndexedBounds](IndexedBounds.lean) 就能截出较短的内部覆盖。[RankedRelations](RankedRelations.lean) 把读名关系拉回有界序数，再在超幂中解码。[IndexedOpen](IndexedOpen.lean) 同时反射开集测试及其不相容性。

这一结果本身没有为任意 $\aleph_1$ 个测度一集合提供共同下界。上文完整的句法相对一致性证明使用强 Ramsey 假设。

### 统一编号下的对角交与顶点递归

[DiagonalRows](DiagonalRows.lean) 和 [DiagonalBase](DiagonalBase.lean) 给出比逐次有界交更强的结论。对源模型或第一次超幂中一张以 $\kappa$ 为指标的表，先将未被测度接受的行补成全集，再取对角交。所有包含这个对角交的某个尾段的旧测度一集合组成一个族。这个族保留了表里所有被接受的行，并在扩张里满足 `LargeSets_d`，包括新选的至多 $\aleph_1$ 个成员的共同下界。

[RankEnumeration](RankEnumeration.lean) 把 $V_\kappa$ 的编号加入源模型，并在第一次超幂中恢复该编号。[DiagonalConflicts](DiagonalConflicts.lean) 统一处理列冲突，[DiagonalTransfer](DiagonalTransfer.lean) 统一处理已经编号的有限模式。两个对角交的交集同时适用于所有顶点步骤。[ListedCharts](ListedCharts.lean) 的 `Decoded.signed` 在这个族上完成带符号的顶点递归。

[ListedSelection](ListedSelection.lean) 的 `derive_listed` 仍有一个显式前提。要只从可数封闭的供给理论推出可强迫性，还需构造状态系统，使开集生成元和回答所用的有限模式分别可由第一次超幂内的表统一编号。这个前提只用于弱化假设的路线。

### 仅用可数封闭性

[LocalMeasures](LocalMeasures.lean) 中的 `Ramsey.SectionNine` 对每个 $a\in H(\kappa^+)$ 要求一个大小为 $\kappa$、包含 $a,\kappa,V_\kappa$ 的传递模型。它满足含收集的 $\mathsf{ZFC}^-$ 和良序原则，对外部 $\omega$ 序列封闭，并带有非主、内部 $\kappa$ 完备、内部正规且弱顺从的测度。[ModelMeasure](ModelMeasure.lean) 要求每个测度一集合属于源模型。完备性和取迹只对图属于源模型的序列量化。[LocalResult](LocalResult.lean) 给出 `Object.Unordered.sectionNine`、`sectionNine_independence` 和 `local_exists`。

证明还给出较弱的充分条件 `Ramsey.LocalMeasures`。保留强不可达性、参数、传递性、公理、可数封闭性和弱顺从的内部完备测度。证明不使用源模型的大小、$V_\kappa$ 的成员资格、额外的良序原则或正规性。

1. [CountableWorld](CountableWorld.lean) 把可数序列封闭性用于任意可数序型。[InternalRows](InternalRows.lean) 用收集把内部二元关系的截面排成序列。[MeasureRows](MeasureRows.lean) 把取迹与完备性应用到这些序列上。
2. [MeasuredTables](MeasuredTables.lean) 先在模型内标记表中所有测度一的行。对于外部选定的少于 $\kappa$ 行，正则性给出行号的共同上界。只交这个界以下所有已标记的行就够了。
3. [RowFamilies](RowFamilies.lean) 区分逐点等式与模测度相等。后者可以在内层提升前代换。外层取交使用逐点相等的行。[StarTables](StarTables.lean) 把统一的代表元表和共同的坐标集联系起来。[OfferTests](OfferTests.lean) 验证外层的精确判定表。
4. [FusionSupport](FusionSupport.lean)、[HistoryFusion](HistoryFusion.lean) 在极限步保持共同的坐标限制。[DiagonalGround](DiagonalGround.lean) 对每个实际阶段的全部未结束目标同时保持这个性质。[HitTables](HitTables.lean) 和 [Hits](Hits.lean) 用同一张表处理所有命中下界。

### 第 9.1 节的参数与 $\omega_1$-Ramsey 表述

[RankParameter](RankParameter.lean) 的 `sectionNine_of_strong` 从 Gitman 的 strongly Ramsey 假设推出第 9.1 节的全部条件。不可达性给出 $|V_\kappa|=\kappa$，故可把 $a$ 和 $V_\kappa$ 一起编码。[HereditaryParameter](HereditaryParameter.lean) 用 $\kappa$ 到传递覆盖的满射把成员关系编码成一个子集。[CollectCollapse](CollectCollapse.lean) 和 [WorldCollapse](WorldCollapse.lean) 在不假定幂集公理的源模型内收集部分递归的图，恢复指定元素。

[Holy 与 Schlicht 的论文](https://arxiv.org/abs/1710.10043) 给出了 $\alpha$-Ramsey 的若干等价表述。下表列出这里用于 $\alpha=\omega_1$ 的两个版本。每个版本都在任意高处选取正则 $\theta$，对该高度的所有 $A\subseteq\kappa$ 使用同一个 $H(\theta)$。每个 $A$ 都属于某个大小为 $\kappa$ 的初等子模型 $M$，其中 $\kappa+1\subseteq M$，且 $M$ 对外部 $\omega$ 序列封闭。允许 $M$ 不传递。

| 入口 | 见证 |
| --- | --- |
| [OmegaOneRamsey](PartEmbedding.lean) | 采用定义 5.1 的传递目标表述。初等嵌入固定 $\kappa$ 以下的序数，移动 $\kappa$，源与目标拥有相同的 $\kappa$ 子集。 |
| [OmegaOneRamseyFilter](HolySchlicht.lean) | 采用定理 5.5(b) 中的正规滤子条件。弱顺从性只取具有模型内满射的族。良基性在内部函数的代表元上检查，见 [FilterUltrapower](FilterUltrapower.lean)。 |

[OmegaEquivalence](OmegaEquivalence.lean) 的 `omegaOne_iff_filter` 证明表中两种形式等价。它的范围限于表中给出的条件。

1. [PartWorld](PartWorld.lean)、[PartClosure](PartClosure.lean) 构造传递坍缩，检验可数封闭性。[HostPairing](HostPairing.lean) 从 $H(\theta)$ 转移配对公式的真值。[HostOrders](HostOrders.lean) 转移良序。
2. 从嵌入出发，[SeedMeasure](SeedMeasure.lean) 在传递模型上取种子 $\kappa$ 导出的测度。[ReturnFilter](ReturnFilter.lean) 将正规滤子和弱顺从性传回原来的 $M$。
3. 从滤子出发，[FamilyMeasure](FamilyMeasure.lean) 得到传递坍缩上的测度。[InternalSelection](InternalSelection.lean) 用收集和内部良序选取见证。[PowerLos](PowerLos.lean) 验证受限超幂的 Łoś 定理。[PowerFixed](PowerFixed.lean) 和 [PowerTrace](PowerTrace.lean) 分别验证临界点与幂集保持。
4. [ParameterNine](ParameterNine.lean) 分别从表中的假设推出第 9.1 节的条件。[OmegaResult](OmegaResult.lean) 的 `Object.Unordered.omegaOne_iteration`、`omegaOne_independence`、`filter_iteration` 和 `filter_independence` 给出无序对上的迭代和独立性结论。

[MeasureToOmega](MeasureToOmega.lean) 从可测性构造上述两种见证。[RamseyComparison](RamseyComparison.lean) 的 `Cubical.IsMeasurable.all_sources` 汇总同一基数上的各项推论。这里没有比较 strongly Ramsey 与 $\omega_1$-Ramsey 两个假设的相对强度。

### 从可测性得到嵌入

[MeasureToRamsey](MeasureToRamsey.lean) 的 `Cubical.IsMeasurable.stronglyRamsey` 证明同一个可测基数满足上面的嵌入定义。更一般地，`MeasureAt.reflect` 允许把 $H(\kappa^+)$ 的任意一个元素作为参数。此处只证明这一方向。

1. [HereditaryTheory](HereditaryTheory.lean) 在 $H(\kappa^+)$ 中验证公理。[Samples](Samples.lean) 同时闭合源模型的元素和超幂的代表函数，每个函数在 $\kappa$ 上的迹都放回源模型。
2. [RestrictedLos](RestrictedLos.lean) 对 YesMetaZFC 的公式作归纳。[DiagonalEmbedding](DiagonalEmbedding.lean) 把结果分别用于常值代表和一般代表，得到初等嵌入。
3. [MeasuredCollapse](MeasuredCollapse.lean) 用可数完备性排除无穷下降链。[CriticalPoint](CriticalPoint.lean) 选择像中最小的非常值序数代表，因此不要求测度正规。[PowerPreservation](PowerPreservation.lean) 用分离和预先闭合的迹证明两个模型在 $\kappa$ 上的子集完全相同。

### 证明导航

* [Measure](Measure.lean)、[Chain](Chain.lean)、[Collapse](Collapse.lean) 和 [NewContinuum](NewContinuum.lean) 处理基数、链条件、坍缩与连续统。[Plan](Plan.lean) 和 [Family](Bundle.lean) 使用连续地址和可数支撑直接定义偏序。
* [PureTransfer](PureTransfer.lean)、[Palette](Palette.lean)、[Limits](Limits.lean) 和 [Graph](Graph.lean) 将两次提升得到的有限约束化为匹配历史上的两色界。[HistoryFusion](HistoryFusion.lean)、[Play](Play.lean) 和 [Hits](Hits.lean) 处理长为 $\omega_1$ 的构造、融合与选择。
* [FiniteColors](FiniteColors.lean) 和 [Residues](Residues.lean) 在布尔完备化中对任意有限着色名字给出两色界，再对可数着色在同一大集上省去一个完整的模三剩余类。[MeasurableModel](MeasurableModel.lean) 将遗漏颜色的结论送入 YesMetaZFC。
* [ProductModel](ProductModel.lean) 以可数闭坍缩和有限条件着色的乘积得到 $R$。这一侧无需大基数或环境宇宙的 CH 假设。[SentenceModels](SentenceModels.lean) 把两个构造放到同一语句下比较。

## English

**Strongly Ramsey theorem** · Start with [StrongQuestion.lean](StrongQuestion.lean). The only hypothesis of `question_10_1_from_embeddings` is the consistency of ZFC with a strongly Ramsey cardinal in Gitman's elementary embedding formulation. The theorem `question_10_1_expanded` spells out consistency and non-derivability for both signs of the question. The theorem `question_10_1_counterexample` gives the countermodel with continuum $\aleph_2$ and the optimal two-color bound.

### Relation to the public preprint

The companion manuscripts here cover the measurable-cardinal argument in [*A Two-Color Bound for Pairs at the Second Uncountable Cardinal*](https://hexagonmath.org/2612.08403v1). For the measurable-cardinal case of §1, the Lean development proves the two-colour bound for all finite colouring names in the Boolean completion of a concrete forcing and derives omission of a residue class for countable colourings. The comparison covers every stage of the iteration. The object language quantifies over all internal finite palettes and all colourings. The Lean supplement below covers the strongly Ramsey and countably closed cases of §9.

Todorčević and Zhang ask in [Stepping up to higher dimensions](https://arxiv.org/abs/2611.35292), §10, Question 10.1, whether failure of CH implies that a single colouring of pairs from $\omega_2$ by natural numbers takes every colour on every subset of size $\aleph_1$. Write $R$ for the existence of such a colouring, denoted by $S$ in the paper.

Assuming an uncountable cardinal carrying a nonprincipal cardinal-complete ultrafilter in the ambient Lean universe, `Object.independence` gives consistency of each sign and nonderivability of both signs for each row of the table above. The first two rows concern $R$ and the last concerns the implication. The project uses the actual YesMetaZFC derivation relation. The next section gives the syntactic transfer for functions on unordered pairs.

### The syntactic reduction in the original manuscript

The consistency reduction listed as open in the manuscript appendix is now formalized as `Object.Joint.measurable_con` in [MeasurableRelative](MeasurableRelative.lean). From $\mathrm{Con}(\mathsf{ZFC}+\text{there is a measurable cardinal})$ it obtains $\mathrm{Con}(T+R)\land\mathrm{Con}(T+\neg R)$ for $T=\mathsf{ZFC}+2^{\aleph_0}=\aleph_2$. The theorem `measurable_independence` gives all three independence statements above.

### Syntactic relative consistency from a strongly Ramsey cardinal

Start with [StrongRelative](StrongRelative.lean). Write $T$ for ZFC plus “there is a strongly Ramsey cardinal”. [StrongSentence](StrongSentence.lean) defines the single first-order sentence `hasStronglyRamsey` and checks its equivalence to the embedding definition in the full small-graph universe.

| Theorem in `Object.Joint` | Conclusion |
| --- | --- |
| `strong_derivation` | $T$ proves there is a set forcing which gives $2^{\aleph_0}=\aleph_2$ and, for every finite coloring, a set of size $\aleph_1$ seeing at most two colors. |
| `relative_extension` | From $\mathrm{Con}(T)$ obtain an enumerated model of $T$ with a generic extension satisfying `negative`. |
| `relative_independence` | From $\mathrm{Con}(T)$ obtain consistency of each side, independence of $R$ at the fixed continuum, and independence over ZFC of the implication in Question 10.1. |
| `strong_alternatives` | $T$ proves that each answer is attainable by set forcing. |
| `relative_fork` | From $\mathrm{Con}(T)$ obtain positive and negative generic extensions of a single enumerated ground. |
| `relative_diagram` | From $\mathrm{Con}(T)$ obtain successive extensions whose composite is also a forcing extension over the original ground up to isomorphism. All three embeddings preserve the ordinals and add none. |

`Consistent` and `Derives` refer to first-order syntax in YesMetaZFC. [StrongAlternatives](StrongAlternatives.lean) and [StrongDiagram](StrongDiagram.lean) allow an externally ill-founded ground. Reading names, finite histories and fusion use its own natural numbers. For a transitive ground, see `ground_and_extensions` below, which uses a large cardinal in the ambient universe.

To trace the proof backwards, follow `strong_derivation` to `graded_selection`, then `selection_fronts` in [MixedSelection](MixedSelection.lean) and `registers` in [MixedRegisters](MixedRegisters.lean). The root file `CheckFormalizations.lean` checks the statements and their axiom dependencies.

The negative model uses a countably supported forcing of continuous charts and countable partial collapse maps. The argument establishes its required properties directly. Two lifts, finite decisions, fusion, and the closed-graph selection argument bound every finite colouring name by two colours on a set of size $\aleph_1$. Reduction modulo three omits a whole residue class for countably many colours. The positive model uses a countably closed collapse times a finite-condition colouring. It requires no ambient CH assumption. Both models satisfy $2^{\aleph_0}=\aleph_2$.

### Functions on unordered pairs

[Object.Unordered.independence](PairResult.lean) gives the three rows for actual set functions in the model, using YesMetaZFC's `ZFC_not_CH` for the second row. The domain $E$ consists of exactly the two-element subsets of $\omega_2$. A set $A$ sees colour $n$ if some $u\in E$ satisfies $u\subseteq A$ and $F(u)=n$.

* [FunctionGraph](FunctionGraph.lean) constructs the function from the symmetric relation. [OrderedGraph](OrderedGraph.lean) goes in the other direction, filling the diagonal with a chosen colour. [PairSpectrum](PairSpectrum.lean) checks the colours on every subset. [PairSentences](PairSentences.lean) proves the equivalences in ZF.
* [Object.Unordered.iteration](PairIteration.lean) fixes the check names for $\omega_1$ and $\kappa$ and treats all finite colouring functions, the binary spectrum and failure of the countable spectrum in one Boolean algebra.
* In YesMetaZFC's full small graph universe, [Native.literal](GraphSpectrum.lean) identifies the question sentence with `Question` from [Statement](Statement.lean). The comparison covers [all maps](GraphPaint.lean), all subsets, [every finite palette](GraphFinite.lean), [the continuum and the binary case](GraphStatements.lean). [Native.measurable_iff](GraphMeasure.lean) identifies `IsMeasurable` with YesMetaZFC's `Measurable_d` in that universe, cardinal by cardinal. `Native.independence` takes truth of the measurable-cardinal sentence in this full universe as its hypothesis.
* [RemainderMap](RemainderMap.lean) and [MissingClass](MissingClass.lean) derive omission of an entire residue class in ZF. They fix one $A$ and one $r<3$ before quantifying over $q\in\omega$ in the model. [Native.literal_residues](GraphResidues.lean) checks that every $3q+r$ is absent on that set. [Object.Unordered.counterexample](ExactCounterexample.lean) puts this conclusion, the continuum value, the binary spectrum, the finite bound and failure of the countable spectrum in one model.

### Checking the original quantifiers and the joint theories

[EdgeImages](EdgeImages.lean) uses `{p : Set X // p.encard = 2}` for $[X]^2$. The domain $[A]^2$ consists of those pairs contained in $A$. In `EdgeImages.question_on_pairs` the spectrum is the ordinary image $f[[A]^2]$. For each fixed $f$, `uncountable_iff` proves that testing sets of size $\aleph_1$ suffices to test every uncountable set. In `finite_on_pairs` the extended cardinality of the image is at most $2$.

[JointModels](JointModels.lean) proves `Object.Joint.measurable` with the same two models for both separations. Both satisfy the built-in negation of CH and $2^{\aleph_0}=\aleph_2$. The negative theory includes the finite bound, binary sharpness, failure of the countable spectrum and omission of an entire residue class. By `Object.Joint.all_presentations` each sentence of this theory has Boolean value one. Every nonzero condition belongs to a Boolean point whose quotient satisfies the entire theory.

### The reverse implication and sharpness

[HartogsCH](HartogsCH.lean) proves in ZF that our CH agrees with the Hartogs formulation in YesMetaZFC. Use `Object.native_notCH_splits` for the result over `ZFC_not_CH kpair_convention_l`.

* [HomogeneousSet](HomogeneousSet.lean) proves the required instance of Erdős–Rado internally. For each terminal vertex, recursively select earlier vertices agreeing with its colours on previous selections. If all histories are countable, a real code [determines the terminal vertex](HistoryRigid.lean). Under CH there are too few codes. In an uncountable history, fix a colour towards the terminal and take exactly $\aleph_1$ vertices in that fibre.
* [ReverseCH](ReverseCH.lean) obtains $\mathrm{ZFC}\vdash R\Rightarrow\neg\mathrm{CH}$ in `Object.strong_imp_notCH`. Under the measurable hypothesis, `Object.equivalence_splits` gives independence of the biconditional $\neg\mathrm{CH}\Leftrightarrow R$ over ZFC.
* For two colours, [Object.binary_iff_notCH](BinarySpectrum.lean) proves in ZFC that $\omega_2\nrightarrow[\omega_1]^2_2$ is equivalent to $\neg\mathrm{CH}$. The colouring compares binary sequences in lexicographic order. [CutCounts](CutCounts.lean) uses finite prefixes to show that every monotone set is countable. [Object.measurable_sharp](Sharpness.lean) obtains the binary spectrum, the bound of two for every finite palette and the failure of the countable spectrum in one model.

Over ZFC alone, [Object.over_zfc](OverZFC.lean) uses the CH model from YesMetaZFC and the product model to prove independence of each of $R$, the finite two-colour bound and the binary spectrum. The first two rows of the table impose a background that rules out the CH model. See `Object.positive_background` and `Object.positive_question` for the remaining conclusions that need no large cardinal.

### The finite bound in the object language

Write $F$ for the assertion that every colouring of $[\omega_2]^2$ with any nonzero finite number of colours admits a subset of size $\aleph_1$ using at most two colours. The witnesses may coincide. [TwoSentence](TwoSentence.lean) encodes $F$ as a single sentence, `Object.twoColors`. [TwoInternal](TwoInternal.lean) uses the Boolean semantics of bounded quantification to pass from the individual numerals to every internal natural number. Under the measurable hypothesis, [TwoModel](TwoModel.lean) proves consistency of $\mathrm{ZFC}+2^{\aleph_0}=\aleph_2+F+\neg R$ in `Object.measurable_full`.

Within any model of ZF, [Compress](Compress.lean) constructs the graph of a retraction to the first three colours by separation. A set witnessing all colours still sees all three. [Consequences](Consequences.lean) uses [completeness](LargeModels.lean) to obtain $\mathrm{ZF}\vdash F\Rightarrow\neg R$ in `Object.finite_imp_zf`. Thus the model of $R$ also refutes $F$. The theorem `Object.measurable_finite_splits` proves independence of $F$ over each of the three background theories in the table.

### Comparing the iteration in §2

[IterationResult](IterationResult.lean) proves the Boolean version of Theorem 1.1 for **every** system satisfying [CS.Iterates](NamedIteration.lean), and supplies a witness to those rules. The first forcing is trivial. At a successor, [Plan.nextIso](NextEquivalence.lean) compares the chart algebra with the two-step construction using all perfect-tree names and then all names for countable partial maps from $\omega_1$ to $\gamma+1$. Both the [tree](SacksComparison.lean) and the [domain](CollapseComparison.lean) may be new. At limits, [Plan.limit_projects](LimitEquivalence.lean) recovers the coordinates of a thread by regular projection. At countable cofinality all coherent nonzero threads are allowed. At other nonzero limits we take those induced from a bounded stage.

[CS.compatibleIso](IterationIso.lean) compares all the Boolean completions simultaneously and respects their complete embeddings. [PinnedOrdinals](PinnedOrdinals.lean) fixes the check names of the old $\omega_1$ and $\kappa$ under this comparison. The theorem `Object.iteration_result` proves that these ordinals are the first and second uncountable cardinals, that $2^{\aleph_0}=\kappa$, and that the two-colour bound holds. It gives both the bound on arbitrary names with a fixed finite palette and the single internal sentence quantifying over all nonempty finite palettes.

### A strongly Ramsey starting point

The Lean supplement uses the single-parameter formulation of Gitman's [Ramsey-like cardinals](https://arxiv.org/abs/0801.4723), Definition 1.4. For each subset of $\kappa$, [RamseyEmbedding](RamseyEmbedding.lean) requires a transitive $\kappa$-model containing that subset and an elementary embedding with critical point $\kappa$ preserving the subsets of $\kappa$. The source is closed under external sequences of every ordinal length below $\kappa$. [World](World.lean) lists the axioms, including collection and full separation. The source also satisfies the well-order principle.

The [parameter](RamseyParameter.lean) encodes many [graphs](RamseyGraphs.lean) at once. Power-set preservation supplies the [trace](RamseyTrace.lean) needed for the local measures in [RamseyHulls](RamseyHulls.lean). In [FiniteColors](FiniteColors.lean) the model is chosen after the colouring name is fixed. The theorem [Object.ramsey_independence](RamseyResult.lean) recovers all three rows. The same hypothesis yields `Object.ramsey_iteration`, `Object.ramsey_full` and `Object.ramsey_finite_splits`. [RamseySharpness](RamseySharpness.lean) proves sharpness and the versions using the biconditional and the built-in CH sentence. The linked manuscripts present the measurable-cardinal version.

For functions on unordered pairs, `Object.Unordered.ramsey_independence`, `Object.Unordered.ramsey_counterexample` and `Object.Unordered.ramsey_iteration` in [RamseySharpness](RamseySharpness.lean) give the same independence results and omission of a whole residue class.

### Two generic extensions of a common ground

[StrongSentence](StrongSentence.lean) proves `Object.Joint.ground_and_extensions`. Given a strongly Ramsey cardinal, it constructs three countable transitive set models with exactly the same ordinals. The ground $G$ satisfies $\mathsf{ZFC}$ and the single sentence `hasStronglyRamsey`. The extensions satisfy the theories `positive` and `negative` of [JointModels](JointModels.lean), respectively. Both have continuum $\aleph_2$. One has a full-spectrum colouring. The other has the sharp bound of two and omission of a whole residue class modulo three on one large set. All cardinalities and colourings are interpreted in the respective models.

In [CountablePosets](CountablePosets.lean), `SetForcing.Extends` requires a partial order with both carrier and relation in the ground, a filter meeting every dense subset in the ground, and equality of the extension with the evaluations of all hereditary ground names. [CountableEdges](CountableEdges.lean) meets one dense set per pair of names to witness true membership by an actual child. [SameOrdinals](SameOrdinals.lean) bounds ranks by forgetting the weights of a tree. [GenericValuation](GenericValuation.lean) compares ordinary names with Boolean names. [GenericSeparation](GenericSeparation.lean) allows a prescribed nonzero condition in each algebra.

The theorem `model_iff` in [WorldSentence](WorldSentence.lean) recognizes the transitive models used here by one first-order formula. The seven fixed axioms use YesMetaZFC relativization. Two external sets of definable unary predicates and partial graphs code the separation and collection schemes. [CertificateTruth](CertificateTruth.lean) proves the required instances by induction on formulas with arbitrary parameters. [SetSequences](SetSequences.lean) and [MeasureSentence](MeasureSentence.lean) handle closure under short sequences, internal normality and completeness, and weak amenability. The theorem `Object.Joint.stronglyRamsey_sentence` identifies truth in the full small-graph universe with the original embedding definition.

[TwoCritical](TwoCritical.lean), [ProductPower](ProductPower.lean), [ProductRange](ProductRange.lean) and [ProductMeasure](ProductMeasure.lean) give the two ultrapowers, the critical points, Łoś's theorem for the product, and the two seeds. In [FailureTable](FailureTable.lean) the second test can have parameters belonging only to $M_1$. [HullOrdinals](HullOrdinals.lean) identifies the forcing coordinates with the ordinals below $j(\kappa)$. The theorem `Supply.shared` in [SharedSource](SharedSource.lean) gives a common source for at most $\kappa$ finite colouring names, allowing separate palettes, conditions and witnesses.

The hypothesis of `Object.Joint.strong_answer` is truth of the large-cardinal sentence in the full small-graph universe. It yields the generic extensions, consistency and nonderivability. Starting solely from $\mathrm{Con}(\mathsf{ZFC}+\mathrm{SR})$, `relative_extension` also handles grounds with externally ill-founded membership and nonstandard natural numbers.

### Comparison with internal forcing in YesMetaZFC

[ForcingAgreement](ForcingAgreement.lean) proves `SetForcing.force_iff` for every complete Boolean algebra $A$, nonzero condition $p$ and pure set-theory sentence $s$. In the full set universe the YesMetaZFC forcing relation $p\Vdash s$ for the coded positive cone is equivalent to $p\le\lVert s\rVert_A$. [InternalFilter](InternalFilter.lean) passes from global to local density, [InternalNames](InternalNames.lean) identifies names with internal supports, and [InternalComparison](InternalComparison.lean) identifies the name quotient with the ordinary generic extension. [CollapseForce](CollapseForce.lean) reflects the forcing formula with the condition as a parameter.

[ForceableSentence](ForceableSentence.lean) defines `forceable s` by asking for a nonempty forcing order all of whose conditions force $s$. [StrongForcing](StrongForcing.lean) proves `strong_forces` in the full small-graph universe. Under the strongly Ramsey hypothesis, the positive cones of the original iteration and the product each supply one order forcing all sentences of the corresponding theory.

[ArbitraryGround](ArbitraryGround.lean) proves $\mathrm{Con}(\mathsf{ZFC}+\texttt{forceable}(s))\Rightarrow\mathrm{Con}(\mathsf{ZFC}+s)$ even for nonstandard grounds. [JointGoals](JointGoals.lean) reduces the entire negative theory over ZFC to $2^{\aleph_0}=\aleph_2$ and the two-colour bound for finite colourings. In [SyntacticTransfer](SyntacticTransfer.lean), `syntactic` needs only consistency of ZFC with the forceability of this conjunction. The theorem `strong_derivation` in [StrongRelative](StrongRelative.lean) supplies the forcing derivation.

### The large-cardinal reduction of Section 9 in ZFC

[SupplyConsistency](SupplyConsistency.lean) proves $\mathsf{ZFC}+\mathrm{SR}\vdash\texttt{hasSupply}$ in the first-order calculus (`Object.Joint.derive_supply`) and gives the corresponding syntactic consistency implication (`consistent_supply`). The ground can be ill-founded and its natural numbers can be nonstandard. In [RelativeSupply](RelativeSupply.lean), `derive_reduction` first proves the equivalence of subset parameters and arbitrary $H_{\kappa^+}$ parameters at the same cardinal, then weakens closure under short sequences to countable closure.

* [RelativeRegular](RelativeRegular.lean) and [RelativeRectangle](RelativeRectangle.lean) treat tails and short intersections. [RelativeCoding](RelativeCoding.lean) brings a binary relation into the source by canonical ordinal pairing. Two rows of the incidence matrix of a proposed injection $\kappa\to\mathcal P(\alpha)$ would agree everywhere. [RelativeInaccessible](RelativeInaccessible.lean) completes the derivation of inaccessibility.
* [RelativeParameters](RelativeParameters.lean) transports membership on a transitive set to $\kappa$ and recovers each value by an internal Mostowski collapse. [RelativeRank](RelativeRank.lean) puts $V_\kappa$ and the given parameter into a single source.
* [StandardSupply](StandardSupply.lean) identifies the new sentence with the original `SectionNine`. In the full universe the parameterized local measures already imply inaccessibility. In [SupplyModels](SupplyModels.lean), `same_ground` retains both large-cardinal sentences and both forcing predictions in the same countable transitive ground.

The theorem `via_supply` isolates one sufficient step for a purely syntactic transfer. It suffices to derive `forceable noGoal` in $\mathsf{ZFC}+\texttt{hasSupply}$. The theorem `supply_forces` establishes the implication in the full small-graph universe.

### The double ultrapower in an arbitrary ground

[DiagramModels](DiagramModels.lean) proves `Object.Joint.consistent_diagrams`. Starting with $\mathrm{Con}(\mathsf{ZFC}+\mathrm{SR})$ it gives an enumerated model retaining both large-cardinal sentences. For each of its $H_{\kappa^+}$ parameters, this model constructs the two transitive ultrapowers of Section 9, the collapse graphs and all four elementary maps. The weaker hypothesis gives `countable_diagrams`.

* [RelativeTowerSentence](RelativeTowerSentence.lean) derives `towers` in ZFC. For every countably closed source and its measure the sentence specifies the representatives, membership relations, collapses, coordinates and map graphs. It asserts commutation, the critical point calculations and preservation of $\mathcal P(\kappa)$. [RelativeDiagram](RelativeDiagram.lean) proves elementarity separately for every actual formula with arbitrary parameters.
* [RelativeChoice](RelativeChoice.lean) uses collection, separation and well-orders in the source to choose witness graphs. [RelativeComplete](RelativeComplete.lean) and [RelativeWellFounded](RelativeWellFounded.lean) exclude descents indexed by the ground's own $\omega$. Well-foundedness is internal throughout, even with nonstandard natural numbers.
* [RelativeProductLos](RelativeProductLos.lean) reads the measure within each row first. [RelativeWideTrace](RelativeWideTrace.lean) compresses the two indices of the tests. [RelativeRowChoice](RelativeRowChoice.lean) selects the regressive row values simultaneously inside the source. [RelativeCritical](RelativeCritical.lean) identifies the second coordinate with $j(\kappa)$, proves that $k$ fixes every ordinal below it and moves it, and obtains $\sigma(\kappa)=j(\kappa)$. [RelativeSubsets](RelativeSubsets.lean) transposes a relation to prove that $M_0$ and $M_1$ have the same subsets of $\kappa$.

### First-order derivations of closure, transfer and bounded intersection

[PreparedModels](PreparedModels.lean) proves $\mathsf{ZFC}+\mathrm{SR}\vdash\texttt{hasReady}$ in `Object.Joint.strong_preparation`, with the consistency implication in `consistent_ready`. This sentence specifies inaccessibility, the two ultrapowers, countable closure, shared tables, bounded intersections and the transfer of failures. [RelativePrepared](RelativePrepared.lean) proves the equivalence to the countably closed source hypothesis at each cardinal in ZFC.

* [RelativeWeakCardinal](RelativeWeakCardinal.lean) obtains strong inaccessibility using only the graph of a short cofinal map and the incidence matrix of a power-set injection.
* [RelativeClosure](RelativeClosure.lean) transposes a sequence of representatives to one representative. Closure passes to the power at lengths which the diagonal map fixes pointwise, including the ground's own natural numbers in both powers.
* [RelativeArrays](RelativeArrays.lean) brings an entire list of subsets of $\kappa$ from $M_1$ to $M_0$. In [RelativeIntersection](RelativeIntersection.lean), `bounded_array` intersects precisely the rows below a given bound accepted by the measure. The set of accepted indices is itself internal.
* [RelativeTestTransfer](RelativeTestTransfer.lean) proves `test_collision` for two arbitrary formulas on conditions indexed by $\kappa$. The first parameter list is in $M_0$, the second in $M_1$. The rows having a common witness form a measure-one set exactly when the two lifted tests at $\kappa$ have the same witness below $j(\kappa)$. The conclusion of `test_transfer` gives the exact complement of the projection of the failures.

The theorem `via_prepared` separates the local measure assumptions from the forcing argument. The following sections construct the iteration in an enumerated ground. [StrongRelative](StrongRelative.lean) uses the same strongly Ramsey cardinal for the iteration and all colorings.

### The original iteration over an enumerated ground

In [MixedModels](MixedModels.lean), `Object.Joint.consistent_mixed` starts with $\mathrm{Con}(\mathsf{ZFC}+\mathrm{SR})$ and obtains a single enumerated ground, the prepared local measures, the iteration and its actual generic extension. The variant `countable_mixed` uses consistency of the countably closed hypothesis of Section 9. The ground may have externally nonstandard natural numbers and ordinals.

* [AlternatingRule](AlternatingRule.lean) and [AlternatingSteps](AlternatingSteps.lean) implement both coordinates. At $2\gamma$ add a Sacks real. At $2\gamma+1$ compute the countable partial functions from the old $\omega_1$ to $\gamma+1$ in that intermediate model. [AlternatingDerivation](AlternatingDerivation.lean) derives existence and properness of every row of the countable-support iteration in first-order ZFC.
* [AlternatingExtension](AlternatingExtension.lean) proves that the check maps preserve $\omega_1$ and commute with prefix embeddings. [AlternatingReal](AlternatingReal.lean) gives a Baire real missing from each strict prefix. Every final real has a name from a strict prefix, and the continuum is at least the final cofinality of the old length.
* [AlternatingCollapse](AlternatingCollapse.lean) recovers a collapse generic over the intermediate model. [AlternatingUnion](AlternatingUnion.lean) takes its union in the final model to obtain a surjection. [AlternatingCardinal](AlternatingCardinal.lean) bounds each ordinal below the old length by $\aleph_1$.

`Run.second` assumes the length stays a cardinal. `Run.continuum` also assumes regularity and an upper bound for the continuum. The theorem `via_mixed` reduces the problem to obtaining `noGoal` in this extension.

### A first-order proof of the chain condition and the continuum value

[IterationZFC](IterationZFC.lean) proves `Alternating.derives_iteration` in first-order ZFC. At each strongly inaccessible length $\kappa$ the mixed iteration exists. All such iterations satisfy the $\kappa$-chain condition and every condition forces $2^{\aleph_0}=\aleph_2$. In each actual generic extension `Run.every_generic` further identifies the image of the length as the regular $\omega_2$. This uses neither CH nor external well-foundedness of the ground.

* [RowInduction](RowInduction.lean) works inside the ground. Each strict prefix has fewer than $\kappa$ classes modulo mutual strengthening. The collapse to a singleton fails separativity. [RowLimitBound](RowLimitBound.lean) tests restrictions against earlier representatives and [RowStepOrder](RowStepOrder.lean) determines name values from membership decisions on a dense set.
* [RowChain](RowChain.lean) reflects an entire antichain into one strict prefix. The density bounds may vary with the prefix. [RowCover](RowCover.lean) covers the range of a short function by a small old set and [RowPreservation](RowPreservation.lean) deduces regularity.
* [RowRealCodes](RowRealCodes.lean) takes the union of the old power sets $\mathcal P(E\times\omega)$ for the earlier sets of representatives $E$. [RowReadCode](RowReadCode.lean) decodes reals using only the terminal generic. [RowContinuum](RowContinuum.lean) proves the full continuum equality.

In [MixedContinuum](MixedContinuum.lean), `consistent_continuum` constructs a generic extension satisfying the common background from $\mathrm{Con}(\mathsf{ZFC}+\mathrm{SR})$. For every coloring with an internally finite nonempty palette, `Mixed.strong_colors` gives a set of size $\aleph_1$ seeing at most two colors.

### Two images of the same iteration and the product over the root

[MixedCuts](MixedCuts.lean) proves `consistent_cuts` in the ground used above. The choice of the local measure in §9 can accommodate an arbitrary extra parameter of hereditary size at most $\kappa$ alongside the coded iteration and $V_\kappa$.

* [OrdinalCodes](OrdinalCodes.lean) identifies conditions exactly up to mutual extension and codes the classes by ordinals. [OrdinalProjections](OrdinalProjections.lean) treats restriction and splicing. [OrdinalSupports](OrdinalSupports.lean) obtains countable sequences from actual supports. [OrdinalCritical](OrdinalCritical.lean) uses the bound on each short row and countable boundedness at the critical point.
* [LiftedCuts](LiftedCuts.lean) identifies $P^1_\kappa=P$ and $P^2_{\kappa_1}=P^1$ with their orders. [LiftedSigma](LiftedSigma.lean) proves $\sigma(s)\restriction\kappa_1=s\restriction\kappa$ using the other factor map.
* [CutTables](CutTables.lean) codes the product, levels and marking by ground sets. [CutMarking](CutMarking.lean) proves that $d=(r,s)\mapsto r\wedge\sigma(s)$ preserves order, commutes with all initial projections and is an order isomorphism at the first cut.

### Coherent Boolean homomorphisms

[MixedHom](MixedHom.lean) proves the initial-segment lemma of §3 in `consistent_homomorphisms`. Both completions use the ground's regular open sets. A single graph $\pi$ from $\mathrm{RO}(P^2)$ to $\mathrm{RO}(\mathbb D)$ respects top, bottom, complement and binary meet. It restricts to each initial algebra, satisfies $d\le\pi(\widehat d)$ and agrees with the canonical identification at the first cut. No preservation of infinite joins is assumed.

* [InternalMaximal](InternalMaximal.lean) constructs maximal chains by internal ordinal recursion. [MarkedExtension](MarkedExtension.lean) adjoins a new decision to a filter compatible with the marks. [MarkedDecision](MarkedDecision.lean) projects an obstruction to the current cut to obtain the exact complement law.
* [MarkedSequence](MarkedSequence.lean) chooses the coherent tables in the ground, including at limit cuts. [MarkedHom](MarkedHom.lean) turns their columns into the required function graph.
* [CutSubalgebra](CutSubalgebra.lean) identifies the initial subalgebras by trace and inverse image. [CutProjection](CutProjection.lean) gives a bounded formula for the least upper projection. [CutRestrictions](CutRestrictions.lean) proves $\mathrm{pr}(\pi(b))\le\pi(\mathrm{pr}(b))$ and the transfer to the first cut.

### Finite assignments over one earlier generic

[MixedAssignments](MixedAssignments.lean) connects the Boolean part of the simultaneous extension argument in Section 3 to the consistency construction. Trees, successor sets and finite meets are interpreted in the ground model, including trees that are internally finite but externally infinite. `CutBackward` and `CutSmaller` prove the backward induction and closure of its values in the second ultrapower. `CutCommonGeneric` supplies a continuation for each child over the same earlier generic, with a corresponding statement at the first coordinate of the root. [MixedCombine](MixedCombine.lean) and [GradeAssemble](GradeAssemble.lean) treat branch amalgamation and protection of splitting levels.

### From an internal colouring to a product partition

[MixedPalette](MixedPalette.lean) proves `consistent_palettes` from consistency of the strongly Ramsey theory, for every internally finite nonempty palette and every symmetric colouring in a single extension satisfying the continuum equation. `ColorNormalize` reduces arbitrary names to small ground tables and recovers every edge over the original generic. `ColorSeed` evaluates at $(\kappa,\kappa_1)$ in the double ultrapower. `ColorFiniteJoin` uses internally finite meets and complements to preserve finite joins through the projection. `ColorFamily` codes the product partition by one set. `ColorContinuations` imposes a colour constraint on selected terminal assignments.

The hypothesis of `via_selection` in [ColorReduction](ColorReduction.lean) asks for an internal selection of $\aleph_1$ vertices in this extension. The final proof uses [GradedReduction](GradedReduction.lean) for sources carrying the graded tables.

### Quotient products in the actual extension

[MixedQuotient](MixedQuotient.lean) presents a quotient by ground conditions with root in the generic. The synchronized pairs are dense in the product of two independent quotients and reflect compatibility. `QuotientInside` and `QuotientActual` construct the square, the partition and its subjoins in the extension. `QuotientFinite` pulls back internally finite parameters selected in the extension. `Product.comparison` gives a ground criterion for each family of rectangles indexed by ground sets, with one root condition working for the entire family. For splitting and fusion in the tail see [MixedSplit](MixedSplit.lean) and [MixedTailFusion](MixedTailFusion.lean).

### Transferring finite constraints simultaneously

[MixedTransfer](MixedTransfer.lean) applies the two ultrapower tests to joins of colors in the quotient product. Every first-power label has a table in the source. With that representation fixed, a choice of colors and a finite pattern in the extension admit one ground measure-one set for the whole pattern. Each vertex in that set meeting the label has a continuation table in the first ultrapower. Children admit continuations over the same earlier generic, and designated leaves satisfy the color restriction. With no protected coordinates, `Product.one` produces an actual stronger condition in the quotient. The finite-front construction below handles the protected case.

### Common measure sets in the extension

[MixedMeasure](MixedMeasure.lean) takes the iteration and the source for each coloring at the same strongly Ramsey cardinal. The source and both ultrapowers retain closure under sequences shorter than \(\kappa\). [MeasureAbove](MeasureAbove.lean) proves Section 4 (iii) inside the extension. A new family of at most \(\aleph_1\) old measure-one sets contains a common old measure-one subset in its intersection. It can be taken above at most \(\aleph_1\) earlier vertices. The measure need not decide new subsets. With only countable closure, `Mixed.array_bound` still works for entries from one array in the first ultrapower. `Joint.derive_closed` reduces the derivation of forceability to a vertex selection hypothesis.

### Reflecting open tests in the extension

[MixedReflection](MixedReflection.lean) proves the simultaneous vertex principle used for reflection in Section 7. Each source table gives open requirements indexed by vertex and test number. The requested list may be new in the extension, of size at most the first uncountable cardinal. If one tail condition at the seed has dense witnesses for each test, the actual generic supplies a vertex meeting the whole list. `Product.select` simultaneously allows measure requirements and lower bounds on the vertex. [ShortReading](ShortReading.lean) reads new parameters using bounded root codes. [ReflectGround](ReflectGround.lean) reduces failure to one root condition and [ReflectRoot](ReflectRoot.lean) obtains the contradiction over the same generic.

### Reflecting requirements involving the actual edge colors

[MixedClauses](MixedClauses.lean) treats an entire family of label tests at once. One source table recovers any given first-power relation column by column at the seed. Each column is available for finite transfer. In the extension each open requirement may be an arbitrary disjunction of alternatives specifying a label test, an earlier vertex and an edge color. `Product.vertex` in [ClauseReflection](ClauseReflection.lean) reflects these requirements for the actual coloring, with common measure constraints and bounds on the vertex. Fusion and the perfect-set construction below supply the witnesses.

### New open sets and bounded stages

[MixedOpenTests](MixedOpenTests.lean) handles the form of Section 5 (c) for families generated by conditions. After fixing the quotient product and its partition, take a new family of at most the first uncountable cardinal many indexed generators in the extension. One relation in the first ultrapower gives dense refinements of all the opens. [OpenColumns](OpenColumns.lean) connects the resulting labels to reflection for the actual coloring and to rectangle transfer.

[PrefixCapture](PrefixCapture.lean) supplies the stage bound in Section 8. Every new subset of a ground set of size below the iteration length appears at some bounded stage and all subsequent stages. This also holds for new subsets of larger ground sets if the subset has size at most the first uncountable cardinal in the extension.

### The final Sacks coordinate and the two-color set

[MixedLast](MixedLast.lean) proves §8 from the ground tests of §2 and a signed sequence as in §7. A positive answer puts a whole level of the tree inside the test. A negative answer avoids it. For tests consisting of words at one level these are the two cylinder constraints. Each target family supports the requests of unboundedly many rows. Whenever distinct rows do not request opposite answers, the color of their actual edge must be one of the two chosen colors.

[LastCut](LastCut.lean) captures both signs and the pullback of the allowed graph. [LastAbsolute](LastAbsolute.lean) transfers the bounded requirements back to the earlier model, where [LastPerfect](LastPerfect.lean) proves density and compatibility. [LastSelection](LastSelection.lean) forms the unbounded set by separation in the final model and proves the size and color conclusions for its image. It uses the actual generic from [PrefixSacks](PrefixSacks.lean). The inputs are `GroundTests` and `Signed`. The enumeration of vertices itself need not occur early.

### The Sacks property for the mixed iteration

[RowSacksProperty](RowSacksProperty.lean) proves the Sacks property at every row, for any prescribed positive ground width tending to infinity. Every new function on the naturals is captured pointwise by a ground slalom of the given width. [RowFactorization](RowFactorization.lean) and [RowTransport](RowTransport.lean) decompose a successor over the original ground parameters. The Sacks step uses binary-tree localization. The countably closed collapse adds no new functions on the naturals. The varying-factor countable-support preservation theorems handle limit rows.

### Ground tests and a direct perfect-subtree construction

[MixedGroundTests](MixedGroundTests.lean) discharges the ground-test input of §8. For any perfect tree in any bounded prefix extension there is an infinite ground family of tests. Every assignment of signs in the prefix extension is realized by a perfect subtree. Each selected test consists of finitely many words at a single height and defines a clopen. Heights strictly increase, so the tests may be indexed by the ground set of distinct codes.

This proof of the tests lemma of §2 uses [FanWide](FanWide.lean) to make every old node have more extensions than the finite number of requests. [FanTrace](FanTrace.lean) bounds the new heights in the ground and captures codes of the actual levels by the Sacks property. [FanSplit](FanSplit.lean) reserves two descendants per sign for every old node and sufficiently large candidate, with all choices distinct. [FanOrbit](FanOrbit.lean) starts at zero and uses each output height as the next input. [FanPerfect](FanPerfect.lean) takes all prefixes of nodes satisfying the preceding tests and verifies perfection and every answer.

In [GroundTestReduction](GroundTestReduction.lean), `consistent_tests` assumes only consistency of the strongly Ramsey theory. The predicate `SignedSelection` specifies the sign tables and vertex sequence. The final proof obtains them for each coloring by `Product.signed_of_fronts`.

### The vertex recursion in §7

[MixedPools](MixedPools.lean) builds an increasing signed sequence from [Pool.Inputs](PoolConstruction.lean) over any model of ZFC. This variant uses fusion only along $\omega$.

1. At each stage keep a pool of at most $\aleph_1$ conditions. For every seed or earlier pool member and every protection level, keep a refinement at that level. Every member meets all vertex requirements so far.
2. For a countable prefix, [PoolDensity](PoolDensity.lean) proves density at each level within the union of earlier pools and the seeds. [PoolFusion](PoolFusion.lean) meets the earlier requirements by fusion along the model's natural numbers. [PoolResponse](PoolResponse.lean) uses the one-vertex hypothesis to choose a large set for each request. Take a common large set before reflecting to an actual vertex.
3. [PoolSchedule](PoolSchedule.lean) makes each test family recur cofinally. [PoolConstruction](PoolConstruction.lean) runs transfinite dependent choice. [PoolSigns](PoolSigns.lean) pulls the signs back along the enumeration. Given the graded fusion, one-vertex and reflection inputs, this proves the recursion of length $\omega_1$ and connects it to the selection in §8.

### Reflection in §7

[ColumnSeparation](ColumnSeparation.lean) finds a condition in the root generic excluding a common witness for disjoint labels. If the conflict set in the source model belonged to the measure, its image would contain the critical point, contradicting this condition. [OpenSeparation](OpenSeparation.lean) obtains separation and positive reflection for the same table.

[PoolCoherence](PoolCoherence.lean) takes one common large set for all pairs of labels. [PoolDemands](PoolDemands.lean) uses disjoint rows for the seed label, address tests and earlier vertices. [PoolReflection](PoolReflection.lean) reflects to one vertex meeting all requirements and proves that its signs fit the designated ground family.

[MixedStates](MixedStates.lean) proves color density and supplies all reflection inputs for the actual quotient. The intermediate condition `StateSelection` asks for the protected conditions, their labels and refinements meeting a single new vertex constraint.

### Backwards induction and the one-vertex constraint

[TransferReturn](TransferReturn.lean) retains the dense continuation requirements at every node in the first ultrapower. [PackingLocal](PackingLocal.lean) synchronizes the earlier parts of the children. [PackingBuild](PackingBuild.lean) argues backwards from a highest failing level inside the model. [PackingTarget](PackingTarget.lean) proves regular openness of the target defined by dense terminal requirements. [PackingRoot](PackingRoot.lean) returns a common refinement through the original generic. The local operations needed here are changing the common prefix of a completed child and gluing children over a common prefix.

[PoolFaces](PoolFaces.lean) permits all colors at a sign conflict and uses the two-color join in the product at the other terminal nodes. [PoolCharts](PoolCharts.lean) passes the local results at coherent addresses to [PoolLocal](PoolLocal.lean). Uniformization over the successful marks gives a common large set before choosing the vertex.

In [MixedFronts](MixedFronts.lean), `signed_of_fronts` proves the signed sequence from the local gluing rules and signed two-color rectangles. [MixedSelection](MixedSelection.lean) supplies these fronts for the iteration with its graded tables.

**Amalgamating two branches of the alternating iteration.** In [RowAmalgamation](RowAmalgamation.lean), `Blend.amalgamate` starts with two incompatible prefixes predense below a specified prefix. It mixes successor coordinates in the original name pools and takes internal unions of coherent rows at limits. The union of three original supports bounds the support throughout. The new condition has exactly the specified prefix. The branches are predense below it and are recovered by imposing their respective prefixes. [MixedCombine](MixedCombine.lean) transfers the bounded amalgamation law to both ultrapowers. Given the join at a cut it lifts the join to full conditions.

**Simultaneous strengthening at the first new coordinate.** [TreeBranches](TreeBranches.lean) proves predensity and minimality of the tree union in the Sacks factor. [FactorJoin](FactorJoin.lean) and [FactorSplit](FactorSplit.lean) use generic tests and the internal maximum principle to recover joins and splitting in the original successor row. [CutFirstSplit](CutFirstSplit.lean) transfers the bounded law at limit indices to the critical point. [MixedBranches](MixedBranches.lean) embeds two arbitrary prescribed extensions into a single live quotient condition when the branches are separated at the first new coordinate. Graded representatives are compared in the separative modification of the quotient. [MixedRootOrder](MixedRootOrder.lean) proves that restricting to a prefix in the root generic preserves this equivalence class.

**Sacks fusion inside the model.** [TreeProtection](TreeProtection.lean) counts splitting ancestors up to and including a node by covering them with at most $m$ labels. [TreeStable](TreeStable.lean) proves that the intersection of a decreasing sequence stabilizing at every grade is perfect and retains every stabilized grade. All finite lengths and the indexing sequence use the model's own $ω$. [TreeSide](TreeSide.lean) gives the unique ordered decomposition at the first split. [TreeGrades](TreeGrades.lean) and [TreeGradesTop](TreeGradesTop.lean) prove that keeping grade $m$ on each side and taking the join is equivalent to keeping grade $m+1$ on the parent.

**Graded relations on successor rows.** [FactorGrades](FactorGrades.lean) gives ground formulas `Duo_d` and `Guard_d`. [FactorLocal](FactorLocal.lean) identifies them with the canonical pair and preservation in every generic extension through the indicated prefix. [FactorOrdered](FactorOrdered.lean) chooses the two actual children with unchanged prefix. [FactorAscend](FactorAscend.lean) proves the recursion law and assembles prescribed refinements. [FactorCover](FactorCover.lean) proves preservation under a change of prefix and permits checking a grade on two refinements whose projections are predense. [FactorIdentity](FactorIdentity.lean) uniquely recovers the top name used in these tests from the original history.

**Transfer of graded relations.** [GradeTables](GradeTables.lean) codes the set of marked Sacks indices, the canonical children and the preservation tests by three sets of hereditary size at most $κ$. [GradeChildren](GradeChildren.lean) and [GradePrefix](GradePrefix.lean) prove uniqueness, assembly and prefix laws on ordinal codes. [GradeLift](GradeLift.lean) and [MixedGrading](MixedGrading.lean) transport the bounded laws to both ultrapowers and the original iteration extension, with the critical point marked. [MixedGradeSource](MixedGradeSource.lean) captures the grading together with the coloring. In [GradedReduction](GradedReduction.lean), `consistent_graded` requires only consistency of the starting theory and provides a model with these tables and readings. In [StrongRelative](StrongRelative.lean), `graded_selection` proves `GradedSelection` and `derive_graded` gives the forcing derivation.

**Graded fusion in the ground model.** [SequenceNames](SequenceNames.lean) through [SequenceFusion](SequenceFusion.lean) read an entire sequence over a common prefix and construct a successor bound by tree intersection or countable closure. [FusionChanges](FusionChanges.lean) and [FusionUnion](FusionUnion.lean) give a common countable support for all changes. [FusionRecursion](FusionRecursion.lean) constructs a lower bound in the full iteration retaining every splitting grade stable from each term. In [FusionTop](FusionTop.lean), `fusing` applies to the ground order and both ultrapower orders. The sequences are quantified in the ground model. Quotient fusion below treats new sequences in the extension.

**Finite protection and decisions.** [GradeFork](GradeFork.lean) pulls canonical binary splits back to full conditions. [GradePeel](GradePeel.lean) uses a least internal size of a counterexample to remove a level at the first protected coordinate. [GradeAssemble](GradeAssemble.lean) transports the remaining finite requirements in both directions. In [GradeRectangle](GradeRectangle.lean), `decide` preserves the specified depth at any internally finite set of coordinates while making a finite subset of a dense set predense below the new condition. In [MixedGradePatch](MixedGradePatch.lean), `patch_root` amalgamates choices depending on the root while also preserving specified tail grades.

**Fusion modulo the initial generic.** [StageFusion](StageFusion.lean) schedules finite protection for every change in the supports encountered along a recursion in the ground model. [StageUniform](StageUniform.lean) uses separation there to localize descent and coordinatewise stabilization at a single root. [StageTop](StageTop.lean) proves `RootFilter.fuse` for such a chain read from any ground table. Its common lower bound in the quotient preserves the designated finite tail requirements of a given term in the original order. The model's natural numbers need not be externally standard.

**Quotient fusion in the extension.** [TailComposition](TailComposition.lean) proves composition and the interval property for protected comparisons modulo the root. [MixedTailRead](MixedTailRead.lean) reads a new sequence from a ground table and pulls finite budgets back to the ground model. In [MixedTailFusion](MixedTailFusion.lean), `Product.quotient_fusion` derives `P.system.Fusion g.actual` from the coded history for all descending, stabilizing sequences internal to the extension.

**The graded order for choosing vertices.** [TailGraded](TailGraded.lean) pairs a quotient representative with a schedule of finite rows and proves graded fusion. Each row stabilizes by its index. Extra support of a limit representative can be scheduled after the distinguished row. [MixedTailBoard](MixedTailBoard.lean) reduces each graded move to a finite ground budget. [TailReduction](TailReduction.lean) gives a sufficient condition `FiniteSelection` with a single common root.

**Finite fronts from pointwise density.** [FrontGather](FrontGather.lean) groups repeated splits at the same coordinate, giving strictly increasing cut indices in [FrontPattern](FrontPattern.lean). [FrontDecision](FrontDecision.lean) simultaneously meets a downward closed dense requirement on every protected branch in the quotient. [FrontNeighborhoods](FrontNeighborhoods.lean) combines finitely many neighborhoods and [FrontPullback](FrontPullback.lean) returns the finite tree to the ground model. [FrontDensity](FrontDensity.lean) gives the sufficient condition `DenseSelection` below a common root. The final proof applies `resolve` of [FrontOpen](FrontOpen.lean) at each state satisfying the depth requests.

[ArrayReading](ArrayReading.lean) proves simultaneous product reading at any internally finite level. A history records the positions of its one bits. Coordinates may recur. Agreement below a stage entails equality of the projections there. Given two prescribed refinements, `refine_pair` first reconciles their roots in the generic filter and propagates each change up to the first differing coordinate. Then `read_level` decides the colors of all ordered pairs that differ at the first coordinate. The induction takes place inside the model and applies to externally nonstandard levels as well.

[MixedReadingTree](MixedReadingTree.lean) constructs a binary tree and a continuous coloring inside the mixed extension from the quotient product partition. Each level splits canonically at the scheduled coordinate and decides the colors simultaneously. The first coordinate, all previously used coordinates, and all active tail coordinates in the supports of nodes recur cofinally. Compatible nodes have comparable histories. The coloring is defined exactly for ordered pairs of addresses with different first coordinates. A pair of finite prefixes decides the cell, and all deeper nodes of the rectangle stay in that cell. This proves the continuous reading part of Section 5. For realization and two-color selection see [MixedPruning](MixedPruning.lean) and [MixedGoodTree](MixedGoodTree.lean).

[MixedArrayFusion](MixedArrayFusion.lean) realizes all finite levels of a `SplittingTree` as predense families below one quotient condition. Children may lie below the two sides of any common canonical fork. The proof forms least upper bounds of finite families of leaves and uses synchronization to join sibling bounds. Each return to a coordinate protects another level. At a coordinate that never occurs, backward induction from the leaves proves preservation of every grade. Quotient fusion and transfer of predensity to the live order finish the argument. This applies to the reading tree and to subtrees satisfying the same splitting and support hypotheses.

[MixedPruning](MixedPruning.lean) combines continuous reading and realization in `product_reading`. A pruning sends histories to deeper levels while preserving prefixes, agreement below each ordinal cut, and the order of the two branches at their first differing coordinate. Two prunings can compose through a different intermediate schedule. Even if a larger coordinate separates earlier in time, `divergence` extracts the required fork from the common projection. For each internal pruning returning to the original schedule, `force_image` gives one condition below which every image level is predense. This expresses membership in the closed image via its finite approximations.

[MixedUniform](MixedUniform.lean) covers the tail addresses by countably many classes. Each class fixes a first-address cylinder and an ordered color pair. In every smaller cylinder a single pair of first addresses realizes both colors for any internally finite list of tails from the class. The proof takes a maximal filter base of sets of ordered first-address pairs meeting every cylinder and applies finite induction to the palette. Then `Selection.rectangles` chooses one depth at which finite rectangles in the reading tree decide both directed colors for the whole list.

[MixedConfigurations](MixedConfigurations.lean) fixes the reading tree before the input schedule. For each schedule a nonempty class of tails retains common first-coordinate splits and admits synchronized copies. An internally finite configuration agreeing through a used tail coordinate has a second realization preserving the prescribed finite prefixes and all synchronization constraints. It agrees with the first below that coordinate and takes a different common value there. A maximal chain gives comparable witnesses for any two deletion records. With the lower coordinates fixed, each class and finite specification forbids at most one value. Diagonalization along the coordinates leaves a surviving point.

[MixedGoodTree](MixedGoodTree.lean) constructs an ordered two-color subtree in the mixed extension. The input schedule can be chosen after the reading tree, using any coordinates occurring in the original schedule. If two equal-length input histories first differ in time at the first coordinate, the two directed rectangles at the image level already decide fixed colors $a,b$, possibly equal. Histories agreeing through the current coordinate share the orientation of the two copies. The internal recursion preserves every old prefix, the order on each axis and all earlier color decisions. Quotient fusion realizes the composite with any ordered pruning from the original schedule into the input schedule.

[MixedSeeds](MixedSeeds.lean) reserves arbitrarily late positions for each original slot and test, with a flag on the first axis immediately before each task. Distinct tests from any infinite subset yield an ordered pruning and a fusion condition by writing the data at the chosen positions in order. Every compatible finite history uses only tests from that subset. Two incomparable legal histories either give opposite signs to one test or determine a rectangle in the fixed two-color palette. The tree and colors are chosen before the infinite subset, all internally in the mixed extension.

[MixedEscape](MixedEscape.lean) bounds the height needed to escape at the first active coordinate. Passing to either side of a Sacks split increases the minimum splitting length by at least one. A tree meeting both sides splits at the original stem. Separation in the κ-model gives a height table. Interpreting Sacks names proves a bounded barrier statement that transfers with the table under the first embedding. In the quotient each condition has a single height bound. For every first-coordinate restriction reaching that bound there is a strengthening incompatible with that restriction.

[MixedRegisters](MixedRegisters.lean) constructs the opens, depth requests and two sign tables inside the mixed extension. Natural depths label ordinary histories and the extra depth ω labels seeds, with at most ω₁ labels in total. Compatible ordinary histories are ordered by initial segment and agree on their signs. Internal induction on the reading tree gives an eventual height bound for whole levels. Escape one sufficiently deep ordinary history in an address and then answer a deeper request. This yields opposite signs or a two-color rectangle. Finite-front fusion selects a single label for the address.

**Completing the relative consistency proof.** [GradedFocus](GradedFocus.lean) restricts the states to those whose projections can answer every depth request. Each seed has an initial state. Strengthening in the separative order preserves this property, so fusion bounds stay in the restriction. [MixedSelection](MixedSelection.lean) applies the finite request theorem at each such state and pulls the protected front back to the ground. This gives `HasFronts` without a common root satisfying all depth requests. [StrongRelative](StrongRelative.lean) proves `graded_selection`, then `strong_derivation` and `relative_independence`.

[StrongWitness](StrongWitness.lean) gives a single ZFC derivation, `counter_in_zfc`, with the large-cardinal hypothesis inside the formula. The same forcing gives all the conclusions of the counterexample at once. The theorem `uniform_negative` gives a forcing witness for each axiom of the negative theory on one poset of an enumerated ground and checks every generic extension. [StrongSplits](StrongSplits.lean) obtains independence for both unordered pairs and symmetric relations from consistency alone. The finite two-color bound and omission of a residue class are each independent even at the fixed continuum.

### Changing the answer at fixed continuum

In [CohenStep](CohenStep.lean), `continuum_positive` derives forceability of the positive answer over ZFC with $2^\omega=\aleph_2$. In particular, `relative_chain` obtains three enumerated models from consistency of the strongly Ramsey theory. The negative model is a generic extension of the ground. It in turn has a positive generic extension. Both extensions have continuum $\aleph_2$.

Add Cohen reals on $\omega_2\times\omega_2$ and read the first one in the increasing orientation. [CohenFreePair](CohenFreePair.lean) selects a free pair inside the extension, including for new sets of size $\aleph_1$. [CohenCertificates](CohenCertificates.lean) uses a table for the name to recover compatible ground conditions. [CohenWord](CohenWord.lean) writes a string of zeros of any internal natural length followed by a one. [CohenHits](CohenHits.lean) uses genericity to obtain the required edge. [CohenPositive](CohenPositive.lean) verifies the unordered sentence.

### Two forcings over the same ground

[CohenFactors](CohenFactors.lean) factors generics for the two-step order. [MixedCohen](MixedCohen.lean) appends it to the mixed iteration. For every enumerated model of $T$, `uniform_fork` gives two posets at once. Every generic for the second projects to a generic for the first. The intermediate extension satisfies the negative theory and the combined extension satisfies the positive theory. [StrongDiagram](StrongDiagram.lean) identifies the iterated and combined extensions up to isomorphism over the original ground. Neither path adds ordinals.

### Starting with an internally coded elementary embedding

In [EmbeddingSource](EmbeddingSource.lean), `hasEmbedding` asks for each $A\subseteq\kappa$ for a transitive $\kappa$-model containing $A$ and an elementary embedding into a transitive target with critical point $\kappa$ preserving $\mathcal P(\kappa)$. YesMetaZFC's `Smap_d` quantifies over all internal formula codes and assignments. [EmbeddingFilter](EmbeddingFilter.lean) defines the measure by $\kappa\in j(X)$. [EmbeddingCompleteness](EmbeddingCompleteness.lean) and [EmbeddingMeasure](EmbeddingMeasure.lean) prove completeness, normality and weak amenability. Thus ZFC proves that this sentence implies `hasStronglyRamsey`. In [EmbeddingAlternatives](EmbeddingAlternatives.lean), consistency of the embedding theory yields the two extensions over a single ground and independence of the original implication.

### Pointwise equivalence in ZFC

[ProgramLos](ProgramLos.lean) proves internal Łoś by induction on the rows of a formula program in the ground, allowing nonstandard lengths. [ProgramTests](ProgramTests.lean) presents each row's truth test as a relation admitting separation in the source. [ProgramChoice](ProgramChoice.lean) and [ProgramWitness](ProgramWitness.lean) collect and choose witnesses in the source. [ProgramMap](ProgramMap.lean) applies the theorem to constant representatives to obtain the full `Smap_d` predicate for the diagonal embedding.

In [EmbeddingEquivalence](EmbeddingEquivalence.lean), `derive_equivalence` proves that ZFC derives $\forall\kappa\,(\mathrm{Gitman}(\kappa)\leftrightarrow\mathrm{StrongAt}(\kappa))$. Both directions keep the source and the prescribed $A\subseteq\kappa$. [StrongEquivalence](StrongEquivalence.lean) proves equivalence of derivability for every sentence and equiconsistency. The theorem `common_diagram_iff` realizes both formulations in the same ground.

### From a measurable cardinal to the same strongly Ramsey cardinal

[MeasurableImplication](MeasurableImplication.lean) proves that ZFC derives both strongly Ramsey predicates at every measurable cardinal. The input uses `Native.hasMeasure` from [GraphMeasure](GraphMeasure.lean) and YesMetaZFC's `Measurable_d`.

* [HullChain](HullChain.lean) and [HullLimit](HullLimit.lean) construct a chain of length $\kappa$ inside the ground. Each stage includes the earlier short subsets and the required outputs. Inaccessibility bounds the size of each stage and regularity bounds the stages needed for a short sequence.
* [HullSlice](HullSlice.lean) intersects the parameter set with $H(\kappa^+)$, producing a transitive part containing the prescribed $A\subseteq\kappa$. [HullCertificate](HullCertificate.lean) supplies the separation and collection schemes.
* [HullAmenability](HullAmenability.lean) restricts a normal measure to the transitive part. For each internal sequence of length $\kappa$, including the index set of its measure-one entries in the closure requirements gives weak amenability. [MeasurableSource](MeasurableSource.lean) concludes both strongly Ramsey assertions.

[StrongPointwise](StrongPointwise.lean) proves `Object.Joint.derive_pointwise` in ZFC. For each $\kappa$ satisfying either strongly Ramsey predicate or the measurable predicate, there exists a presentation of the countable support recursion in [MixedPresentations](MixedPresentations.lean). Every such presentation is proper at all stages and forces the counterexample at the last stage. [MixedPositions](MixedPositions.lean) evaluates `AtCardinals_d` on the check names of the old $\omega_1$ and this very $\kappa$. The old $\omega_1$ is preserved, $\kappa=\omega_2=2^{\aleph_0}$, the two-colour bound holds for all finite palettes, and no countable colouring witnesses the negative square-bracket relation. The theorem `prescribed_extension` applies to any ground model for which a generic is given.

### Positive forcing and the common ground criterion

[PositiveZFC](PositiveZFC.lean) proves `positive_in_zfc`. ZFC alone derives the forceability of the positive answer with $2^{\aleph_0}=\aleph_2$. [CohenPreparation](CohenPreparation.lean) forces CH and decides which ground ordinal becomes the second uncountable cardinal. [CohenCapacity](CohenCapacity.lean) adds Cohen reals indexed by ordered pairs of vertices on that ordinal. CH gives $(\aleph_2)^{\aleph_0}=\aleph_2$, the reading codes bound the new continuum from above and the reals on the diagonal give the lower bound.

For any theory $T$ extending ZFC, `fork_iff` in [ForkCriterion](ForkCriterion.lean) shows that a countable model of $T$ with generic extensions giving both answers exists exactly when $T$ together with the negative forcing prediction is consistent. [CohenEmpty](CohenEmpty.lean) uses a one-point second step below a given condition to pass from forcing a sentence at that condition to an order forcing it everywhere. The general criterion allows trivial extensions. The strongly Ramsey construction also identifies the iteration and the two check names. No consistency lower bound for the large cardinal is claimed.

### Closure used for reflection

[RankedTests](RankedTests.lean) proves `countable_ranked` from the consistency of the theory supplying countably closed sources. For each new finite colouring in the mixed extension one source yields the two ultrapowers, the grading tables and the fronts, with the following reflection properties.

* [RankedReadings](RankedReadings.lean) places the names of vertex requests and option tables in $V_\kappa$. For a countable family of generators in the extension, [IndexedNames](IndexedNames.lean) uses properness to obtain a countable ground cover.
* For at most $\aleph_1$ generators drawn from one $\kappa$-indexed table in the first ultrapower, [IndexedBounds](IndexedBounds.lean) gives a shorter internal cover. [RankedRelations](RankedRelations.lean) pulls the reading relation back to bounded ordinals and decodes it in the ultrapower. [IndexedOpen](IndexedOpen.lean) reflects open tests together with their incompatibility.

This result alone gives no common lower bound for arbitrary families of $\aleph_1$ measure-one sets. The complete syntactic relative consistency proof above uses strong Ramseyness.

### Diagonal intersections and the vertex recursion with internal lists

[DiagonalRows](DiagonalRows.lean) and [DiagonalBase](DiagonalBase.lean) start with an internal list of length $\kappa$ in either the source or the first ultrapower. Pad rejected rows by the whole cardinal and take the diagonal intersection. Keep the old measure sets containing some tail of this intersection. This family includes every accepted row, and satisfies `LargeSets_d` in the extension even for newly selected families of size at most $\aleph_1$.

[RankEnumeration](RankEnumeration.lean) adds an enumeration of $V_\kappa$ to the source parameters and recovers it in the first ultrapower. [DiagonalConflicts](DiagonalConflicts.lean) treats all column conflicts at once. [DiagonalTransfer](DiagonalTransfer.lean) does the same for listed finite patterns. The intersection of the two diagonals works at every vertex. [ListedCharts](ListedCharts.lean) proves the signed recursion in `Decoded.signed`.

[ListedSelection](ListedSelection.lean) keeps one explicit hypothesis in `derive_listed`. The route from just the countably closed supply theory still needs a state system with internal lists for both its open generators and the finite patterns used by its replies. The strongly Ramsey derivation above is independent of this hypothesis.

### Countably closed sources

The predicate `Ramsey.SectionNine` in [LocalMeasures](LocalMeasures.lean) requests, for every $a\in H(\kappa^+)$, a transitive model of size $\kappa$ containing $a,\kappa,V_\kappa$. It satisfies $\mathsf{ZFC}^-$ with collection and the well-order principle. It is closed under external $\omega$-sequences and carries a nonprincipal, internally $\kappa$-complete, internally normal, weakly amenable measure. The positive sets in [ModelMeasure](ModelMeasure.lean) belong to the source. Completeness and the trace operation quantify only over sequences whose graphs belong to the source. See `Object.Unordered.sectionNine`, `sectionNine_independence` and `local_exists` in [LocalResult](LocalResult.lean).

The weaker sufficient condition `Ramsey.LocalMeasures` retains inaccessibility, the parameter, transitivity, the axioms, countable closure and the weakly amenable internally complete measure. The proof dispenses with the size of the source, the presence of $V_\kappa$, the extra well-order principle and normality.

1. [CountableWorld](CountableWorld.lean) handles all countable order types. [InternalRows](InternalRows.lean) uses collection to code the sections of an internal binary relation as a sequence. [MeasureRows](MeasureRows.lean) applies the measure laws to these sequences.
2. [MeasuredTables](MeasuredTables.lean) marks the positive rows internally. Regularity bounds the indices of fewer than $\kappa$ externally selected rows. Intersecting all marked rows below that bound suffices.
3. [RowFamilies](RowFamilies.lean) distinguishes pointwise equality from equality modulo the measure. The latter suffices before the inner lift. The outer intersection needs exact rows. [StarTables](StarTables.lean) relates uniform representatives to common coordinate sets. [OfferTests](OfferTests.lean) proves the exact statement for the outer tests.
4. [FusionSupport](FusionSupport.lean) and [HistoryFusion](HistoryFusion.lean) preserve common coordinate restrictions at limits. [DiagonalGround](DiagonalGround.lean) maintains them for all remaining targets at each stage. [HitTables](HitTables.lean) and [Hits](Hits.lean) treat all bounds on hits by one table.

### Hereditary parameters and the $\omega_1$-Ramsey hypotheses

The theorem `sectionNine_of_strong` in [RankParameter](RankParameter.lean) gives all three conditions of §9.1 from Gitman's strongly Ramsey hypothesis. Inaccessibility gives $|V_\kappa|=\kappa$, so one can encode $a$ and $V_\kappa$ together. [HereditaryParameter](HereditaryParameter.lean) codes membership on a transitive cover by one subset of $\kappa$. [CollectCollapse](CollectCollapse.lean) and [WorldCollapse](WorldCollapse.lean) recover its elements by collecting partial recursion graphs inside the source without using power set.

[Holy and Schlicht](https://arxiv.org/abs/1710.10043) give several characterizations of $\alpha$-Ramseyness. The two versions used here specialize to $\alpha=\omega_1$. For arbitrarily large regular $\theta$, one host $H(\theta)$ works for all $A\subseteq\kappa$. Each $A$ belongs to an elementary submodel $M$ of size $\kappa$ containing $\kappa+1$ as a subset and closed under external $\omega$-sequences. The source may be nontransitive.

| Entry | Witness |
| --- | --- |
| [OmegaOneRamsey](PartEmbedding.lean) | The transitive-target formulation of Definition 5.1. The elementary embedding fixes the ordinals below $\kappa$, moves $\kappa$ and preserves the subsets of $\kappa$. |
| [OmegaOneRamseyFilter](HolySchlicht.lean) | The normal filter condition from Theorem 5.5(b). Weak amenability is restricted to families equipped with an internal surjection. [FilterUltrapower](FilterUltrapower.lean) checks well-foundedness on representatives. |

The theorem `omegaOne_iff_filter` in [OmegaEquivalence](OmegaEquivalence.lean) proves equivalence for these two formulations.

1. [PartWorld](PartWorld.lean) and [PartClosure](PartClosure.lean) construct the transitive collapse and verify countable closure. [HostPairing](HostPairing.lean) transfers the pairing test from $H(\theta)$. [HostOrders](HostOrders.lean) transfers well-orders.
2. Starting with an embedding, [SeedMeasure](SeedMeasure.lean) derives a measure using the seed $\kappa$. [ReturnFilter](ReturnFilter.lean) transports normality and weak amenability to the original $M$.
3. Starting with a filter, [FamilyMeasure](FamilyMeasure.lean) gives a measure on the collapse. [InternalSelection](InternalSelection.lean) uses collection and a well-order in the source to select witnesses. [PowerLos](PowerLos.lean) proves Łoś for the restricted ultrapower. [PowerFixed](PowerFixed.lean) and [PowerTrace](PowerTrace.lean) verify the critical point and power-set preservation.
4. [ParameterNine](ParameterNine.lean) derives the hypotheses in §9.1 separately from each formulation. See `Object.Unordered.omegaOne_iteration`, `omegaOne_independence`, `filter_iteration` and `filter_independence` in [OmegaResult](OmegaResult.lean) for the iteration and independence statements on unordered pairs.

[MeasureToOmega](MeasureToOmega.lean) constructs both kinds of witnesses from a measurable cardinal. The theorem `Cubical.IsMeasurable.all_sources` in [RamseyComparison](RamseyComparison.lean) collects the implications at a single cardinal. This development makes no comparison between strongly Ramsey and $\omega_1$-Ramsey cardinals.

### From a measure to an embedding

[MeasureToRamsey](MeasureToRamsey.lean) proves `Cubical.IsMeasurable.stronglyRamsey` at the same cardinal. More generally, `MeasureAt.reflect` lets the source contain any prescribed member of $H(\kappa^+)$. This proves one implication between the hypotheses.

1. [HereditaryTheory](HereditaryTheory.lean) checks the axioms in $H(\kappa^+)$. [Samples](Samples.lean) closes the source and a family of representatives together, putting the trace of each representative back in the source.
2. [RestrictedLos](RestrictedLos.lean) proves Łoś's theorem for these families by induction on the YesMetaZFC formulas. [DiagonalEmbedding](DiagonalEmbedding.lean) applies it to both families to prove elementarity.
3. [MeasuredCollapse](MeasuredCollapse.lean) rules out infinite descent by countable completeness. [CriticalPoint](CriticalPoint.lean) selects a minimal nonconstant ordinal representative, without assuming normality. [PowerPreservation](PowerPreservation.lean) uses separation and the traces to prove that the two models have the same subsets of $\kappa$.

## 检验 / Verification

从库根目录运行下列命令，使用锁定的 Lean 4.37.1、Mathlib 4.37.1 和 [YesMetaZFC](https://github.com/lanxinge/YesMetaZFC/tree/7c3c00a3e12d30cc6026a53c7613f764ed708cc8)。

Run these commands from the repository root with its pinned Lean 4.37.1, Mathlib 4.37.1 and YesMetaZFC dependencies.

```sh
lake build Formalizations.CHBracket
lake env lean CheckFormalizations.lean
pwsh -NoProfile -File ./verify.ps1
```

[Main.lean](Main.lean) 汇总项目。[CheckFormalizations.lean](../../../CheckFormalizations.lean) 展开主要量词。[Audit.lean](../../../Audit.lean) 检查依赖。The full verification checks import coverage, unfolded statements and axiom dependencies, and writes a source-hash manifest.
