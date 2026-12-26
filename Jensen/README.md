# L 中的平方、简化 morass、钻石与凝聚

[中文](#中文) | [English](#english)

## 中文

独立项目固定 [YesMetaZFC ba5910c9](https://github.com/lanxinge/YesMetaZFC/tree/ba5910c9cce6777ccaae59380297be259013e136) 和 Lean 4.37.1。与 Suslin 和 CountableSupport 共用同一上游版本。

### L 中每个不可数正则基数上的简化 (κ,1)-morass

**主定理**见 [MorassExistence](MorassExistence.lean)。
`Morass.statement_derives` 给出 ZF + V=L 中的全称闭句。
`Morass.statement_in_L_derives` 给出 ZF ⊢ “L 中每个不可数正则基数 κ 上都存在简化 (κ,1)-morass”。
[闭句](MorassStatement.lean)要求一张图同时满足 [P0–P5](MorassDiagram.lean)，
其顶行宽度为模型自己的 κ⁺，每个较低行的宽度和同一对低行间的映射数都小于 κ。

最短阅读顺序如下。

1. [构造标号](MorassLabelSpace.lean)并[保住全部顶层小极限](MorassKeepLabels.lean)。
   [行宽](MorassSelectedWidths.lean)给出低层上界和顶层的精确值。
2. [同一张比较表](MorassTrackTable.lean)记录所有闭初段。
   [共同分解](MorassTrackFactor.lean)只复制一次较小的壳，得到作用在整个前缀上的同一张中间映射。
3. [最后访问](MorassLastHit.lean)控制有界前驱。[极限秩](MorassLimitRanks.lean)
   把端点二分送到[伴随点](MorassNumberedCompanion.lean)及[连续情形](MorassNumberedContinuity.lean)。
4. `Network.system` 消去比较系统的输入条件。
   [同步递归](MorassAssembly.lean)在任意模型内部建出一张带顶层的窄图。
   下文的其他补全判据各自保留其参数。主定理不要求另给路径族或预先指定的部分标记。

在根工程导入 `InfinitaryCombinatorics.Constructible`。
[`RegularInL.morass`](../InfinitaryCombinatorics/Constructible/MorassInL.lean)
给出 L 内后继与整张图，`simplified_code_iff` 反向还原同一份编码。
若内外 κ⁺ 一致，[限制映射计数](../InfinitaryCombinatorics/Constructible/MorassDimensions.lean)
给出主库的 `N.Simplified κ` 及 [Kurepa 树](../CheckConstructible.lean)。

### 任意无限基数的平方

[SquareConstructible](SquareConstructible.lean) 证明 **ZF ⊢ (∀κ 无限基数，□κ)ᴸ**。κ、κ⁺ 和平方序列均在 L 内取值，包含 ω 和所有奇异基数。每个非零极限 β < κ⁺ 都有一条序型至多 κ 的 club，且在每个真聚点处等于上方行的初段。无贯穿性见 [SquareTransfer](SquareTransfer.lean) 的 `no_thread`。

| `Square` 中的入口 | 对象推导 |
|---|---|
| `square_derives` | `Derives ZFL statement` |
| `square_in_L_derives` | `Derives ZF (inL statement)` |
| `ranked_in_L_derives` | 同一结论，使用上游 `Oc_card_square_d` 的序型编码 |
| `weak_in_L_derives` | `Derives ZF (inL weakStatement)`，每层宽度至多 κ |

`statement_iff` 展开内部量词。证明按 [Friedman 与 Koepke 第 3 节](https://www.math.uni-bonn.de/people/koepke/Preprints/An_elementary_approach_to_the_fine_structure_of_L.pdf) 的思路组织，用逐层加入名称取值的层级实现凝聚。可从下文的[凝聚证明](#凝聚如何闭合证明)反查构造。旧的抽稀引理和壳间转移图仍可独立使用。

#### 两个宇宙如何比较同一张图

记 $h(α)$ 为不能单射到序数 α 的最小序数。若 α 是无限基数 κ，$h(κ)=κ^+$。任意序数版本以 α 为序型界，以 $h(α)$ 为长度。有限情形只涉及空的行图。

| 对象层 | 在根工程中的对应 |
|---|---|
| [`ordinal_in_L_derives`](SquareOrdinal.lean) 在 ZF 中把上述任意序数版本相对化到 L。 | [`ordinal_in_L_iff`](../InfinitaryCombinatorics/Constructible/Inheritance.lean) 对任意原生序数读回，`square_for_every_cardinal` 可直接传入基数，包括 0。 |
| [`innerNext_iff`](SquareHeight.lean) 利用有界公式绝对性，用图属于 L 的单射刻画 $δ=h^L(α)$。 | `innerNext_iff_native` 将比较转为原生序数间的 `SuccessorInL`。 |
| [`transfer_graph`](SquareGraph.lean) 在任意两个 ZF 模型间沿传递成员嵌入上移原图。重取目标幂集后，限制到非零极限点不会改变图。 | `ambient_iff_inner` 证明在外界读到的可构造短相干系统与 L 内的系统等价。 |
| [`outcome_derives`](SquareInheritance.lean) 在 ZF 内给出可构造序列和两种可能。若 $δ<h(α)$，则 δ 与 α 等势，且 δ 到 α 的每个单射的图都不属于 L。若 $δ=h(α)$，`agreement_derives` 给出外部平方系统。 | `outcomeStatement_iff`、`agreement_iff_native` 分别把这两条闭句读成主库定理。 |

#### 为什么可以处理奇异 κ

固定 θ = κ⁺，在 L 中工作。需要解决的两个问题是让每行变短，以及让不同行在聚点处作出同样的选择。

**先找临界位置。** 对 κ < β < θ 的极限序数 β，在有序层级中考察带有限参数 p 的壳。给定一段闭包指令 s，称 i < β 为不动点，若由 i 的所有元素和 p 中的参数生成的壳与 β 的交正好是 i。取最早一层和该层最短的指令初段，使某个有限 p 的不动点有界。这样的位置必存在。只要层内有一张 β 到 κ 的单射，读逆像的指令就能从所有小于 κ 的值恢复 β 的每个元素，任何 i ≥ κ 都不再是不动点。见 [FineWitness](FineWitness.lean)。

**用较早的初段生成 club。** 最小性保证每个更短初段仍有无界多不动点。沿选定的初段序列，取不小于同一阈值的首个不动点。此列单调连续，若最终有界，取上确界便在临界位置得到被排除的不动点。保留合适的尾段，并将每个值送到它第一次出现的指标，便得到序型小于 β 的 club。两种无法按此取指标的情形都推出 cf(β) = ω，可在未被相干性指定的行上补梯列。见 [FineCases](FineCases.lean) 和 [FineRow](FineRow.lean)。

**在聚点处重做同一选择。** 设 d 为该行的真聚点。在首次到达 d 的指标处坍塌相应的壳。凝聚识别出一个较早或相同的层，指令投影保留壳所看见的次序。若 d 的临界层、指令初段或生成参数可以更小，便与原选择的最小性矛盾。故 d 行恰为原行在 d 以下的截段。见 [FineTrace](FineTrace.lean) 和 [FineMinimality](FineMinimality.lean)。

**最后把严格退行改成统一的界。** 对预备行 $B_β$，令 $τ = \mathrm{otp}(B_β) < β$。以 $e_β$ 表示它的递增枚举，沿 β 递归取 $D_β = e_β[D_τ]$。聚点以下的枚举正是相应初段的枚举，所以相干性保留。递归到不超过 κ 的行时直接取整个初段。这里只用了严格的序型下降，未用 κ 正则。见 [SquareCompression](SquareCompression.lean)。

### 与主库双向转换

从仓库根目录导入 [InfinitaryCombinatorics.Constructible](../InfinitaryCombinatorics/Constructible.lean)。下列定理均在 `InfinitaryCombinatorics.Constructible.Universe` 中。

| 入口 | 数学内容 |
|---|---|
| [`jensenSquare_iff`](../InfinitaryCombinatorics/Constructible/SmallSquare.lean) | 原有的 `JensenSquare κ` 等价于在完整小图宇宙里对 κ 和外部 κ⁺ 取值的内部系统。 |
| [`statement_in_L_iff`](../InfinitaryCombinatorics/Constructible/InnerStatement.lean) | 相对化闭句在小图宇宙中成立，当且仅当所有 L 内无限基数及其 L 后继都有可构造的短相干序列。量词遍历全部序数，故也涵盖外界已坍塌的 L 基数。 |
| [`square_at_cardinal`](../InfinitaryCombinatorics/Constructible/InnerStatement.lean) | 对任意 mathlib 无限基数 κ，从对象证明得到 θ ≤ κ⁺、θ = (κ⁺)ᴸ 以及 θ 上的平方序列。 |
| [`jensenSquare_of_all`](../InfinitaryCombinatorics/Constructible/NativeStatement.lean) | 若小图宇宙满足 V=L，就在外部后继上得到原生的平方。只假设该后继算对时可用 `jensenSquare_of_successor`。 |
| [`drop_of_not_square`](../InfinitaryCombinatorics/Constructible/Transfer.lean) | 外界 □κ 失败时，θ 严格介于 κ 和 κ⁺ 之间。给出 θ 与 κ 的外部双射，并证明其图不可构造。 |

[应用验收](../CheckConstructible.lean)包含 ω、ℵω 两个实例，以及特殊树、梯列 MAD、好尺度和树性质或坏尺度给出的反向结论。

### 钻石

[源文件](Jensen.lean) 中 `diamondSentence` 是纯隶属语言的闭句。量词要求存在模型内部的 ω、其 Hartogs 数 κ、P(κ) 和一个定义域为 κ 的集合函数 D。每个 D(δ) 都是 δ 的子集。对于任意 x ⊆ κ 和任意 club c ⊆ κ，存在 δ ∈ c 使 D(δ) = x ∩ δ。`ClubIn` 用严格无界和在非零极限点闭合表述。公式与语义对应由 `diamond_sat` 和 `diamondSeq_sat` 证明。

| 声明 | 结论 |
|---|---|
| `diamond_sequence` | 在满足 ZFC 且每个集合均可构造的模型中，对给定内部 ω、ω₁ 和幂集构造钻石序列 |
| `diamond_in_L` | 任意 ZF 结构的 Jensen 内模型满足上述闭句 |
| `diamond_derives` | `Derives ZFL diamondSentence`，其中 ZFL 为 ZF 加 V=L |
| `diamond_in_L_derives` | `Derives ZF diamondInL`，其中 `diamondInL` 由上游的 `l_rel_m` 对完整闭句相对化得到 |

两条推导使用原库 [ProjectCompleteness](https://github.com/lanxinge/YesMetaZFC/blob/ba5910c9cce6777ccaae59380297be259013e136/YesMetaZFC/Model/SetTheory/ProjectCompleteness.lean) 将任意结构上的结论送回 Hilbert 推导核。模型证明对任意 universe 成立，调用完备性时实例化在 0。相对化使用 `l_rel_sat_l`，其中原子部分由传递性保证。没有引入外部标准自然数、真实良基性或可传递模型假设。

### 阅读顺序

1. `pair_capture_in_L` 是双参数小层界。后面的证明直接使用原 Σ₁ 壳和凝聚图，保留壳、初段与坍塌的对应。
2. `hull_delta`、`hull_pick` 用同一矩阵再查询一次，将壳内见证作为参数带回传递的环境层。`hull_downward` 用 α 到 ω 的内部单射和逆像唯一性证明 X ∩ ω₁ 向下封闭。种子包含内部 ω 的每个元素。
3. `capture_hull` 构造 δ = X ∩ ω₁。坍塌图固定 δ 的成员，把 ω₁ 映到 δ，并把目标集映到实际初段。由 `collapse_injections`，坍塌后的 J 层里没有从 δ 到 ω 的单射。该条件只依赖 δ 和层本身。
4. `countable_level` 反向使用凝聚，固定 δ 和 ω，把一个计数见证带到可数 J 层。由层的单调性，这一层包含该阶段的全部候选。`numberings` 用内部选择同时编号。
5. `bad_family` 在模型中统一选取假想反例，`code_targets` 用 κ × ω 到 κ 的单射把所有目标编成一个子集。壳包含编码映射和反例族。每个内部 n 对应的反例 club 都在壳中，故 δ 落在每个这样的 club 上。坍塌后得到的候选编号给出矛盾，`good_column` 从而得到单列。最后分离和统一选择构造 D。

### κ⁺ 以下的坍塌层

[CollapseLevels](CollapseLevels.lean) 给出任意内部无限基数 κ 和其 Hartogs 数 θ 的两个结论。Fits κ δ b 表示 Jᵦ 中有一张从 δ 到 κ 的单射图。单射性、定义域和值域在模型内检查。

- levels 构造集合函数 F 从 θ 到 θ，满足对每个 δ < θ 和每个序数 b，Fits κ δ b 当且仅当 F(δ) < b。证明先把 δ、κ 和它们的所有成员放入大小至多 κ 的 Σ₁ 壳，用凝聚取得 θ 以下的单射见证，再在模型内取最早见证层。J 层递归方程给出真正的前一步，cut_unique 证明截点唯一。
- club_levels 构造 θ 的 club C，其中每个 δ 都是大于 κ 的极限序数。对所有序数 x，Jδ 中有 x 到 κ 的单射当且仅当 x < δ。证明给每个 b < θ 选择更大的 t < θ，使 Jₜ 已含 b 到 κ 的单射且 t 不在 Jᵦ 中，再用 closure_club 取闭包点。若较大序数已有单射图，该图属于某个较早的层，其定义域却必须包含该层遗漏的序数。
- at_cut 证明 δ ≤ F(δ)，同样的单射刻画在 J 的第 F(δ) 层成立。stable 给出中间各层的版本。关键是 restrict_fit 在原层内用直积与两次差构造受限图。
- collapse_derives 证明 ZF + V=L 下的闭句，collapse_in_L_derives 证明其在 ZF 下的 L 相对化。闭句包含截点函数、club 和截点处的刻画。这里的 club 尚未证明满足原文定理 3.1 中的完全初等性。

### 平方序列的内部抽稀

参照 [Schimmerling 和 Zeman 第 3 节引理 3.6](https://citeseerx.ist.psu.edu/document?doi=d970b3b949dde40ca5000db285273b542b69e27d&repid=rep1&type=pdf#page=54) 中 S₀ 情形的序型缩短步骤。这里以最小遗漏指标严格创纪录的点描述保留集。

1. [Thinning](Thinning.lean) 在内部序数 τ 上给定一个 club B 和二元关系 H。H(a,i) 表示第 i 个壳被 a 处的值域覆盖。输入要求覆盖随 a 增大，每点仍有遗漏，每个指标最终被覆盖。用分离和正则公理得到最小遗漏指标，再取这些指标严格超过所有先前指标的点。每次首次覆盖先前遗漏的指标都会产生一个这样的点。内部函数图把保留集严格递增地映入 κ。
2. [System](System.lean) 的 Prepared 要求两个集合函数在 S ⊆ θ 上给出这些行及其覆盖关系。每个非零真聚点必须在 S 中，原始 club 在此相干，覆盖关系满足 Compatible 的两条传递律。assemble 通过唯一性和集合函数构造，给出一张从 S 到 P(θ) 的图，同时证明各行是短 club 及聚点处的初段等式。
3. generated_iff 和 compatible_of_queries 在 Σ₁ 子结构和真实坍塌图上研究这些传递律。参数和指标有对应的坍塌值，较早的值域在下层由其坍塌像表示。第二条传递律用到上层在中间切口处的覆盖。这里的有界公式族由外部索引，未把一般高阶细结构的可定义性当成普通 Σ₁ 查询。

thinning_derives、assembly_derives 给出两条 ZF 闭句推导。thinning_in_L_derives、assembly_in_L_derives 给出相应的 ZF 下 L 相对化推导。后者的结论是 Prepared 蕴含短相干系统。下文处理 ω 共尾度的空行。任意 κ 的证明使用后文的分层凝聚构造和规范行。

### 从内部平方到弱平方与单列选择

[Width](Width.lean) 使用相同的纯隶属语言。对内部无限基数 κ 及其 Hartogs 数 θ，limits_m 要求 S 恰好包含 θ 以下全部非零极限序数。square_m 量化一张以 S 为定义域的相干短 club 序列。weak_m 量化一张同定义域的族序列，各行非空，每行有到 κ 的内部单射。对于每个候选和每个真聚点，初段必须属于聚点处的族。

| 推导 | 内容 |
| --- | --- |
| implication_derives | ZF 中逐基数的 □κ → □κ*。singleton_rows 通过集合函数构造把每行送到其单元素族，并用常值图证明宽度界。 |
| implication_in_L_derives | ZF ⊢ (∀κ 无限基数，□κ → □κ*)ᴸ。内部平方作为前提保留。 |
| selection_in_L_derives | ZF 中证明 L 内的弱平方可选出一列短 club。每个极限层有大小至多 κ 的集合覆盖上方所有聚点迹。 |

单列选择使用 L 内的选择公理。所选单列只保证聚点迹窄，无须自身相干。任意截断的计数及特殊树构造见[主库](../docs/SquareCichon.md)，当前没有把这些浅嵌入定理转成 ZF 的对象推导。

### 简化 morass 所用的序数映射

[Transitions](Transitions.lean) 复用上游 jc_bounded_condensation_l。对同一 J 层内嵌套的两个 Σ₁ 壳，取同一序数 α 的两个坍塌值 β、γ。通过共同原像定义内部函数 p 从 β 到 γ，将第一个坍塌值送到第二个坍塌值。ordinal_image 验证两端确为内部序数。nested_hulls 证明保持次序和固定共同包含的传递初段。triangle 对三层图证明双向复合等式。

transition_derives 与 transition_in_L_derives 在 ZF 中分别证明转移图存在的闭句和 L 相对化。闭句量化两张坍塌同构和一个共有序数。三个壳的复合及凝聚应用在任意模型中验证。映射族的大小界可由下文的[计数定理](#简化-morass-的映射族)推出。

### 平方的两种编码和 ω 共尾度

[SquareRank](SquareRank.lean) 对任意序数界证明，存在到 κ 的严格递增函数，当且仅当行的规范秩把它排成某个 τ ≤ κ。若某个编号低于自己的秩，最小的这类编号已是某个更早点的秩，产生更小的反例。

[SquareTransfer](SquareTransfer.lean) 与 [SquareStatement](SquareStatement.lean) 把原有的 `Width.square_m` 和 YesMetaZFC 的 `Oc_card_square_d` 接在一起。反向读入时只保留非零极限行。闭句 `comparison_derives` 的背景是 ZF，`comparison_in_L_derives` 是它在 L 中的相对化。传递嵌入沿原序数搬运图。应用 `no_thread` 时必须在目标模型重新核实后继基数。

[SquareLadder](SquareLadder.lean) 取可数共尾子集中的严格递增共尾列。它的逆图给出规范秩，真聚点会产生某个内部自然数以下的非零极限序数。[SquareCompletion](SquareCompletion.lean) 的 `complete_rows` 保留已指定的行，只在未指定的 ω 共尾度处补入梯列。它要求已有行在每个真聚点已经指定相容的初段，且这些聚点都高于 κ。κ 以下及 κ 本身的极限行取整个初段。

空的预备图给出 `omega_derives` 和 `omega_in_L_derives`，分别为 ZFC ⊢ □ω 与 ZF ⊢ (□ω)ᴸ。任意无限基数的目标闭句为 `Square.statement`，其语义见 `statement_iff`。

### 从退行序型到 □κ

[Friedman–Koepke，第 3 节](https://www.math.uni-bonn.de/people/koepke/Preprints/An_elementary_approach_to_the_fine_structure_of_L.pdf) 的全局平方使用 otp($B_β$) < β。[SquareTail](SquareTail.lean) 中的 `Preliminary_d` 只在 κ < β < θ 的极限行要求这样的界，允许 ω 共尾度处有空行。上方行在 a > κ 处聚积时，a 行必须已经给出确切初段。

1. [SquareReduction](SquareReduction.lean) 去掉 κ 及以下的点，补上没有被指定的行，选择一张函数图。
2. [SquareRecursion](SquareRecursion.lean) 递归计算 $D_β$。若 β ≤ κ，取 $D_β$ = β。否则令 τ = otp($B_β$)，取 $D_β$ 为 $D_τ$ 在秩映射下的原像。τ < β 保证只读取递归前缀。
3. [SquarePullback](SquarePullback.lean) 证明原像闭、无界且短。[SquareTrace](SquareTrace.lean) 证明在聚点 a 处，a 的秩等于 $B_a$ 的序型。[SquareCompression](SquareCompression.lean) 因而能把 $D_τ$ 的相干性拉回到 $D_β$。

`reduction_derives` 在 ZFC 中证明上述蕴含，`reduction_in_L_derives` 在 ZF 中证明其 L 相对化。两者保留预备行前提。

### 用壳构造预备行

`Fine` 命名空间在任意 ZF 模型内处理 [Friedman–Koepke 第 3 节](https://www.math.uni-bonn.de/people/koepke/Preprints/An_elementary_approach_to_the_fine_structure_of_L.pdf) 的一般情形。模型中的指令由支撑、输出和标签组成，支撑和输出在该模型内有限。

1. [FineClosure](FineClosure.lean) 定义初段壳。[FineUnion](FineUnion.lean) 和 [FineContinuity](FineContinuity.lean) 证明有向并与指令初段的连续性。
2. 在首次使固定点有界的位置，取每个较早截段在界 b 以上的首个固定点。[FinePeak](FinePeak.lean) 证明此值连续，且截段穷尽时其上确界为 β。
3. [FineSteering](FineSteering.lean) 和 [FineGuide](FineGuide.lean) 在内部选择唯一的有限参数 q 与引导序数 a。[FineFinal](FineFinal.lean) 证明保留的指标构成非空尾段。
4. [FineRow](FineRow.lean) 的 `Driver.regressive` 给出闭无界行及进入 a < β 的严格递增映射。[FineAccumulation](FineAccumulation.lean) 在每个聚点 d 找到首个对应指标 e < d，并证明所有先前到达的截段严格更短。

此处 `Driver` 仍要求生成性、首次失去无界固定点、以及非零引导序数。跨行相干性需要在 e 对应的壳上应用凝聚。

### 坍塌下的相干性与可数共尾度

在 `[κ,κ⁺)` 上应用时，需要区分原模型中有限集的像与壳中元素的坍塌值。[FineCopies](FineCopies.lean) 使用逐元素像。[FineProjection](FineProjection.lean) 证明截段投影可以合并不同截段，但若较大截段由子壳到达，严格不等式仍然保留。

- [FineWindow](FineWindow.lean) 在聚点 d 处重建同一层上的最小性，量化任意内部有限参数。[FineParameter](FineParameter.lean) 证明最小生成参数也随之转移。
- [FineTrace](FineTrace.lean) 的 `Window.coherent` 在壳坍塌保持基础闭性与指令次序时证明两行相干。具体层级的坍塌见 [CondenseLevels](CondenseLevels.lean)，最小性见 [FineMinimality](FineMinimality.lean)。
- [FineCases](FineCases.lean) 的 `Critical.driver_or_omega` 处理两种例外。所有真种子的到达范围有界时，迭代取严格上界。有限种子就能到达整个指令序时，从可数壳读出共尾截段。两者在原 ZFC 模型中都给出 cf(β) = ω。

### 从分层凝聚到任意无限基数的平方

[FineWitness](FineWitness.lean) 中 `CofinalLevels.square` 把余下工作集中到 [FineHierarchy](FineHierarchy.lean) 的具体实现上。在包含 𝒫(θ × κ) 的一层，Hartogs 性质给出的每张单射图都在层内。取逆像见证就能使每个 κ < β < θ 的极限序数失去无界固定点。

[FineLocation](FineLocation.lean) 先选最早的层，再选最短的指令初段。[FineGeneration](FineGeneration.lean) 从最小性导出存在有限生成参数。[FineMinimality](FineMinimality.lean) 证明聚点处不可能有更早的层已成功。[FineAssembly](FineAssembly.lean) 在模型中用分离组成行图，接入可数共尾度补全和序型压缩。

本节使用下文证明的 `CofinalLevels`。它要求任意给定集合都可放进具有指定闭包、凝聚与逆像读取性质的层级。

### 在 L 中构造共尾的有序层级

[MicroQuery](MicroQuery.lean) 只在旧层中查询基本运算的输出成员。[MicroSuccessor](MicroSuccessor.lean) 因而每步恰加一个序数。用[最小名称](MicroNames.lean)确定[后继良序](MicroOrder.lean)，经[模型内部超限递归](MicroRecursion.lean)和[极限并](MicroContinuity.lean)，[MicroHierarchy](MicroHierarchy.lean) 证明每一层都是后来层的初段。

[MicroRud](MicroRud.lean) 给出统一的五步界，[MicroClosed](MicroClosed.lean) 证明高于 ω 的极限层对全部 13 种基本运算封闭。[MicroModel](MicroModel.lean) 和 [MicroCofinality](MicroCofinality.lean) 把 YesMetaZFC 的 Jensen 递归证书从并类送回背景。由此 `layers_cofinal` 在满足 V=L 的任意 ZF 模型中给出容纳指定集合的一层。下面给这些层加上指令并验证凝聚。

空初段的固定点条件只在不可数共尾度处使用，详见 `Location_d.driver`。在 ω 处，含有全部自然数的壳与 ω 的交就是 ω 本身。

### 有序指令与初段投影

[ScheduleTasks](ScheduleTasks.lean) 的七种见证检验依次处理配对、并、边、纤维及名称差异，最后取最小名称的三个坐标。[ScheduleBatch](ScheduleBatch.lean) 把同一有限支撑的回答合并成一个有限集。[ScheduleOrder](ScheduleOrder.lean) 按阶段和支撑的反字典序排列指令。[ScheduleDecode](ScheduleDecode.lean) 的 `Agenda_d.reads` 实现逆像读取。

[ScheduleMap](ScheduleMap.lean) 到 [ScheduleNormalize](ScheduleNormalize.lean) 逐阶段验证绝对性。在 `Chart` 给定的有序坍塌上，[ScheduleProjection](ScheduleProjection.lean) 的 `Route.sync` 证明每个使壳封闭的指令初段都投影为一个初段，`Chart.prepared` 给出子集的全指令闭包等价。[CondenseOrder](CondenseOrder.lean) 用 `Route.full` 证明此等价。

### 基底闭包与空初段

[BaseStock](BaseStock.lean) 把层标记、名称求值和最小名称解码实现为按有限支撑分组的闭包操作。[BaseExtension](BaseExtension.lean) 的 `floor_successor` 刻画后继层中的闭壳。壳若越过旧层，就由旧层截面中的名称生成，且该截面对全部指令封闭。

[BaseArchive](BaseArchive.lean) 在模型内收集有序层及其指令表。[BaseBottom](BaseBottom.lean) 证明在共尾数大于 ω 的极限序数处，首次失去无界多不动点的初段不可能为空。后继情形把有限参数换成有限名称坐标，极限情形只需一个包含参数的较早层。

### 凝聚如何闭合证明

1. [Condensation](Condensation.lean) 把有序坍塌、序数反射和所有子集的闭包等价写成模型内谓词。壳有界时直接使用较早层。
2. [CondenseNames](CondenseNames.lean) 把旧层坍塌逐坐标作用在名称上。见证指令保证这个作用在取值上良定义且单射。[CondenseOrder](CondenseOrder.lean) 通过最小名称转移良序，[CondenseSpan](CondenseSpan.lean) 通过截面与生成集转移闭包。[CondenseSuccessor](CondenseSuccessor.lean) 得到后继情形。
3. [CondenseCover](CondenseCover.lean) 在极限层的无界壳中找到覆盖任意有限参数的层标记。[CondenseSection](CondenseSection.lean) 用 `mc_map_unique_l` 将各截面坍塌识别为总坍塌的限制。[CondenseHeight](CondenseHeight.lean) 取值域中的序数部分为层高，证明值域就是该层。[CondenseLocal](CondenseLocal.lean) 用有限支撑双向传递任意子集的闭包。
4. [CondenseLevels](CondenseLevels.lean) 在模型内取最小反例，得到 `Layer_d.condenses`，由此构造 `Archive.hierarchy` 并证明 `cofinal_levels`。[SquareConstructible](SquareConstructible.lean) 将它交给 `CofinalLevels.square`，再用完备性和 L 相对化取得闭句推导。

### 简化 morass 的映射族

[MorassDiagram](MorassDiagram.lean) 用序数作层，每一支箭头都是以整个源层为定义域的函数图。[MorassStatement](MorassStatement.lean) 给出 P0–P5 的对象公式 `Simplified_d`。包含存在量词的 `statement` 以模型内部的 κ⁺ 为顶层。

[MorassCriterion](MorassCriterion.lean) 的 `criterion_derives` 证明，在 ZFC 中，对任意不可数正则 κ，删去映射族大小界 P1 得到的 `Frame_d` 与完整条件在**同一个图**上等价。后继处每个首段至多有两种延伸。极限处，先按像集的向下闭包分组，在组中固定一张参考映射。与它作共同分解后，中间层和到达中间层的第一张映射唯一决定原映射，见 [By_d.unique](MorassCuts.lean) 与 [Counting.limit](MorassCount.lean)。证明也处理像无界的组。`criterion_in_L_derives` 给出 ZF 上的 L 相对化。

### 从路径族构造 morass 的极限层

[MorassLimitStep](MorassLimitStep.lean) 给出了 ZF 推导 `limitStep_derives` 和相对化到 L 的 `limitStep_in_L_derives`。输入是极限高度以下的图、向下封闭的非空良序路径族 P，以及仅涉及旧层的条件 [Room_d](MorassRoom.lean)。这个条件要求每个路径坐标都能沿旧映射前进到某个闭初段中，且映射的整个值域落在该初段内。输出是以 P 的序型为宽度的新行及其全部入射映射。

1. [Guide.path](MorassGuide.lean) 把共尾的相容坐标延伸为路径。[Path_d.prefix](MorassPrefixes.lean) 在指定坐标下方构造唯一的相容路径。
2. [Line.enumerate](MorassEnumeration.lean) 复用平方证明的内部良序枚举。[Numbered.read_map](MorassGates.lean) 以路径的序号读出旧映射。
3. [View_d.raise](MorassLift.lean) 把两个读法移到更高的公共初段。[Extension.build](MorassLimitRow.lean) 验证新行的全部条件。

顶行所用的路径族由 [MorassComparisonLine](MorassComparisonLine.lean) 从同一张位置表读出。

### 极限层的宽度与顶层补全

[MorassBounds](MorassBounds.lean) 用一个坐标区分在同一层已经落入指定路径初段的路径。对高度和各层宽度都小于 κ 的图，若路径族在路径顺序下有大小小于 κ 的共尾子族，则 [Line.advance](MorassCompletion.lean) 接出的新行仍窄于 κ。

高度为 κ 时，[Numbered.terminal](MorassHeights.lean) 证明每个真初段大小至多为 κ。若全族不能单射进 κ，序型就恰为模型内的 κ⁺。[Line.complete](MorassCompletion.lean) 用这一点和 `Room_d` 加上顶层，保留此前各行并导出全部 P0–P5。对象推导为 `completion_derives` 与 `completion_in_L_derives`。两个推导都以给定的图和路径族为前提。

### 用大路径链判定顶层可补全

[MorassLongChain](MorassLongChain.lean) 将顶层的输入简化为 κ 以下的窄图和一条大小大于 κ 的路径链。图还要满足 [Straighten_d](MorassBuffer.lean)，即每条点边都能由一张在该像点以上不跳过中间点的映射实现。链只要求两两可比，比较时必须由同一张映射同时传送两个点。

* [Stage.minimal](MorassDescent.lean) 在模型内使用依赖选择。若有无限下降，就能在同一旧层看到整条下降序列，与该层是序数矛盾。[Closure_d.line](MorassCanopy.lean) 据此证明向下闭包是良序。
* 给定宽度为 u 的源层，[Line.window](MorassWindows.lean) 用正则性在同一更高的旧层中同时看见指定路径之后的 u + 1 个点。[Window.bound](MorassBuffer.lean) 证明拉直的映射不能越过它们，否则其逆会把 u + 1 严格保序地嵌入 u。
* 因而 `Room_d` 在顶层自动成立。`longChain_derives` 和 `longChain_in_L_derives` 推出同一张图的补全。主证明通过比较表提供下部图和顶层覆盖。

### 从共尾指定的坐标构造顶层

[Chain_d.append_top](MorassBranching.lean) 去掉了上面判据中的 `Straighten_d`。给定路径 p 和起始层 i，若每个较高层的坐标都能区分已在该层共同看见 p 的所有上方路径，则至多 κ 个大小小于 κ 的集合便覆盖了 p 上方的所有路径。这与全族大于 κ 且 p 以下至多有 κ 条路径矛盾。

因此存在两条在某个较高层重合的路径。[首次分离](MorassDivergence.lean) 必在后继层，极限层由 P4 排除。分离的两个像分居旧宽度两侧。[改用恒等映射作最后一步](MorassForkGap.lean) 仍命中 p 的坐标，且整个值域有界，给出了 `Room_d`。

[cofinalTop_derives](MorassCofinal.lean) 与 `cofinalTop_in_L_derives` 进一步允许每条路径只指定共尾多个相容坐标。每对不同的指定须在某层严格分开，并由共同的映射把这对坐标送到共尾多个较高指定处。该判据的输入为下部图及大于 κ 的这样一族指定。

### 初始层、后继层与有限构造

[Base.start](MorassStart.lean) 从内部 ω 取出 0 和 1，构造宽度为 1 的首层。[Base.split](MorassForkConstruction.lean) 在旧宽度 u 内任取 d，复用 YesMetaZFC 的 `ot_gap_reindex_l`，把 d 移到 u。取 u 的像作新宽度，故新宽度仍小于 κ。

[Stage.successor](MorassSuccessorRow.lean) 把所有旧映射分别与恒等映射、跳跃映射复合，验证双向分解和覆盖，并保持已有的直化性质。[Base.run](MorassFinite.lean) 对模型内部的每个 n ∈ ω 构造到第 n 层。关系 R 若在当前层指定了合法的切点，就从中选取一个，否则允许任意合法切点。不同长度的存在性并未给出一条单独的无限序列。

[MorassSuccessorStep](MorassSuccessorStep.lean) 给出 `successorStep` 和 `finiteRuns` 在 ZFC 中的推导及在 ZF 中的 L 相对化推导。

### 任意长度不超过 κ 的下部图

[lowerDiagram_derives](MorassLowerDiagram.lean) 在 ZFC 里对每个不可数正则 κ、每个序数 l ≤ κ 和任意集合 R、S，构造一张覆盖所有 j < l 的窄图。[相对化推导](MorassLowerDiagram.lean) 在 ZF 中对 L 成立。取 l = κ 得到同一张图的全部下层。

* [Inclusions](MorassInclusions.lean) 和 [DirectLimit](MorassDirectLimit.lean) 保留早期层到晚期层的包含映射。极限处可取旧宽度的并，所有旧映射都能提高到共同的中间层，因此满足 P4。正则性保证新宽度仍在 κ 以内。
* [Recode](MorassRecode.lean) 把每张映射限制为 κ × κ 的子集，给各行的编码找出统一的集合界。[Select](MorassSelect.lean) 复用 YesMetaZFC 的 `uniformize_formula_l` 和平方证明所用的 `recursiveSequenceIn_exists`。
* [Schedule](MorassSchedule.lean) 排除第一个失败层。R 指定后继层的合法切点。S 在每层指定若干组映射。如果一个保留包含映射且满足切点要求的合法新层可以同时容纳它们，则新层必须覆盖所有这些映射。对任意 S 不保证可同时容纳。
* [原生接口](../InfinitaryCombinatorics/Constructible/MorassLower.lean) 对同一个编码双向翻译下部图。`native_of_prescriptions` 对可补全的图应用顶层定理。上述递归本身没有保证大路径族。

### 在极限层同时延伸标记路径

[markedLimit_derives](MorassMarkedLimit.lean) 处理任意极限 h < κ，包括可数共尾的 h。输入为窄图和非空、大小小于 κ 的良序标记路径链。另需两个条件。

* [稳定性](MorassTraceGap.lean) 要求沿每个标记在共尾多层上，严格前缀的像下方漏掉的点都被较早标记的投影覆盖。[良序证明](MorassGapOrder.lean) 先找能盖住待测集合某个元素的最小标记，再在稳定层最小化可见坐标。
* [跳跃](MorassGapRoom.lean) 要求每个标记之上有一个更高标记，后者在共尾多个后继层落在前层宽度处。这排除了末标记，并为下方映射留出空间。

[新层](MorassTransport.lean) 以路径向下闭包的序型为宽度。每个给定坐标处可用同一映射把该路径和它在此处可见的所有前驱送往各自的秩。ZF 可在 L 中推出此扩张定理。[比较系统](MorassExistence.lean)提供迭代所用的局部条件和顶层覆盖。

### 从局部标记构造顶层

[localTop_derives](MorassLocalTop.lean) 的输入是窄的下部图、大小超过 κ 的标记集，以及若干下层点到标记的部分单射。标记本身不要求带序。每个标记在共尾多层出现，每对标记只需共同出现一次。每张局部图有一个指定标记。若更高一层的图包含该标记，则旧图中有一张层间映射，将该局部图上所有标记送到对应位置。

1. [比较](MorassPatchComparison.lean) 先将两个指定标记共同出现的局部图提升到两个源层之上，再分别应用指定标记的条件，得到共同延伸。
2. [投影](MorassLabelTraces.lean) 把每个标记出现的所有位置收集成一个集合。层间映射的分解和前驱唯一性保证相容。
3. [比较标记](MorassPatchOrder.lean) 用共同延伸上的序数决定方向。[内部单射](MorassPatchFamily.lean) 保证标记数不减少，故可调用顶层定理。

若共同延伸已知，可直接用 [patchTop_derives](MorassPatchTop.lean)。两个推导都有 ZF 中相对化到 L 的版本。此处使用给定的局部标记。

### 正则 κ 的壳与凝聚

[clubCharts_in_L_derives](MorassClubCharts.lean) 在 ZF 里证明如下结论在 L 中成立。任给不可数正则 κ 和集合 K，先选同时包含两者的有序层 U 和对应的层级记录。对 U 的每个含 κ 的有限参数集 p，有 club 多个极限序数 i < κ，使 i 和 p 生成的壳 X 满足 X ∩ κ = i。

* [大小估计](MorassRegularHull.lean) 把 X 分解为有限种子生成的壳的有向并，复用平方证明中的可数界和有限支撑紧致性。
* [界](MorassHullBound.lean) 和 [club](MorassHullClub.lean) 用模型内部的 ω 链和正则性证明无界性，用初段捕获证明闭性。
* [凝聚](MorassHullCollapse.lean) 给出同一层级内更早的一层 V 和坍缩 j。X、V 的大小都小于 κ。j 固定每个小于 i 的序数，将 κ 送到 i。V 由 i 和 p 的像在投影后的指令下生成。

见 [MorassTrackFactor](MorassTrackFactor.lean) 中对不同来源的同时分解。

### κ⁺ 上的同时捕获与比较

[terminalSystem_in_L_derives](MorassTerminalSystem.lean) 在 ZF 中证明 L 有如下系统。对于任意不可数正则 κ，取 θ = κ⁺。只选一次源层 U、层级记录 A 和关系 G。给每个 β < θ 和 i < κ 取由 i 和 {κ,G,β} 生成的壳 Xᵢ(β)。

* [G](MorassInjectionTable.lean) 记录每个 β 到 κ 的所有单射。壳的逆像闭包先取出一张单射 f，再用 f(α) 找回 α。因此每个 α < β 都有一个界 y < κ，所有 i > y 都满足 α ∈ Xᵢ(β)。
* [嵌套](MorassTerminalHulls.lean) 来自生成元的包含。若 i ≤ j 且 α ∈ Xⱼ(β)，则 Xᵢ(α) ⊆ Xⱼ(β)。
* 每个 β 都有 club 多个精确交点。对满足上述包含条件的两个交点，[比较映射](MorassHullMaps.lean) 固定 i 以下的序数，将 i 送到 j，保持成员关系和层上的良序。三个嵌套壳的比较映射满足复合律。

这里的映射定义在坍缩后的层上。[MorassTrack](MorassTrack.lean) 在选定标号上读出比较。

### 从同时捕获到序数上的标记图

[ordinalRows_in_L_derives](MorassOrdinalFamily.lean) 在 ZF 中证明 L 中存在一族标记图 R。每个 β < κ⁺ 在 club 多层上成为某张图的末值。每个 α < β 最终出现在所有以 β 结束的图中。

* [逆坍缩](MorassOrdinalChart.lean) 的定义域取 β 的像的后继，大小和序型都小于 κ，值域恰是壳中不超过 β 的序数。[标记位置](MorassOrdinalRows.lean) 保留 i 以下出现的点。若 β ≥ κ，则位置 i 上的值为 κ。
* [分解定理](MorassRowComparison.lean) 给出从早期图到含有其末值的后期图的唯一递增映射，保持每个标记的取值。[收集](MorassRowSet.lean) 在 κ × κ⁺ 的幂集内界定各图。
* [两点比较](MorassPairMaps.lean) 允许另选层号和坐标。每个标记需在共尾多层保留相应原图的全部取值。为每个点和末点分别给出矩形后，前缀唯一性使一张层间映射同时满足全部要求。

[ordinalExtension_in_L_derives](MorassOrdinalExtension.lean) 先构造 R，再对满足保留和两点比较条件的窄图添加宽度 κ⁺ 的顶层。这个判据以满足两个条件的同一张图为输入。单张标记图的定义域小于 κ 并不蕴含整层窄。

### 同一行上指定层的像

[collapseBound_in_L_derives](MorassCollapseBound.lean) 在 L 中固定 μ < κ 和一个层 T。先选出一个参数 G 和更大的源层 U。对于 μ ≤ i < κ 且 i 能单射到 μ 的每一行，存在一个大小小于 κ 的集合 H，收纳该行所有符合条件的坍缩 j 的 j(T)。同一行还有一个统一的序数界 d < κ。若逆坍缩的限制以 θ ⊆ T 为目标，定义域 u < κ，则 u ⊆ d。H 与 d 都在选择有限参数之前给出。T 和 G 只需属于壳。

* [两输入检验](MorassInjectionTests.lean) 只看候选关系与 κ × μ 的交。一次失败用一个有序对编码。[保护引理](MorassProtectedLayer.lean) 在壳中解出这一对，证明 j(T) 中没有从 i 到 μ 的单射。
* [有界图不动性](MorassGraphCollapse.lean) 给出一个[小参照层](MorassSmallReference.lean)，其中确实有这样的单射。层的可比性迫使每个 j(T) 都是参照层的元素。

这个界适用于指定的 T。完整行宽见 [MorassSelectedWidths](MorassSelectedWidths.lean)。

### 对所有不可数正则 κ 同时控制每一行的定义域

[boundedCharts_in_L_derives](MorassBoundedCharts.lean) 给出满足 `OrdinalFamily_d` 的同一个 Q，同时满足对每个 i < κ，存在 d < κ，使该行每个图的定义域都包含于 d。每个终点仍在闭无界多行出现，较小标记仍被最终捕获，比较映射仍唯一。

[筛选](MorassChartSelection.lean) 保留带坍缩见证的完整图，去掉有界首段。若 κ 是后继基数，在尾段应用指定层的统一界。若 κ 是极限基数，[较小正则基数](MorassRowCardinals.lean) 直接控制每个壳的大小。主构造用统一截点控制整行标号。

### 同一行的公共前缀

[prefixCharts_in_L_derives](MorassBoundedCharts.lean) 在同一个有统一定义域界的图族上证明 `Agree_d`。同一行任意两张图只要取到同一个值，就在该值处有相同坐标，且此前的所有取值相同。末值和定义域可以不同。

[反向关系表](MorassReverseTable.lean) 让已有的逆像读取操作也能读取函数值。在[两个壳的交集](MorassCommonSlice.lean)中选取同一个单射，证明两壳在公共标记以下截取相同的序数集。[坍缩唯一性](MorassCommonPrefix.lean) 给出相同的坐标和前缀。[应用](MorassSelectedAgreement.lean) 对筛选后的全部图同时成立。

### 任意公共标记处的初段分解

[factorCharts_in_L_derives](MorassBoundedCharts.lean) 在同一个有界且具有公共前缀的图族上给出初段唯一分解。设 i ≤ j 且 F(x) = H(y)，其中 F、H 分别位于 i、j 行。则存在唯一的递增映射 f，定义域为 x + 1，满足 H ∘ f 在这个初段上等于 F，并且 f(x) = y。公共值可在两张图的内部。

[迹的单调性](MorassTraceMonotone.lean) 给出先前各值的出现位置。[初段分解](MorassInitialComparison.lean) 与原有的末点分解共用 [factor_on](MorassRowComparison.lean)。[比较映射的相容性](MorassFactorPrefix.lean) 适用于目标的公共标记。仅坐标相同的情况见下节。

### 不同目标图落在同一位置时的相容性

`canonicalCharts_in_L_derives` 在同一族图上给出 `CoordinateAgreement_d`。两个比较映射可以有不同的定义域和不同的目标图。若它们从同一行出发，在同一较高行取到相同位置，则原像相同，此前所有位置的像也相同。无需假设该位置上的两个标签相等。

先读 `MorassRejection` 和 `MorassFirstInjection` 中对较早候选的反例，再读 `MorassInjectionImage` 中最小注入在坍缩下的保持。`MorassCanonicalRead` 用该注入恢复可见初段。`MorassFactorRead` 将同一规则传给比较映射。`MorassCoordinateAgreement` 由值域恢复原像。此处的映射只作用于初段。

### 同一组窄行上的初段系统

`segments_in_L_derives` 同时给出一组标记和保留下来的整张终端图族。每行的标记向下封闭且有小于 κ 的统一界。任意非末标记都有共尾多前驱。对具有共尾多前驱的点，任意更小坐标都可由任意给定行以上的前驱覆盖。顶行的每个点也满足这一性质。

沿 `MorassReadingProducts` → `MorassClosedSegment` 阅读复合、截断和经中间前驱的唯一分解。在 `MorassViableRows` 中取满足前驱条件的最大标记集。`MorassMarkClub` 用 YesMetaZFC 的二元闭点定理，`MorassRetainedEnds` 按终端标签归纳，证明每个标签在闭无界多行仍是某张图的终点。`MorassSegmentCoverage`、`MorassFilteredCharts` 和 `MorassSegmentSystem` 给出覆盖、保留以及对象语言结论。这里的初段有最后一点。主构造用下文的同步递归延伸到整行。

### 有最大标记的中间极限行

`MorassLastMark` 中的 `lastMark` 在 ZFC 和 L 内给出最大标记情形的延拓。
沿最大路径选择指定点以上无空隙的箭头，`MorassSlideOrder` 将其上方的有界区间拉回同一旧行。
`MorassSlideLine` 接上稳定标记已有的良序，`MorassSlideRoom` 用正则性控制宽度，
用共尾多次停顿给旧箭头留出空间。停顿要求路径的值保持不变且旧宽度已经成为新点。
这里仍需旧图具有包含映射、可直化性和相应标记条件。

### 直化性质在极限行的保持

`MorassStraightLimit` 处理非空标记链。给定稳定跳跃以及最大标记处的停顿，
`straightLimit_derives` 构造窄极限行并证明直化性质和包含映射都保留。
在下一个标记之前用稳定性拉回开区间，在最大标记之上用滑动路径的凸性。
`Stage.straight_includes` 证明直化本身就蕴含包含映射的存在。
没有标记时，`MorassUnmarkedLimit` 用原来的行并集继续递归。

### 从同一张位置表读出顶行

`MorassSegmentTable` 收集所有标记间的闭初段比较，包括进入顶行的比较。
`MorassComparisonPaths` 和 `MorassComparisonRays` 用低行实现和消去律确定唯一路径及其共同矩形，
允许在图中插入额外的行。`ThreadLine.bijection` 在模型内给出标签到路径的双射。
`comparisonTop_derives` 在 ZFL 中构造比较表，并证明只要在一个可直化的窄下图中实现低行比较，
就能得到 κ⁺ 条路径和完整顶行。主构造以 [MorassTrackTable](MorassTrackTable.lean) 作为比较表。

### 共尾节点的同时实现

`MorassCofinalRow` 在一个窄极限行中同时放置具有共尾前驱的节点。
每个节点都在任意给定界之上有孤立前驱。沿比较行共尾地检查一次空隙条件即可，
无需在所有插入的行上另加假设。`MorassRankGaps` 证明遗漏的点仍有较低标记作界。
所得一个秩映射和相应的全域箭头满足 `LiftsInto_d`。输入包括先前各行的实现、
孤立节点的分裂位置和空隙条件。这个步骤只处理共尾部分。

### 新增一个孤立最大节点

`MorassLastSource` 把所有旧行的相容性归结到最后一个前驱。
`MorassCutCases` 为最小点、后继点和已经有相同严格初段的较低端点选择切点。
没有前驱时可以任选切点。`MorassSplitRow` 添加两个后继行，固定已有标记，
并同时实现进入新最大节点的所有比较，保留空隙界。
连续的极限前驱若没有较低端点，仍需另外构造切点。

### 连续比较的共同投影

当严格前段的像在目标端点中共尾，且每个中间层都有尚未重现的下方标记时，
`MorassProjections` 从较早行的区间填充性质推出投影与锚点选择无关。
`MorassVirtualLimit` 在 ZF 中构造同时承载这些标记的路径，并证明回拉和同步停顿。
这里的延迟与旧行填充是显式前提。

### 连续极限比较的切点与新行

`MorassVirtualCut` 使用共同路径的秩作为切点。位于全体旧标记之上的路径可以拉回，
因而这个切点仍有完整的区间控制。`MorassStallCut` 和 `MorassStallPad` 将区间性质
传给新行。`MorassContinuousRow` 在已有窄图上同时实现全部进入该行的比较。
这个行扩张定理使用显式的延迟条件和旧行假设。

### 同一窄图上的一般行扩张

`MorassClosedVisits` 证明有统一界的逐点访问可以同步到同一层。
`MorassOrdinaryRow` 由前驱层闭性、非末点共尾、联合覆盖和两个极限条件导出行的分类。
`MorassComparisonStep` 在此条件下给出保持旧行的扩张，同时提升所有进入新行的比较，
包括空行、无最后标记的行以及需要分裂的行。这里仍给定局部比较表和此前的图。

### 从部分比较表到完整简化 morass

[MorassAssembly](MorassAssembly.lean) 给出 ZFC 中的转换和 ZF 中相对化到 L 的版本。
输入 [ComparisonSystem_d](MorassRowRecord.lean) 只规定源行、局部比较和顶层覆盖。
在非零极限层需要分支消去、前段相容以及 `RowDemand_d`。输出是同一个内部模型
中的 `Exists_d`，即满足 P0–P5 的完整简化 morass。[Network.system](MorassExistence.lean) 在 L 中提供这张表。

* [记录](MorassRecordLifts.lean) 同时恢复旧比较的全映射和空隙界。
* [极限步](MorassBlockLimit.lean) 同时放置所有标记。第 i 步保留到 i + 2 层。
* [对角并](MorassUnionHistory.lean) 逐行读取模型内部的历史。
  YesMetaZFC 的 `ZFC.transfinite_dependent_choice_l` 选择 κ 长历史。
  在 κ 直接使用 [终层链定理](MorassComparisonTop.lean)。

### L 的初段表与孤立末点

[限制来源](MorassLimitSources.lean)先取非零极限行再做最大标记构造。
[行长](MorassMarkLengths.lean)取该行所有标记所成的序数。
[拼接](MorassEndAssembly.lean)用既有覆盖定理处理每个严格初段，再调用整图递归。

这个判据对有前驱、前驱高度有界的最后一个标记保留假设 [LastMarkRule_d](MorassEndRule.lean)。
它要求有最高来源。若来源坐标是极限序数，还需要同前缀的较低落点，
或者连续且满足延迟条件。对象定理 `endAssembly` 保留这个前提。

### 凝聚与最高来源

[位置定理](MorassLocationClub.lean)复用平方证明的层级。设 β 是 κ 以上的极限序数，
其首个失去无界不动点的位置可由 κ 和有限参数生成。取最小生成参数，
可在 club 多个高度 i 上把该位置凝聚成 β 的迹序型的首个位置，参数也降为
相对于 i 的最小生成参数。β 的共尾度可以是 ω。

* [早期界](MorassReflectedBounds.lean)只需在有限支撑已经出现的指令之前反映。
  [位置恢复](MorassTraceLocation.lean)排除较低载体与同一载体上的较早截断。
* [统一层次](MorassBoundStage.lean)和[闭点](MorassReflectingClub.lean)给出无界性。
  [极限闭性](MorassReflectingHull.lean)给出[界内最高来源](MorassGreatestSource.lean)。

这个结论针对给定的可生成位置。位置之间的相容性由下文的比较检验保证。

### 后继基数上的闭无界集

[生成位置定理](MorassGeneratedLocations.lean)在 L 中为位置定理提供生成条件。
κ 和 κ⁺ 之间的所有序数共用同一套层级。对其中 club 多个 β，
在首个失去无界不动点的位置之前，已有一张把 β 的各真初段单射到 κ 的表。
因此每个这样的 β 在 κ 以下都有 club 多个规范投影高度。

* [一致界](MorassFullBounds.lean)和[凝聚](MorassFullCollapse.lean)保证表足够早地出现。
* [生成](MorassTableGeneration.lean)用单射表证明闭包在 β 上的迹是初段，
  再由失去不动点的阈值推出该迹覆盖 β。

内层的 club 可以随 β 变化。比较系统还要求不同位置之间的相容性。

### 比较映射的末端

[末端二分](MorassEndpointDichotomy.lean)允许目标高度 κ 为任意极限序数，
要求 ω < i < κ 且 i 为极限。在由 κ 生成的首个位置取一个反映界的 i 闭包 X。

* [可见指令](MorassActiveCut.lean)没有末项。把种子扩大到 κ 并只保留可见指令
  所生成的初段后，[所有新参数的界](MorassExpandedBounds.lean)都可在原 X 内选取。
* [共尾](MorassCutContinuity.lean)恰好对应截断等于全部指令。
  此时只要中间高度通过不动点检验，所需的界就会自动反映。
* 若迹有界且 X 含有较早的载体和单射表，
  [移到迹的上确界](MorassCompanionLocation.lean)后严格初段的迹逐点不变。

此处处理的是序数迹。[MorassTraceType](MorassTraceType.lean) 记录迹在中间图中的序型。

### 端点的局部见证

[遗传大小定理](MorassHereditaryLayer.lean)证明 L 中任意不可数正则 θ
处的微层恰好是 Hθ。取 θ = κ⁺，[闭包点](MorassSmallClub.lean)给出
介于 κ 与 θ 之间由极限序数组成的闭无界集。对其中每个 α，任意小于 α
的序数都有到 κ 的单射，且图属于第 α 层。称这样的层为小层。

[可见传递集上的初等性](MorassLocalElementarity.lean)复用 YesMetaZFC
的 Tarski 判据和带参数可定义性，在坍缩两侧双向传递
[小层判据](MorassSmallLayer.lean)。对反射包，投影端点是小层的极限
当且仅当原迹中小层共尾出现。在不连续情形，迹的上确界同样是小层的极限。
[局部端点定理](MorassLocalEndpoints.lean)由此构造严格迹相同的伴随端点，
无须预设整张单射表。标号的选择与中间层访问见 [MorassKeepLabels](MorassKeepLabels.lean)。

### 固定高度上的首次覆盖

[首次覆盖](MorassSpanning.lean)选出由 κ 和有限参数覆盖 β 的最早载体和切段。
若首次失去不动点的位置已由 κ 和有限参数生成，它就是首次覆盖位置。
[供给定理](MorassFirstSpan.lean)在 L 中为不可数正则 κ 和**每个** κ < β < κ⁺
同时给出这样的点。[坍缩](MorassSpanGeneration.lean)给出最小生成参数。
若 β 是小层的极限，所选切段非空且无最大指令。

此时，包含 κ 及其全部元素的包只要在 β 以下[共尾](MorassCofinalSeed.lean)
就覆盖 β，故真切段的迹有界。[坍缩高度](MorassSmallBarrier.lean)严格小于 β，
由此得到对所有种子同时有效的[低层检验](MorassCutControl.lean)。
[连续情形的不动点定理](MorassContinuousSeed.lean)要求比较包能看到这些检验，
并且中间种子通过低层检验。编号后的应用见 [MorassNumberedContinuity](MorassNumberedContinuity.lean)。

### 一次坍缩下的比较映射

[双向分解定理](MorassSpanFactor.lean)在 ZF 中及其 L 相对化中证明，
将首次覆盖点沿一个满足反射条件的包坍缩后，所得点仍是首次覆盖点。
固定这次坍缩，对每个更小的起点和每个被携带的子包，
原图中的比较与像图中的比较等价。

[坍缩的唯一性](MorassVisibleReduction.lean)和[界的反射](MorassCutReflection.lean)
使复合和消去能用同一次检验。[低层检验](MorassLowerTests.lean)还跟踪
参数在较小载体上的恢复。存在性见 [MorassCrossingSupply](MorassCrossingSupply.lean)。

### 比较映射的共同坍缩图

[共同坍缩图定理](MorassCommonChart.lean)在 ZF 及其 L 相对化中给出同一个图，
同时读取全部较早标号、限制到较短初段，并沿该图双向搬运每个较小起点的比较。
[低层限制](MorassWindowRestriction.lean)使用完整指令序，
[界的传递](MorassLayerBounds.lean)保证小层的极限在两个方向都被识别。
[初段引理](MorassBranchSlice.lean)证明较早点的比较仍满足全部低层检验。
本定理从一次满足检验的比较出发。下节在顶层给出足够多的比较。

### 顶行的比较映射

[顶行供给定理](MorassCrossingSupply.lean)在 L 中为任意不可数正则 κ
构造同一份层级数据，覆盖 κ⁺ 中一个闭无界集的标号。
对每个小层的极限标号，κ 中有闭无界多个起点给出满足全部检验的比较，
投影标号严格小于 κ。每个较早的点都被充分晚的比较捕获。

证明从[首次命中](MorassFirstHit.lean)得到同时适用于所有切段的恢复与界检验。
[统一见证](MorassWitnessClub.lean)由一个内部函数的闭包点提供。
[像的精确性](MorassWitnessImage.lean)与[早期载体上的限制](MorassTopCrossing.lean)
给出实际比较。把这些比较组织成有界宽度的低行并验证极限行公理是后续步骤。

### 有界像与连续端点

[端点定理](MorassCrossingEndpoints.lean)在 ZF 和 L 相对化中给出两条结论。
像有界时，沿[已触发指令的初段](MorassCommonCut.lean)扩大种子，
在上确界处得到[伴随比较](MorassCompanionCrossing.lean)，其严格初段与原像相同。
若较大种子已经访问原像中共尾多个较早标号，它也能访问原端点。
关键是[切片等式](MorassExactSlice.lean)，它让每次有限检验都能送到
[同一较早载体](MorassContinuousSample.lean)中完成。
这些结论针对原始标号。编号后的端点公理见 [Network.limits](MorassNumberedContinuity.lean)。

### 下层宽度与比较分解

[统一截点](MorassLabelBound.lean)使每个低于 κ 的高度 h 上的原始标号都有
严格小于 κ 的共同上界，顶层仍保留一个 club。
[序型](MorassTraceType.lean)只读严格初段，经过中间图计算得到相同的值。
由此[原始比较](MorassRawDescent.lean)的起点唯一，且能沿中间高度双向分解。
[对象句](MorassBoundedLabels.lean)给出 ZFL 和 L 相对化版本。

### 保留标号与行宽

[选择规则](MorassSelectedRows.lean)要求每个严格前驱都有共尾多个来自已选标号的访问。
在[闭点](MorassVisitClub.lean)把较早的访问经当前图分解，用[最小反例](MorassKeepLabels.lean)
证明每个顶层小极限标号都保留且仍有共尾多个访问。
按[原有次序编号](MorassRowNumbers.lean)后，[低行宽度小于 κ，顶行宽度为 κ⁺](MorassSelectedWidths.lean)。
[对象句](MorassNumberedRows.lean)同时给出这些行。

### 同一张表上的闭性与覆盖

[有限请求](MorassApproximation.lean)让[坍缩检验](MorassLimitTests.lean)和
[下层切片](MorassLimitSlices.lean)通过极限。由此[访问高度闭合](MorassLimitHit.lean)，
在给定上界下可取[最后一次访问](MorassLastHit.lean)。
将每个带编号的[比较映射](MorassTrack.lean)作为 θ × θ 的子集，
在模型内收成[一张表](MorassTrackTable.lean)。从[任意边读出初段](MorassReadTable.lean)，
得到[同图覆盖和完整顶行](MorassNumberedLine.lean)。

### 验收

可用 `lake build +MorassTrackPrefix` 编译单个模块，用 `lake build MorassExistence` 编译存在性证明。
[lakefile.toml](lakefile.toml) 按证明依赖把同一目录中的多个模块列为一个库的 `roots`，避免 Windows 上的 `LEAN_SRC_PATH` 过长。
模块名和 `import` 路径保持不变。构建 `:static` 或 `:shared` 时使用所在库的名称。
新增模块时，把名字同时加入 `defaultTargets` 和相应的 `roots`，并在下游导入。

本目录运行 `./verify.ps1`，或按[工作流](../.github/workflows/lean.yml)构建固定依赖后，运行 `./verify.ps1 -YesMetaPath <上游目录>`。脚本在本地生成 `verification.json`，请按提交核对实际检查记录。

[Audit.lean](Audit.lean) 检查 951 个公共接口及对象推导的类型，并遍历导入的所有本库声明及其传递公理依赖，只接受 propext、Classical.choice、Quot.sound。

## English

**Square, simplified morasses, diamond and condensation in L**

This project uses Lean 4.37.1 and [YesMetaZFC ba5910c9](https://github.com/lanxinge/YesMetaZFC/tree/ba5910c9cce6777ccaae59380297be259013e136). Suslin and CountableSupport share this pin.

### Simplified (κ,1)-morasses at every regular uncountable cardinal in L

[MorassExistence](MorassExistence.lean) proves the [universal sentence](MorassStatement.lean).
`Morass.statement_derives` works over ZF + V=L.
`Morass.statement_in_L_derives` proves its relativization to L over ZF.
A single [diagram](MorassDiagram.lean) satisfies P0–P5. Its top has width κ⁺
computed in the model. Every lower width and every family of maps between
two lower levels has size strictly less than κ.

A short route through the proof follows.

1. [Choose labels](MorassLabelSpace.lean) and [retain all top small limits](MorassKeepLabels.lean).
   [Number the rows](MorassSelectedWidths.lean) with bounded lower widths and the exact top width.
2. [One table](MorassTrackTable.lean) records all closed initial segments.
   [Simultaneous factorization](MorassTrackFactor.lean) copies the smaller hull once
   to obtain one intermediate map on the entire prefix.
3. Use the [last visit](MorassLastHit.lean) for bounded predecessors.
   [Limit ranks](MorassLimitRanks.lean) transfer the endpoint dichotomy to the
   [companion](MorassNumberedCompanion.lean) and [continuous](MorassNumberedContinuity.lean) cases.
4. `Network.system` supplies every hypothesis of the [simultaneous recursion](MorassAssembly.lean)
   inside the model. The other completion criteria below have their own inputs.
   The main theorem needs no preassigned path family or partial labelling.

Import `InfinitaryCombinatorics.Constructible` in the root project.
[`RegularInL.morass`](../InfinitaryCombinatorics/Constructible/MorassInL.lean)
supplies the L-successor and the full diagram. Use `simplified_code_iff` to recover
the same code. If the two successors agree, [counting the restricted maps](../InfinitaryCombinatorics/Constructible/MorassDimensions.lean)
gives the native `N.Simplified κ` and a [Kurepa tree](../CheckConstructible.lean).

### Square at every infinite cardinal

[SquareConstructible](SquareConstructible.lean) proves **ZF ⊢ (∀ infinite κ, □κ)ᴸ**. Both cardinals and the sequence are computed in L. This includes ω and singular cardinals. Each nonzero limit β < κ⁺ gets a club of order type at most κ with exact agreement at proper accumulation points. See `no_thread` in [SquareTransfer](SquareTransfer.lean).

| Entry in `Square` | Object derivation |
|---|---|
| `square_derives` | `Derives ZFL statement` |
| `square_in_L_derives` | `Derives ZF (inL statement)` |
| `ranked_in_L_derives` | Same conclusion with the upstream `Oc_card_square_d` order-type encoding |
| `weak_in_L_derives` | `Derives ZF (inL weakStatement)` with width at most κ |

`statement_iff` expands the internal quantifiers. The proof adapts [Friedman and Koepke, §3](https://www.math.uni-bonn.de/people/koepke/Preprints/An_elementary_approach_to_the_fine_structure_of_L.pdf), using a hierarchy adding values of names at each successor. See [the condensation argument](#completing-condensation) below.

#### Comparing the same graph in two universes

Let $h(α)$ be the least ordinal that does not inject into α. For an infinite cardinal κ it is $κ^+$. The ordinal version bounds the order types by α and uses length $h(α)$. For finite bounds the graph is empty.

| Object layer | Native comparison in the root project |
|---|---|
| [`ordinal_in_L_derives`](SquareOrdinal.lean) relativizes the general ordinal statement to L over ZF. | [`ordinal_in_L_iff`](../InfinitaryCombinatorics/Constructible/Inheritance.lean) works with arbitrary ordinals. `square_for_every_cardinal` takes a cardinal, including zero. |
| [`innerNext_iff`](SquareHeight.lean) uses bounded absoluteness to characterize $δ=h^L(α)$ by injections whose graphs lie in L. | `innerNext_iff_native` identifies this with `SuccessorInL` on native ordinals. |
| [`transfer_graph`](SquareGraph.lean) moves the original graph along a transitive membership embedding of ZF models. Taking the new power set and restricting to nonzero limit ordinals preserves every pair. | `ambient_iff_inner` identifies the ambient constructible system with the internal system of L. |
| [`outcome_derives`](SquareInheritance.lean) gives the constructible system and the two alternatives in ZF. If $δ<h(α)$ then δ and α have the same size and every injection from δ to α has a nonconstructible graph. If $δ=h(α)$ then `agreement_derives` gives the ambient square system. | `outcomeStatement_iff` and `agreement_iff_native` interpret the two closed sentences as native theorems. |

#### Why singular κ works

Fix θ = κ⁺ inside L. We need short clubs whose choices agree at every accumulation point.

**Find a critical position.** For a limit κ < β < θ fix a level, a cut s of its closure instructions and a finite set p of parameters. Call i < β fixed if the hull generated by all elements of i together with the parameters in p meets β in exactly i. Choose the first level and shortest cut at which some finite p has bounded fixed points. Such a position exists. At a level containing an injection from β to κ, the inverse-fiber instructions recover all of β from the injection and the ordinals below κ. This rules out every fixed point i ≥ κ. See [FineWitness](FineWitness.lean).

**Use earlier cuts.** Every proper cut still has unbounded fixed points. Along the selected cuts, take the first fixed point at or above a common threshold. The resulting sequence is increasing in the weak sense and continuous. A bound below β would give a forbidden fixed point at the critical cut by taking the supremum. Retain a suitable tail and send each value to its first index, obtaining a club of order type below β. The two exceptional cases imply cf(β) = ω, so ladders can fill any rows that coherence leaves unspecified. See [FineCases](FineCases.lean) and [FineRow](FineRow.lean).

**Repeat the choice at a limit point.** At the first index reaching an accumulation point d, collapse the corresponding hull. Condensation identifies a level and the projection preserves the order of instructions visible in the hull. The minimality arguments rule out any earlier critical position or smaller generator at d. Thus the chosen row at d is exactly the trace below d. See [FineTrace](FineTrace.lean) and [FineMinimality](FineMinimality.lean).

**Get a uniform bound.** If the preliminary row $B_β$ has order type $τ < β$ and increasing enumeration $e_β$, set $D_β = e_β[D_τ]$ using the already shortened row at τ. The enumeration below an accumulation point enumerates precisely the corresponding trace. This preserves coherence. At indices at most κ take the entire initial segment. Strict decrease of order types suffices for the recursion even when κ is singular. See [SquareCompression](SquareCompression.lean).

### Moving between the native and object statements

At the repository root, import [InfinitaryCombinatorics.Constructible](../InfinitaryCombinatorics/Constructible.lean). These theorems live in `InfinitaryCombinatorics.Constructible.Universe`.

| Entry | Meaning |
|---|---|
| [`jensenSquare_iff`](../InfinitaryCombinatorics/Constructible/SmallSquare.lean) | The original native `JensenSquare κ` is equivalent to the internal system evaluated at κ and the ambient κ⁺ in the full small graph universe. |
| [`statement_in_L_iff`](../InfinitaryCombinatorics/Constructible/InnerStatement.lean) | The relativized sentence holds there exactly when every infinite cardinal of L has a constructible short coherent sequence on its L-successor. Quantification over all ordinals includes L-cardinals collapsed in the ambient universe. |
| [`square_at_cardinal`](../InfinitaryCombinatorics/Constructible/InnerStatement.lean) | For each infinite mathlib cardinal κ the object derivation supplies θ ≤ κ⁺, θ = (κ⁺)ᴸ and a square sequence on θ. |
| [`jensenSquare_of_all`](../InfinitaryCombinatorics/Constructible/NativeStatement.lean) | V=L in the small graph universe gives native square. Agreement at the one successor suffices by `jensenSquare_of_successor`. |
| [`drop_of_not_square`](../InfinitaryCombinatorics/Constructible/Transfer.lean) | If square fails in the ambient universe then κ < θ < κ⁺. The proof gives an ambient bijection from θ to κ and shows that its graph is nonconstructible. |

The [consumer checks](../CheckConstructible.lean) include ω, ℵω, special trees, MAD families containing ladder systems, good scales and consequences of the tree property or a bad scale.

### Diamond

[Jensen](Jensen.lean) expresses diamond in the membership language. The model supplies ω, its Hartogs number κ, the power set of κ and a set function D on κ. For every internal subset x of κ and club c, some δ in c satisfies D(δ) = x ∩ δ. Clubs are strictly unbounded and closed at nonzero limit points. The semantic bridges are `diamond_sat` and `diamondSeq_sat`.

The construction captures two parameters, forms a Σ₁ hull, collapses it at δ, bounds the candidates by a countable J level, and uses a coded family of counterexamples to select one column. The model argument applies to arbitrary structures. Upstream completeness and relativization yield `Derives ZFL diamondSentence` and `Derives ZF diamondInL`. No external standardness of the model's natural numbers is required.

[CollapseLevels](CollapseLevels.lean) tracks injections into κ below its successor. [Thinning](Thinning.lean) and [System](System.lean) turn prepared rows into a short coherent system. The proof for arbitrary κ uses the hierarchy and canonical rows below. [Width](Width.lean) gives weak square from square and selects a sequence with narrow limit traces. The selected sequence need not be coherent. [Transitions](Transitions.lean) constructs ordinal maps between nested hull collapses. For the size of the incoming map families see [Counting maps](#counting-maps-in-a-simplified-morass).

### Two square encodings and cofinality ω

[SquareRank](SquareRank.lean) identifies an increasing map into κ with the canonical rank on a row having order type τ ≤ κ. A least image below its rank would already be the rank of a point with a smaller image. The bound can be any ordinal.

[SquareTransfer](SquareTransfer.lean) and [SquareStatement](SquareStatement.lean) identify `Width.square_m` with existence of a graph satisfying the upstream `Oc_card_square_d`. In the reverse direction we restrict to nonzero limit rows. The equivalence is derivable in ZF (`comparison_derives`) and relativizes to L (`comparison_in_L_derives`). Transitive embeddings transport the graph at its original ordinals. To use `no_thread`, check the cardinal successor again in the target model.

[SquareLadder](SquareLadder.lean) takes a strictly increasing sequence inside a countable cofinal set. Its inverse ranks the range. A proper accumulation point would give a nonzero limit ordinal below an internal natural number. In [SquareCompletion](SquareCompletion.lean), `complete_rows` retains prescribed rows and fills only gaps of countable cofinality. Every proper accumulation point of a prescribed row must be above κ and already have the prescribed trace. Limit rows at or below κ take the entire initial segment.

Starting from the empty graph gives `omega_derives` and `omega_in_L_derives`, proving ZFC ⊢ □ω and ZF ⊢ (□ω)ᴸ. The target for all infinite cardinals is `Square.statement`, with semantics in `statement_iff`.

### From regressive order types to □κ

The global square of [Friedman and Koepke, §3](https://www.math.uni-bonn.de/people/koepke/Preprints/An_elementary_approach_to_the_fine_structure_of_L.pdf) uses otp($B_β$) < β. The input `Preliminary_d` in [SquareTail](SquareTail.lean) requires this only at limit rows κ < β < θ. Gaps are permitted at cofinality ω. Each accumulation point a > κ of an upper row must already carry its exact trace.

1. [SquareReduction](SquareReduction.lean) removes points at or below κ, fills unspecified rows and selects a function.
2. [SquareRecursion](SquareRecursion.lean) sets $D_β$ = β for β ≤ κ. Otherwise $D_β$ is the preimage of $D_τ$ under the rank on $B_β$, where τ = otp($B_β$) < β. Only the recursion prefix is needed.
3. [SquarePullback](SquarePullback.lean) proves closedness, unboundedness and shortness. At an accumulation point a, [SquareTrace](SquareTrace.lean) identifies the rank of a with the order type of $B_a$. [SquareCompression](SquareCompression.lean) uses this identity to pull the coherence equation on $D_τ$ back to $D_β$.

`reduction_derives` proves the implication in ZFC and `reduction_in_L_derives` proves its relativization to L over ZF. Both take the preliminary rows as a hypothesis.

### Constructing preliminary rows from hulls

The `Fine` namespace treats the generic case of [Friedman and Koepke, §3](https://www.math.uni-bonn.de/people/koepke/Preprints/An_elementary_approach_to_the_fine_structure_of_L.pdf) in an arbitrary ZF model. Instructions carry a support, an output and a label. Both support and output are internally finite.

1. [FineClosure](FineClosure.lean) defines initial hulls. [FineUnion](FineUnion.lean) and [FineContinuity](FineContinuity.lean) prove continuity for directed unions and reached cuts.
2. At the first location where fixed points are bounded, take the least fixed point at or above b for each earlier cut. [FinePeak](FinePeak.lean) proves continuity and shows that the supremum is β when the cuts exhaust the schedule.
3. [FineSteering](FineSteering.lean) and [FineGuide](FineGuide.lean) select the unique finite parameters q and steering ordinal a internally. [FineFinal](FineFinal.lean) proves that the retained indices form a nonempty final segment.
4. In [FineRow](FineRow.lean), `Driver.regressive` gives a club and a strictly increasing map into a < β. At each accumulation point d, [FineAccumulation](FineAccumulation.lean) identifies the first corresponding index e < d and proves that all earlier reaches are strictly smaller.

The hypotheses on `Driver` include generation, first loss of unbounded fixed points and a nonzero steering ordinal. Coherence between rows needs condensation at the hull indexed by e.

### Coherence under collapse and countable cofinality

Finite parameter sets are copied pointwise in [FineCopies](FineCopies.lean). They need not belong to the hull. As [FineProjection](FineProjection.lean) shows, projection can identify distinct cuts, but strict inequality survives when the larger cut is reached by a subhull.

- [FineWindow](FineWindow.lean) recovers minimality within the collapsed level at an accumulation point d, for every internally finite parameter set. [FineParameter](FineParameter.lean) transfers minimality of the generating parameters.
- In [FineTrace](FineTrace.lean), `Window.coherent` proves agreement of the rows for a collapse that respects base closure and the instruction order. See [CondenseLevels](CondenseLevels.lean) for the actual collapse and [FineMinimality](FineMinimality.lean) for minimality.
- In [FineCases](FineCases.lean), `Critical.driver_or_omega` handles both exceptions. If every proper seed has bounded reach, iterate strict bounds. If a finite seed has full reach, read a cofinal set of cuts from a countable hull. Both arguments give cf(β) = ω in the original ZFC model.

### From condensation to square at any infinite cardinal

`CofinalLevels.square` in [FineWitness](FineWitness.lean) reduces the remaining construction to the requirements in [FineHierarchy](FineHierarchy.lean). A level containing 𝒫(θ × κ) contains the graphs of the injections supplied by the Hartogs property. Inverse witnesses bound the fixed points for every limit κ < β < θ.

[FineLocation](FineLocation.lean) minimizes first the level and then the instruction cut. [FineGeneration](FineGeneration.lean) obtains finite generators from minimality. [FineMinimality](FineMinimality.lean) rules out all earlier levels at an accumulation point. [FineAssembly](FineAssembly.lean) forms the row graph by separation inside the model and applies countable-cofinality completion and order-type compression.

The input `CofinalLevels` is proved below. Every given set must occur in a hierarchy with the specified closure, condensation and inverse witness properties.

### A cofinal ordered hierarchy in L

[MicroQuery](MicroQuery.lean) tests rudimentary membership only on the old level. [MicroSuccessor](MicroSuccessor.lean) then adds exactly one ordinal. [Least names](MicroNames.lean) determine the [successor order](MicroOrder.lean). [Internal recursion](MicroRecursion.lean) and [unions at limits](MicroContinuity.lean) give the initial segment theorem in [MicroHierarchy](MicroHierarchy.lean).

The uniform five-step bound in [MicroRud](MicroRud.lean) gives [closure under all 13 rudimentary operations](MicroClosed.lean) at limits above ω. [MicroModel](MicroModel.lean) and [MicroCofinality](MicroCofinality.lean) transfer the YesMetaZFC Jensen recursion certificate from the union class to the ground. Thus `layers_cofinal` supplies a level containing any specified set in every model of ZF with V=L. The following sections equip the levels with instructions and prove condensation.

The empty-cut fixed-point requirement applies at uncountable cofinality, as used in `Location_d.driver`. At ω a hull containing all natural numbers meets ω in the whole of ω.

### Ordered instructions and projection of cuts

The seven witness tests in [ScheduleTasks](ScheduleTasks.lean) handle pairs, unions, edges, fibers and disagreements between names. A last phase takes the coordinates of least names. [ScheduleBatch](ScheduleBatch.lean) batches the answers at each finite support. [ScheduleOrder](ScheduleOrder.lean) orders the batches by phase and then colexicographically by support. `Agenda_d.reads` in [ScheduleDecode](ScheduleDecode.lean) proves the inverse witness property.

[ScheduleMap](ScheduleMap.lean) through [ScheduleNormalize](ScheduleNormalize.lean) prove absoluteness in phase order. Given an ordered collapse as in `Chart`, [ScheduleProjection](ScheduleProjection.lean) proves that any cut under which the hull is closed projects to a cut (`Route.sync`). For the full schedule, `Chart.prepared` transfers closure on all subsets. [CondenseOrder](CondenseOrder.lean) proves this equivalence using `Route.full`.

### Base closure and the empty cut

[BaseStock](BaseStock.lean) realizes level markers, evaluation and decoding of least names by operations indexed by finite supports. In [BaseExtension](BaseExtension.lean), `floor_successor` characterizes closed sets at successors. A set crossing the old level is generated by names from its old trace, which is closed under the full schedule.

[BaseArchive](BaseArchive.lean) collects the ordered levels and their schedules inside the model. [BaseBottom](BaseBottom.lean) excludes a first loss of unboundedly many fixed points at the empty cut for a limit ordinal of uncountable cofinality. At successors use finitely many name coordinates, and at limits use an earlier level containing the parameters.

### Completing condensation

1. [Condensation](Condensation.lean) expresses the ordered collapse, reflection of ordinals and preservation of closure for all subsets by an internal predicate. Bounded hulls reduce to an earlier level.
2. [CondenseNames](CondenseNames.lean) applies the old collapse coordinatewise to names. Witnesses ensure a well-defined injection on values. [CondenseOrder](CondenseOrder.lean) transfers the order by least names. [CondenseSpan](CondenseSpan.lean) transfers closure by traces and spans. [CondenseSuccessor](CondenseSuccessor.lean) combines these at successors.
3. At limits [CondenseCover](CondenseCover.lean) finds a marked level covering any finite family in an unbounded hull. [CondenseSection](CondenseSection.lean) identifies each local collapse with the restriction of the global one by `mc_map_unique_l`. [CondenseHeight](CondenseHeight.lean) takes the ordinal part of the range as its height and proves equality with that level. [CondenseLocal](CondenseLocal.lean) transfers closure of arbitrary subsets in both directions by finite supports.
4. [CondenseLevels](CondenseLevels.lean) uses an internal least counterexample to prove `Layer_d.condenses`, constructs `Archive.hierarchy` and proves `cofinal_levels`. [SquareConstructible](SquareConstructible.lean) applies `CofinalLevels.square`, completeness and relativization to obtain the object derivations.

### Counting maps in a simplified morass

[MorassDiagram](MorassDiagram.lean) uses ordinal levels and graphs with the whole source level as domain. [MorassStatement](MorassStatement.lean) encodes P0–P5 as `Simplified_d`. The existence sentence `statement` takes the successor of κ inside the model.

[MorassCriterion](MorassCriterion.lean) proves that for uncountable regular κ the map bound P1 follows in ZFC from the remaining clauses for the **same diagram**. At successors each first leg has at most two extensions. At limits, group the maps by the downward closure of their images and fix a reference map in each nonempty group. In a common factorization with it, the middle index and the first leg determine the map, even for cofinal images. See [By_d.unique](MorassCuts.lean) and [Counting.limit](MorassCount.lean). The endpoints are `criterion_derives` and its relativization `criterion_in_L_derives` over ZF.

### Constructing a limit row from paths

[MorassLimitStep](MorassLimitStep.lean) proves `limitStep_derives` in ZF and its relativization `limitStep_in_L_derives`. Start with a diagram below a limit height, a nonempty downward closed well-ordered family P of paths, and [Room_d](MorassRoom.lean). This last condition concerns only earlier levels. Each path coordinate must continue along an old map whose entire range fits into a closed prefix at the later coordinate, possibly under a larger path. The new row has width equal to the order type of P.

1. [Guide.path](MorassGuide.lean) extends compatible cofinal data. [Path_d.prefix](MorassPrefixes.lean) constructs the unique compatible path below a given coordinate.
2. [Line.enumerate](MorassEnumeration.lean) reuses the internal ranking theorem from the square proof. [Numbered.read_map](MorassGates.lean) interprets an old map by path ranks.
3. [View_d.raise](MorassLift.lean) lets two maps share a later prefix. [Extension.build](MorassLimitRow.lean) verifies all row clauses.

The terminal family is read from a single position table in [MorassComparisonLine](MorassComparisonLine.lean).

### Widths and the terminal row

[MorassBounds](MorassBounds.lean) distinguishes paths already visible in a common prefix at a fixed row by one coordinate. If the height and earlier widths are below κ, a cofinal subfamily of size below κ suffices for [Line.advance](MorassCompletion.lean) to append a row of width below κ.

At height κ, [Numbered.terminal](MorassHeights.lean) bounds each proper initial segment by κ in cardinality. If the whole family does not inject into κ, its order type is exactly the model's κ⁺. [Line.complete](MorassCompletion.lean) uses this and `Room_d` to append the top, preserving all earlier rows and obtaining P0–P5. The object proofs `completion_derives` and `completion_in_L_derives` both take the lower diagram and path family as input.

### Completing the top from a large chain

[MorassLongChain](MorassLongChain.lean) takes a narrow diagram below κ and a chain of more than κ paths. The diagram must satisfy [Straighten_d](MorassBuffer.lean). Each edge must admit a map with no gaps above its image point. Comparability of paths uses a single map carrying both coordinates at each later row.

* [Stage.minimal](MorassDescent.lean) uses dependent choice in the model. An infinite descent would appear at a single old row, contradicting its ordinal order. Thus [Closure_d.line](MorassCanopy.lean) gives a well-ordered downward closure.
* For a source of width u, [Line.window](MorassWindows.lean) uses regularity to see u + 1 points above a given path simultaneously in one later row. [Window.bound](MorassBuffer.lean) shows that a straightened map cannot overshoot them. Its inverse would embed u + 1 into u in increasing order.
* This proves `Room_d` at the top. The endpoints `longChain_derives` and `longChain_in_L_derives` complete the same diagram. The main proof obtains the lower diagram and terminal coverage via the comparison table.

### Completing the top from cofinal prescriptions

[Chain_d.append_top](MorassBranching.lean) removes the `Straighten_d` hypothesis above. Fix a path p and a source row i. If at every later row the coordinates distinguished all paths above p already sharing a prefix with it there, κ sets of size below κ would cover the upper paths. The initial segment through p has size at most κ. This contradicts the size of the family.

Two such paths therefore still agree at some later row. Their [first disagreement](MorassDivergence.lean) occurs at a successor by P4. The two images straddle the old width. [Using the identity for the last step](MorassForkGap.lean) still hits the coordinate of p and bounds the whole range, proving `Room_d`.

[cofinalTop_derives](MorassCofinal.lean) and `cofinalTop_in_L_derives` allow only cofinally many compatible points per path. Distinct prescriptions must separate at a common row, with a single map carrying both points to the prescribed pair at cofinally many later rows. This criterion takes a narrow lower diagram and more than κ such prescriptions as inputs.

### Initial and successor rows and finite constructions

[Base.start](MorassStart.lean) obtains zero and one from the internal ω and builds the first row with width one. For any cut d below the old width u, [Base.split](MorassForkConstruction.lean) uses `ot_gap_reindex_l` from YesMetaZFC to move d to u. The image of u is the new width and remains below κ.

[Stage.successor](MorassSuccessorRow.lean) composes the old maps with both the identity and the jump, proving factorization in both directions, coverage and preservation of straightening when available. [Base.run](MorassFinite.lean) constructs diagrams through each internal n ∈ ω. If the relation R specifies any legal cuts for a row, one of them is chosen. Otherwise every legal cut is allowed. Existence for each finite length leaves the choice of a single infinite sequence open.

[MorassSuccessorStep](MorassSuccessorStep.lean) proves `successorStep` and `finiteRuns` over ZFC and their relativizations to L over ZF.

### A lower diagram of any height at most κ

[lowerDiagram_derives](MorassLowerDiagram.lean) constructs a single narrow diagram on all j < l for each regular uncountable κ, each ordinal l ≤ κ and any sets R and S. The proof is in ZFC and [lowerDiagram_in_L_derives](MorassLowerDiagram.lean) relativizes it to L in ZF. Taking l = κ gives all the lower rows at once.

* [Inclusions](MorassInclusions.lean) and [DirectLimit](MorassDirectLimit.lean) preserve the inclusion maps. At a limit take the union of the earlier widths. Old maps can be read at a common intermediate row, proving P4. Regularity keeps the new width below κ.
* [Recode](MorassRecode.lean) bounds all row codes using graphs in κ × κ. [Select](MorassSelect.lean) uses YesMetaZFC's `uniformize_formula_l` and the same `recursiveSequenceIn_exists` as the square proof.
* [Schedule](MorassSchedule.lean) excludes a least failure. R prescribes permissible successor cuts. S requests sets of maps at each row. All requests at one row must be honored together if some legal extension of the chosen prefix preserves the inclusions and cut policy and includes them all. Joint feasibility is not guaranteed for arbitrary S.
* The [native interface](../InfinitaryCombinatorics/Constructible/MorassLower.lean) translates lower diagrams in both directions at the same code. `native_of_prescriptions` applies the top theorem. The recursion alone does not guarantee a large path family.

### Extending marked paths simultaneously at a limit

[markedLimit_derives](MorassMarkedLimit.lean) applies to any limit h < κ, including limits of countable cofinality. Start with a narrow diagram and a nonempty well-ordered chain of fewer than κ marked paths. Two further hypotheses are used.

* [Stability](MorassTraceGap.lean) holds cofinally along each mark. Points missed below images of the strict prefix must be covered by projections of earlier marks. The [well-order proof](MorassGapOrder.lean) first chooses the least mark bounding a member of a test set, then minimizes visible coordinates at a stable row.
* [Jumps](MorassGapRoom.lean) require a higher mark above each mark that lands at the preceding width at cofinally many successor stages. This excludes a last mark and leaves room for maps below it.

The [new row](MorassTransport.lean) has width equal to the order type of the downward closure. At a given coordinate one map carries a path and all its visible predecessors to their respective ranks. ZF proves the extension theorem in L. The [comparison system](MorassExistence.lean) supplies the local conditions and terminal coverage.

### Constructing the top row from partial labellings

[localTop_derives](MorassLocalTop.lean) starts with a narrow lower diagram, more than κ labels and partial injections from lower rows to the labels. No order on the labels is required. Each label occurs cofinally often and each pair occurs together at least once. Each chart has an anchor. Whenever a later chart contains that anchor, a map in the lower diagram must carry all the labels of the first chart to their places in the later one.

1. [Comparison](MorassPatchComparison.lean) raises one joint occurrence of two anchors above both sources, then uses the anchor conditions to obtain a common refinement.
2. [Projection](MorassLabelTraces.lean) collects the occurrences of a label into a set. Factorization and uniqueness of predecessors give coherence.
3. [Comparison of labels](MorassPatchOrder.lean) orients each pair by the ordinal order in a common refinement. An [internal injection](MorassPatchFamily.lean) preserves the size bound needed for terminal extension.

When common refinements are available directly, use [patchTop_derives](MorassPatchTop.lean). Both derivations have versions relativized to L over ZF. This criterion uses a given partial labelling.

### Hulls and condensation at regular κ

[clubCharts_in_L_derives](MorassClubCharts.lean) proves the following in L over ZF. For every uncountable regular κ and set K, first choose an ordered level U containing both and an archive of its hierarchy. For every finite parameter set p in U containing κ, club many limit ordinals i < κ satisfy X ∩ κ = i for the hull X generated by i and p.

* The [size estimate](MorassRegularHull.lean) writes X as a directed union of hulls of finite seeds, reusing the countable bound and finite support compactness from the square proof.
* The [bound](MorassHullBound.lean) and [club argument](MorassHullClub.lean) use an internal ω-chain and regularity for unboundedness, and initial capture for closure.
* [Condensation](MorassHullCollapse.lean) yields an earlier level V in the same archive and a collapse j. Both X and V have size below κ. The map j fixes every ordinal below i and takes κ to i. The projected instructions generate V from i and the image of p.

See [MorassTrackFactor](MorassTrackFactor.lean) for simultaneous factorization.

### Simultaneous capture and comparison below κ⁺

[terminalSystem_in_L_derives](MorassTerminalSystem.lean) proves the following in L over ZF. Given any uncountable regular κ, put θ = κ⁺. Choose a single source level U, archive A and relation G. For each β < θ and i < κ, take the hull Xᵢ(β) generated by i and {κ,G,β}.

* [G](MorassInjectionTable.lean) records all injections of each β into κ. Inverse closure first retrieves an injection f, then recovers α from f(α). Thus for each α < β there is a y < κ with α ∈ Xᵢ(β) for every i > y.
* [Nesting](MorassTerminalHulls.lean) follows from inclusion of the generators. If i ≤ j and α ∈ Xⱼ(β), then Xᵢ(α) ⊆ Xⱼ(β).
* Each β has club many exact intersections. For two such intersections satisfying the inclusion conditions, the [comparison map](MorassHullMaps.lean) fixes ordinals below i, sends i to j and preserves both membership and the level order. Comparisons of three nested hulls compose.

These maps act on collapsed levels. [MorassTrack](MorassTrack.lean) reads the action on selected labels.

### Ordinal charts from simultaneous capture

[ordinalRows_in_L_derives](MorassOrdinalFamily.lean) proves over ZF that L has a family R of ordinal charts. Every β < κ⁺ is the last value of a chart at club many heights. Every α < β eventually occurs in every chart ending at β.

* The [inverse collapse](MorassOrdinalChart.lean) has domain the successor of the image of β, an ordinal below κ. Its range consists exactly of the ordinals in the hull at most β. The [positions](MorassOrdinalRows.lean) below the index i are fixed wherever present. For β ≥ κ the value at i is κ.
* [Factorization](MorassRowComparison.lean) gives the unique increasing map from an earlier chart into a later chart containing its endpoint, preserving all labels. The [collection argument](MorassRowSet.lean) bounds the charts by the power set of κ × κ⁺.
* [Two-point comparisons](MorassPairMaps.lean) allow reindexing heights and coordinates. For each endpoint retain the range of a corresponding original chart cofinally often. Separate rectangles for each point and the endpoint suffice by prefix uniqueness.

[ordinalExtension_in_L_derives](MorassOrdinalExtension.lean) first constructs R, then adds a top of width κ⁺ to any narrow diagram satisfying retention and the two-point comparisons. This criterion takes a single diagram satisfying both conditions as input. Bounding individual chart domains does not bound the entire row.

### Simultaneous images of a distinguished layer

[collapseBound_in_L_derives](MorassCollapseBound.lean) fixes μ < κ and a layer T in L. First choose one parameter G and a larger source U. For each μ ≤ i < κ admitting an injection into μ, a single set H of size below κ contains the images j(T) of all eligible collapses at i. One ordinal d < κ also bounds every inverse chart at that row with target θ ⊆ T and domain u < κ, in the sense that u ⊆ d. Both bounds precede the choice of finite parameters. T and G need only belong to the hull.

* The [two-input test](MorassInjectionTests.lean) inspects the restriction of any relation to κ × μ. The [protection lemma](MorassProtectedLayer.lean) decodes a failing pair in the hull and rules out injections from i to μ in j(T).
* [Fixing bounded graphs](MorassGraphCollapse.lean) gives a [small reference layer](MorassSmallReference.lean) containing such an injection. Comparability places every j(T) strictly below it.

The bound concerns the designated T. For the widths of entire rows see [MorassSelectedWidths](MorassSelectedWidths.lean).

### Bounding each row at every regular uncountable κ

[boundedCharts_in_L_derives](MorassBoundedCharts.lean) gives one Q satisfying `OrdinalFamily_d` with a common bound d < κ for the domains of all charts at each i < κ. It retains club occurrence of every endpoint, eventual capture of each predecessor and unique comparison maps.

[Selection](MorassChartSelection.lean) keeps complete graphs backed by collapses and discards a bounded initial segment. At a successor cardinal the protected layer controls the tail. At a limit cardinal [smaller regular cardinals](MorassRowCardinals.lean) bound the hulls directly. The main construction uses a uniform cutoff on all labels in a row.

### Common prefixes within a row

[prefixCharts_in_L_derives](MorassBoundedCharts.lean) establishes `Agree_d` for the very same family with bounded domains. Two charts at the same row that attain a common value agree on its position and on every earlier value. Their domains and endpoints can differ.

The [reverse table](MorassReverseTable.lean) lets the existing inverse lookup read forward values as well. Choosing one injection in the [intersection of two hulls](MorassCommonSlice.lean) gives identical traces below the common label. [Uniqueness of the collapse](MorassCommonPrefix.lean) identifies the positions and the prefixes. This applies to [all selected charts](MorassSelectedAgreement.lean).

### Initial factors at an arbitrary shared label

[factorCharts_in_L_derives](MorassBoundedCharts.lean) gives unique initial factors for the same bounded family with common prefixes. Let i ≤ j with charts F and H on those rows and F(x) = H(y). There is a unique increasing f on x + 1 for which H ∘ f agrees with F throughout that segment. It sends x to y. The common value can be internal to both charts.

[Trace monotonicity](MorassTraceMonotone.lean) locates the earlier values. [Initial factorization](MorassInitialComparison.lean) uses [factor_on](MorassRowComparison.lean) just as endpoint factorization does. [Factor agreement](MorassFactorPrefix.lean) requires a shared target label. The next section treats coincident target coordinates.

### Agreement at a coordinate across target charts

`canonicalCharts_in_L_derives` supplies `CoordinateAgreement_d` on the same family. Two factors between the same rows may have different domains and different target charts. If they hit the same coordinate, they have the same preimage there and agree at all earlier points. The two labels at that coordinate need not be equal.

Start with the failures of earlier candidates in `MorassRejection` and `MorassFirstInjection`. In `MorassInjectionImage` the least injection stays least under collapse. `MorassCanonicalRead` recovers the visible part of each prefix, `MorassFactorRead` passes the rule to factors, and `MorassCoordinateAgreement` recovers the preimages from the range. These maps act on initial segments.

### A system of closed segments on the same narrow rows

`segments_in_L_derives` supplies one set of marked coordinates and a retained family of whole terminal charts. Each row is downward closed and bounded below κ. Every nonfinal mark has cofinally many predecessors. Where predecessors are cofinal, they cover any prescribed smaller coordinate from arbitrarily high rows. This also holds at every point of the top row.

Read `MorassReadingProducts` and `MorassClosedSegment` for composition, restriction and cancellation through an intermediate predecessor. `MorassViableRows` takes the largest set satisfying the predecessor condition. `MorassMarkClub` uses the binary closure theorem from YesMetaZFC. `MorassRetainedEnds` inducts on terminal labels to show that each remains an endpoint on a club. Continue to `MorassSegmentCoverage`, `MorassFilteredCharts` and `MorassSegmentSystem` for coverage, retention and the object sentence. The comparison maps have a last input. The main construction uses simultaneous recursion to extend the comparisons to whole rows.

### Intermediate limits with a greatest mark

`MorassLastMark` proves the last-mark extension in ZFC and in L.
Straight arrows along the greatest path pull bounded intervals above it
back to a single old row (`MorassSlideOrder`). This extends the existing
well-order (`MorassSlideLine`). Regularity bounds the width, and cofinal
pauses give room (`MorassSlideRoom`). At a pause the path stays fixed
while the old width becomes a new point. The theorem assumes inclusions,
straightening and the stated mark conditions on the input diagram.

### Preservation of straightening

For a nonempty marked chain with cofinal stable jumps and pauses at a greatest mark,
`MorassStraightLimit` proves that a narrow limit row can preserve straightening
and inclusions. Pull back open intervals using stability below the next mark
and convexity of slides above the greatest mark. By `Stage.straight_includes`,
straightening already implies the existence of inclusion maps.
`MorassUnmarkedLimit` uses the union of the old rows when there are no marks.

### Reading the terminal row from one position table

`MorassSegmentTable` collects the closed comparisons between marks,
including those into the top. `MorassComparisonPaths` and
`MorassComparisonRays` use cancellation and realization at earlier
rows to determine unique paths and joint rectangles even across
inserted rows. `ThreadLine.bijection` is the internal bijection from
labels to paths. In ZFL, `comparisonTop_derives` constructs the comparison
table and obtains κ⁺ paths and the full top row given a simultaneous
realization below κ. The main construction takes its comparisons from
[MorassTrackTable](MorassTrackTable.lean).

### Simultaneous realization at cofinal nodes

`MorassCofinalRow` places the nodes with cofinal predecessors together
in one narrow limit row. Every such node has isolated predecessors
arbitrarily high. A gap test along a cofinal sequence of comparisons
suffices, even when extra rows were inserted. `MorassRankGaps` bounds
the new omissions by earlier marks. A single rank map and full-domain
arrows then satisfy `LiftsInto_d`. The inputs include realization below
the limit, split positions at isolated nodes and the local gap bounds.
This step covers the cofinal part of the row.

### Adding an isolated maximum

`MorassLastSource` reduces compatibility with all earlier rows to the
last predecessor. `MorassCutCases` chooses the cut at a first point,
a successor, or a comparison with a lower endpoint sharing its strict
prefix. With no predecessor any cut works. `MorassSplitRow` appends
two successor rows, fixes the older marks and lifts all comparisons
to the new maximum with gap bounds. A continuous limit predecessor
without a lower companion still needs a separate choice of cut.

### Common projections at a continuous comparison

Assume the strict prefix has cofinal image and at every intermediate
level some lower mark has not yet recurred. Using interval filling on
earlier rows, `MorassProjections` proves independence of the chosen
anchor. `MorassVirtualLimit` constructs a path carrying the prescribed
marks simultaneously, with pullbacks and synchronized pauses, in ZF.
The delays and earlier interval property remain explicit hypotheses.

### A cut and a new row for a continuous limit comparison

`MorassVirtualCut` uses the rank of the common path as a cut. Pullback
above the older marks supplies gap control up to that cut.
`MorassStallCut` and `MorassStallPad` pass interval filling to the next
row. `MorassContinuousRow` realizes all incoming comparisons at once on
an extension of the earlier narrow diagram. This row theorem uses the
explicit delay and earlier-row hypotheses.

### General row extension on one narrow diagram

`MorassClosedVisits` synchronizes pointwise visits with a common
bound. `MorassOrdinaryRow` derives the row cases from closed
predecessor levels, cofinality below the last point, joint coverage
and the two limit conditions. `MorassComparisonStep` extends the
diagram while lifting all incoming comparisons, including empty,
entirely cofinal and split rows. The local comparison table and
the earlier diagram are still inputs.

### From partial comparisons to a complete simplified morass

[MorassAssembly](MorassAssembly.lean) proves the conversion in ZFC and
its relativization to L over ZF. The input [ComparisonSystem_d](MorassRowRecord.lean)
specifies source rows, local comparisons and terminal coverage. At a
nonzero limit it requires cancellation, coherent prefixes and
`RowDemand_d`. The output is `Exists_d` in the same model, including
P0–P5. [Network.system](MorassExistence.lean) supplies this table in L.

* [Records](MorassRecordLifts.lean) recover full maps and gap bounds.
* The [limit step](MorassBlockLimit.lean) places all marks together.
  State i includes the physical rows through i + 2.
* The [diagonal union](MorassUnionHistory.lean) reads the internal
  history one row at a time. YesMetaZFC's `ZFC.transfinite_dependent_choice_l`
  chooses a history of length κ. At κ use the [terminal chain](MorassComparisonTop.lean).

### Initial segments in L and isolated last marks

[Restrict to nonzero limits](MorassLimitSources.lean) before taking the
largest viable marking. The [row length](MorassMarkLengths.lean) is the
ordinal of all marks on that row. [Assembly](MorassEndAssembly.lean)
uses coverage for every proper initial part and then the full recursion.

This criterion assumes [LastMarkRule_d](MorassEndRule.lean) at a last
mark whose predecessor levels are nonempty and bounded. It requires a
greatest source. For a limit source coordinate it also requires a lower
endpoint with the same prefix, or continuity with delayed visits.
The object theorem `endAssembly` retains this condition.

### Condensation and the greatest source

[The location theorem](MorassLocationClub.lean) uses the hierarchy
from the square proof. Let β be a limit above κ. Suppose the first
location losing unbounded fixed points is generated by κ and a
finite parameter. Choose the least such parameter. At club many
heights i the collapse gives the first location of the order type of
the β-trace and the least generator over i. β may have cofinality ω.

* [Earlier bounds](MorassReflectedBounds.lean) are requested before
  instructions with available support. [Minimality](MorassTraceLocation.lean)
  excludes lower carriers and earlier cuts on the same carrier.
* [Common stages](MorassBoundStage.lean) and [closure points](MorassReflectingClub.lean)
  give unboundedness. [Limit closure](MorassReflectingHull.lean)
  gives a [greatest source below a bound](MorassGreatestSource.lean).

This applies to a given generated location. The comparison tests below
ensure coherence across locations.

### A club at the successor cardinal

[Generated locations](MorassGeneratedLocations.lean) supplies the
generation hypothesis of the location theorem in L. A single archive
works at every ordinal between κ and its successor. At club many
such β there is an earlier carrier with injections of all proper
initial segments of β into κ. Hence there is a club of canonical
projections below κ for each of these β.

* [Full bounds](MorassFullBounds.lean) and [collapse](MorassFullCollapse.lean)
  put the table strictly before the first loss.
* [Generation](MorassTableGeneration.lean) uses the table to turn the
  trace on β into an initial segment. The loss threshold then forces
  the trace to exhaust β.

The inner clubs can vary with β. A comparison system also needs
coherence between the different locations.

### Endpoints of comparisons

[The endpoint dichotomy](MorassEndpointDichotomy.lean) allows arbitrary
limit heights ω < i < κ. Take a reflecting i-hull X at a first
location generated over κ.

* [The visible instructions](MorassActiveCut.lean) have no last element.
  Enlarge the seed to κ and keep the initial segment generated by these
  instructions. [All new parameters](MorassExpandedBounds.lean) admit
  bounds chosen in the original X.
* [Cofinality](MorassCutContinuity.lean) is equivalent to reaching the
  full schedule. In this case an intermediate fixed point automatically
  reflects the required bounds.
* For a bounded trace with the earlier carrier and injection table in X,
  [moving to the supremum](MorassCompanionLocation.lean) preserves the
  strict ordinal trace pointwise.

[MorassTraceType](MorassTraceType.lean) records how order types behave in intermediate charts.

### Local witnesses for endpoints

The [hereditary layer theorem](MorassHereditaryLayer.lean) identifies
the micro layer at any uncountable regular θ in L with Hθ.
[Closure points](MorassSmallClub.lean) give club many limit α above κ
and below θ = κ⁺ at which every ordinal below α injects into κ by a
graph in the α layer. Call these small layers.

[Elementarity on visible transitive sets](MorassLocalElementarity.lean)
uses YesMetaZFC's Tarski criterion and definability with parameters.
It transfers the [small layer test](MorassSmallLayer.lean) through
collapse in both directions. At a reflecting hull, the projected
endpoint is a limit of small layers precisely when small layers occur
cofinally in the original trace. In the discontinuous case this also
holds at its supremum, and [local endpoints](MorassLocalEndpoints.lean)
supply a companion with the same strict trace without a table of
injections. For label selection and intermediate visits see
[MorassKeepLabels](MorassKeepLabels.lean).

### First coverage over a fixed height

[FirstSpan](MorassSpanning.lean) minimizes the carrier and cut at which
κ together with finitely many parameters covers β. A generating first
loss is already the first covering location. The [supply theorem](MorassFirstSpan.lean)
in L gives these locations simultaneously for **every** κ < β < κ⁺
at uncountable regular κ. [Condensation](MorassSpanGeneration.lean)
gives a least generating parameter. At limits of small layers the
schedule is nonempty and has no last instruction.

For such β, [cofinality suffices for coverage](MorassCofinalSeed.lean)
when the hull contains κ and its elements. A proper cut therefore
has bounded trace. Its [collapse](MorassSmallBarrier.lean) lies below β,
giving a [lower test](MorassCutControl.lean) for all seeds at once.
The [continuous seed theorem](MorassContinuousSeed.lean) applies when
the comparison sees these tests and the intermediate seed is fixed
on the lower carriers. For the application to numbered rows
see [MorassNumberedContinuity](MorassNumberedContinuity.lean).

### Comparisons through a single collapse

[Two-way factorization](MorassSpanFactor.lean) in ZF and in its
relativization to L sends a first covering point to a first covering
point along a reflecting hull. For this **one** collapse, every
smaller seed and every carried subhull give equivalent comparison
tests before and after collapse.

[Uniqueness of collapse](MorassVisibleReduction.lean) and
[reflection of bounds](MorassCutReflection.lean) handle composition
and cancellation together. [Lower tests](MorassLowerTests.lean)
track recovery on smaller carriers as well. For existence see
[MorassCrossingSupply](MorassCrossingSupply.lean).

### A common chart for comparisons

The [common chart theorem](MorassCommonChart.lean) in ZF and its
relativization to L gives a single graph reading all earlier labels,
restricting comparisons to initial segments, and carrying comparisons
for every smaller seed in both directions. The [restriction](MorassWindowRestriction.lean)
uses the full lower instruction order. [Layer bounds](MorassLayerBounds.lean)
identify limits of small layers on both sides. The [initial segment lemma](MorassBranchSlice.lean)
retains all lower tests. The theorem starts from a comparison satisfying
these tests. The next section supplies enough comparisons at the top.

### Comparisons to the top row

The [supply theorem](MorassCrossingSupply.lean) in L builds one archive
for each uncountable regular κ. Its labels include a club in κ⁺. At
each limit of small layers, a club of source heights in κ gives
comparisons satisfying all the tests, with projected labels below κ.
Every earlier point is captured by all sufficiently late comparisons.

[First hits](MorassFirstHit.lean) give recovery and bound tests uniform
in the cut. Closure points of one internal function yield the
[simultaneous witnesses](MorassWitnessClub.lean). [Exact images](MorassWitnessImage.lean)
and [restrictions](MorassTopCrossing.lean) give actual comparisons.
The organization into narrow lower rows and the limit row laws are
further steps.

### Bounded images and continuous endpoints

The [endpoint theorem](MorassCrossingEndpoints.lean) in ZF and in its
relativization to L treats two cases. For a bounded image the
[reached cut](MorassCommonCut.lean) gives a [companion comparison](MorassCompanionCrossing.lean)
at the supremum with the same strict trace. If a larger seed
visits cofinally many earlier labels in the image, it visits the
endpoint itself. The [exact slice lemma](MorassExactSlice.lean)
allows each finite test to be performed on [one earlier carrier](MorassContinuousSample.lean).
These are laws on the raw labels. For the numbered versions see
[Network.limits](MorassNumberedContinuity.lean).

### Bounded rows and factorization

A [single cutoff](MorassLabelBound.lean) bounds the raw labels at each
height below κ strictly below κ and retains a club on top.
The [order type](MorassTraceType.lean) reads only the strict trace and
is unchanged when computed through an intermediate chart.
Consequently [raw descents](MorassRawDescent.lean) have unique sources
and factor in both directions. See the [sentence](MorassBoundedLabels.lean)
in ZFL and its relativization to L.

### Selection and exact row widths

[Select](MorassSelectedRows.lean) a label when every strict predecessor
has cofinally many visits from selected labels. At [closure points](MorassVisitClub.lean)
factor earlier visits through the current chart. An [internal least-counterexample argument](MorassKeepLabels.lean)
retains every small-limit top label with cofinally many visits.
[Numbering](MorassRowNumbers.lean) gives [widths below κ and top width κ⁺](MorassSelectedWidths.lean).
The [sentence](MorassNumberedRows.lean) provides all these rows simultaneously.

### Closed visits and coverage in the same table

[Finite requests](MorassApproximation.lean) pass the [collapse tests](MorassLimitTests.lean)
and [lower slices](MorassLimitSlices.lean) through limits. This proves
[closure of the visiting heights](MorassLimitHit.lean) and gives a
[last visit below a bound](MorassLastHit.lean). Each [numbered comparison](MorassTrack.lean)
is a subset of θ × θ. Collect them in [one internal table](MorassTrackTable.lean),
[read the prefix at any edge](MorassReadTable.lean), and obtain
[joint coverage and the full top line](MorassNumberedLine.lean).

### Verification

Use `lake build +MorassTrackPrefix` for a single module or `lake build MorassExistence` for the existence proof.
The [Lake configuration](lakefile.toml) groups modules by proof dependencies using multiple `roots` per library.
This keeps `LEAN_SRC_PATH` short on Windows. Module names and imports stay the same.
For `:static` or `:shared`, use the enclosing library name.
Register a new module in both `defaultTargets` and the relevant `roots`, and import it downstream.

Run `./verify.ps1` here, optionally passing `-YesMetaPath` after building the pinned dependencies as in [CI](../.github/workflows/lean.yml). The script writes `verification.json` for the local checkout. [Audit](Audit.lean) checks 951 named declarations and the types of the object derivations, then visits every imported project declaration. The only permitted axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`.
