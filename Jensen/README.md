# Jensen 凝聚、钻石、平方抽稀与序数转移

[中文](#中文) | [English](#english)

## 中文

独立项目固定 [YesMetaZFC 269c978](https://github.com/EgoFakeFantasy/YesMetaZFC/tree/269c978a279e123ff328a7a5b0c684a798335567) 和 Lean 4.33.1。主库与论文项目沿用 4.30.0。两个构建分开执行。

### 结果

[源文件](Jensen.lean) 中 `diamondSentence` 是纯隶属语言的闭句。量词要求存在模型内部的 ω、其 Hartogs 数 κ、P(κ) 和一个定义域为 κ 的集合函数 D。每个 D(δ) 都是 δ 的子集。对于任意 x ⊆ κ 和任意 club c ⊆ κ，存在 δ ∈ c 使 D(δ) = x ∩ δ。`ClubIn` 用严格无界和在非零极限点闭合表述。公式与语义对应由 `diamond_sat` 和 `diamondSeq_sat` 证明。

| 声明 | 结论 |
|---|---|
| `diamond_sequence` | 在满足 ZFC 且每个集合均可构造的模型中，对给定内部 ω、ω₁ 和幂集构造钻石序列 |
| `diamond_in_L` | 任意 ZF 结构的 Jensen 内模型满足上述闭句 |
| `diamond_derives` | `Derives ZFL diamondSentence`，其中 ZFL 为 ZF 加 V=L |
| `diamond_in_L_derives` | `Derives ZF diamondInL`，其中 `diamondInL` 由上游的 `l_rel_m` 对完整闭句相对化得到 |

两条推导使用原库 [ProjectCompleteness](https://github.com/EgoFakeFantasy/YesMetaZFC/blob/269c978a279e123ff328a7a5b0c684a798335567/YesMetaZFC/SetTheory/InnerModel/FiniteTruth/Foundation/ProjectCompleteness.lean) 将任意结构上的结论送回 Hilbert 推导核。模型证明对任意 universe 成立，调用完备性时实例化在 0。相对化使用 `l_rel_sat_l`，其中原子部分由传递性保证。没有引入外部标准自然数、真实良基性或可传递模型假设。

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

thinning_derives、assembly_derives 给出两条 ZF 闭句推导。thinning_in_L_derives、assembly_in_L_derives 给出相应的 ZF 下 L 相对化推导。后者的结论是 Prepared 蕴含短相干系统。仍缺规范初始行、可数共尾度处的补全及其与所有行的相容性。指定 S 上的条件推导尚不能给出 L 满足 □κ。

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

transition_derives 与 transition_in_L_derives 在 ZF 中分别证明转移图存在的闭句和 L 相对化。闭句量化两张坍塌同构和一个共有序数。三个壳的复合及凝聚应用在任意模型中验证。构造完整简化 morass 仍需要选择满足宽度、后继分裂、极限有向性和顶层覆盖的一整族壳与映射。

### 验收

本目录运行 `./verify.ps1`，或使用已构建的固定版本运行 `./verify.ps1 -YesMetaPath <上游目录>`。本次采用第二种方式。[记录](verification.json) 给出实际源码和核验报告。

[Audit.lean](Audit.lean) 检查 111 条定理，其中包括钻石、坍塌层、抽稀、系统组装、宽度、单列选择和转移图的十三条闭句推导。上游的八个固定公理闭合性计算在原依赖图中仍有原生计算常量。审计对每个精确命题另用 Eq.refl 构造独立证明并由内核核验，未改写上游证明项。新增未列明的依赖会中断验收。

## English

**Jensen condensation, diamond and thinning square sequences**

This project uses Lean 4.33.1 and [YesMetaZFC 269c978](https://github.com/EgoFakeFantasy/YesMetaZFC/tree/269c978a279e123ff328a7a5b0c684a798335567). It builds independently of the Lean 4.30.0 library.

[Jensen](Jensen.lean) expresses diamond in the membership language. The model supplies ω, its Hartogs number κ, the power set of κ and a set function D on κ. For every internal subset x of κ and club c, some δ in c satisfies D(δ) = x ∩ δ. Clubs are strictly unbounded and closed at nonzero limit points. The semantic bridges are `diamond_sat` and `diamondSeq_sat`.

The construction captures two parameters, forms a Σ₁ hull, collapses it at δ, bounds the candidates by a countable J level, and uses a coded family of counterexamples to select one column. The model argument applies to arbitrary structures. Upstream completeness and relativization yield `Derives ZFL diamondSentence` and `Derives ZF diamondInL`. No external standardness of the model's natural numbers is required.

[CollapseLevels](CollapseLevels.lean) tracks injections into κ below its successor. [Thinning](Thinning.lean) and [System](System.lean) turn prepared rows into a short coherent system. The canonical rows and countable-cofinality completion are still required to derive square in L. [Width](Width.lean) gives weak square from square and selects a sequence with narrow limit traces. The selected sequence need not be coherent. [Transitions](Transitions.lean) constructs ordinal maps between nested hull collapses. The full simplified morass remains a separate goal.

Run `./verify.ps1` here, optionally passing `-YesMetaPath` for the pinned build. [Audit](Audit.lean) covers 111 theorems and 13 closed derivations. Eight upstream closure computations have independent kernel checks using reflexivity. The [verification record](verification.json) identifies the checked files and dependencies.
