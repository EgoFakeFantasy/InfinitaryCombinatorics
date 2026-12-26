# Countable-support iterations · 可数支撑迭代

[CountableSupport.lean](CountableSupport.lean) works in an arbitrary model of ZFC with the [YesMetaZFC internal forcing API](https://github.com/lanxinge/YesMetaZFC/tree/ba5910c9cce6777ccaae59380297be259013e136/YesMetaZFC/Model/Forcing/Iteration).
The model may have nonstandard natural numbers. The iteration, cofinalities, names and countable covers all use its own sets.

[入口模块](CountableSupport.lean) 在任意 ZFC 模型中直接使用 YesMetaZFC 的内部力迫。允许模型具有非标准自然数。迭代、共尾数、名称及可数覆盖均在对应模型内部解释。

[Cichoń’s maximum · Cichoń 图的最大分离](CichonMaximum.lean) · [Forcing construction · 力迫构造](MaximumBuild.lean)

[𝔭 = 𝔱 in ZFC · 塔数与伪交数相等](TowerEquality.lean) · [Selection and fusion · 选择与融合](TowerFusion.lean)

## Classical iterations · 经典力迫迭代

Start with [ClassicalModels](ClassicalModels.lean). Each `derives_iteration` is a ZFC derivation in the membership language. It constructs the history through any internal ordinal γ, including the terminal order at γ. Each `long_extension` constructs a generic extension at the ground’s ω₂ over a countable CH ground. For Miller and Mathias see [LongModels](LongModels.lean) for the stronger value theorems.

从 [ClassicalModels](ClassicalModels.lean) 进入。每条 `derives_iteration` 都是成员关系语言中的 ZFC 推导，构造任意内部序数 γ 上的迭代历史及第 γ 阶的终端偏序。`long_extension` 在外部可数的 CH 地模型上构造长度为地模型 ω₂ 的泛型扩张。Miller 和 Mathias 的取值定理见 [LongModels](LongModels.lean)。

| Factors · 因子 | Support · 支撑 | Additional conclusion · 额外结论 |
| --- | --- | --- |
| Cohen (Add(ω,ω)), Hechler, EventuallyDifferent, AntiLocalization, Localization | finite 有限 | ccc at every stage, all old infinite cardinals preserved, ω₁ and regular ω₂ identified by one check map. 逐阶段 ccc，保持所有旧无限基数，同一检查映射识别 ω₁ 与正则的 ω₂。 |
| Random | finite 有限 | Positive binary trees, compatibility by intersection. 正测度二叉树，以交判断相容性。 |
| Laver | countable 可数 | Internal fusion and properness. Under CH at ω₂, 𝔟 = 𝔡 = 𝔠 = ℵ₂. 内部融合、proper 性及 CH 下的 ω₂ 迭代取值。 |
| Sacks, Silver | countable 可数 | Fusion, finite predense witnesses and properness at every stage. 融合、有限预稠密见证及逐阶段 proper 性。 |

[ClassicalIteration](ClassicalIteration.lean) and [ChainSentence](ChainSentence.lean) connect canonical names to object sentences. [TreeFactor](TreeFactor.lean) handles [Laver](LaverIteration.lean) and [binary trees](BinaryIterations.lean). [StemIteration](StemIteration.lean) and [SlotOrders](SlotOrders.lean) specify finite promises and width h(i) = i. [StemChain](StemChain.lean) proves compatibility for equal stems under closure by unions. [FiniteChain](FiniteChain.lean) applies the upstream finite support theorem. These constructions alone give no new exact values for cardinal characteristics.

[ClassicalIteration](ClassicalIteration.lean) 与 [ChainSentence](ChainSentence.lean) 把典范名称接到对象句子。[TreeFactor](TreeFactor.lean) 处理 [Laver](LaverIteration.lean) 和[二叉树](BinaryIterations.lean)。[StemIteration](StemIteration.lean) 与 [SlotOrders](SlotOrders.lean) 定义有限承诺及宽度 h(i) = i。[StemChain](StemChain.lean) 在承诺集可取并时证明相同初段的条件相容。[FiniteChain](FiniteChain.lean) 调用上游有限支撑保持定理。以上构造本身不包含新的基数不变量精确取值。

For localization use `Localization.derives_chain_iteration` and `Localization.preserving_extension`. [Room](LocalizationRoom.lean) bounds the union of promises at the common length. [Fill](LocalizationFill.lean) uses the image of this union under evaluation at each new coordinate. [Merge](LocalizationMerge.lean) restores the reserve at a longer stem. [Chain](LocalizationChain.lean) counts finite slaloms inside the ground.

定位力迫请用 `Localization.derives_chain_iteration` 和 `Localization.preserving_extension`。[容量估计](LocalizationRoom.lean) 控制两个承诺集之并的大小，[填槽](LocalizationFill.lean) 在每个新坐标取承诺函数的值域，[合并](LocalizationMerge.lean) 在更长初段恢复预留容量，[链条件](LocalizationChain.lean) 在地模型内部对有限 slalom 计数。

[RandomIteration](RandomIteration.lean) uses trees with a single positive finite k satisfying 2ⁿ ≤ k · |T ∩ 2ⁿ| for every internal n. Inclusion orders the codes, and two trees are compatible exactly when their intersection has such a bound. The construction does not transfer ccc from an external measure algebra.

[随机力迫](RandomIteration.lean) 取存在统一正有限数 k、对每个内部 n 满足 2ⁿ ≤ k · |T ∩ 2ⁿ| 的树。树按包含排序，交树满足同一形式的正下界恰好刻画相容性。此处尚未证明内部 ccc。

## Localization values · 定位力迫取值

For finite support and any length γ of uncountable ground cofinality, [`Localization.exact_values`](LocalizationValues.lean) gives **𝔟 = 𝔡 = cf(γ)** in the extension. At the ground ω₂, [`Values.derives_localizationBD`](LocalizationSentence.lean) proves in ZFC that every condition forces **𝔟 = 𝔡 = ℵ₂**, without CH. The separate model construction uses the available CH ground. No continuum upper bound is part of this sentence.

有限支撑迭代的长度 γ 在地模型中具有不可数共尾性时，[精确取值定理](LocalizationValues.lean) 给出扩张里的 **𝔟 = 𝔡 = cf(γ)**。取地模型的 ω₂，[对象层推导](LocalizationSentence.lean) 证明每个条件都力迫 **𝔟 = 𝔡 = ℵ₂**，无需 CH。另有模型构造使用现成的 CH 地模型。取值句不含连续统上界。

[Density](LocalizationDense.lean) → [generic slalom](LocalizationGeneric.lean) → [strict bounds on prefixes](LocalizationValues.lean) → [joint values](LocalizationSentence.lean). [DominatingRows](DominatingRows.lean) is shared with Mathias. [Reading](Reading.lean) needs countable domains and properness at the final order, so the same proof applies to finite support ccc iterations.

[稠密性](LocalizationDense.lean) → [泛型捕获](LocalizationGeneric.lean) → [初段上的严格支配](LocalizationValues.lean) → [联合取值](LocalizationSentence.lean)。[支配族估计](DominatingRows.lean) 与 Mathias 共用。[名称读取](Reading.lean) 只用到条件定义域可数及终端偏序 proper，因而适用于有限支撑 ccc 迭代。

## Hechler and ED · Hechler 与最终不同力迫

[NaturalFill](NaturalFill.lean) and [NaturalDense](NaturalDense.lean) allow one common choice of new digits strictly above all current promises. [NaturalGeneric](NaturalGeneric.lean) reads a function in the final model. [NaturalPrefix](NaturalPrefix.lean) uses the actual order of each forcing to prove its effect on prefix functions.

[填充自然数初段](NaturalFill.lean) 和 [稠密性](NaturalDense.lean) 共用高于现有承诺值的新数字。[泛型函数](NaturalGeneric.lean) 在最终模型中构造。[初段定理](NaturalPrefix.lean) 按照两种力迫各自的原序证明支配与最终不同性质。

* [Hechler](HechlerSentence.lean) gives **𝔟 = 𝔡 = cf(γ)** for finite support at lengths of uncountable ground cofinality, with cf computed in the extension. `Values.derives_hechlerBD` yields ℵ₂ at ω₂ without CH. 地模型共尾性不可数时，两个值都等于扩张中的 cf(γ)。在 ω₂ 处无需 CH 即可推出二者等于 ℵ₂。
* [ED](EventuallyDifferentValues.lean) supplies a single eventually different real for each family of size below the final cf(γ). [`Values.derives_edForced`](EventuallyDifferentSentence.lean) covers every family of size at most ℵ₁ at ω₂. 对小于扩张中 cf(γ) 的每个函数族，存在同一个实数最终避开每个成员。ω₂ 长度的对象层定理覆盖所有大小至多为 ℵ₁ 的族。

## Miller results · Miller 结果

| Theorem · 定理 | Scope and conclusion · 范围与结论 |
| --- | --- |
| [`Values.miller_preserves_splitting`](MillerArbitraryGround.lean) | Every internal length, no CH. Each ground ω-splitting family remains ω-splitting. 任意内部长度，无需 CH，保持每个地模型 ω-分裂族。 |
| [`Miller.omega_two_exact`](MillerOmegaTwoExact.lean) | CH ground, countable support, length ω₂. **𝔟 = 𝔰 = 𝔯 = ℵ₁ < 𝔡 = 𝔠 = ℵ₂**. 地模型满足 CH，迭代长度为地模型的 ω₂。两侧均有上下界。 |
| [`Values.derives_millerSplittingForced` and `Values.derives_millerValuesForced`](MillerDerivations.lean) | ZFC derives both forcing assertions in the membership language. 在成员关系语言中，ZFC 可推导上述两个力迫断言。 |
| [`Values.miller_values_consistent`](MillerSentence.lean) | A model of ZFC with the joint values. 构造满足联合取值句的 ZFC 模型并得到一致性。 |

## Using the theorems · 使用方法

* [NamedStep](NamedStep.lean) takes a formula for the names of a factor's carrier, order and top. Prove existence, uniqueness of the three codes, and the forced preorder, top and properness assertions. The theorem `rules` constructs the two rule proofs required by YesMetaZFC. It uses `row_system_successor_l` for the actual two-step order.
* [NamedStep](NamedStep.lean) 接收定义因子条件集、序和顶元名称的公式。调用者证明三个名称编码存在唯一，并证明前阶段强制它们满足前序、顶元和 proper 性。定理 `rules` 调用 `row_system_successor_l` 构造实际两步偏序，给出上游需要的两项规则证明。
* `iterate` invokes `row_iteration_proper_exists_l` at length γ+1, so the system includes the forcing at γ. For cf(γ) > ω, `read_reals` applies to every generic at γ. Only `extension`, which also constructs a generic, requests an external enumeration of the ground.
* `iterate` 使用上游 `row_iteration_proper_exists_l`，取长度 γ+1 以包含第 γ 阶段。若 cf(γ) > ω，`read_reals` 适用于第 γ 阶段任意泛型。只有实际构造泛型的 `extension` 需要地模型的外部枚举。

## Miller and Mathias · Miller 与 Mathias

[Miller.iteration](Miller.lean) and [Mathias.iteration](Mathias.lean) construct the actual internal countable-support iterations through any ordinal γ of a ZFC ground. Their hypotheses are only ZFC, the internal ω and the ordinal. Both call `row_iteration_l` with the generated successor formula. The construction includes stage γ even when γ is zero or a limit of countable cofinality.

[Miller.iteration](Miller.lean) 和 [Mathias.iteration](Mathias.lean) 在任意 ZFC 地模型中构造到内部序数 γ 为止的可数支撑迭代。输入只有 ZFC、内部 ω 和序数条件。两个定理都把生成的后继公式传给 `row_iteration_l`。阶段 γ 本身也在系统中，包括零和可数共尾的极限。

* Miller conditions are nonempty prefix trees on all internal finite sequences of naturals. Each node extends to one with unboundedly many immediate successors. Stronger trees are smaller. Miller 条件是内部自然数有限序列上的非空前缀树，每个节点都能延长到直接后继无界的节点，子树更强。
* Classical Mathias conditions have an internally finite stem and an arbitrary unbounded reservoir above the stem. Strengthening grows the stem from the old reservoir and shrinks the reservoir. 经典 Mathias 条件为内部有限初段和位于其后的任意无界余集，加强条件从旧余集添加初段元素并缩小余集。

[MathiasProper](MathiasProper.lean) proves internal properness of classical Mathias forcing. [LabelledClub](LabelledClub.lean) adapts the binary witness argument from [YesMetaZFC](https://github.com/lanxinge/YesMetaZFC/blob/cce4b9748698ad67a1250d1e823a7f2bcf89574d/YesMetaZFC/SetTheory/BinaryWitnessClub.lean) to countably many labels. [MathiasSteps](MathiasSteps.lean) schedules all finite stems against all dense sets in the countable model. A diagonal reservoir almost contained in each chosen reservoir produces a master condition with the original stem. No selective ultrafilter is assumed.

[MathiasProper](MathiasProper.lean) 证明经典 Mathias 力迫的内部 proper 性。[LabelledClub](LabelledClub.lean) 将上游二元见证闭包推广到内部可数的标签族。[MathiasSteps](MathiasSteps.lean) 将每个有限初段与可数模型中的每个稠密集配对。取对角余集使其几乎包含于每步余集，再配上原初段得到主条件。无需假设选择性超滤子。

`Mathias.proper_iteration` gives properness of every row. Apply `Definable.Presentation.iteration` with `Mathias.presentation` for real reading at uncountable cofinality.
`Mathias.proper_iteration` 给出各阶段 proper 性。把 `Mathias.presentation` 传给 `Definable.Presentation.iteration` 可在不可数共尾的极限读取实数。同一接口适用于 `Miller.presentation`。

[MillerProper](MillerProper.lean) proves internal properness for the full Miller order. The [cone](MillerCone.lean) above a node supplies the input for a dense extension in the countable model. The [front construction](MillerFront.lean) chooses a labelled split for every immediate successor. [Indexed choice](MillerRun.lean) builds the sequence of fronts inside the ground. [Fusion](MillerFusion.lean) takes their downward closure and proves that every stronger tree reaches each successive front. Internal induction then proves predensity at all levels. Use `Miller.proper_iteration` at arbitrary lengths or `Miller.presentation` for reading.

[MillerProper](MillerProper.lean) 证明完整 Miller 偏序在内部模型中的 proper 性。先用[锥限制](MillerCone.lean)在可数模型中选出稠密加强，再为每个直接后继选择带有条件标记的[下一层分裂节点](MillerFront.lean)。[内部依赖选择](MillerRun.lean)给出整条序列。[融合](MillerFusion.lean)取各层节点的向下闭包，证明任意加强树都能从一层进入下一层。最后用内部归纳得到每层的预稠密性。`Miller.proper_iteration` 适用于任意内部长度。

## Definable factors · 可定义因子

For a parameter-free poset, import [Presentation](Presentation.lean). Supply one formula with bound variables 0, 1 and 2 for the top, carrier and order respectively. Prove `Definable.Presentation` in arbitrary ZFC models. This requires existence and uniqueness of the triple, a preorder with the stated top, and internal properness. The theorem `Presentation.iteration` gives the iteration and the reading theorem. Use `Definable.model` with `h.projections` for an externally countable ground.

无参数偏序可导入 [Presentation](Presentation.lean)。在同一公式中，变量 0、1、2 分别表示顶元、条件集和序。对任意 ZFC 模型证明三元组存在唯一、前序、指定顶元和内部 proper 性，即得到 `Definable.Presentation`。此时 `Presentation.iteration` 直接给出迭代和实数读取定理。地模型外部可数时，可把 `h.projections` 传给 `Definable.model` 构造扩张。

[CanonicalNames](CanonicalNames.lean) applies the upstream unique maximum principle three times to the projections of this formula. [DefinableFactor](DefinableFactor.lean) transfers its ZFC consequences to each preceding forcing. Thus the poset is defined afresh in each extension. [DefinableCohen](DefinableCohen.lean) tests this path with ω Cohen rows, starting from the ordinary poset definition.

[CanonicalNames](CanonicalNames.lean) 对该公式的投影三次应用上游唯一最大值原理。[DefinableFactor](DefinableFactor.lean) 把 ZFC 下的语义结论转为各前段的力迫断言。每个扩张都重新解释偏序定义。[DefinableCohen](DefinableCohen.lean) 从普通偏序定义出发，以 ω 行 Cohen 力迫验证这条路径。

## Reading a real · 实数读取

For each real X in the final extension, there is a strict prefix and a name over it whose value in the final quotient is exactly X. The name and cut may depend on the generic. The argument requires neither CH nor regularity of γ.

对终扩张中的每个实数 X，存在严格早于 γ 的阶段和该阶段的名称，使它在终扩张名称商中的值恰为 X。阶段和名称都允许依赖泛型。证明无须 CH 或 γ 的正则性。

1. [RealTrace](RealTrace.lean) forms the ground decision relation. Internal choice in the extension selects one positive condition per member of X. 在地模型中组成决定关系，在扩张内为 X 的每个成员选取一个肯定其隶属的泛型条件。
2. [SupportBound](SupportBound.lean) uses `row_countable_coords_l` to bound the union of supports of an old countable cover. The inclusion is a regular embedding and the restricted filter is generic. 对旧可数覆盖使用上游的可数支撑并定理，得到共同的严格界。阶段包含是正则嵌入，泛型限制仍为泛型。
3. [Reading](Reading.lean) obtains the cover from `row_iteration_preserves_l`. It constructs a prefix name from the old decision relation, then proves equality by the atomic truth lemma in both directions. 由上游保持定理取得旧可数覆盖，在前段构造名称，用原子真值定理双向证明其解释准确。

[CohenCheck](CohenCheck.lean) exercises the direct route with the upstream Cohen names. [CohenCheck](CohenCheck.lean) 用上游 Cohen 名称验证直接接入路径。

## Intermediate models · 中间模型

[Intermediate](Intermediate.lean) uses YesMetaZFC's `stage_extension_l` for the identity graph of a row inclusion. For any linked rows and final generic, `prefix_model` embeds the earlier ZFC extension into the later one with transitive image. The map is uniquely determined by its action on names. For nested prefixes, `PrefixMap.factor` produces a commuting injection between their extensions. These facts require no properness.

[Intermediate](Intermediate.lean) 将阶段包含的恒等图传给上游 `stage_extension_l`。给定相连的两阶段及后一阶段的泛型，`prefix_model` 将前段 ZFC 扩张嵌入后段，像是传递的。名称解释唯一确定该映射。对嵌套的两个前段，`PrefixMap.factor` 构造二者扩张间的单射，证明直接嵌入与经中间阶段嵌入相同。这些结论不要求 proper 性。

With the reading theorem above, `Reads.union_of_prefixes` identifies the final reals with the union of the images of the strict prefixes' reals. Here a real is a subset of the model's own ω. The equality concerns membership in the images of the embeddings between models.

结合上面的读取定理，`Reads.union_of_prefixes` 证明终扩张的实数恰好是所有严格前段扩张的实数之像的并。实数指相应模型内部 ω 的子集，各前段通过上述嵌入在终扩张中比较。

## Small families · 小实数族

[FamilyReading](FamilyReading.lean) proves `read_families` for any countable ground set W. Taking W = ω covers sets of naturals and W = ω × ω covers function graphs. At an ordinal γ of uncountable **ground** cofinality, any internal family of subsets of W of size below the **final** cofinality of γ has all its members in one strict prefix extension. The family as a set can still be new.

[RealTables](RealTables.lean) proves an internal test for membership in a prefix. A ground table on W × P paired with the restricted generic recovers exactly the subsets represented by prefix names. The final model chooses one stage per member using this test and bounds the range by cofinality. No chain condition enters this argument.

[FamilyReading](FamilyReading.lean) 的 `read_families` 适用于任意地模型可数集 W，包括自然数集和自然数对集。设 γ 在**地模型**中的共尾数不可数。若终扩张中一个 W 的子集族的大小小于 γ 在**终扩张**中的共尾数，则存在一个严格前段，其扩张包含该族的每个成员。整个族本身仍可能是新的。

[RealTables](RealTables.lean) 给出前段归属的内部判据。地模型中 W × P 上的表与受限泛型配合，恰好读出前段名称表示的子集。终模型据此为每个成员选取一个阶段，再由共尾数给出共同上界。此论证无需链条件。

## Verification · 验证

Run `bash verify.sh` here. Set `YESMETA_ROOT` to an existing checkout at the pinned revision to reuse its compiled modules. CI shares the checkout and cache with the Suslin project. [Audit](Audit.lean) checks the transitive axiom dependencies of local declarations.

在本目录执行 `bash verify.sh`。可将 `YESMETA_ROOT` 指向固定版本的已有检出目录，复用编译产物。CI 与 Suslin 子项目共用上游及缓存。[公理审计](Audit.lean) 检查本地声明的传递公理依赖。

## Successor generics / 后继阶段泛型

[SuccessorGeneric](SuccessorGeneric.lean) pulls a row generic back through the two-step coding bijection, identifies its first projection with the prefix filter, and uses YesMetaZFC's `two_step_second_l`. A name for the second coordinates and separation in the successor extension realize the filter as a set.

[FactorAt](FactorAt.lean) proves `factor_at` for any definable ordered factor. Given rows α, α+1 and γ ≥ α+1, the prefix at α evaluates the defining formula, and the final model contains a filter on the image poset generic over that prefix. The dense sets are those of the prefix.

[SuccessorGeneric](SuccessorGeneric.lean) 沿两步编码双射拉回行泛型，将第一投影识别为前段滤子，再调用 YesMetaZFC 的 `two_step_second_l`。通过第二坐标名称和后继扩张中的分离得到实际的滤子集合。

[FactorAt](FactorAt.lean) 的 `factor_at` 适用于任意可定义的有序因子。给定 α、α+1 和 γ ≥ α+1 三行，因子定义在 α 前段模型中解释，终模型中有其像偏序上的滤子，满足相对于该前段的泛型性。稠密集取自前段。

## Splitting in the Mathias iteration / Mathias 迭代的分裂数

[MathiasReal](MathiasReal.lean) forms the union of the generic stems in the final model. It is unbounded in internal ω and almost contained in every generic reservoir. [MathiasSplitting](MathiasSplitting.lean) proves `splitting_lower`. If γ has uncountable ground cofinality, then 𝔰 ≥ cf(γ) in the extension, where the cofinality on the right is computed in the extension.

[MathiasReal](MathiasReal.lean) 在终模型中构造泛型初段之并，证明它在内部 ω 中无界且几乎包含于每个泛型余集。[MathiasSplitting](MathiasSplitting.lean) 的 `splitting_lower` 证明，若 γ 在地模型中的共尾数不可数，则终模型满足 𝔰 ≥ cf(γ)，右侧共尾数在终模型中计算。

## Bounding and domination / 无界数与支配数

[MathiasValues](MathiasValues.lean) proves `Mathias.exact_values` for any internal length γ of uncountable ground cofinality. For ν the cofinality of γ in the extension, 𝔟 = 𝔡 = ν. [MathiasSparse](MathiasSparse.lean) obtains a strict eventual bound on all prefix functions using two points of the generic real. [CofinalBounds](CofinalBounds.lean) uses internal uniformization on a cofinal sequence and proves minimality for the usual non-strict eventual order.

[MathiasValues](MathiasValues.lean) 的 `Mathias.exact_values` 适用于在地模型中共尾数不可数的任意内部长度 γ。设 ν 是 γ 在扩张中的共尾数，则 𝔟 = 𝔡 = ν。[MathiasSparse](MathiasSparse.lean) 用泛型实数中两个点构造前段所有函数的最终严格上界。[CofinalBounds](CofinalBounds.lean) 沿共尾序列在模型内做一致化，证明通常的非严格最终支配关系下的最小性。

## Simultaneous values / 同时取值

[SplittingUpper](SplittingUpper.lean) turns a strictly dominating family into a splitting family of at most the same size by spacing intervals. [MathiasExact](MathiasExact.lean) combines both bounds to obtain 𝔟 = 𝔡 = 𝔰 = cf(γ) in the same extension.

[SplittingUpper](SplittingUpper.lean) 以间隔区间将严格支配族转成大小不超过原族的分裂族。[MathiasExact](MathiasExact.lean) 合并上下界，在同一扩张中得到 𝔟 = 𝔡 = 𝔰 = cf(γ)。

## Miller lower bound / Miller 下界

[MillerBranch](MillerBranch.lean) constructs the branch in the later extension. Internal induction reaches every level. Cones decide each coordinate, and a splitting extension forces a value above any given old function beyond any old threshold. [MillerLower](MillerLower.lean) applies this simultaneously to a family in a common prefix, giving 𝔡 ≥ cf(γ) in the extension for lengths of uncountable ground cofinality.

[MillerBranch](MillerBranch.lean) 在较晚的扩张中构造泛型分支，通过内部归纳到达每层，再用锥限制决定坐标。对每个旧函数和每个阈值，可在更高的分裂节点取超过函数值的后继。[MillerLower](MillerLower.lean) 将其用于同一前段中的整族函数，得到在地模型中共尾数不可数的长度下，扩张满足 𝔡 ≥ cf(γ)。

## Continuum criterion / 连续统判据

[PrefixContinuum](PrefixContinuum.lean) uses the definable layer relation to count the union of the actual prefix power sets inside the final model. For ν = cf(γ) there, assuming ω and γ have size at most ν there, `Miller.continuum_criterion` proves 𝔡 = 𝔠 = ν iff each prefix power set of ω has final size ≤ ν. `Mathias.continuum_criterion` does the same for 𝔟 = 𝔡 = 𝔰 = 𝔠 = ν. The ω₂ calculation below derives preservation from the prefix density estimate.

[PrefixContinuum](PrefixContinuum.lean) 用可定义的前段归属关系在终模型中计算各前段幂集之并。令 ν 为终模型中的 cf(γ)，假设其中 ω 和 γ 的大小都不超过 ν。则 Miller 迭代的 𝔡 = 𝔠 = ν 等价于每个前段的 ω 幂集在终模型中大小都 ≤ ν。Mathias 迭代的 𝔟 = 𝔡 = 𝔰 = 𝔠 = ν 也有同一判据。下文的 ω₂ 计算从前段稠密度估计推出保持性。

## Proper forcing and density / Proper 力迫与稠密度

[DenseCodes](DenseCodes.lean) proves that a proper order of density at most the ground continuum has at most that many reals in the extension, measured against the image of that ordinal. Use a countable old cover of positive witnesses from the dense set, then pair each condition with its real of decisions. [DensePrefixes](DensePrefixes.lean) applies this to all earlier rows. Both `values_of_density` theorems retain the ground prefix density hypothesis and the final bounds on the length and old continuum by the final cofinality.

[DenseCodes](DenseCodes.lean) 证明，若 proper 偏序的稠密度不超过地模型连续统，则扩张中的实数集可嵌入该旧序数的像。先对稠密集中的正向见证取地模型可数覆盖，再将条件与它决定的正向信息配对编码。[DensePrefixes](DensePrefixes.lean) 把该结论用于全部前段。两条 `values_of_density` 都保留地模型中的前段稠密度假设，并要求终模型中迭代长度和旧连续统的大小都不超过终共尾数。

## The two successor cardinals / 两个后继基数

[ReflectRow](ReflectRow.lean) combines YesMetaZFC’s stationary-set theorem `oc_cof_gt_omega_stationary_l` with its club of closure points. [PrefixChain](PrefixChain.lean) shows that every antichain is contained in a strict prefix when earlier rows have density ≤ κ for an uncountable regular κ below the regular iteration length. [HartogsPreservation](HartogsPreservation.lean) uses the upstream chain-condition injection bound and proper preservation. Under CH and density ≤ ℵ₁ for every strict prefix, [OmegaTwo](OmegaTwo.lean) proves preservation of ω₁, ω₂ and regularity of ω₂, then 𝔡 = 𝔠 = ℵ₂ for Miller and 𝔟 = 𝔡 = 𝔰 = 𝔠 = ℵ₂ for Mathias. This intermediate theorem takes prefix density as input. [Density](Density.lean) discharges it below.

[ReflectRow](ReflectRow.lean) 复用上游的驻集定理和函数闭点 club。[PrefixChain](PrefixChain.lean) 证明，若严格前段的稠密度都不超过某个小于正则迭代长度的不可数正则基数 κ，则每个反链都包含在某个严格前段中。[HartogsPreservation](HartogsPreservation.lean) 复用链条件的单射界与 proper 保持定理。[OmegaTwo](OmegaTwo.lean) 在 CH 及每个严格前段稠密度 ≤ ℵ₁ 的假设下证明 ω₁、ω₂ 及 ω₂ 正则性保持，从而得到 Miller 的 𝔡 = 𝔠 = ℵ₂ 和 Mathias 的 𝔟 = 𝔡 = 𝔰 = 𝔠 = ℵ₂。此处的前段稠密度输入由下文的 [Density](Density.lean) 消去。

## Separativity and size of iterands / 因子的可分离性与大小

[Separative](Separative.lean) proves separativity in the original orders and bounds the sizes of the two factors by any infinite cardinal bounding the continuum in the factor model. The proofs use cones through specified nodes and extensions by specified reservoir points.

[Separative](Separative.lean) 在两个因子的原偏序上证明可分离性。若因子所在模型中的无穷基数 κ 不小于该模型的连续统，两种偏序的大小也都不超过 κ。证明使用指定节点的锥和加入指定余集点的初段延长。

## Separativity of the iteration / 迭代的可分离性

[TwoSeparative](TwoSeparative.lean) projects common refinements to the first generic and uses the actual second-stage order. [RowSeparative](RowSeparative.lean) proves separativity by internal ordinal induction for both iterations over externally countable ZFC models. External enumeration enters the all-generics test at successors. No external well-foundedness is assumed.

[TwoSeparative](TwoSeparative.lean) 将共同加强投影到第一步泛型，并在第二步原偏序中比较。[RowSeparative](RowSeparative.lean) 在外部可数的 ZFC 地模型上用内部序数归纳证明两种迭代的可分离性。外部枚举用于后继步的全泛型判据，未假设外部良基性。

## Density at limits / 极限步的稠密度

[LimitBasis](LimitBasis.lean) proves the density bound at zero and at every limit of size at most the ground continuum κ, given properness, countable supports and separative earlier rows of density ≤ κ. [BasisUnion](BasisUnion.lean) handles bounded supports. Otherwise [TraceMaster](TraceMaster.lean) takes one master condition for a countable cofinal set of cuts. Each trace records countably many tagged witnesses below the original projections. Separativity shows that **any** condition realizing their predensity refines the original condition. [SmallBasis](SmallBasis.lean) counts these traces and chooses representatives.

[LimitBasis](LimitBasis.lean) 在零和大小不超过地模型连续统 κ 的极限步证明稠密度上界，使用 proper 性、可数支撑及先前各行的可分离性和稠密度上界 κ。[BasisUnion](BasisUnion.lean) 处理支撑有界情形。否则 [TraceMaster](TraceMaster.lean) 为可数共尾集选取同一个主条件。每份记录包含可数个带阶段标记的见证，分别加强原条件的投影。由可分离性，满足这些预稠密要求的任意条件均加强原条件。[SmallBasis](SmallBasis.lean) 计数并选取代表。

## Exact values at ω₂ under CH / CH 下的 ω₂ 精确取值

[LongIterations](LongIterations.lean) proves `Miller.omega_two` and `Mathias.omega_two` in every corresponding generic extension over a CH ground. Both preserve ω₁ and ω₂ and prove regularity of ω₂. Miller gives 𝔡 = 𝔠 = ℵ₂ and Mathias gives 𝔟 = 𝔡 = 𝔰 = 𝔠 = ℵ₂. [SuccessorBasis](SuccessorBasis.lean) uses one injection name for the factor and [TwoBasis](TwoBasis.lean) chooses representatives by a dense first component and the forced index. [DensityInduction](DensityInduction.lean) combines this with the limit argument. [Density](Density.lean) reflects the ground formulas using YesMetaZFC, removing the external enumeration.

[LongIterations](LongIterations.lean) 中的 `Miller.omega_two` 和 `Mathias.omega_two` 对任意相应的泛型扩张成立，地模型假设为 CH。二者均保持 ω₁ 和 ω₂ 并证明 ω₂ 正则。Miller 给出 𝔡 = 𝔠 = ℵ₂，Mathias 给出 𝔟 = 𝔡 = 𝔰 = 𝔠 = ℵ₂。[SuccessorBasis](SuccessorBasis.lean) 取因子的单射名称，[TwoBasis](TwoBasis.lean) 根据第一坐标稠密集中的条件及其强制的编号选代表。[DensityInduction](DensityInduction.lean) 将后继步与极限步合并。[Density](Density.lean) 调用上游对地模型公式的反射，消去外部枚举。

## Generic extensions and object sentences / 泛型扩张与对象句子

[LongModels](LongModels.lean) starts with the YesMetaZFC collapse model of CH and takes a countable elementary substructure. The two `extension_model` theorems construct the row histories, terminal generics and quotient models. [ValueSentences](ValueSentences.lean) connects their least-cardinality results to closed sentences in the language of membership.

[LongModels](LongModels.lean) 取 YesMetaZFC 的 CH 塌缩模型的可数初等子结构。两个 `extension_model` 定理构造迭代历史、终阶段泛型及商模型。[ValueSentences](ValueSentences.lean) 把最小基数结论对应到隶属语言的闭句。

| Sentence / 句子 | Values / 取值 | Witness / 见证 |
| --- | --- | --- |
| `Values.dc` | 𝔡 = 𝔠 = ℵ₂ | Miller |
| `Values.bsdc` | 𝔟 = 𝔰 = 𝔡 = 𝔠 = ℵ₂ | Mathias |

`Values.consistency` uses Project soundness to prove syntactic consistency for both augmented theories. `Values.independence` proves that ZFC derives neither sentence nor its negation. CH refutes each entire conjunction through its continuum clause. The Miller calculation leaves 𝔟 and 𝔰 open in the formalization.

`Values.consistency` 用 Project 可靠性证明两种扩充理论的句法一致性。`Values.independence` 证明对每个句子，ZFC 既不能推出它，也不能推出它的否定。CH 通过连续统取值排除整个合取。Miller 模型中 𝔟 和 𝔰 的取值仍待形式化。

## Reaping in the Mathias extension / Mathias 扩张中的收割数

[MathiasReaping](MathiasReaping.lean) proves `Mathias.exact_reaping` for any length γ of uncountable ground cofinality. In the extension, 𝔯 = cf(γ). [Reaping](Reaping.lean) obtains the lower bound by splitting all members of a small family with a single set. For the upper bound, choose one unsplit real at each stage of a cofinal set in the extension. Every proposed splitter appears at an earlier stage.

[MathiasReaping](MathiasReaping.lean) 中的 `Mathias.exact_reaping` 适用于地模型中共尾数不可数的任意迭代长度 γ，扩张中有 𝔯 = cf(γ)。[Reaping](Reaping.lean) 用同一个集合分裂小族的所有成员以证明下界。上界在扩张中沿共尾集选取各阶段不被前段实数分裂的实数，每个候选分裂集都出现在某个更早的阶段。

Under CH, `Mathias.omega_two_reaping` gives 𝔟 = 𝔰 = 𝔡 = 𝔯 = 𝔠 = ℵ₂ at length ω₂. [ReapingSentence](ReapingSentence.lean) proves `Values.reaping_consistency` for ZFC augmented by this joint value sentence.

在 CH 下，`Mathias.omega_two_reaping` 对长度 ω₂ 给出 𝔟 = 𝔰 = 𝔡 = 𝔯 = 𝔠 = ℵ₂。[ReapingSentence](ReapingSentence.lean) 中的 `Values.reaping_consistency` 证明 ZFC 加上这一联合取值句子的句法一致性。

### The MAD number in the Mathias extension · Mathias 扩张中的 MAD 数

[MadLower](MadLower.lean) and [MadUpper](MadUpper.lean) work entirely in the model. `MadFamily_d` requires an injection of its ω into the family, so finite maximal partitions do not count. An infinite intersection means an unbounded intersection in that ω. For 𝔟 ≤ 𝔞, an internal sequence of distinct members gives a family of overlap bounds of no larger size. A common eventual bound would yield an infinite range almost disjoint from every member. For existence, the internal maximal-antichain recursion is applied only to the mutually disjoint infinite rows and the infinite sets almost disjoint from every row. This forces all rows into the result.

[MadLower](MadLower.lean) 和 [MadUpper](MadUpper.lean) 只用模型内部的集合。`MadFamily_d` 要求内部 ω 可单射到族中，排除有限极大分划；无限交指交集在该 ω 中无界。先从互异成员序列构造交点界函数族，若存在共同最终上界，则可选出与原族每个成员几乎不交的无限值域。上界证明把内部极大反链递归限制在成对不交的无限行及与每一行几乎不交的无限集上，保证所有行都入选。

[MathiasMad](MathiasMad.lean) proves `Values.derives_madSandwich` in the Project proof system and adds 𝔞 to the same model as `mathias_reaping_model`. The sentence in `Values.mathias_mad_consistency` asserts **𝔟 = 𝔰 = 𝔡 = 𝔯 = 𝔞 = 𝔠 = ℵ₂**, with one ω, one pair of Hartogs numbers and one power set. [MathiasMadForced](MathiasMadForced.lean) derives in ZFC that, under ground CH, every condition at the ground ω₂ row of the countable-support Mathias iteration forces these values and an infinite orthogonal set for **each** checked old MAD. The escape can depend on the old family. This is not a preservation theorem for Miller forcing or an identification of a Boolean valuation with syntactic consistency.

[MathiasMad](MathiasMad.lean) 在 Project 证明系统中给出 `Values.derives_madSandwich`，并在 `mathias_reaping_model` 的同一模型中添入 𝔞。`Values.mathias_mad_consistency` 的联合句共用同一个 ω、两个 Hartogs 数和同一个幂集，断言 **𝔟 = 𝔰 = 𝔡 = 𝔯 = 𝔞 = 𝔠 = ℵ₂**。[MathiasMadForced](MathiasMadForced.lean) 在 ZFC 内推导：若地模型满足 CH，则可数支撑 Mathias 迭代在地模 ω₂ 阶的每个条件都强制以上取值，也对每个给定的地模 MAD 族强制存在一个与其成员几乎不交的无限集。见证可依赖于该族。这里不声称 Miller 保持，也没有把布尔赋值当成句法一致性。

### Destruction across every strict Mathias interval · 任意严格 Mathias 区间上的破坏

* [MadLower](MadLower.lean) now factors the old proof of 𝔟 ≤ 𝔞 through `Mad.escaping_range`. Given distinct rows of an infinite family, this range avoids any member whose row-overlap bounds are eventually dominated. [MadDominatingImage](MadDominatingImage.lean) transports each such bound along a transitive image, proving the destruction criterion of [Chodounský–Guzmán, *Indestructibility of ideals and MAD families*, Proposition 33](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=11). The avoiding set is formed in the larger model. No elementarity of the prefix map is used.
* [MathiasMadPrefix](MathiasMadPrefix.lean) factors the actual countable-support iteration at α + 1 inside the row γ whenever α < γ. The Mathias real dominates every function of the α-extension. `Mathias.destroys_prefix_mad` applies to **each MAD in that intermediate extension**, not just checked ground families, for the given generic and prefix map.
* [MathiasMadNames](MathiasMadNames.lean) gives the closed Project ZFC theorem `Values.derives_mathiasBreaksPrefix`: if p at α forces a name to be MAD, then **the same p** at γ forces an infinite subset of ω almost disjoint from all members of **that same name**. [MathiasMadAny](MathiasMadAny.lean) derives the checked-family case at every nonzero row. These results require neither CH, regularity of the length, nor external standardness of the ground. They do not exclude new MADs in the last extension.

先把 𝔟 ≤ 𝔞 证明中的逃逸集合抽出，对沿前缀映射搬运的每个旧交叠界使用支配性。若 α < γ，在 γ 行内分解出 α + 1 这一步，因此 α 扩张中的每个 MAD 到 γ 都不再极大。Project ZFC 内的结论保留原名字和原条件 p；零前缀特例给出任意非零行对每个地模 MAD 的破坏。不要求 CH、长度正则或地模外部标准，也不排除末行新生的 MAD。

### One name in two histories · 同一检查名，两套迭代历史

* [MadNamedMinimum](MadNamedMinimum.lean) keeps the size calculation attached to the checked family: its cardinality is at most the first Hartogs successor of ω, and no infinite MAD is smaller. This lower bound covers new families as well.
* [MadCommonGround](MadCommonGround.lean) derives `Values.derives_commonMad` in Project ZFC. Under ground CH, choose a tight MAD A once. There exist two actual countable-support histories through the same ground ω₂, with the same check names for ω and A. All conditions in the Miller terminal row force the checked A to be a minimum tight MAD (minimum among **all** infinite MADs) and force 𝔟 = 𝔰 = 𝔯 = 𝔞 = ℵ₁ < 𝔡 = 𝔠 = ℵ₂. In the Mathias terminal row all conditions force that very name to have an infinite orthogonal set and force 𝔟 = 𝔰 = 𝔯 = 𝔞 = 𝔡 = 𝔠 = ℵ₂. The two forcing predicates are separate; the alternatives are not asserted in one extension. This is a named-witness strengthening of the earlier joint calculations, not an attribution of those calculations to Proposition 33.

在满足 CH 的地模中先取同一 tight MAD 及同一检查名，然后构造两套实际经过地模 ω₂ 的历史。Miller 末行保留它的 tight 性且它在所有无限 MAD 中大小最小；Mathias 末行让同一名字具有无限正交集。两者各自在自己的末行同时给出六个基数的取值，并不把两种结论放在同一扩张。

For the classical comparison, see Fischer–Mejía, [*Splitting, bounding, and almost disjointness can be quite different*, §1, p. 1](https://arxiv.org/pdf/1508.01068#page=1), citing Blass. The internal proofs and the application to the existing long Mathias iteration are given here; this is not their distinct template-iteration theorem.

### Checked MADs throughout a Miller iteration · Miller 迭代中原 MAD 的保持

* [MadPositive](MadPositive.lean) defines `Mad.OneHit_d`: for every internal list of sets positive for the generated ideal, **one member of the family** meets every row infinitely. A row is positive iff it escapes every internal finite list of old members arbitrarily far out. The convention in [Guzmán-González et al., *Generic existence of MAD families*, Definition 3.3](https://www.matmor.unam.mx/~oguzman/GenericMAD.pdf#page=7) asks only for a member of the **ideal**. The preservation hypothesis here is stronger in form, not a claim about all tight families in that convention.
* [MadTightCH](MadTightCH.lean) selects a family before forcing. Each countable history can be avoided while meeting every row of one candidate relation that remains positive. The recursion is internal. [MadTraceOptions](MadTraceOptions.lean) puts the countable range of the positive decision table into the hull. [MadRequests](MadRequests.lean) first obtains a hit in the selected member X, then excludes X to obtain a hit outside it. This allows [MadTrace](MadTrace.lean) to reuse the two-sided requests and actual trace induction without changing any proper forcing infrastructure.
* [MillerMadPreservation](MillerMadPreservation.lean) derives the CH construction and the **CH-free**, every-row preservation statement separately in Project ZFC. `Values.miller_preserves_mad` accepts any indicated generic and its check map. [MillerMadValues](MillerMadValues.lean) gives **𝔟 = 𝔰 = 𝔯 = 𝔞 = ℵ₁ < 𝔡 = 𝔠 = ℵ₂**, with a diagonalizing witness of minimum size, forced at the ground ω₂ row under CH. `Values.miller_mad_consistency` proves consistency in the Project calculus via its CH ground and the actual quotient. The method uses the repository's Miller trace argument, not a claim about arbitrary proper iterations or Miller partition forcing.

这里的正集须在任意尾段逃出任意内部有限个成员的并。命中整列正集的是原族中的同一个成员，而非任意理想元素。先由 CH 在地模型内部构造该族，保持定理本身不需 CH。沿原可数支撑 Miller 迭代，任意行的每个有效条件都强迫原族仍是满足这一命中性质的 MAD，允许扩张中出现新的正集列。地模型满足 CH 时，在其 ω₂ 行用同一检查映射得到上述全部数值与极小见证。这里的模型无外部良基或 ω 标准性前提，结论不是一般适当力迫迭代定理。

### Ideal-tight MADs and a common consistency base · 理想型 tight MAD 与共同理论

* [MadIdealRows](MadIdealRows.lean) follows [Guzmán-González et al., *Generic existence of MAD families*, Definition 3.3](https://www.matmor.unam.mx/~oguzman/GenericMAD.pdf#page=7). Given any sequence of positive sets, a **single member of the generated ideal** must meet them all infinitely often. This does not require one member of the almost disjoint family. All finite supports and bounded errors are internal.
* [MadIdealTrace](MadIdealTrace.lean) applies `OneHit` to the old ideal itself, not to the family generating it. In the extension the checked old ideal is a collection of small sets; it need not be the full new ideal. Gathering the finite supports by internal induction shows that a new row positive for the checked MAD is positive for this collection. This step also handles nonstandard finite subfamilies.
* [MillerTightMad](MillerTightMad.lean) transfers `OneHit` through the existing Miller trace theorem for arbitrary collections. [MillerTightMadForced](MillerTightMadForced.lean) derives `Values.derives_millerKeepsTightMad` in Project ZFC at every row and every valid condition of any countable-support Miller iteration, without CH. `Miller.tight_mad_all` works with the supplied generic and check map on any ground and chooses a witness from the checked **old** ideal even for new positive rows. This is not a general theorem on all proper iterations, nor a claim about arbitrary prescribed elementary-submodel master conditions.
* [MadSharedTheory](MadSharedTheory.lean) combines the independent long Miller and Mathias constructions over the same **theory**, not inside one extension. In the Project proof system `Values.tight_dc_consistency` and `Values.tight_dc_independence` give consistency of each choice and non-derivability of either choice over **ZFC + 𝔡 = 𝔠 = ℵ₂** for the existence of an infinite tight MAD of size at most ℵ₁. The negative direction uses 𝔞 = ℵ₂, not merely destruction of checked families. The metatheory uses the existing upstream CH model construction.

这里 tight 的见证是生成理想中的同一个集合，而不要求是 MAD 族的成员。把旧理想本身代入 Miller 迹定理，逐个搬运旧小集；并不把旧理想的检查名等同于扩张中的整个理想。对内部有限族归纳后，即使正集列是新的，也可用一个旧理想成员同时无限命中。这样得到无 CH、任意长度和任意行的实际可数支撑 Miller 迭代保持。两条长迭代另给出对共同理论 ZFC + 𝔡 = 𝔠 = ℵ₂ 的独立性：大小不超过 ℵ₁ 的无限 tight MAD 可有可无。反面来自对所有 MAD 的下界，不只是旧族失效。

## Small families / 小基数族

[CountableBounds](CountableBounds.lean) diagonalizes over internal countable families. An injection assigns slots to the members, so empty families and unused slots need no special enumeration. For splitting, the argument uses the same thinning and diagonal reservoir as classical Mathias forcing. [Reaping](Reaping.lean) turns any reaping family into an unbounded family of at most its size.

[CountableBounds](CountableBounds.lean) 对内部可数族作对角化。用单射分配编号，允许空族与空缺编号。分裂数下界复用经典 Mathias 力迫的抽稀与对角余集。[Reaping](Reaping.lean) 将任意收割族变为大小不超过它的无界族。

[SmallSentences](SmallSentences.lean) gives two ZFC derivations in the Project calculus. `Values.derives_reapBound` proves 𝔟 ≤ 𝔯. By `Values.derives_smallValues`, a splitting family and a reaping family each of size at most ℵ₁ suffice for 𝔟 = 𝔰 = 𝔯 = ℵ₁. The two families may be different.

[SmallSentences](SmallSentences.lean) 在 Project 推导核中给出两个 ZFC 推导。`Values.derives_reapBound` 证明 𝔟 ≤ 𝔯。`Values.derives_smallValues` 证明若存在大小均不超过 ℵ₁ 的分裂族与收割族，则 𝔟 = 𝔰 = 𝔯 = ℵ₁。两族可以不同。

## Splitting and reaping at limits / 极限步的分裂与收割

[SplitTransport](SplitTransport.lean) proves absoluteness of splitting for old pairs of reals. [SplitLimit](SplitLimit.lean) shows that failure for either checked family persists up the iteration. Whenever reals are read early, testing cofinally many strict prefixes suffices. The argument uses the actual restrictions of one generic filter.

[SplitTransport](SplitTransport.lean) 证明旧实数对的分裂关系具有绝对性。[SplitLimit](SplitLimit.lean) 证明任一旧族一旦失效，在后续阶段仍然失效。若每个实数都可在严格前段读出，则只需在共尾多个前段检验。各前段使用同一个终阶段泛型滤子的实际限制。

[MillerLimits](MillerLimits.lean) specializes this to countable-support iterations of proper orders at any length of uncountable ground cofinality. By `omega_tests_iff`, preservation is equivalent to preservation at every cut α + ω below the length. Under CH at length ω₂, `Miller.values_of_omega_tests` gives 𝔟 = 𝔰 = 𝔯 = ℵ₁ and 𝔡 = 𝔠 = ℵ₂ **assuming** these tests for the old reals and old infinite subsets of ω. Preservation at the countable-cofinality cuts remains to be proved.

[MillerLimits](MillerLimits.lean) 适用于地模型中长度共尾数不可数的 proper 可数支撑迭代。`omega_tests_iff` 证明保持性等价于每个严格前段 α + ω 上的保持性。CH 地模型上长度 ω₂ 的 `Miller.values_of_omega_tests` **以旧实数和旧无限子集在这些前段通过检验为条件**，给出 𝔟 = 𝔰 = 𝔯 = ℵ₁ 与 𝔡 = 𝔠 = ℵ₂。可数共尾阶段的保持仍需证明。

## Old splitters after one Miller step / 单步 Miller 后的旧分裂族

[MillerTasks](MillerTasks.lean) reuses the fronts of the properness proof for local requirements. [MillerOptions](MillerOptions.lean) closes a countable collection of conditions under cones and positive decisions above any given bound. One ground real splits all the resulting sets of possible points. [MillerSplit](MillerSplit.lean) fuses decisions of both colours. [MillerSplitter](MillerSplitter.lean) applies atomic truth to an arbitrary name in the extension.

[MillerTasks](MillerTasks.lean) 将 proper 性证明的前沿用于局部要求。[MillerOptions](MillerOptions.lean) 使可数条件族对取锥和任意界以上的正向决定封闭。一个地模型实数同时分裂由此得到的所有可能取值集。[MillerSplit](MillerSplit.lean) 融合两种颜色的决定。[MillerSplitter](MillerSplitter.lean) 将原子真值定理用于扩张中的任意名称。

`Miller.old_splitters` proves that the ground power set of ω splits every infinite subset of ω in a single Miller extension, without CH. Under ground CH, `Miller.omega_one_split` gives 𝔰 = ℵ₁ in this extension. Preservation of a particular older family across further steps requires a separate argument.

`Miller.old_splitters` 证明单步 Miller 扩张中每个无限自然数集都被地模型中的某个集合分裂，无需 CH。地模型满足 CH 时，`Miller.omega_one_split` 给出该扩张中的 𝔰 = ℵ₁。继续迭代时需要单独证明指定的更早分裂族得到保持。

## Unbounded families after one Miller step / 单步 Miller 后的无界族

[MillerBounds](MillerBounds.lean) chooses one possible value at each input for every label and bounds the resulting countable collection of functions. An old family member escaping that bound gives local decisions arbitrarily late. [MillerUnbounded](MillerUnbounded.lean) interprets these decisions in the quotient. `Miller.preserve_unbounded` preserves every old unbounded family without CH. With CH in the ground, `Miller.omega_one_bs` proves 𝔟 = 𝔰 = ℵ₁ jointly after one step.

[MillerBounds](MillerBounds.lean) 对每个标签在各个输入处选择可行值，再对所得的可数函数族取共同上界。选取旧无界族中逃过该界的成员，可在任意晚的坐标取得所需局部决定。[MillerUnbounded](MillerUnbounded.lean) 在泛型商中解释这些决定。`Miller.preserve_unbounded` 无需 CH，保持任意旧无界族。在地模型满足 CH 时，`Miller.omega_one_bs` 在同一个单步扩张中证明 𝔟 = 𝔰 = ℵ₁。

## Successor rows / 后继阶段

[SuccessorOver](SuccessorOver.lean) identifies the actual successor extension with the extension by the formula-defined factor over the preceding cut. It uses YesMetaZFC’s `two_step_factors_over_l` and `extension_order_congr_l` to fix every checked ground parameter. [MillerSuccessor](MillerSuccessor.lean) applies this to the formula for unboundedness. `Miller.unbounded_successor` carries the same ground family from any internal row to its successor without CH. Countable-cofinality limits still require preservation.

[SuccessorOver](SuccessorOver.lean) 将实际后继扩张与前一截段上由公式定义的因子扩张识别。它复用 YesMetaZFC 的 `two_step_factors_over_l` 和 `extension_order_congr_l`，固定每个地模型检查参数。[MillerSuccessor](MillerSuccessor.lean) 将同构用于无界性公式。`Miller.unbounded_successor` 无需 CH，把同一地模型族的无界性从任意内部阶段传递到后继阶段。可数共尾极限的保持性仍需证明。

## Limits and exact prefix values / 极限与截段精确值

[UnboundedLimit](UnboundedLimit.lean) proves absoluteness of eventual domination between old functions. At a limit of uncountable ground cofinality, a ground family remains unbounded iff it does so at cofinally many earlier rows. [MillerCuts](MillerCuts.lean) reduces the test to cuts of the form α + ω.

[UnboundedLimit](UnboundedLimit.lean) 证明旧函数间最终支配关系的绝对性。在地模型共尾性不可数的极限，地模型族保持无界当且仅当它在共尾多个较早阶段保持无界。[MillerCuts](MillerCuts.lean) 将检验归约到 α + ω 形式的截段。

Under ground CH, `Miller.prefix_values` proves 𝔟 = 𝔰 = 𝔯 = 𝔡 = 𝔠 = ℵ₁ at **every** stage β < ω₂, including countable-cofinality limits. It computes witnesses in each prefix from properness and the dense basis. At ω₂ we have 𝔡 = 𝔠 = ℵ₂. For 𝔟 and 𝔯 at ω₂ see [MillerReapingValues](MillerReapingValues.lean) below.

地模型满足 CH 时，`Miller.prefix_values` 证明**每个** β < ω₂ 的阶段都有 𝔟 = 𝔰 = 𝔯 = 𝔡 = 𝔠 = ℵ₁，包括共尾性可数的极限。证明通过 proper 性与稠密基，在各截段内分别取得见证。在 ω₂ 处已知 𝔡 = 𝔠 = ℵ₂。ω₂ 处 𝔟 与 𝔯 的计算见下文 [MillerReapingValues](MillerReapingValues.lean)。

## Simultaneous splitting / 同时分裂

[OmegaSplit](OmegaSplit.lean) expresses ω-splitting by one splitter for all rows of each sequence of infinite sets. It proves that the power set of ω has this property. [MillerRowMarks](MillerRowMarks.lean) indexes possibilities by a tree and a row, and [MillerRowFusion](MillerRowFusion.lean) meets both colour requirements for each row above every threshold. [MillerOmegaSplit](MillerOmegaSplit.lean) proves preservation of the **same** ω-splitting family at a single step and at arbitrary successor rows. [OmegaSplitLimit](OmegaSplitLimit.lean) uses early reading of the whole sequence at limits of uncountable cofinality. The remaining countable-cofinality case needs a different argument.

[OmegaSplit](OmegaSplit.lean) 要求对每列无限集，都有一个集合同时分裂各行，并证明 ω 的幂集具备此性质。[MillerRowMarks](MillerRowMarks.lean) 以树和行的二元组为指标收集可能值，[MillerRowFusion](MillerRowFusion.lean) 使每一行在每个界以上都能实现两种颜色。[MillerOmegaSplit](MillerOmegaSplit.lean) 证明单步与任意后继阶段保持**同一个** ω-分裂族。[OmegaSplitLimit](OmegaSplitLimit.lean) 在不可数共尾极限将整列提前读出。可数共尾极限仍需另外证明。

## No splitting real in a single Miller extension / 单步 Miller 不添加分裂实数

[MillerThinFusion](MillerThinFusion.lean) allows thinning to unboundedly many immediate successors. [MillerPrediction](MillerPrediction.lean) and [MillerFan](MillerFan.lean) choose a real at a splitting node whose finite initial segments can be decided along arbitrarily large children. The construction uses internal indexed choice, including for nonstandard ω.

[MillerThinFusion](MillerThinFusion.lean) 允许在每个分裂节点只保留无界多个直接后继。[MillerPrediction](MillerPrediction.lean) 与 [MillerFan](MillerFan.lean) 在分裂节点选出一个实数，其每个有限初段都能沿任意大的后继实现。构造使用模型内部的递归选择，也适用于非标准 ω。

[MillerPreference](MillerPreference.lean) takes a common almost homogeneous set for the countable family of forecasts and fixes a colour below a refinement. [MillerSpacing](MillerSpacing.lean) bounds the thresholds needed at the next stage. [MillerHomogeneous](MillerHomogeneous.lean) thins the set using Mathias sparsification and fuses the blocks. [MillerReaping](MillerReaping.lean) reads the result in the quotient. Every new real contains or misses an entire old infinite set, without CH. Under ground CH, `Miller.omega_one_bsr` proves 𝔟 = 𝔰 = 𝔯 = ℵ₁ in one extension. The old infinite sets here range over the entire immediate ground.

[MillerPreference](MillerPreference.lean) 为可数个预测取共同的几乎同色集，再在一个加强条件下固定颜色。[MillerSpacing](MillerSpacing.lean) 控制下一阶段所需的界。[MillerHomogeneous](MillerHomogeneous.lean) 利用 Mathias 稀疏化选点并融合各段。[MillerReaping](MillerReaping.lean) 在泛型商里读出结论。每个新实数都包含某个旧无限集或与之不交，无需 CH。地模型满足 CH 时，`Miller.omega_one_bsr` 在同一个扩张中证明 𝔟 = 𝔰 = 𝔯 = ℵ₁。这里的旧无限集取自紧邻这一步的整个地模型。

## Preserving a P-point base / 保持 P 点基

[MillerBase](MillerBase.lean) uses a family of infinite subsets that decides every real, admits common refinements past any finite bound, and has lower bounds modulo finite for countable subfamilies. The interval cutter gives arbitrarily late gaps for the fusion argument. It does not require a rapid ultrafilter. [MillerPPoint](MillerPPoint.lean) uses YesMetaZFC’s `proper_set_cover_l` for new countable subfamilies. Given such a ground base, its check image is still a P-point base after a Miller step, at successors where it survived the preceding row, and at uncountable-cofinality limits with cofinally many good rows.

[MillerBase](MillerBase.lean) 使用由无限集组成的基，要求它能判定任意实数，任意两个成员在任意有限界以上都有共同细化，且可数子族有模有限下界。区间分裂引理提供融合所需的任意晚的空隙，无需假设超滤子是 rapid。[MillerPPoint](MillerPPoint.lean) 用 YesMetaZFC 的 `proper_set_cover_l` 覆盖扩张中的可数子族。给定这样的地模型基，其检查像在 Miller 单步后仍为 P 点基。若它在前一阶段得到保持，则在后继阶段也得到保持。对地模型共尾性不可数的极限，只需共尾多个较早阶段保持该基。

## A ground P-point under CH / CH 下的地模型 P 点

[CountableTower](CountableTower.lean) constructs an infinite pseudointersection for a countable chain modulo finite. [CHTower](CHTower.lean) uses YesMetaZFC’s internal recursion to decide an enumeration of all reals along ω₁. [CHPPoint](CHPPoint.lean) bounds the indices of every countable subfamily by regularity. The upward closure modulo finite gives the required base. [PPointSentence](PPointSentence.lean) proves the membership-language implication `Values.derives_chBase` in Project ZFC. This supplies the initial base for Miller preservation. See [MillerAllBases](MillerAllBases.lean) for preservation at arbitrary length.

[CountableTower](CountableTower.lean) 为模有限可数链构造无限伪交。[CHTower](CHTower.lean) 用 YesMetaZFC 的内部递归沿 ω₁ 依次判定枚举中的每个实数。[CHPPoint](CHPPoint.lean) 用正则性给出每个可数子族的指标上界，再取模有限向上闭包得到所需的基。[PPointSentence](PPointSentence.lean) 在 Project ZFC 中证明了成员关系语言的蕴涵 `Values.derives_chBase`。这给出了 Miller 保持证明的初始基。任意长度的保持见 [MillerAllBases](MillerAllBases.lean)。

## Internal induction over prefixes / 前缀的内部归纳

[CheckedTable](CheckedTable.lean) uses YesMetaZFC’s forcing translation and truth lemma for a fixed two-parameter formula. [CheckedInduction](CheckedInduction.lean) reads the ground table of forcing decisions against the final generic. Separation in the final extension then supports ordinal induction over all earlier rows, including externally ill-founded systems. [CheckedZero](CheckedZero.lean) applies the upstream trivial-forcing isomorphism at zero.

[CheckedIteration](CheckedIteration.lean) proves preservation of the original ω-splitting family and P-point base at every internally finite Miller cut without CH. For arbitrary lengths, the induction discharges zero, successor and all limits where countable subsets are bounded. [MillerIterationValues](MillerIterationValues.lean) combines this with CH at the ground and the long-model cardinal calculation. The conditional criterion `Miller.values_of_countable_steps` isolates two obligations at limits of cofinality ω below ω₂. One old splitter must handle every row of each new sequence, and a member of the old base must decide each new real. Both steps may assume preservation at every strict prefix of the given generic.

[CheckedTable](CheckedTable.lean) 对固定的双参数公式复用 YesMetaZFC 的力迫翻译和真值引理。[CheckedInduction](CheckedInduction.lean) 用最终泛型滤子读取地模型里的力迫判定表，在最终扩张中通过分离实现对较早阶段的序数归纳，允许迭代在外部看来非良基。[CheckedZero](CheckedZero.lean) 在零阶段调用上游平凡力迫同构。

[CheckedIteration](CheckedIteration.lean) 在不假定 CH 的条件下证明，任意内部有限长的 Miller 前缀保持原来的 ω-分裂族和 P 点基。一般长度的归纳已处理零、后继及所有可数子集有界的极限。[MillerIterationValues](MillerIterationValues.lean) 将其与地模型 CH 和长迭代基数计算结合。条件判据 `Miller.values_of_countable_steps` 将问题归约到 ω₂ 以下共尾性为 ω 的极限处的两项性质。每个新序列的所有行都要由同一个旧分裂集分裂，每个新实数都要被旧基的一个成员判定。两项都可使用给定泛型的每个严格前缀上的保持性。

## P-point diagonalization at master conditions / 主条件下的 P 点对角化

[Blass and Shelah, §4](https://backend.production.deepblue-documents.lib.umich.edu/server/api/core/bitstreams/fd30bfb0-3b47-4ffe-b9a0-efe39ae4eff1/content#page=16) use the diagonal property of Lemmas 4.4 and 4.6. [PPointDiagonal](PPointDiagonal.lean) proves that some base member Y satisfies Y ∖ n ⊆ Xₙ for unboundedly many n. The tail includes n. [PPointLevels](PPointLevels.lean) allows finitely many requests at each level. [PPointReflection](PPointReflection.lean) reflects the bounded assertion in the membership structure of H(χ).

[PPointLift](PPointLift.lean) and [PPointMaster](PPointMaster.lean) reuse the YesMetaZFC proper iteration lemma, the elementary lift and ground trace. The ground choice of N and X precedes the choice of row, master, generic and list in N[G]. This applies to rows in N where the original base still generates a P-point. The uniform transition below uses this choice of N and X.

[Blass 与 Shelah 第 4 节](https://backend.production.deepblue-documents.lib.umich.edu/server/api/core/bitstreams/fd30bfb0-3b47-4ffe-b9a0-efe39ae4eff1/content#page=16) 使用引理 4.4 和 4.6 中的对角化性质。[PPointDiagonal](PPointDiagonal.lean) 证明存在基成员 Y，使得对无界多个 n 有 Y ∖ n ⊆ Xₙ，其中尾段包含 n。[PPointLevels](PPointLevels.lean) 允许每一层有有限多个要求。[PPointReflection](PPointReflection.lean) 在 H(χ) 的成员关系结构中反射该有界断言。

[PPointLift](PPointLift.lean) 和 [PPointMaster](PPointMaster.lean) 复用 YesMetaZFC 的 proper 迭代引理、初等提升和地模型回拉。在地模型中先选定 N 和 X，之后才选阶段、主条件、泛型以及 N[G] 内的序列。它适用于 N 中仍保持原 P 点基的阶段。下文的统一选择定理使用这里的 N 和 X。

## Decisions in the quotient / 商力迫中的判定

[RowQuotient](RowQuotient.lean) forms the set of conditions whose restrictions belong to the prefix generic. YesMetaZFC’s projection and splicing lemmas give density in this quotient for every ground dense set. [QuotientBits](QuotientBits.lean) constructs two tables for membership and nonmembership in a terminal name. [QuotientTransfer](QuotientTransfer.lean) transfers dense decidability to the quotient.

[QuotientApproximation](QuotientApproximation.lean) constructs a real whose every finite initial segment is attainable below the given condition. When the original P-point base survives, [QuotientSides](QuotientSides.lean) gives a base member with one attainable colour. If the positive alternative fails for every member at a cut, the negative alternative works below each stronger active condition at later coherent cuts that preserve the base. The member can vary with the condition, and the deciding extension can vary with the length. Fusion must still produce simultaneous decisions on one fixed member.

[RowQuotient](RowQuotient.lean) 在前缀扩张中取出限制属于前缀泛型的条件。用 YesMetaZFC 的投影和拼接引理证明每个地模型稠密集在商中仍稠密。[QuotientBits](QuotientBits.lean) 为末端名称构造属于和不属于两张判定表。[QuotientTransfer](QuotientTransfer.lean) 将稠密可判定性传到商中。

[QuotientApproximation](QuotientApproximation.lean) 构造一个实数，使其任意有限初段都可在给定条件下实现。若原 P 点基仍被保持，[QuotientSides](QuotientSides.lean) 给出一个基成员和一种可实现的颜色。若某阶段所有成员都无法取正色，则在保持原基的相容后续阶段，每个更强的商条件下都可取反色。此处基成员可随条件变化，判定条件也可随初段长度变化。仍需通过融合在同一个固定成员上实现同时判定。

## Uniform colour and finite requests / 统一选色与有限要求

[QuotientDenial](QuotientDenial.lean) expresses failure of one colour with a formula using the canonical generic name. [QuotientStability](QuotientStability.lean) uses the truth lemma and splicing to localize failure. The strengthening, initial cut and colour in `stabilize` precede the quantifiers over later cuts, generics preserving the base and stronger active conditions.

[QuotientCandidates](QuotientCandidates.lean) uses YesMetaZFC’s internal finite powerset theorem to refine continuation sets simultaneously for every attainable positive request at each length. [QuotientAdvance](QuotientAdvance.lean) uses a diagonal member to choose a candidate deciding its initial segment past a prescribed index. For any stronger condition the remaining tail request suffices in the next quotient. The application to a master thread is in [BaseThread](BaseThread.lean).

[QuotientDenial](QuotientDenial.lean) 用典范泛型名称写出一种颜色失败的公式。[QuotientStability](QuotientStability.lean) 用真值引理和拼接将失败固定在某个条件上。`stabilize` 先选定加强条件、起始阶段和颜色，再量化后续阶段、保持原基的泛型以及更强的商条件。

[QuotientCandidates](QuotientCandidates.lean) 复用 YesMetaZFC 的内部有限幂集定理，对每个长度的所有可实现正位要求同时细化延续集合。[QuotientAdvance](QuotientAdvance.lean) 用对角化成员选取一个候选条件，判定该成员超过指定下标的初段。此后对任何加强条件，在下一商中只需满足尾段要求。用于主条件序列时，仍需从下一阶段得到延续关系，在 N[G] 中取得相应序列并完成融合。

## Moving between two cuts / 两个阶段之间的延续

[QuotientGeneric](QuotientGeneric.lean) applies YesMetaZFC’s `generic_countable_l` to active conditions over an **externally countable** ground model. Internal ω may be nonstandard. [ContinuationTruth](ContinuationTruth.lean) and [ContinuationTable](ContinuationTable.lean) encode the request at the next cut by the forcing truth lemma. The request is conditional on the original base surviving at that cut. [ContinuationRelation](ContinuationRelation.lean) finds an active condition committing to the request. [ContinuationWindows](ContinuationWindows.lean) constructs the sequence in the earlier extension.

[ContinuationStep](ContinuationStep.lean) proves the transition for a given diagonal member and separately constructs one for a prescribed pair of cuts. In [ContinuationTail](ContinuationTail.lean), `moves_on_tail` fixes one strengthening, cut and colour before the two later rows are chosen. The base member can depend on these rows and the earlier generic. It works for every requested length.

[QuotientGeneric](QuotientGeneric.lean) 在**外部可数**的地模型上对商条件使用 YesMetaZFC 的 `generic_countable_l`，允许内部 ω 非标准。[ContinuationTruth](ContinuationTruth.lean) 和 [ContinuationTable](ContinuationTable.lean) 用力迫真值引理记录下一阶段的要求，该要求以原基在该阶段仍被保持为前提。[ContinuationRelation](ContinuationRelation.lean) 找到确保该要求的商条件。[ContinuationWindows](ContinuationWindows.lean) 在较早的前缀扩张中构造所需序列。

[ContinuationStep](ContinuationStep.lean) 证明了给定对角化成员时的延续步骤，也能为指定的一对阶段构造该成员。[ContinuationTail](ContinuationTail.lean) 的 `moves_on_tail` 在给定后续两阶段之前固定加强条件、起始阶段和颜色。基成员可以依赖这两个阶段和较早的泛型，对任意要求长度均有效。

### Uniform selection in the lifted hull / 提升子模型中的统一选择

[UniformMoves](UniformMoves.lean) fixes N and X before the pair of cuts, master condition and generic. The ground model is externally countable. On a stable tail, start with a condition in N below the chosen strengthening, and assume every finite request for X is realizable in the earlier quotient. If the original base survives there, the two output conditions belong to N. The terminal condition decides the requested initial segment. Every next generic containing the second condition in which the base survives retains finite realizability for X.

[HullTables](HullTables.lean) chooses the continuation tables in the ground. [HullWitness](HullWitness.lean) uses YesMetaZFC’s maximum principle. [HullAdvance](HullAdvance.lean) uses it twice, first for a diagonal witness and then for an answer to a bounded request. [HullFinite](HullFinite.lean) includes every internally bounded subset, even for nonstandard ω. [HullDecode](HullDecode.lean) applies the ground trace to the pair of conditions. The initialization, recursion and fusion are developed below, with a separate argument for ω-splitting.

[UniformMoves](UniformMoves.lean) 在选择两个阶段、主条件和泛型之前固定 N 和 X，地模型要求外部可数。在已稳定的尾段，取 N 中位于指定加强条件之下的条件，假定 X 的每个有限请求在较早的商力迫中都可实现。若该阶段仍保持原基，得到的两个条件均属于 N。终端条件决定要求的初段。下一阶段中包含第二个条件且保持原基的任意泛型，仍使 X 的有限请求可实现。

[HullTables](HullTables.lean) 在地模型中统一选择延续表。[HullWitness](HullWitness.lean) 使用 YesMetaZFC 的最大值原理。[HullAdvance](HullAdvance.lean) 先选对角见证，再选有界请求的答案。[HullFinite](HullFinite.lean) 包括所有内部有界子集，允许非标准 ω。[HullDecode](HullDecode.lean) 用地模型迹定理处理条件对。下文给出初始化、递归和融合证明，并单独处理 ω-分裂保持。

### Request fusion at countable cofinality / 可数共尾极限处的融合

[UniformStart](UniformStart.lean) chooses the initial master and checked quotient name in the same hull as the uniform moves. The possible finite decisions for the chosen X are available in each prefix generic through that master in which the original base survives.

[RequestRecursion](RequestRecursion.lean) applies internal indexed choice to a definable invariant with an initial state and a successor operation. [RequestFusion](RequestFusion.lean) uses YesMetaZFC’s `row_pr_fuse_l` and `row_pr_total_l` at the successor of each request index. [RequestAcceptance](RequestAcceptance.lean) proves that the terminal generic meets each request. The request sets themselves need not be dense. [RequestObstruction](RequestObstruction.lean) transfers a counterexample to a generic through the fused condition over an externally countable ground.

[SplitSerial](SplitSerial.lean) uses a single splitter across all scheduled rows and thresholds. [BaseSerial](BaseSerial.lean) handles both orientations of a stabilized decision table. [MillerSerialValues](MillerSerialValues.lean) is **conditional**. The two premises require definable serial systems for the specific tasks in [SplitRequests](SplitRequests.lean) and [BaseRequests](BaseRequests.lean). The following sections discharge the base premise and reduce the splitting premise to an interval property.

[UniformStart](UniformStart.lean) 在统一选择所用的同一个初等子模型中取得初始主条件和商力迫的标准名称。通过该主条件且保持原基的任意前缀泛型，都能实现所选 X 的每个有限请求。

[RequestRecursion](RequestRecursion.lean) 从可定义的不变量、初态和单步延续性出发，在模型内使用带指标的选择定理。[RequestFusion](RequestFusion.lean) 对每个请求的后继指标调用 YesMetaZFC 的 `row_pr_fuse_l` 与 `row_pr_total_l`。[RequestAcceptance](RequestAcceptance.lean) 证明终端泛型满足每一项请求，请求集本身无需稠密。[RequestObstruction](RequestObstruction.lean) 在外部可数的地模型上将反例转移到通过融合条件的泛型。

[SplitSerial](SplitSerial.lean) 对所有行及界使用同一个分裂集。[BaseSerial](BaseSerial.lean) 处理稳定后的两种颜色。[MillerSerialValues](MillerSerialValues.lean) 是**条件性结论**。它要求为 [SplitRequests](SplitRequests.lean) 与 [BaseRequests](BaseRequests.lean) 的具体任务构造可定义且逐步可延续的状态系统。下文消除了基的前提，并把分裂前提归约到区间保持。

### Splitting over lifted hulls / 提升子模型中的分裂性

[SplitPreservation](SplitPreservation.lean) proves a countable-cofinality limit theorem for externally countable grounds. Its hypothesis `SplitPrefixes` asks for master extensions that preserve a given splitter of the infinite reals in the lifted hull, on intervals **strictly below** the limit. It allows a countable set of parameters to be specified before the hull and the splitter. The proof in [MillerTrace](MillerTrace.lean) instead uses dense requests on the trace, avoiding this stronger hypothesis.

[UniformSplit](UniformSplit.lean) chooses a single old splitter. [SplitOptions](SplitOptions.lean) and [SplitColours](SplitColours.lean) put unbounded sets of possible positions in the lifted hull and recover active witnesses in the ground hull. [SplitAdvance](SplitAdvance.lean) chooses the second colour below the first witness. [QuotientSelection](QuotientSelection.lean) uses the maximum principle for a request outside the hull. [QuotientStep](QuotientStep.lean) projects the chosen name. [SplitMaster](SplitMaster.lean) internalizes preservation using the canonical hull name. [SplitStart](SplitStart.lean) starts the recursion at the first cut, and [SplitThread](SplitThread.lean) constructs the invariant required by request fusion.

[SplitPreservation](SplitPreservation.lean) 证明外部可数地模型上的可数共尾极限保持判据。前提 `SplitPrefixes` 要求在端点**严格低于极限**的区间上，主加强能保持给定集合对提升子模型中所有无限实数的分裂性。可在选择子模型和分裂集之前指定可数个参数。[MillerTrace](MillerTrace.lean) 通过迹上的稠密请求证明保持性，无需该较强前提。

[UniformSplit](UniformSplit.lean) 选出统一的旧分裂集。[SplitOptions](SplitOptions.lean) 与 [SplitColours](SplitColours.lean) 将可选位置的无界集放入提升子模型，再在原子模型中取得商条件见证。[SplitAdvance](SplitAdvance.lean) 在第一种颜色的见证之下选第二种颜色。[QuotientSelection](QuotientSelection.lean) 对子模型外的请求使用最大值原理。[QuotientStep](QuotientStep.lean) 投影所选名称。[SplitMaster](SplitMaster.lean) 利用提升子模型的标准名称将保持性质内部化。[SplitStart](SplitStart.lean) 在第一个阶段建立初态，[SplitThread](SplitThread.lean) 构造请求融合所用的递归不变量。

### P-point preservation and the long Miller model / P 点保持与长 Miller 模型

[MillerAllBases](MillerAllBases.lean) proves `Miller.pbase_all` for an externally countable ZFC ground and every internal row of the countable-support Miller iteration. [AllGenerics](AllGenerics.lean) performs induction on the forcing decision at the greatest condition. This supplies the preservation hypothesis for **every** generic of each strict prefix. [BasePreservation](BasePreservation.lean) chooses a cofinal sequence starting above the stabilization cut. [BaseThread](BaseThread.lean) keeps one ground X through the internal recursion. [BaseCommit](BaseCommit.lean) splices the new prefix into the terminal condition, keeping earlier decisions and the possibility of future ones.

Under ground CH and at the ground second uncountable cardinal, [MillerReapingValues](MillerReapingValues.lean) proves **b = r = ℵ₁ and d = c = ℵ₂** in the extension. This calculation uses no splitting hypothesis. It is a theorem about the internal generic extension, with both Hartogs successors identified. The splitting argument below completes the calculation.

[MillerAllBases](MillerAllBases.lean) 的 `Miller.pbase_all` 对外部可数的 ZFC 地模型和可数支撑 Miller 迭代的任意内部阶段证明 P 点基的保持。[AllGenerics](AllGenerics.lean) 在地模型中对最大条件的力迫判断归纳，覆盖每个严格前缀的**所有**泛型。[BasePreservation](BasePreservation.lean) 选取从稳定阶段之后开始的共尾序列。[BaseThread](BaseThread.lean) 在内部递归中固定同一个地模型集合 X。[BaseCommit](BaseCommit.lean) 把新前缀拼入终端条件，保留已有决定和后续请求的可实现性。

在地模型满足 CH、迭代长度取地模型的 ℵ₂ 时，[MillerReapingValues](MillerReapingValues.lean) 在内部泛型扩张中证明 **𝔟 = 𝔯 = ℵ₁，𝔡 = 𝔠 = ℵ₂**，同时识别两个 Hartogs 后继。该计算不依赖分裂保持。下文通过 ω-分裂保持补齐 𝔰 的取值。

### Dense requests on a countable trace / 可数迹上的稠密请求

[TraceRequests](TraceRequests.lean) considers requests in an outer countable elementary submodel W, dense on the conditions in N. Both N and its elements belong to W. [TraceProject](TraceProject.lean) proves that after restricting each request to N, projection to a prefix preserves this density. [TraceSchedule](TraceSchedule.lean) schedules the requests internally.

[TraceLimit](TraceLimit.lean) starts at the given left endpoint and fuses at sup(N ∩ γ), which can be strictly below γ. The comparison with the original quotient name uses YesMetaZFC’s `row_pr_total_l`. [TraceInduction](TraceInduction.lean) extends the adjacent-step property to arbitrary internal intervals. [TracePreservation](TracePreservation.lean) reduces ω-splitting preservation for a specified ground family to **adjacent** trace preservation. The variant `split_of_lifted_trace` passes the actual prepared lift to the successor proof.

[TraceRequests](TraceRequests.lean) 处理外层可数初等子模型 W 中的请求，只要求它们在 N 中的条件上稠密。N 本身及其元素都属于 W。[TraceProject](TraceProject.lean) 证明先将请求限制到 N 再投影到前缀仍保持这种稠密性。[TraceSchedule](TraceSchedule.lean) 在模型内枚举这些请求。

[TraceLimit](TraceLimit.lean) 从指定左端点出发，在可能严格小于 γ 的 sup(N ∩ γ) 处融合，利用 YesMetaZFC 的 `row_pr_total_l` 与原商名称比较。[TraceInduction](TraceInduction.lean) 把相邻阶段的性质传递到任意内部区间。[TracePreservation](TracePreservation.lean) 将指定地模型族的 ω-分裂保持归约到**相邻后继步**的迹保持。其中 `split_of_lifted_trace` 将准备阶段给出的提升传给后继步。


### Miller successor fusion / Miller 后继步融合

[TraceSuccessor](TraceSuccessor.lean) proves `miller_trace_successor` for the actual two-step representation of a Miller successor, assuming the indicated parameters belong to the hull and using YesMetaZFC’s lift. [TraceNames](TraceNames.lean) evaluates a single name for the projected requests. [TraceDenseStep](TraceDenseStep.lean) shows that these are dense on the lifted hull. [TraceGuideFusion](TraceGuideFusion.lean) narrows trees inside that hull before meeting each request. [TraceBack](TraceBack.lean) uses the two-step common extension to recover compatibility in the ground iteration. The prefix stays fixed even for a mixed quotient name.

[TraceSuccessor](TraceSuccessor.lean) 对实际 Miller 后继步的二步表示证明了 `miller_trace_successor`，使用指定参数属于子模型的条件及 YesMetaZFC 的提升定理。[TraceNames](TraceNames.lean) 用一个名称读出所有投影请求。[TraceDenseStep](TraceDenseStep.lean) 证明请求在提升后的子模型中稠密。[TraceGuideFusion](TraceGuideFusion.lean) 在子模型内先收窄树再满足各项请求。[TraceBack](TraceBack.lean) 用二步力迫的共同加强证明原迭代中的相容性。即使商条件由混合名称给出，前缀仍完全不变。


### Arbitrary-length Miller preservation and exact values / 任意长度的 Miller 保持与精确取值

[MillerTraceData](MillerTraceData.lean) selects one table of actual two-step presentations. [MillerTraceSeed](MillerTraceSeed.lean) puts that table and the check name of ω into the hull before the splitter is chosen. [MillerTrace](MillerTrace.lean) then proves preservation for every internal length over an externally countable ground, including zero and limits of countable cofinality. For each new sequence of infinite subsets of ω, one member of the original family splits all rows. CH enters [MillerFullValues](MillerFullValues.lean) to bound the size of the checked ground power set of ω. The lower bound for 𝔰 uses the countable unsplitting theorem.

[MillerTraceData](MillerTraceData.lean) 统一选取实际二步表示。[MillerTraceSeed](MillerTraceSeed.lean) 在选取分裂集之前，先把表示表与 ω 的检查名称放入初等子模型。[MillerTrace](MillerTrace.lean) 对外部可数的地模型证明任意内部长度的保持，包括零阶段与可数共尾极限。对每个新出现的无限子集序列，原族中有同一个集合分裂全部行。[MillerFullValues](MillerFullValues.lean) 用 CH 控制地模型 ω 的幂集在扩张中的检查像大小。𝔰 的下界来自可数族不能成为分裂族的定理。

[MillerSentence](MillerSentence.lean) constructs a model and proves `Consistent (withSentence millerValues)`. [MillerForcingSentence](MillerForcingSentence.lean) expresses the two forcing assertions with YesMetaZFC’s internal countable-support history. [MillerDerivations](MillerDerivations.lean) reflects closed ground sentences to countable models and applies completeness. [MillerArbitraryGround](MillerArbitraryGround.lean) uses soundness and forcing truth to remove external countability. [MillerOmegaTwoExact](MillerOmegaTwoExact.lean) identifies both Hartogs successors under the same check map.

[MillerSentence](MillerSentence.lean) 构造模型并证明联合取值句与 ZFC 相容。[MillerForcingSentence](MillerForcingSentence.lean) 用 YesMetaZFC 的内部可数支撑迭代历史表达两条力迫断言。[MillerDerivations](MillerDerivations.lean) 将地模型中的闭句反射到可数模型，再应用完备性。[MillerArbitraryGround](MillerArbitraryGround.lean) 通过可靠性和力迫真值定理去掉外部可数性。[MillerOmegaTwoExact](MillerOmegaTwoExact.lean) 用同一个检查映射识别两个 Hartogs 后继。

## Joint preservation and values · 联合保持与取值

[MillerPBaseForced](MillerPBaseForced.lean) proves in object ZFC that
each Miller row preserves every checked P-point base, including the
pseudointersection requirement for new countable subfamilies.
[MillerJointBases](MillerJointBases.lean) uses CH to choose a ground base
and a diagonal MAD. At the ℵ₂ row these survive together with the ground
ω-splitting family. See [the sentence comparison](../../docs/BooleanBridge.md#concrete-countable-support-models--具体可数支撑模型)
for the two complete rows and their consistency proofs.

`derives_millerKeepsPBase` 在对象 ZFC 中证明各阶段对 P 点基的保持，量词包括新出现的可数子族。
`derives_millerJointForced` 在地模型 CH 的条件下，把小 P 点基、同时分裂族、对角化 MAD
和精确基数取值放入同一个 ℵ₂ 阶段的强迫断言。根库的 `ConcreteIterations` 将 Miller
和 Mathias 的具体扩张转为统一闭句的模型及一致性证明。

## Finite-support density and localization · 有限支撑稠密度与局部化

[FiniteDensity](FiniteDensity.lean) bounds the continuum after a ccc iteration of
length ℵ₂ over CH with real-sized factors and the matching lower bound on 𝔡.
[LocalizationContinuum](LocalizationContinuum.lean) captures any family of functions
smaller than the final cofinality by one slalom from the next stage after a common
prefix. The width at n is n, including zero.

在 CH 地模型上，有限支撑迭代的每个真初段有大小至多 ℵ₁ 的稠密子集。
非空极限使用 YesMetaZFC 的有限支撑直接并定理，零阶段单独处理。
局部化迭代在终模型中同时给出 𝔟、𝔡 和连续统等于 ℵ₂，并用同一个早期阶段
之后的泛型 slalom 捕获任意小函数族。根库据此计算两个局部化最小值。

## Laver

1. [Stem](LaverStem.lean) → [Join](LaverJoin.lean) → [Pure](LaverPure.lean).
   Join a family of subtrees over immediate successors. A dense set then
   gives a refinement with the same trunk and a predense family of witnesses.
2. [Club](LaverClub.lean) → [Run](LaverRun.lean) → [Fusion](LaverFusion.lean)
   → [Proper](LaverProper.lean). Each new front advances one level. Induction
   on the model's own ω proves that every node above the trunk splits in the
   fusion. The master condition gives the premise of `row_iteration_proper_l`.
3. [Cone](LaverCone.lean) → [Fast](LaverFast.lean) → [Domination](LaverDomination.lean)
   → [Values](LaverValues.lean). Pruning against any old function gives strict
   eventual domination. For lengths of uncountable ground cofinality, 𝔟 and 𝔡
   equal the final cofinality of the length. At ω₂ under CH, strict-prefix
   density gives the matching bound on the continuum.

先沿直接后继拼接子树，得到保干细化及稠密集中的预稠密见证。每一步只前进
一层，沿模型内部的 ω 归纳可知融合树在干以上处处分裂。主条件证明给出
YesMetaZFC 可数支撑迭代定理所需的 proper 性。再对任意旧函数剪枝，得到
泛型分支的严格最终支配性。当长度在地模型中的共尾数不可数时，𝔟 和 𝔡
均等于该长度在终模型中的共尾数。CH 下取长度 ω₂，用真初段密度给出连续统上界。

## Sacks and Silver · Sacks 与 Silver

[Levels](BinaryLevels.lean) → [Uniformity](BinaryUniform.lean) → [Cones](BinaryCone.lean)
→ [Patching](BinaryPatch.lean) → [Grafting](BinaryGraft.lean).
Sacks replaces one cone. Silver copies allowed digits above the cut to every
cone and keeps all initial words of the chosen length.

[Finite fronts](BinaryFront.lean) → [Club](BinaryClub.lean) → [Run](BinaryRun.lean)
→ [Fusion](BinaryFusion.lean) → [Master conditions](BinaryMaster.lean).
At each step the protected height passes a fork on each old cone.
For every dense set in the hull a finite subset in the sense of the ground,
consisting of members of the hull, is predense below the fusion.
[Proper iterations](BinaryProper.lean) proves the two ZFC derivations
`Sacks.derives_proper_iteration` and `Silver.derives_proper_iteration` for
all internal ordinal lengths, using [the shared sentence](ProperHistory.lean).

Sacks 只替换一个锥，Silver 将切点之后的允许数字同步到整层，保留该层所有初段。
每步提升受保护的高度，使每个旧锥都保住一次完整分裂。融合条件下，每个属于壳的
稠密集都有一个在地模型中有限、元素均属于壳的预稠密子集。最后在成员关系语言中
证明任意内部序数长度的可数支撑迭代存在，且包括终端在内的所有阶段都 proper。

### Pointwise bounds / 逐点上界

[Pointwise cofinality](PointwiseBounds.lean) uses strict inequality on **all**
coordinates. [Tables](BoundTable.lean) and [interpretation](BoundReading.lean)
take arbitrary names, even names which are functions only in the generic
being considered. [Finite capture](FiniteCapture.lean) turns the fusion
witnesses into internal finite lists of possible values. The
[one-step derivations](BoundFactor.lean) for Sacks and Silver preserve every
pointwise cofinal family without CH. [Prefix transfer](BoundPrefix.lean)
uses the same successor isomorphism as Miller and reads entire graphs at
limits where countable supports are bounded.

上界在每个坐标都严格大于原函数值。名称只需在当前扩张中解释为函数。
两种完美树力迫共用有限预稠密子集的取界证明，单步保持定理
`Sacks.derives_bounding`、`Silver.derives_bounding` 都在 ZFC 推导核中成立。
后继步复用 Miller 的两步同构，可数支撑有界的极限步在一个前缀读取整个函数图。

### Countable-support bounding / 可数支撑有界性保持

The object theorems [Sacks.derives_bounding_iteration and
Silver.derives_bounding_iteration](BoundSentence.lean) quantify over every
row, every condition, and every checked pointwise cofinal family.
`Bounding.preserves` applies them to arbitrary ground structures.
[Bounding.iteration](BoundIteration.lean) also works for a varying proper
iteration given the corresponding successor transfers.

1. [Quotient prediction](BoundQuotient.lean) uses
   [internal dependent choice](BoundPrediction.lean).
   [Live predictions](BoundLive.lean) cover every compatible prefix condition.
2. [Continuations](BoundOptions.lean) preserve an arbitrarily long initial
   segment. [Absoluteness](BoundAbsoluteness.lean) identifies exactly the
   old data. [Two selectors](BoundSelectors.lean) give one tail bound for
   all lengths, then a continuation at the chosen length.
3. [Ground traces](BoundHull.lean) and [diagonalisation](BoundDiagonal.lean)
   keep both choices below a fixed bound. [Hull preparation](BoundPreparation.lean)
   supplies all the choices before the recursion starts.
4. The [extra invariant](BoundState.lean) is definable. [Fusion](BoundSerial.lean)
   applies the proper iteration lemma to obtain **one** condition controlling
   all the coordinates at a limit of countable cofinality.

[对象定理](BoundSentence.lean) 处理任意内部序数长度、任意阶段和条件，并保持任意旧的
逐点共尾族。证明先在前缀扩张的商偏序中取预测函数，拉回后要求它应付每个相容的前缀条件。
换到下一截点时先为所有可选长度取共同尾界，再选择足够大的长度和相应的延续。
最大原理与地模型迹保证两次选择都能回到原来的可数子模型。
由此把同一个地模型上界写入迭代不变量，并用 proper 迭代引理得到同时控制所有坐标的融合条件。
最后通过推导可靠性把结果用于任意基模型，无需外部枚举、传递性或标准自然数。

### Sacks and Silver models / Sacks 与 Silver 模型

[BinaryReal](BinaryReal.lean) constructs a real escaping each earlier model.
[FreshRows](FreshRows.lean) converts such reals into a lower bound for the
continuum by reflecting the entire candidate enumeration to one prefix.
[BinaryValues](BinaryValues.lean) uses CH for the upper bound and for the
size of the preserved cofinal family. [BinaryTerminal](BinaryTerminal.lean)
reads 𝔟 = 𝔡 = 𝔰 = ℵ₁ < 𝔠 = ℵ₂ in the final model. The public
[bridge](../../InfinitaryCombinatorics/Forcing/Boolean/ConcretePerfect.lean)
also gives the separate ZFC derivations for the two histories.

每个后继阶段都有一个实数逃出此前的模型。对试图枚举全部实数的小族，
先把整个枚举反映到同一前缀，再用下一个实数反证。由地模型 CH 和前缀
密度得到连续统的上界。由迭代保持地模型的共尾族，在同一终模型中得到
𝔟＝𝔡＝𝔰＝ℵ₁＜𝔠＝ℵ₂。上面的桥接入口分别给出两种历史的对象 ZFC 推导。

### Realization and finite character / 模型实现与有限特征

[ChainResult](ChainResult.lean) turns a statement about all final generics
into a ZFC derivation with the actual history, all-row ccc or properness,
and the forcing assertion at ω₂. The same proof of the statement can also
be applied to a concrete CH ground and generic. For a first example see
[HechlerContinuum](HechlerContinuum.lean) and [ConcreteFamilies](../../InfinitaryCombinatorics/Forcing/Boolean/ConcreteFamilies.lean).
[FiniteCharacter](FiniteCharacter.lean) proves internal maximality by
transfinite dependent choice. It covers a finite subset of the union of
an increasing chain at one stage, even for nonstandard models.

[ChainResult](ChainResult.lean) 把全体终行泛型上的结论转为对象 ZFC 推导，保留
迭代历史、各阶段的 ccc 或 proper 性及 ω₂ 行的力迫断言。对一个具体的 CH 地模型与
泛型也可应用相同的证明。Hechler 例子沿用无 CH 要求的 𝔟、𝔡 计算，在 CH 下补齐
连续统的上界。[有限特征](FiniteCharacter.lean) 使用内部超限依赖选择，证明递增链
并集的任意内部有限子集均被某一阶段覆盖，用于构造极大独立族。

### Natural stems and large families / 自然数茎与大基数不变量

`StemHigh → StemHit → StemPair` uses the freedom to choose a sufficiently
large digit to add one unbounded function and one splitter for all old
infinite sets. `AntiHigh` handles the finite union of forbidden slots.
`FiniteReading → StemBounds` reads a competing family at one prefix.
At any length of uncountable ground cofinality the lower bounds on
𝔡 and 𝔯 use the cofinality in the extension. `AntiSize → StemValues`
adds the density bound over CH and gives 𝔡 = 𝔯 = 𝔠 = ℵ₂ at ω₂ for
eventually different and anti-localization forcing.

`StemHigh → StemHit → StemPair` 利用高位数字的选取自由，加入一个逃出旧界的
函数和一个同时分裂所有旧无限集的实数。`AntiHigh` 处理各槽禁集的有限并。
`FiniteReading → StemBounds` 在同一前缀读出整个候选族。对地模型中
共尾性不可数的长度，𝔡、𝔯 的下界取扩张中的共尾性。
`AntiSize → StemValues` 在 CH 地模型上补密度上界，给出 ω₂ 长的最终不同和
反局部化两种迭代的 𝔡 = 𝔯 = 𝔠 = ℵ₂。

### Agreement and avoidance / 无穷次相等与最终不同

`StemAgreement` reuses the infinite disjoint rows in `MadUpper` to
color the generic function. Its image agrees cofinally with every old
function. `AntiPromise → AntiDifferent` puts a function into a slalom
that is empty at zero and singleton elsewhere. `StemDifference`
obtains two functions for every family smaller than the final
cofinality. One agrees cofinally with each family member and one is
eventually different from each. The thresholds may vary by member.

`StemAgreement` 用 `MadUpper` 中两两不交的无限行给泛型函数着色，其像与
每个旧函数无穷多次相等。`AntiPromise → AntiDifferent` 用第零槽为空、
其余槽为单点的狭道编码旧函数。`StemDifference` 对小于最终共尾性的每个族
同时给出两个函数，一个与每个成员无穷多次相等，另一个与每个成员最终不同，
起点允许依成员而变。

### Galois–Tukey maps inside ZFC / ZFC 模型内部的 Galois–Tukey 映射

`InternalTukey` handles internal function graphs, image size, duality and
minimum transfer. `WidthRows → WidthTests → WidthRead` sends a slalom
to one Baire test. Each code in slot i is assigned a separate coordinate
of its finite word. The address of this coordinate is strictly above i,
so eventual difference from the test gives eventual avoidance of the
slalom. `WidthSupport` uses YesMetaZFC's increasing enumeration of the
positive slots to build the converse when the support is infinite.
`WidthMaps` obtains both maps by internal choice on the full spaces.

`InternalTukey` 处理模型内部的函数图、像集大小、对偶与最小值搬运。
`WidthRows → WidthTests → WidthRead` 将一条狭道送到一个贝尔空间测试函数。
第 i 槽中每个有限列编码各分配一个坐标，该坐标的地址严格大于 i，因而与
测试函数最终不同就能推出最终避开狭道。`WidthSupport` 在正宽度支撑无限
时调用 YesMetaZFC 的递增枚举做反向构造。`WidthMaps` 在整个内部空间上
用选择公理同时取得映射。

### Cofinalities and dense open sets / 共尾性与稠密开集

`SplittingNumbers` and `EventualNumbers` identify the predicates used in the
forcing calculations with the corresponding YesMetaZFC minima, including the
different tail conventions. `DenseMinima` through `DenseRegular` use the
non-density of the intersection of dense open sets of infinite subsets of ω
ordered by almost inclusion. They give ω < 𝔭 ≤ 𝔥 ≤ cf(𝔰) and regularity of 𝔥.
`DominatingCofinality` proves 𝔟 ≤ cf(𝔡) and transports Mildenberger's
𝔰 ≤ cf(𝔡). `SparseRefinement` and `DenseBounding` use the same spaced
endpoints as the splitting calculation to derive 𝔥 ≤ 𝔟.

`SplittingNumbers` 和 `EventualNumbers` 把力迫计算中的极小值与
YesMetaZFC 的定义对齐，处理两种尾部截断。对于按模有限包含排序的无限自然数集，
`DenseMinima` 到 `DenseRegular` 用稠密开集的交不稠密定义 𝔥，
证明 ω < 𝔭 ≤ 𝔥 ≤ cf(𝔰) 及 𝔥 的正则性。
`DominatingCofinality` 证明 𝔟 ≤ cf(𝔡) 并接入 Mildenberger 的 𝔰 ≤ cf(𝔡)。
`SparseRefinement` 和 `DenseBounding` 复用分裂数证明中的间隔端点得到 𝔥 ≤ 𝔟。

### Localization at varying widths / 变宽局部化

`LocalBlocks` applies YesMetaZFC's interval partition construction to the
eventual thresholds of a divergent width h. The codes in `LocalPrefixes`
and the slot injections in `LocalDigits` yield the internal Tukey map
`WidthCoding.local_reduction` from h-localization to k-localization for
arbitrary k. With both widths divergent the reductions run both ways.
`LocalCountable` handles a whole internally countable family by one injection
into ω. `RelationalMinima` minimizes definable covers using the same ordinal
argument as the distributivity number.

`LocalBlocks` 在趋于无穷的宽度 h 的尾部阈值上应用 YesMetaZFC 的区间划分。
`LocalPrefixes` 的前缀编码与 `LocalDigits` 的逐槽单射共同给出
`WidthCoding.local_reduction`，从 h 局部化归约到任意 k 局部化。
当两个宽度都趋于无穷时可作双向归约。`LocalCountable` 利用到 ω 的单射
同时处理整个内部可数族。`RelationalMinima` 复用分配数的序数极小化证明。

### Finite liminf / 有限下极限

`DifferenceFamily` codes subsets of ω by their finite restrictions.
`FiniteThreshold` chooses a single internal bound on all pairwise
separation thresholds and all capture thresholds in a finite family.
`NarrowSlots` uses a slot of width at most m after that bound.
Thus one slalom catches at most m members of the eventually different
family. `ContinuumCover` turns this into a lower bound of 𝔠 on the size
of a cover, and `FiniteLocalValues` produces the m+1 obstruction.
Neither m nor any finite set used in the proof has to be externally standard.

`DifferenceFamily` 把自然数子集编码为有限截段的序列。
`FiniteThreshold` 在模型内部同时界住有限族的逐对分离阈值和捕获阈值。
`NarrowSlots` 在界后取宽度至多为 m 的槽，推出一个滑道至多捕获最终不同族中的
m 个成员。`ContinuumCover` 据此给出覆盖大小的下界 𝔠，
`FiniteLocalValues` 构造大小为 m+1 的障碍族。证明对模型内的有限性成立，
不要求 m 或有限集在外部是标准的。

## Weak bounding with finite supports / 有限支撑的无界性保持

* `FrechetLinked → FrechetGood → FrechetPreservation` proves the one-step
  theorem. Given a countable Fréchet-linked cover and a function name, one
  old function works for every generic in which the name is a function.
  Any old real escaping this test also escapes the interpretation of the name.
* `BoundCutoff → BoundWitnesses → BoundRows → BoundSelection → WeakLimit`
  handles countable cofinality. Record each old graph and cutoff together,
  find an escape in each prefix and select simultaneously in the final model.
  Proper covering and countable directedness in the ground yield the contradiction.
* `WeakIteration → WeakSentence` uses the same internal induction, factor
  isomorphism and uncountable-cofinality reading as the countable support
  proofs. The sentence `WeakBounding.forced θ` says that all checked ground
  families which were countably directed and unbounded stay unbounded in
  every row. It does not assert that each new function has an old bound.

单步证明从可数个 Fréchet-linked 块得到每个名字的统一检验函数，选取在泛型之前。
极限步把旧函数和截点作为一对记入表中，在终扩张内部同时选取各前缀的逃逸见证，
再用可数覆盖和地模型的可数有向性对角化。后继步和不可数共尾极限复用共享的
分解同构与名字读取。对象句断言地模型中可数有向的无界族在每个阶段仍无界，
这与每个新函数都有旧上界的强保持性有别。

For a CH ground, `WeakBounding.one` uses the derived law for the old
Baire space. An injection into the checked first uncountable cardinal
supplies the upper bound for 𝔟. The lower bound is proved in the extension.

地模型满足 CH 时，`WeakBounding.one` 以旧的 Baire 空间为见证，
将其到首个不可数基数的单射搬入扩张，再在扩张内证明 𝔟 的下界。

### Eventually different and anti-localization forcing / 最终不同与反局部化力迫

`PromiseFilter` through `PromiseCover` treat conditions with a common stem
and a fixed bound on the size of the side condition. Rank the promises
and take the values persistent along a free ultrafilter, separately at
each rank. A finite intersection witnesses every finite subset of a limit
slot on a single original promise, so the width bound survives. A second
finite intersection deals with all the added digits of an extension.
`PromiseSentence` derives σ-Fréchet-linkedness and preservation in ZFC.
`PromiseValues` applies the result to the CH ground family at length ω₂.
In each extension 𝔭 = 𝔥 = 𝔟 = ℵ₁ < 𝔡 = 𝔯 = 𝔲 = 𝔦 = 𝔠 = ℵ₂.

`PromiseFilter` 至 `PromiseCover` 固定词干和边条件的大小上界。
先给承诺编号，再对每个编号沿自由超滤子取持续出现的值。利用有限交，
极限槽的任意有限子集可在同一个原承诺中实现，因而保留宽度界。
再对加强条件新添的全部位取有限交，即得到兼容性。
`PromiseSentence` 在对象 ZFC 中证明 σ-Fréchet-linked 及保持定理。
`PromiseValues` 将其用于 CH 地模型的 ω₂ 步迭代，得到上述同模型取值。

### Simultaneous splitting in finite support iterations / 有限支撑迭代中的同时分裂

* `BlockTests` → `BlockGround` → `BlockRows`. For each colour, require every
  subfamily with common upper bounds on the next occurrences of that
  colour to be countable. Spaced cutters under CH give an uncountable
  family with this property. At most countably many members fail to
  split some row of any given sequence of infinite sets.
* `BlockName` → `BlockPreservation` use a common possible reading on each
  Fréchet-linked piece. `BlockPrefix` reads the endpoints at a bounded
  stage. At cofinality ω, `BlockTrace` → `BlockLimit` group the positive
  decisions by their rows instead. The countable union is internal.
* `BlockIteration` → `BlockSentence` derive the preservation law at every
  stage. `BlockValue` and `BlockModels` compute 𝔰 = 𝔰ω = ℵ₁ jointly with
  𝔯 = 𝔠 = ℵ₂ for ED and anti-localization over CH.

在 CH 下用分段切割构造不可数族。对每种颜色，若一个子族中该颜色的下一次
出现位置有逐点公共上界，则该子族可数。因此对任意一列无限集，不能同时
分裂各行的成员至多可数。单步证明对每个 Fréchet-linked 分块控制名字的
可能读值。不可数共尾极限处将端点函数读回前缀，可数共尾极限处则把
肯定判定按阶段归类，在终模型中做可数并。保持定理覆盖所有内部阶段。
两种力迫的 ω₂ 步迭代都在同一扩张中给出上述分裂数与再分数的分离。

### Tight MAD families and finite blocks / 紧 MAD 族与有限块

* `MadBlockTest` → `MadBlockRows`. A family of nonempty finite blocks is
  live when it has a member above each cutoff disjoint from each given
  finite union of the almost disjoint family. Require all but countably
  many members of the latter family to contain some block of each fixed
  live family. The equivalent uniform gap test gives a single member
  meeting all rows of each countable sequence of positive sets.
* `MadBlockSeed` → `MadBlockGround`. The internal CH construction meets
  every earlier live requirement at every later stage. The seed excludes
  finite maximal partitions. `Mad.Blocks.derives_ch` gives the object sentence.
* `MadBlockCone` and `MadBlockLinked`. Below one condition of the given
  generic, decisions of the gap endpoint are dense for each finite list
  and cutoff. Each Fréchet-linked piece then has countably many possible
  positive reports. See also [Mejía, §3](https://arxiv.org/abs/1803.05102)
  for the relation of Fréchet-linkedness to preservation of MAD families.
* `MadBlockImage` → `MadBlockLimit`. At high cofinality read a code on
  the finite subsets of ω. At countable cofinality use
  `BlockSplitting.countable_by_rows`. `MadBlockIteration` through
  `MadBlockModels` derive the all-stage preservation statement and apply
  it to both ω₂-stage extensions.

称一个非空有限块组成的族为活跃的，如果对任意给定截点和有限多个旧成员，
都有一个块完全落在截点之后且避开这有限多个成员的并。要求每个固定的
活跃族都有如下性质，除了至多可数个例外，几乎不交族的每个成员都包含
其中一个块。这个要求等价于统一空隙检验，能推出单个成员同时命中所有正行。
在 CH 下，每一阶都处理全部仍然活跃的早期要求。单步保持先在泛型中选取
一个条件，使每个有限名单与截点的端点判定在其下稠密，再逐块使用
Fréchet-linked 性。不可数共尾极限读取有限块编码，可数共尾极限复用分裂族
的判定表分解。对象层定理给出同一族在每一阶段的保持及两个终模型的精确取值。

### Category on Baire space / 贝尔空间的第一纲理想

* `BaireCategory.meager_iff` (namespace `BaireCategory`) identifies the
  dense-open code with coverage by an internal sequence of nowhere dense
  sets. `CategoryWords`, `CategoryFusion` and `CategoryBaire` prove the
  Baire category theorem using indexed choice and the union of the words.
* `CategoryMinima` takes minima over actual families of subsets of ω^ω.
  `BaireCategory.code_family` selects all their codes internally.
* `CategoryProjection` → `CategoryCohen` → `CategoryLimit`. Colour each
  generic digit using an old function with infinite fibres. Lift arbitrary
  extensions of the coloured stem and meet each old dense row. Read all
  codes of a small family in one prefix to get the covering lower bound.
* `CategoryModels` uses eventual difference for the uniformity lower bound
  and obtains cov(ℳ) = non(ℳ) = 𝔠 = ℵ₂ for both ED and anti-localization.
  `JointResults` conjoins statements for the same history and generic.

这里用有限词的柱集刻画无处稠密，证明稠密开集编码与内部可数无处稠密覆盖
等价，并通过带指标选择证明贝尔纲定理。取最小值时量化的是实际的第一纲集族。
对一个小族同时选择编码，在同一个前缀中读取，再把下一步泛型的每位投影到
具有无限纤维的颜色，即可避开整个族。最终不同实数给出另一方向的下界。
两个模型在同一泛型下都满足 cov(ℳ) = non(ℳ) = 𝔠 = ℵ₂。

### Inclusion and category / 第一纲理想的包含序

* `CategoryUnion` interleaves countably many sequences of dense open sets.
  `CategoryBox` → `CategoryAvoidBox` assign to f a nowhere dense box. Given
  a meager set, countably many extension costs have one eventual bound.
  Every box contained in the set comes from a function below that bound.
* `CategoryOrder`, `CategoryMembership` give both internal Tukey maps
  and their duals. `CategoryBase` counts a cofinal family via the codes.
  `BaireCategory.derives_laws` in `CategoryLaws` proves existence of the
  minima, ℵ₀ < add(ℳ) ≤ 𝔟 ≤ non(ℳ) ≤ cof(ℳ) ≤ 𝔠 and
  add(ℳ) ≤ cov(ℳ) ≤ 𝔡 ≤ cof(ℳ) in ZFC.
* `CategoryFour` computes add(ℳ) = ℵ₁ < cov(ℳ) = non(ℳ) = cof(ℳ) = ℵ₂
  in the ED and anti-localization models.

可数并的证明合并内部稠密开集编码。给每个函数分配一个无处稠密的盒子，
再对每个第一纲集同时估计所有有限词进入各行的代价。如果一个盒子被包含，
原函数就最终受这个估计支配。由此构造从隶属关系到最终支配、从最终支配到包含关系的 Tukey 映射并取对偶，
用编码计算共尾基的大小。对象层给出上述 ZFC 不等式，在两个迭代模型中
四个取值与已有指标同时成立。

### Category identities / 第一纲理想的恒等式

* `CategorySplice` through `CategoryResponse`. For each meager X there
  is a meager set of bad patterns. Outside it, any fixed pattern enters
  every dense row after every finite initial change. A single function
  then bounds the lengths needed for the first n rows at trial n.
  A pattern and any eventual upper bound for its costs give a meager
  superset of X.
* `CategoryAdditivity` chooses one pattern for a small family before
  bounding its response functions. `CategoryCofinality` uses every pair
  from a nonmeager set and a dominating family.
  `BaireCategory.derives_identities` proves both ZFC equalities
  add(ℳ) = min{𝔟, cov(ℳ)} and cof(ℳ) = max{𝔡, non(ℳ)}.
* `CategoryHechler` combines the projection to Cohen forcing with
  𝔟 = 𝔠 and the additivity identity in the ω₂-stage Hechler model.

对每个第一纲集，除去一个第一纲的例外集后，剩下的每个实数即使任意
改写有限前缀，仍能进入每行稠密开集。选定这个实数后才确定代价函数，
记录第 n 次试验进入前 n 行所需的长度。对加性，先找一个共同实数再控制
所有代价。对共尾性，取非第一纲集与支配族的乘积。由此在 ZFC 中证明
上述两条恒等式。Hechler 模型还用到 Cohen 投影及已证的 𝔟 = 𝔠。

### Predicting dense requirements / 预测稠密要求

* `CategoryMoves` assigns a transition function to each code for a
  meager set. The transition at k extends the current word, decides
  digit k and visits the first k dense rows of the code.
* `CategoryEnvelope` and `CategoryPrediction` bound the possible
  states at trial n in advance. Predicting a finite restriction of the
  transition function now suffices even though the state depends on
  earlier trials. `CategoryBranch` takes the union inside the model.
* `CategoryMatching` turns a common eventual bound and a common cofinal
  matcher into a real outside a proposed small cover. `CategoryCapture`
  reuses the anti-localization addresses to obtain the matcher from
  one localizing slalom. `CategoryEstimates` transfers this to add(ℳ).

给每个第一纲集的编码指定一个转移函数。状态 k 处的转移延长当前有限串，
决定第 k 位，并进入前 k 行稠密开集。先控制第 n 次试验的所有可能状态，
就能预先编码所需的有限段。若预测在任意晚的试验中命中，每一行都会被
访问。在模型内部取并得到覆盖之外的实数。公共局部化束通过反局部化
证明用过的寻址函数给出这样的预测。

### The dual estimate / 对偶估计

`CategoryBudgets` fixes one sequence of lengths per eventual bound.
`CategoryPositive` uses the product of a dominating family and a family
matching every function cofinally often. Its image is nonmeager. Pair
this image with the dominating family once more to obtain a cofinal
base of the ideal. `CategoryHitReduction` obtains a matching family
from a localizing family by reversing the two anti-localization maps.

先为支配族中的每个函数选定长度序列，再与能无限次命中每个实数的函数族
取积，得到一个非第一纲集。将其与原支配族再次取积，就得到第一纲理想
的共尾基。反向使用反局部化归约的两个映射，可以从局部化支配族取得
所需的命中族。

### Eventual difference and category / 最终不同关系与第一纲理想

The argument follows the two matching steps in
[Cardona and Mejía, §5](https://arxiv.org/abs/2305.03248).
Here the dense rows are on Baire space.

* `CategoryProposals` to `CategoryPartial` turn ordinary cofinal
  matches into matches restricted to any infinite domain. At trial n
  select a coordinate above n which has not yet been used. The finite
  offer has more positions than there have been previous trials.
* `CategoryCrossing` and `CategoryTrials` use a first match to put
  all moves below the next envelope on an infinite set of trials.
  A double finite maximum ensures that two successive failures are
  impossible at a crossing. `CategoryTimed` uses the same recursion
  as the earlier bounded argument.
* `CategoryChallenges` to `CategoryEquality` use a second match on
  this set. For covering, choose a common response twice. For
  uniformity, take the square of one family and then its image.
  There is a Tukey reduction in the forward direction. The converse
  proved here concerns all ordinal bounds on the sizes of witnesses.

参照 Cardona 与 Mejía 第 5 节的两次命中论证，这里直接处理 Baire 空间的
稠密开集编码。先在任意无限坐标集上编码预测，每步用模型内的依赖选择
取一个未占用坐标。第一次命中保证能做正确转移的试验有无限多个，
第二次命中只需发生在这些试验中。覆盖数方向两次选取共同响应，
非第一纲数方向取同一族的平方再取像。正向是 Tukey 归约，逆向证明
每个内部序数给出的见证大小上界都能搬运。

### Splitting by fibers / 用纤维分裂

`CategorySplitting` → `CategoryReaping` → `CategorySimultaneous`.
For an infinite row the functions whose zero fiber fails to split it form a meager set.
A nonmeager family escapes the union of these exceptions for an entire countable sequence.
The backwards map to the ideal also gives cov(ℳ) ≤ 𝔯.

对每个无限行，零纤维不能分裂该行的函数组成第一纲集。非第一纲族能避开整个可数序列
的例外集之并，因而同一个零纤维同时分裂所有行。到理想的逆向映射同时给出 cov(ℳ) ≤ 𝔯。

### Keeping nonmeager sets / 保持非第一纲集

`TraceMeeting` → `CategoryOffers` → `CategoryTrace` → `CategoryWitness` →
`CategoryReading` → `CategoryPreservation` → `CategoryMiller` → `CategoryUniformity`.

`BaireCategory.derives_millerNonmeager` covers **every** internal row of
a countable support Miller iteration. For a name coding countably many dense open sets,
the first countable hull supplies possible finite words. Nonmeagerness chooses
one old real meeting all the live rows. The second hull contains the requests,
and the Miller trace master makes them predense. A row inactive at a condition
cannot be dense in a generic containing that condition. The separate CH application
`miller_uniformity` computes non(ℳ) = ℵ₁.

`BaireCategory.derives_millerNonmeager` 覆盖 Miller 可数支撑迭代的任意内部阶段。
给定稠密开集序列的名称，第一层可数初等子模型提供可能的有限词。用非第一纲性
选出一个同时命中所有可行行的旧实数，再将相应要求放入第二层初等子模型，
由现有 Miller 主条件使它们预稠密。若某行在条件下不可行，包含该条件的泛型
也不能把它解释为稠密行。最后单独使用地模型 CH 得到 non(ℳ) = ℵ₁。

### Pointwise slaloms / 逐坐标窄集

In `Narrow`, `Tests_d` stores the ground pairs (positive finite alphabet,
full space of slaloms for a positive divergent width). `Captured_d` asks
for pointwise capture of **every** bounded real in the extension by a
member of the checked space. Start with `SlalomTests`, then
`SlalomBudget`, `SlalomPacking`, `SlalomCodes` and `SlalomAbsorption`.
The individual lists pull back by YesMetaZFC's finite word theorem.
The sequence of their codes can be new and is captured using the
hypothesis on the prefix. `compose` applies this to two full embeddings.
`SlalomPrefix` uses the actual successor isomorphism and the reading
theorem at limits of uncountable cofinality. Neither case assumes CH.

在 `Narrow` 中，`Tests_d` 把正的有限字母表和给定宽度下的全体窄集配对，
宽度处处为正且趋于无穷，无须单调。`Captured_d` 要求扩张中每个受界函数
都被相应地模型空间中的某个窄集逐坐标捕获。先读 `SlalomTests`，再读
`SlalomBudget`、`SlalomPacking`、`SlalomCodes` 和 `SlalomAbsorption`。
YesMetaZFC 的有限序列定理只拉回单行。整串编码可能是新的实数，需要
前缀的保持性。`compose` 给出两步合成，`SlalomPrefix` 把它用于实际后继
同构，并处理不可数共尾极限的名称读取。两种情形都不需要 CH。

### Countable support and the Laver property / 可数支撑与 Laver 性质

`Narrow.derives` gives the object sentence `Narrow.forced θ` from
properness and the single-step Laver property of θ in intermediate
models. It covers every stage of every internal ordinal length, with no
CH hypothesis. `Narrow.preserves` consumes a derivation in an arbitrary
universe. `CheckedLaw.between` allows the ground test and its required
interpretation in the extension to be different formulas.

At countable cofinality, follow `SlalomQuotient` → `SlalomOptions` →
`SlalomEnvelope` → `SlalomHull` → `SlalomLimit`. Choose the next
predictor only after the diagonal window is wide enough for its index.
Three successive square bounds pay for this diagonal, for bringing it
back to the ground, and for the final diagonal over a countable hull.
`GuidedRequests` shares the proper iteration argument with ordinary
bounding. For background see [Goldstern, Tools for your forcing
construction kit, §6](https://dmg.tuwien.ac.at/goldstern/www/papers/tools.pdf).

`Narrow.derives` 从 proper 性和中间模型内的单步 Laver 性质推出对象句子
`Narrow.forced θ`，覆盖任意内部序数长度的每一行，无须 CH。
`Narrow.preserves` 在任意宇宙中使用该推导。`CheckedLaw.between`
允许地模型的检验条件与扩张里要满足的性质使用不同公式。

可数共尾极限的阅读顺序为 `SlalomQuotient` → `SlalomOptions` →
`SlalomEnvelope` → `SlalomHull` → `SlalomLimit`。每个索引都先等对角窗口
足够宽，再选择切换位置。三次平方估计分别用于商中的对角化、拉回地模型和
对可数初等子模型中的选择作最后一次对角化。`GuidedRequests` 与普通有界性
共用 proper 迭代证明。背景可参阅上面链接的 Goldstern 第六节。

### Perfect-tree iterations and the Sacks property / 完美树迭代与 Sacks 性质

`Sacks.derives_laver_iteration` and `Silver.derives_laver_iteration` use
`BinaryTree.captures`. A Sacks front keeps two extensions over each old
node. A Silver front leaves one new coordinate free and synchronizes the
others. In both cases a level of height n pays for at most 2·2ⁿ answers
on the next front, regardless of the height of that front.
`BinaryTree.crossing` charges coordinate i to its first responding stage.
This works even for nonmonotone widths tending to infinity.

`Narrow.derives_sacks` combines the Laver property with pointwise bounding.
For **each** old positive divergent width, every new real belongs pointwise
to some old slalom of that width. The internal statements
`Sacks.derives_sacks_iteration` and `Silver.derives_sacks_iteration` cover
every stage of countable-support iterations of arbitrary ordinal length.
They require no CH.

Sacks 树在旧层的每个节点上保留两个延伸，Silver 树统一固定中间各位，放开一个新位。
这样下一层所需的候选数只依赖旧层高度。按首次覆盖坐标的阶段分配宽度，无需单调性。
再由逐点有界性选出地模型中的字母表，得到任意序数长度的可数支撑迭代在每一行都满足
Sacks 性质。对每个旧的正发散宽度和扩张中的每个实数，都有一个相应宽度的旧 slalom
逐点捕获它，不要求 CH。

### Slaloms after the iteration / 迭代后的局部化族

`Narrow.old_slaloms` is the CH application of the Sacks property. It
counts the old reservoir by coding each slalom as a subset of ω × ω
and uses properness to preserve ℵ₁. The result `traceOne` still
quantifies over every real of the extension. See `PerfectLocalization`
in the Boolean library for the transfer to arbitrary divergent widths.

在 CH 地模型中把每个 slalom 编成 ω × ω 的子集，由 proper 性保持 ℵ₁。
`traceOne` 用一个大小至多为 ℵ₁ 的族逐点捕获扩张中的所有实数。主库的
`PerfectLocalization` 再把这个上界传给任意发散宽度。

### Laver property for the Laver iteration / Laver 迭代的 Laver 性质

`Laver.derives_laver_iteration` derives `Narrow.forced Laver.formula`
in ZFC. It quantifies over all rows of the countable-support iteration,
all old positive divergent widths, and every new real bounded pointwise
by an old alphabet. No CH is required.

1. `Laver.avoid_barrier` extracts the pruning argument of the properness proof.
   A barrier gives a dense mark. Its failure gives a pure refinement omitting
   that mark. `Narrow.pure_block` runs two internal finite inductions.
2. `Laver.visit` refines j+1 conditions at stage j and adds one child at
   the next stage. A map with infinite fibers visits each persistent trunk
   unboundedly often. `Laver.slow_fusion` takes their downward closure.
3. `Laver.finite_cover` proves predensity even when conditions overlap.
   `Narrow.windows` and `Narrow.cover_word` budget one digit per index.
   `Laver.table_capture` then supplies the hypothesis of the general
   preservation theorem.

复用 proper 性证明中的剪枝论证，对内部有限字母表和有限块做纯决定。第 j 轮只需
j+1 个候选条件，每次新增一个子节点。利用具有无限纤维的函数反复访问每个保留的树干，
得到处处无限分裂的融合树。有限覆盖允许条件重叠。每个坐标按首次覆盖它的阶段分配
宽度，每个条件贡献一个候选值。最终在对象 ZFC 中证明任意序数长度的可数支撑迭代
逐阶段具有 Laver 性质，无需 CH。

### Old reals and category / 旧实数与纲

`Narrow.derives_separated` uses the Laver property to prove that every
real in every row differs everywhere from some ground real. No size
assumption occurs here. `BaireCategory.old_reals` uses CH and properness
to count the old functions. It supplies the size bound for both Miller
uniformity and Laver covering. `BaireCategory.laver_cover` gives cov(ℳ)
= ℵ₁ in the ω₂ iteration. See `ConcreteLaverFour` for the joint theory.

利用 Laver 性质将新实数投影到地模型字母表，在旧 slalom 每一行外取一个字母，
得到与该实数处处不同的地模型函数。这一步无需 CH。再用 CH 与 proper 性控制旧实数族
的大小，分别用于 Miller 模型的非第一纲见证和 Laver 模型的第一纲集覆盖。

### Full Mathias forcing / 完整 Mathias 力迫

`Mathias.derives_laver_iteration` proves the Laver property at every
stage of an arbitrary ordinal countable-support iteration in ZFC. Each
factor uses all infinite reservoirs in the current intermediate model.

* `Mathias.fusion` refines one common tail for every sub-stem of a finite
  reservation. Indexed choice inside the model produces the sequence.
  The union of the reservations is infinite. `Mathias.align` proves
  predensity at each stage and exact stem recovery at sufficiently late stages.
* `Mathias.reject_next` uses the least new point to make a diagonal
  sequence of accepting children accept at the parent. In the absence
  of a pure accepting extension one can therefore thin out every such
  child. Fusion yields `Mathias.pure_decision` for any internal open set.
* `Mathias.block_rule` applies pure decision to arbitrary finite-alphabet
  tables. The same fusion now reads blocks with at most 2^j options at
  stage j. `Narrow.windows` schedules the blocks for each prescribed
  positive divergent width. `Narrow.derives` handles the limit steps.

这里每个中间模型都用自身全部无限尾集。先对一个有限保留集的所有子集共同缩尾，
再用内部带下标选择得到融合。若每个尾集都容许一个接受的直接后继，沿这些后继作
对角选择，利用新茎最小的新增点证明父茎也可接受。因此拒绝可逐层保持，融合给出对
任意内部开集的纯决定。第二次融合用同一机制读取有限块，第 j 轮候选数至多为
2^j。按任意给定的正发散宽度安排各块，最后由一般迭代保持定理得到对象 ZFC 推导。

### Pseudointersections and category / 伪交与范畴

`BaireCategory.Pseudo.derives_laws` proves 𝔭 ≤ add(ℳ) ≤ cov(ℳ)
with the first and last comparisons to 𝔭 explicit. For each f and
threshold k, use indices of words whose first digit m is greater than
k and which match f somewhere after m. Finite lists are handled by
extension, with cofinally many indices per word. A pseudointersection
now supplies one word for each dense row. Its first digit makes splicing
safe. `common_match` gives the resulting single real agreeing cofinally
with every member of the family. The category characterization by
eventual difference and the additivity identity finish the proof.

每个函数 f 和门槛 k 对应一组有限词的编号。要求首位 m 大于 k，且在 m 之后
与 f 至少有一点相同。逐次延长有限词可满足任意有限组要求，从而得到强有限交性。
在伪交中选取首位超过当前前缀长度的词，拼接时所有匹配点都能保留。由 Baire 定理
得到同时与全族无穷多次相等的函数。结合最终不同刻画和可加性恒等式得到
𝔭 ≤ add(ℳ) 及 𝔭 ≤ cov(ℳ)。

### Splitting over Laver trees / Laver 树上的分裂

`Laver.derives_omega_split : Derives ZFC Laver.singleSplit` proves
one-step preservation of each given ω-splitting family. For the
broader filter setting see [Chodounský, Guzmán González and Hrušák,
Proposition 27](https://www.matmor.unam.mx/~oguzman/MathiasLaver.pdf).
Here the trees split into infinitely many immediate successors.

* `LaverPaving` and `LaverColumns` track exact agreement on cones and
  the digits that a pure extension can make predense.
* `Laver.bounded_tree` in `LaverPaint` prunes a failed
  request. An unbounded union of option sets among the remaining
  children gives a hit of the chosen colour. Otherwise the finitely
  many options stabilize by internal induction. One bound then works
  throughout the pruned tree.
* `Laver.guard_hull` works for an elementary hull containing the
  club. It yields one master covering all its real tables, including
  a bounded alternative when a table can be forced finite.
  `LaverSplitRows` and `LaverSplitSentence` use both colours to
  preserve the original family without CH.

单步定理保持给定的整个 ω-分裂族。每个节点记录保持树干不变时可迫使命中的数字。
若所有充分靠后的直接子节点的选项并仍无界，指定颜色必有命中。否则用模型内的有限
归纳稳定选项，剪出一棵具有统一上界的树。融合时在锥上保留与原标签的精确一致性。
`Laver.guard_hull` 对包含相应 club 的初等子模型给出同一个主条件，处理模型中的
所有实数决定表。单步证明无需 CH。

### Splitting through countable support / 可数支撑下的分裂保持

`RowQuotient.split_of_adjacent` reduces preservation of a given
ω-splitting family to the adjacent interval test
`LiftedSplitSuccessors`. The test concerns a specified splitter over
the lifted hull. Ordinary properness alone does not supply it.

* `SplitPadding` through `SplitReadSeed` give a normal form for
  infinite subsets of ω in a lifted hull. A name may be finite in
  some generics. The extra entries on those cones cannot affect an
  infinite reading. One set of tables works for every initial segment.
* `SplitSchedule` interleaves dense sets in the hull with two-colour
  tests outside it. `GuardedAdvance` uses the ordinary dense name
  lemma and the quotient response lemma on the corresponding moves.
* `EnrichedThread`, `ThreadFusion` and `IntervalInduction` are shared
  by the trace and splitting arguments. The fusion uses the internal
  support bound at the supremum of the hull and the original
  YesMetaZFC proper iteration thread.
* `GuardedInduction` internalizes the splitting invariant for
  transfinite induction. `GuardedPreservation` applies it at the
  terminal row, where an active condition already lies in the generic.

`split_of_adjacent` 从相邻行的加强区间引理推出原 ω-分裂族在整条迭代中的保持。
该引理要求在提升的子模型上保留指定分裂实数。先把可能在部分锥上有限的名字规范化，
再把模型中的稠密集和依赖外部颜色的要求交错安排。极限步在子模型决定的支撑上界融合。
迹保持与分裂保持共同调用同一套内部递归、融合和序数归纳。最后在终行使用恒等投影，
使商中的可用条件直接给出泛型滤子中的见证。

### Laver splitting at every stage / Laver 迭代逐阶段保持分裂

`Laver.derives_splitting_iteration` proves in ZFC that every old
ω-splitting family survives at every stage of a countable support
iteration of Laver forcing. `Laver.preserves_splitting` specializes this
to an arbitrary ground structure. Neither statement assumes CH.

* `ChartName`–`ChartSelection` convert a table at the successor into
  a name for a chart on the next Laver order. The activating prefix
  belongs to the name. This matters for mixed names for trees.
* `LaverLiftedClub`–`GuardedForce` supply a club and a master with both
  colours available for the specified splitter in the lifted hull.
* `ChartGeneric`–`GuardedTransfer` read the chart in both directions
  via the two-step generic theorem. Live rows exclude the bounded
  alternative. Each colour can then be recovered in the original row.
* `LaverGuardedStep`–`LaverSplitIteration` verify the adjacent interval
  test and apply the countable support theorem.

在每个后继行把尾部命中表译成下一步 Laver 序上的名字，保留激活名字的前缀条件。
提升的子模型中有相应的闭无界集，可以同时满足主条件和两色要求。
两步泛型分解的正向用来排除有界分支，反向把两种颜色送回原来的行。
这样验证了相邻区间条件，进而对任意长度的可数支撑迭代应用保持定理。

### Small splitting in the Laver extension / Laver 扩张中的小分裂族

`Definable.old_family` transfers a small witness from a CH ground
along the given proper history. Its input and output properties can
differ. The Baire space arguments and `Laver.small_rows` share this
transfer. For Laver, the checked old power set of ω supplies one
ω-splitting family of size at most ℵ₁. Countable families cannot
even split all single infinite sets. The existing proof from
cf(𝔰) gives 𝔭 = 𝔥 = 𝔰 = 𝔰ω = ℵ₁.

`old_family` 将 CH 地模型中的小族沿给定的 proper 迭代送入扩张，
允许前后验证不同的性质。在 Laver 模型中，旧的 ω 的幂集同时分裂
每个新可数序列的所有行。结合可数族的下界和 𝔥 ≤ cf(𝔰)，
得到 𝔭、𝔥、𝔰 和 𝔰ω 同为 ℵ₁。

### Reflection of terminal sets of reals / 终模型实数集的反射

`RowTrace.reflect_family` works with countable support, proper rows
and bounded countable subsets of the length in the ground. In the
terminal extension suppose the checked ordinals satisfy ω < κ < γ,
κ and γ are regular, and the image of each strict prefix power set
of ω has size at most κ. Fix **any** new relation A on κ and the reals,
any binary relation Q on reals and any club in γ in that extension.

There is one stage in the club, of uncountable cofinality, such that
each of the κ sections of A restricted to that stage's reals is a set
of the intermediate extension. For every such real x and every section,
if some y in the section satisfies Q(x,y), there is also a witness in
the restriction. The input family itself need not occur early.

* `TraceTags`–`TraceRestriction` read a local real code and a positive
  membership decision. Agreement of the two generics on that row
  suffices to reconstruct the section in the earlier extension.
* `TraceStages`–`TraceApproximation` bound both supports and obtain
  increasing sections with the required union.
* `TraceContinuity`–`TraceReflection` work in the final model. Close
  each layer under both kinds of requests, intersect with the given
  club and use continuity at a stage of uncountable cofinality.
  The proof shares `small_layers` with the continuum calculation
  and `reflecting_schema` with the chain condition argument.

定理使用可数支撑、每行 proper 和地模型中长度的可数子集有界性。
在终模型中要求 ω < κ < γ，κ 与 γ 正则，各严格前缀的实数集大小至多为 κ。
对任意新出现的 κ 个实数集和二元关系 Q，任给终模型中的闭无界集，
可同时选出其中一个不可数共尾阶段。每个实数集在该阶段实数上的限制
都是该中间模型中的集合。对阶段中的 x，若某一截面中存在满足 Q(x,y)
的 y，则可在对应限制中找到见证。证明先把实数和成员关系的支撑一起截断，
再在终模型中对成员关系和存在见证同时取闭包。

### Distributivity in the Mathias model / Mathias 模型中的分配数

`Mathias.derives_distributivity` proves the forcing calculation of
𝔥 = ℵ₂ in ZFC. The history is full Mathias forcing with countable
support of length ω₂ over CH.

1. `DenseCone`–`DenseDiagonal` use the increasing enumeration of an
   arbitrary infinite B. Pull each dense set back to a family admitting
   literal refinements. An almost diagonal through these families
   maps to a common member below B. Thus the intersection is dense.
2. `MathiasDenseTrace`–`MathiasDistributivity` apply
   `RowTrace.reflect_family` to an arbitrary terminal sequence of
   families and the relation of infinite inclusion. A single later
   Mathias real is almost contained in a member from each section.
3. `MathiasDenseValue` supplies the regular cardinals and prefix size
   bounds from the CH calculation. The upper bound uses the existing
   proof of 𝔥 ≤ cf(𝔰).

在 CH 地模型上作 ω₂ 长可数支撑的全 Mathias 迭代。对任意无限条件 B，
先用递增枚举把稠密集拉回到整个偏序，再反射终模型中给定的族和无限子集关系。
下一步的同一条 Mathias 实数模有限地落在每一族的某个成员中。
送回 B 后得到稠密交的下界。结合已有的 𝔥 ≤ cf(𝔰) 和 𝔰 = ℵ₂，得到 𝔥 = ℵ₂。

### Groupwise density / 群稠密数

`Characteristics.Groupwise.derives_laws` proves in object ZFC that
𝔥 ≤ 𝔤 ≤ cf(𝔡) and 𝔤 is uncountable regular. The domains, partitions
and choices all live in the given structure.

* `Groupwise` represents a partition by its infinite set of endpoints.
  A member contains arbitrarily late whole blocks. `GroupwiseUnion`
  and `GroupwisePull` recover exact unions indexed by an infinite set
  and prove closure under regrouping. Compare the native
  `InfinitaryCombinatorics.Invariants.Groupwise`.
* `GroupwiseRoom`–`GroupwiseCofinality` cut a dominating family into
  cf(𝔡) smaller pieces. For a piece B take the infinite sets missing
  infinitely many windows [n,f(n)] of each f in B. Escape all pairwise
  maxima in B by one function g. Pack two unions of blocks so each
  [n,g(n)] meets at most one. Failure on both would bound g eventually.
* `GroupwiseMeet`–`GroupwiseLaws` show that the intersection of fewer
  than 𝔤 such families is itself groupwise dense and deduce regularity.

用无限端点集表示区间划分。先从包含任意晚的整块恢复由无限指标集确定的
精确并集，再证明对区间重新分组的封闭性。把支配族分成 cf(𝔡) 个小族，
对每个小族同时避开两两最大值，据此选出两组相隔足够远的区间，至少一组
对小族中的每个函数都留下无穷多个空窗。最后证明少于 𝔤 个群稠密族的交
仍群稠密，推出正则性。参见 [Blass and Rupprecht, §8](https://www.math.cmu.edu/~eschimme/Appalachian/BLASS.pdf#page=22)。

### Record values and groupwise density / 纪录值与群稠密数

`GroupwiseTrees.derives_miller` and `GroupwiseTrees.derives_laver`
give 𝔤 = 𝔠 = ℵ₂ in the respective countable support iterations
of length ω₂ over CH. Both prove the stronger diagonal statement
for arbitrary terminal ℵ₁-indexed sections answering all interval
requests. The proof of the lower bound only needs this property.

* `RecordTree` checks the pruning criterion for both actual orders.
  `RecordDigits` uses strict record values because a Miller path
  can drop to a small digit between splits.
* `RecordSteps` and `RecordIntervals` choose a partition in the
  intermediate model. One answer controls arbitrarily high choices
  at each split, including the whole path to the next split.
* `RecordPrune`–`RecordReal` give an infinite set of records almost
  contained in a member of each old family. The set is read from the
  generic filter in the terminal model.
* `RecordTrace`–`RecordModels` reflect the new sections together
  with the interval requests. The next factor supplies a diagonal.
  This also gives a continuum lower bound via 𝔤 ≤ 𝔠.

对两种树都截取泛型分支上严格超过此前所有数字的纪录值。Miller 树的
两个分裂点之间允许出现很小的数字，只控制纪录值就能保留整段。先把
每个分裂点要求的延伸长度和数字上界纳入同一划分，再以终模型中新族
的反射截面选取区间。下一步泛型给出的同一个无限集，模有限地落在
每个截面的一位成员中。结合旧的前缀密度估计得到 𝔤 = 𝔠 = ℵ₂。

### Silver parity and reaping / Silver 奇偶编码与不可分裂数

* EN: `SilverParity`–`SilverSplitter` compute the parity of an internal initial
  segment by recursion. Toggle a free bit below a late point of an old
  infinite set to obtain either parity. The even-prefix real splits every
  such set. `Definable.supported_prefix` and `Silver.lower` give the final
  cofinality of the length as a lower bound on 𝔯 for lengths of uncountable
  ground cofinality. `Silver.derives_reaping` specializes to 𝔯 = 𝔠 = ℵ₂
  for the countable-support iteration of length ω₂ over CH.
* 中文：在模型内部递归计算前缀奇偶性，在旧无限集的足够晚端点之前翻转一个自由位，
  从而强制任一颜色。偶前缀集同时分裂每个旧无限集。对地模型中共尾度不可数的长度，
  终模型中任何小于该长度终模型共尾度的实数族，都可在同一前缀读取其成员。
  所以下一个 Silver 坐标给出 𝔯 的下界。CH 下做 ω₂ 步可数支撑迭代得到 𝔯 = 𝔠 = ℵ₂。
* Background / 参考：[Sobota–Zdomskyy, Corollary 6.5](https://dmg.tuwien.ac.at/zdomskyy/measures_forcing_01.pdf#page=18).

### Sacks and P-points / Sacks 与 P 点

* EN: `PPointBatches`–`PPointPlay` turn finite requests into a single
  internal play. At cutoff n the schedule contains a reply to every state
  reached earlier. Apply `PPoint.level_diagonal` to the finite sets of
  targets at those levels. Each chosen cutoff leaves the next state's
  tail valid. The transition relation need not be transitive.
* EN: `SacksSide`–`SacksDecisions` choose one side of a name on a cone,
  amalgamate the finite front and fuse the play. `Miller.pbase_all_for`
  supplies the shared limit proof. `Sacks.derives_pbase_iteration`
  preserves every checked P-point base at every internal stage without CH.
  `Sacks.derives_small_point` uses CH to start with a base of size ℵ₁
  and computes 𝔯 = ℵ₁ at the ω₂ stage.
* 中文：先在模型内对每个截点列出先前所有可能状态的有限批回应，
  用已有的 P 点对角引理为这些有限批目标选一个共同见证。选到的每个截点
  都为新状态留出满足后续要求的尾部，转移关系无须传递。对 Sacks 名称，
  先在某个锥内固定颜色，再合并有限层上的子树并融合。
  可数支撑的极限证明与 Miller 共用。保持每个旧 P 点基的定理适用任意内部长度，
  无须 CH。CH 用于起点构造，在 ω₂ 步扩张中得到小 P 点基及 𝔯 = ℵ₁。

### Trace preservation in the Sacks and Silver iterations / Sacks 与 Silver 迭代中的保持

* `RowQuotient.Guides` isolates the factor requirement used in the Miller proof. In the intermediate extension the schedule can lie outside the lifted hull. `BinaryTraceGraft` reflects each prescribed graft, `BinaryTraceFront` performs finite induction in the suborder, and `BinaryTrace` fuses the local requests.
* `BinaryPreservation` gives `derives_hit_iteration`, `derives_tight_iteration`, `derives_splitting_iteration` and `derives_nonmeager_iteration` for both forcings. These apply at every stage without CH. `MadTraceValue` uses CH to choose the original small family and proves 𝔞 = ℵ₁ against all competing MAD families in the terminal extension.
* `RowQuotient.Guides` 抽出了 Miller 证明对单步因子的要求。中间扩张中的请求表可以在提升的初等子模型之外。先逐次反射嫁接，再在子序内做有限归纳，最后融合整列请求。
* `BinaryPreservation` 对两种力迫逐阶段证明单成员对角化、tight MAD、ω-分裂族及非贫集的保持，均不需要 CH。`MadTraceValue` 在 CH 下选出原始小族，在终模型中对任意竞争的 MAD 族证明下界，得到 𝔞 = ℵ₁。

### Internal fair-coin measure / 模型内部的公平硬币测度

* `CantorClopen` represents a binary sequence by its support in 𝒫(ω). For a clopen A decided by the first n bits, `CantorMass.start` tests μ(A) ≤ 1/|D| by an injection of D × (A ∩ 𝒫(n)) into 𝒫(n). `free_bits` transports this calculation to every higher level. Sizes, injections and levels all belong to the same model.
* `CantorCoding` and `CantorCompact` transport YesMetaZFC's `cantor_compact_l` using the characteristic map. `CantorNull` defines light opens by testing every clopen subset. `Null_d` requires an open cover of bound 2⁻ᵏ for every k ∈ ω.
* `CantorSeries` proves the geometric tail and limsup bounds. `CantorMass.derives_laws` in `CantorIdeal` gives the proper σ-ideal containing all countable sets and the limsup test in object ZFC.
* `CantorClopen` 用二进制序列的支撑把点表示为 ω 的子集。若前 n 位决定开闭集 A，`CantorMass.start` 用从 D × (A ∩ 𝒫(n)) 到 𝒫(n) 的单射验证 μ(A) ≤ 1/|D|。`free_bits` 把计数传到更高层。所有有限集、单射和层级都在同一模型内。
* `CantorCoding`、`CantorCompact` 通过特征函数调用 YesMetaZFC 的 `cantor_compact_l`。开集的测度上界要检验它的每个开闭子集。`Null_d` 要求对每个 k ∈ ω 都存在测度至多 2⁻ᵏ 的开覆盖。
* `CantorSeries` 证明几何尾和与上极限的估计。`CantorIdeal` 的 `CantorMass.derives_laws` 在对象 ZFC 中给出包含一切可数集的真 σ-理想和上极限判据。

### Clopen tests and localization / 开闭集检验与局部化

* `CantorPacking` through `CantorCharacterization` prove the clopen test characterization in ZFC. A maximal disjoint family of expensive clopen pieces is finite. Remove a sufficiently deep layer, carry the remaining open set to the next budget, then add a fresh small cover. Any point missed on a tail would retain a whole cylinder until that cylinder is removed.
* `CantorMass.derives_clopenTests` gives a countable clopen algebra and tests of cost at most 2⁻ᶠ⁽ⁱ⁾ for every f ∈ ω^ω. For f(i) > i the sets covered infinitely often are null. `CantorMass.to_local` uses two internal maps to reduce (𝒩, ⊆) to localization for any width. At each row it counts only the clopens meeting the row budget. Compare Cardona–Mejía, [Localization and anti-localization cardinals](https://arxiv.org/abs/2305.03248), §4.
* `CantorPacking` 至 `CantorCharacterization` 在对象 ZFC 中证明开闭集刻画。两两不交且测度超过给定下界的开闭集只能有有限多个。取极大族后截去足够深的一层，把余下的开集与新的小开覆盖一起计入下一行。若一点在某个尾段都未命中，它的整个柱状邻域就会一直保留到被截去的那一行，矛盾。
* `CantorMass.derives_clopenTests` 给出可数开闭代数。对任意 f ∈ ω^ω，零测集有逐项测度至多 2⁻ᶠ⁽ⁱ⁾ 的开闭集上极限覆盖。若 f(i) > i，逆向也成立。`CantorMass.to_local` 用模型里的两个映射把 (𝒩, ⊆) 归约到任意宽度的局部化系统，每行只合并满足预算的开闭集。

### From localization back to null sets / 从局部化回到零测集

* `CantorColumns` assigns disjoint blocks of k bits to the possible answers at a row. Clearing one block sends each word avoiding every cell to a word in just that cell. `CantorExclusive` reconstructs the word from the output and k bits. `CantorExceptions` uses the disjoint images to bound the exceptional answers by 4ᵏ per clopen whose residual measure exceeds the row threshold.
* `CantorSchedules` takes k = i + 1 and reserves k · 4ᵏ slots for the first k clopen codes. `CantorEscape` uses internal indexed choice and compactness on a closed positive complement. A real escaping the slalom selects a limsup meeting that complement. Together these give `CantorMass.from_local`. `InternalComposition` composes maps even when the ambient domains differ.
* `CantorNumbers` through `CantorCross` define the four minima, compare incidence with inclusion and use prefix coding for the cross inequalities. The root consumer `Forcing.Boolean.CichonDiagram` combines the two reductions with the existing change-of-width theorem.
* `CantorColumns` 在每行给每个可能答案分配互不相交的 k 个比特。把一组比特清零可将避开所有柱状集的字送到只落入该柱状集的字。`CantorExclusive` 用输出和 k 个比特还原原字。`CantorExceptions` 由像两两不交得到计数上界，对余下测度超过阈值的每个开闭集，例外答案最多 4ᵏ 个。
* `CantorSchedules` 取 k = i + 1，给前 k 个开闭集编码留出 k · 4ᵏ 个位置。`CantorEscape` 在正测闭集上用内部依赖选择和紧致性，证明逃出 slalom 的实数选出的上极限与该闭集相交，从而得到 `CantorMass.from_local`。`InternalComposition` 处理环境定义域不一致的映射复合。
* `CantorNumbers` 至 `CantorCross` 定义四个最小基数，比较隶属关系和包含关系，用前缀编码证明交叉不等式。根工程的 `Forcing.Boolean.CichonDiagram` 将两个归约与已有变宽度定理结合。

### The Laver property and null covers / Laver 性质与零测覆盖

`CantorMass.derives_null` uses the Laver property at each stage to
cover Cantor space by bodies of old thin prefix tables. `CantorAlphabet`
bounds the codes of finite prefixes before forcing. `CantorImage`
transports exactly the finite power sets and proves the cost bound
for the new bodies. `CantorMass.small_cover` combines this with CH
in the ground and properness to get cov(𝒩) = ℵ₁, witnessed by closed
null sets.

`CantorMass.derives_null` 逐阶段使用 Laver 性质，以旧的稀疏前缀表在扩张中
定义的路径集覆盖 Cantor 空间。`CantorAlphabet` 在地模型中为有限前缀的编码
选取上界。`CantorImage` 搬运内部有限幂集，并验证新路径集的测度估计。
`CantorMass.small_cover` 再用地模型的 CH 与 proper 性，得到由闭零测集见证的
cov(𝒩) = ℵ₁。

### Splitting modulo null sets / 零测集与分裂

`CantorFixed` bounds cylinders on sparse sets of coordinates and
shows that agreement on a tail of any fixed infinite set is null.
`CantorUnsplit` uses both eventual colours. `CantorSplitting` constructs
the internal Tukey reduction to reaping and shows that each positive
family is ω-splitting. One real splits all rows at once.

`CantorFixed` 估计任意稀疏坐标上的柱状集，证明在固定无限集的尾部与指定
模式一致的实数组成零测集。`CantorUnsplit` 合并两种最终常值情形。
`CantorSplitting` 构造到再收割关系的内部 Tukey 归约，并证明任何正外测度族
都能用同一实数同时分裂给定序列的所有行。

### Centered forcing and null tests / 中心化与零测检验

`Centered.derives_noRandom` proves in object ZFC that a poset with
a dense union of countably many centered sets adds no random real.
The formula fixes an arbitrary ground injection from the finite
subsets of ω into ω. Every real in the extension has a ground
predictor that guesses the code of its first i+1 bits for cofinally
many i. `Centered.null_test` bounds the resulting limsup by a
geometric series. The forcing calculation reuses `Bounding.name_table`
and `Stem.colors`. A piece gives a common possible letter, with
the deciding condition allowed to depend on the starting condition.

`Centered.predict_limit` only requires σ-centeredness of proper
initial segments at limits of uncountable cofinality, together with
the indicated support and properness assumptions on the last row.
`Centered.small_cover` specializes this to length ω₂ over CH.

`Centered.derives_noRandom` 在对象 ZFC 中证明，若可数多个中心族的并稠密，
则该力迫不添加随机实数。固定地模型中任意一个有限自然数集的单射编码。
扩张中每个实数都有地模型预测函数，在共尾多个 i 处猜中前 i+1 位的编码。
`Centered.null_test` 用几何级数估计相应的上极限。力迫证明复用
`Bounding.name_table` 和 `Stem.colors`。每个中心族提供一个共同的可能值，
决定这个值的加强条件可以随起始条件改变。

在不可数共尾的极限，`Centered.predict_limit` 对真前缀要求 σ-中心化，
另对末行使用支撑与 proper 性条件。`Centered.small_cover` 将此应用于
满足 CH 的地模型上长度为 ω₂ 的迭代。

### Centered prefixes of stem iterations / 带茎条件迭代的中心化前缀

`Centered.derives_initial` applies to finite support iterations of
`Stem.formula` with `Stem.FreeSide`. Every prefix indexed by an ordinal
of cardinality at most the ground continuum has a dense union of
countably many centered pieces. Read `StemDecision` for the predicate
on rows, `StemJointName` for the maximum principle preserving the stem,
`StemInduction` for density and directedness, and `FinitePatterns`
and `StemCentered` for the countable coloring. All finite sets of
coordinates and intersections are computed in the model.

`Centered.hechler_cover`, `ed_cover` and `anti_cover` give cov(𝒩) = ℵ₁
after ω₂ steps over CH. Only the proper prefixes use the size bound.
The reserve constraint of localization forcing does not have the
free side condition used here.

`Centered.derives_initial` 适用于满足 `Stem.FreeSide` 的带茎力迫有限支撑迭代。
若前缀长度的基数至多为地模型连续统，该前缀就有可数多个中心族的稠密并。
`StemDecision` 定义行标记，`StemJointName` 用最大值原理保持茎，
`StemInduction` 证明稠密性和向下有向性，`FinitePatterns` 和
`StemCentered` 完成可数着色。坐标集和有限交都按模型内部的有限性处理。

`Centered.hechler_cover`、`ed_cover`、`anti_cover` 给出 CH 地模型上
迭代 ω₂ 步后的 cov(𝒩) = ℵ₁。长度限制只用于真前缀。
局部化力迫的预留条件不满足这里的自由合并要求。

### The measure algebra / 测度代数

`CantorMass.derives_complete` works with measurable representatives
modulo null sets. It proves closure under differences and countable
unions, ccc, existence of arbitrary suprema and preservation of a
dyadic upper bound from all finite subunions to the supremum. Start
with `Meas_d` and `Almost_d` in `CantorMeasurable`. The approximation
and compactness argument in `CantorConvergence` controls the error of
a finite subcover. `CantorSupremum` samples one representative per
occupied clopen ball and scale. A supremum is represented by a
countable subunion, even for uncountable families.

`CantorMass.derives_fatou` is the indicator version of Fatou's lemma.
A cofinal sequence of dyadic bounds with arbitrarily small extra
errors bounds the liminf. All indices and countability witnesses are
internal to the model.

`CantorMass.derives_complete` 以模零意义下的可测集为代表，证明差与
可数并的封闭性、ccc、任意上确界的存在和从有限子并到上确界的二进上界传递。
从 `CantorMeasurable` 的 `Meas_d`、`Almost_d` 读起，`CantorConvergence`
用紧致性控制有限子覆盖的误差，`CantorSupremum` 按开闭集和精度选取代表。
任意大集合族的上确界都有可数子并为代表。

`CantorMass.derives_fatou` 是指标函数版 Fatou 引理。若在共尾多个位置
可把附加误差取得任意小，则下极限仍满足原有的二进上界。下标和可数性见证
全部取自模型内部。

### Random points and tree pruning / 随机点与树的剪枝

`RandomGame.derives_games` and `RandomGame.derives_response` are
object ZFC theorems. A request at a position allows a set of replies,
each giving an unbounded sequence of children. Two requests can be
strengthened together. A marked measurable charge can be retained
on all children by making a request.

* `RandomReply` through `RandomSaturation` construct exceptional
  sets with measure at most 2⁻ᵏ whenever every finite union of charges
  at one position has that bound. A reply fails at the liminf of
  its children's exceptional sets. One reply works for a finite batch,
  so Fatou's lemma controls the whole batch. The maximal profile
  argument uses `FiniteCharacter.maximal_of_limits`.
* `RandomMenu` and `RandomGame` use countable representatives of
  Boolean suprema. Outside the exceptional set and a null set, one
  of a countable menu of replies has infinitely many good children.
* `RandomHull` through `RandomResponse` choose one parameter before
  taking the hull. For any point random over that hull and every
  sequence of starts in it, some index k works. The menu and the
  children can be taken inside the hull. The requests can vary during
  play. The fusion of a particular tree forcing is a separate step.

在一个位置可以同时加强两个要求。每个答复给出无界多个后继。标记的可测集
可由一个要求传给所有后继。若同一位置的任意有限个标记之并的测度至多为
2⁻ᵏ，则由 Fatou 估计和极大化得到同样小的例外集。用测度代数上确界的
可数表示为每个要求选择可数多个答复。在例外集和一个零测集外，至少有
一个答复保留无穷多个可用后继。对初等子模型上的随机点和子模型内任意
起点序列，可选取一个精度 k，并在子模型内持续选择答复及后继。
两个对象 ZFC 定理处理剪枝选择，具体力迫的融合另行证明。

### Random tests in extensions / 扩张中的随机性检验

`RandomCode.derives_coding` fixes a countable alphabet and a
partition into cofinal columns. A subset of Cantor space is null
exactly when one real codes clopens of cost at most 2⁻⁽ⁱ⁺¹⁾ whose
limsup on **each** column contains the set. The alphabet and the
partition survive check images. The point can be old even when
the test is new.

`RandomDecisions` through `RandomReadback` link this criterion to
arbitrary forcing names. `read_all` supplies a ground decision table
for every real of the extension. `misses_of_reader` characterizes
passing one test by a tail of one column avoided at all generic
decisions. This separates the reading argument from the subsequent
preservation proof.

`RandomCode.derives_coding` 固定一个可数编码表和共尾列划分。
康托空间的一个子集零测，当且仅当存在一个实数编码一列测度至多
2⁻⁽ⁱ⁺¹⁾ 的开闭集，使每一列的上极限都覆盖该子集。编码表和列划分
经标准嵌入仍有效，检验本身允许是扩张中的新实数。

`read_all` 为扩张中的任意实数提供地模型的决定表。
`misses_of_reader` 将通过一次检验等价地写成在某一列的某条尾段上，
泛滤子中的所有决定都避开给定点。读名与保持性证明因此可以分开使用。

### Random-point masters for Miller and Laver / Miller 与 Laver 的随机点主条件

`RandomTree.derives_treeLaw : Derives ZFC treeLaw` treats both
orders. Fix any absolute alphabet and cofinal partition as in
`RandomCode`. One parameter works for all appropriate elementary
hulls N. If x passes every test in N, take any internal sequence in
N of triples (pₖ, Hₖ, ℓₖ) of conditions, decision tables and natural
numbers. Some k admits an N-master q ≤ pₖ with both properties.

* Every stronger condition avoids x in every decided digit of Hₖ
  from k onward on the first ℓₖ columns.
* For each table in N, densely below q one can fix a column with
  the same avoidance from k onward. This column may vary by branch.

`RandomFlags` through `RandomSurvivors` instantiate the pruning
game with one charge per index. `RandomFront` through
`RandomProjection` use internal indexed choice and project the
enriched fronts to `Miller.Run`. The Laver projection keeps
immediate successors. `RandomFrontMeet` through `RandomSafe` go
past both a barrier and an installation level to transfer a digit
decision from an arbitrary refinement. `RandomInitial` through
`RandomTreeLaw` quantify over the initial sequence. This theorem
supplies the single-step input for iteration.

`RandomTree.derives_treeLaw` 在对象 ZFC 中同时处理两种偏序。先固定
`RandomCode` 的编码表和共尾划分，再选一个适用于所有相关初等子模型
N 的参数。若 x 通过 N 中的每个测试，则对 N 中任意由条件、决定表和
自然数组成的内部序列 (pₖ, Hₖ, ℓₖ)，存在 k 及 N 的主条件 q ≤ pₖ。
从下标 k 开始，q 的所有加强在 Hₖ 的前 ℓₖ 列决定的数字都避开 x。
对 N 中每张表，稠密地可以固定一列也从 k 开始避开 x，这一列允许随分支改变。

剪枝博弈在每个下标至多收取一个开闭集的测度。内部带指标选择产生带有
测试列表的前沿，忘掉列表后直接使用 `Miller.Run`。Laver 情形逐层保留
直接后继。任意更强条件的数字决定都能在越过稠密集屏障和测试安装层的
一个更晚前沿上读出。这个定理提供迭代所需的单步结论。

### Positive outer measure / 正外测度保持

`RandomPreservation.derives_step : Derives ZFC step` proves that
one Miller or Laver extension preserves every old set of positive
outer measure. No measurability hypothesis is imposed on the set.
The null ideal and Cantor space in the conclusion are computed
anew in the extension. `RandomEscape` uses a constant trial to
obtain dense avoidance. `RandomPositive` applies it to the table
of a putative new cover, even one chosen after the old set.

`RandomIteration.master_iff` gives an internal forcing formula for
preserving a random point over the lifted hull. `read_seed`
chooses a uniform supply of readers on all member prefixes. A
function in a lifted hull can be new, but its reader is checked
and lies in the original hull by the ground trace theorem.
`master_zero` initializes this criterion at the empty iteration.

`RandomPreservation.derives_step` 在对象 ZFC 中证明 Miller 或 Laver
单步扩张保持每个旧正外测度集。原集合可以不可测，结论中的康托空间和
零测理想在扩张中重新计算。常值试验给出稠密避开条件，适用于根据整个
旧集合选出的新覆盖。

`RandomIteration.master_iff` 将随机点在提升的初等子模型上的保持性
写成内部力迫公式。`read_seed` 一次为子模型中的全部前缀准备读取函数。
提升后的检验函数可以是新的，其判定表则由地模型迹定理拉回原子模型。
`master_zero` 处理空迭代。

### Finite realization over a prefix / 前缀扩张中的有限实现

For a linked pair of rows C and D, a trial for D consists of an
old condition, a decision table and a finite set of initial columns.
`RandomIteration.shift_seed` prepares the following operation on
every such pair in the hull. The input sequence can be new in a
still earlier prefix extension.

* Insert a new test in the next unused column. Each index still
  tests only one clopen event.
* Project the conditions to C. For each projected trial produce
  a clean C-table K and a C-name for a sequence of active D-trials.
  `pledge` proves that K reads a single real approximated by those
  trials. At a prescribed index i the trial is a common upper
  bound in the given dense set. Fixing i digits before entering
  the dense set avoids requiring it to be open.
* `pass_trial` keeps these choices in the hull even for a new
  input sequence. If trial n succeeds for K, `realize_window`
  gives avoidance on [n,k) for every continuation trial k. These
  are the finite windows used for composition and fusion.

对有投影的两行 C、D，D 上的试验由旧条件、判定表和初始列数构成。
`RandomIteration.shift_seed` 同时为子模型中的所有这样的行准备变换。
输入序列可以来自更早的前缀扩张。先用下一列安装新检验，每个下标仍只
测试一个开闭事件。然后投影条件，对每个试验给出 C 上的判定表 K 和一串
活动 D 条件的名称。`pledge` 证明这一串试验有限实现 K 读出的同一个实数。
指定下标 i 的试验落在给定稠密集，且是所有试验的共同上界。先决定 i
个数字再进入稠密集，因此不要求它向下封闭。`pass_trial` 保证新序列
也保留子模型内的选择。如果第 n 个投影试验成功，`realize_window`
对每个后续试验 k 给出区间 [n,k) 上的避开结论，供复合与融合使用。

### Random points over intervals / 区间上的随机点

`RandomIteration.Interval` starts with an exact prefix master and
a name for an element of the quotient. Its other input is a trial
sequence in the lifted hull. `advance` projects it and obtains a
name for a continuation. In the final extension `uniform_tail`
turns successes at every finite cutoff into one successful index
for the entire old window and a missed column for the new test.
The index need not have been fixed before forcing. `combine`
composes two strict intervals. `stages` is internal ordinal
induction with the adjacent and limit cases as separate premises.

`RandomIteration.Interval` 从前缀主条件、商力迫元素的名称和提升子模型
内的试验序列出发，要求精确保留前缀。`advance` 投影试验并选取后续
序列的名称。`uniform_tail` 在最终扩张中将各个有限截段的成功合成为
原序列的一个全程见证，同时给新增检验留出一列。见证下标可以依赖泛型。
`combine` 合成两个严格区间。`stages` 在模型内部作序数归纳，分别接收
相邻步和极限步。

### Countable support fusion for random points / 随机点的可数支撑融合

`RandomIteration.of_adjacent` reduces preservation on strict
intervals of an arbitrary internal countable support iteration to
the adjacent case. At a limit, actual indexed choice in the model
selects a sequence of masters, quotient names and lists. The same
name meets the scheduled dense set and bounds the next list.
`RowQuotient.fuse_schedule_with` exposes acceptance of every anchor
at the YesMetaZFC fusion, including when sup(N ∩ γ) < γ. For each
internal cutoff d, a later pivot succeeds vacuously above d.
`Aligned.propagate` uses the definable transitive implication on the
sequence to carry this back across nonstandard gaps. One more
transition yields both a single witness for all digits and a missed
column for the scheduled test. See `Aligned.whole` and `fuse`.

`RandomIteration.of_adjacent` 把任意内部长度的可数支撑迭代的严格区间
保持性归约到相邻步。极限处在模型内用带下标选择选出主条件、商名称与
试验序列，同一个名称命中指定稠密集并作为下一串试验的上界。
`RowQuotient.fuse_schedule_with` 复用 YesMetaZFC 的融合和支撑控制，
逐下标取回每个商名称的实现，也允许 sup(N ∩ γ) < γ。固定任意内部有限
截点 d，在较晚的指定下标上窗口为空。`Aligned.propagate` 用可定义
传递关系跨过非标准间隔。再读一次相邻转移，同时得到对所有数字有效的
单一见证和指定检验漏掉的一列，见 `Aligned.whole` 和 `fuse`。

### Successor transfer of random points / 随机点的后继传递

`RandomIteration.stage_seed` chooses, before forming the hull, a
single parameter for the interval theorem at any stage. The factor
hypothesis is proved by `miller_factor` and `laver_factor`. Follow
`send_table` for transport of decisions, `force_reply` for the
single mixed suffix name and `transfer` for recovery of the selected
trial and all missed columns. `RowQuotient.recover_rows_with_cut`
identifies the first generic with the actual prefix restriction,
so the prefix embedding carries the selected graph entry to the
final extension. The previous `recover_rows` interface is retained.

`RandomIteration.stage_seed` 在取子模型前选定一个参数，控制指定阶段
的全部严格区间。`miller_factor` 和 `laver_factor` 验证因子条件。
`send_table` 传递判定表，`force_reply` 同时实现主条件与窗口保护，
`transfer` 取回选中的试验和各检验漏过的列。新接口
`RowQuotient.recover_rows_with_cut` 证明两步分解中的第一个泛型就是
实际的前缀限制，所以前缀嵌入能把所选图项送进终扩张。仍保留
`recover_rows` 的原签名。

### Positive outer measure at every stage / 逐阶段保持正外测度

`RandomIteration.derives_miller` and `derives_laver` are ZFC proofs
for arbitrary internal countable support lengths. For a ground
subset of Cantor space of positive outer measure, the checked set
has positive outer measure against *all* new null covers. No CH or
measurability is assumed. `RandomStart` uses a constant trial at
zero. A missed column throughout a generic yields a cone by meeting
the definable set of failures if it were dense. `RandomCone` picks
the point after the table enters the hull. `RandomIterationLaw`
also treats the empty stage. Only the application in
`RandomUniformity` uses ground CH to get non(𝒩) = ℵ₁.

`RandomIteration.derives_miller` 和 `derives_laver` 在对象 ZFC 中
处理任意内部长度的可数支撑迭代。旧 Cantor 空间的每个正外测度子集
在扩张里仍有正外测度，量化所有新零测覆盖。无需 CH 或可测性。
`RandomStart` 在零行使用常值试验。若泛型滤子漏掉一整列，但没有
任何锥保证漏掉这一列，则可定义的失败条件集稠密，矛盾。
`RandomCone` 在判定表进入子模型后取点，`RandomIterationLaw`
单独处理空阶段。仅在 `RandomUniformity` 的应用里用地模型 CH，
得到 non(𝒩) = ℵ₁。

### Finite-support matrices / 有限支撑矩阵迭代

* `MatrixSuborder` → `MatrixLimit`. A vertical inclusion preserves and reflects
  the order and compatibility and supplies reductions. Horizontal splicing
  transports reductions. Limit columns use finite domains in the ground model.
* `MatrixFilters` → `MatrixCoherence`. The upper prefix tests the lower
  iterand's dense sets by lower names. A generic for the larger two-step
  poset restricts to the smaller one by decomposition, pullback and
  recomposition. `Matrix.derives_coherence` uses this criterion only when
  the preceding column is complete. The presentation shares the omitted
  top name and requires inclusion of the pools of names. The lower row
  may also stay fixed. See [Mejía, §2](https://arxiv.org/abs/1803.05102).
* `MatrixShared` → `MatrixGrid`. For a shared name, pool inclusion and the
  relative test are theorems. `derives_grids` builds a set of actual histories
  indexed by an arbitrary family of schedules ordered by inclusion.
  Each entry lists a coordinate and names of the carrier, order and top.
  The recursion is total on unrelated histories. `Loaded_d` says exactly
  that no requested coordinate before the last column was skipped.
* `MatrixChain` → `MatrixProducts`. `derives_sources` proves execution
  and ccc on the entire grid if each requested triple is forced to be a
  σ-linked iterand with top at a source row below it. `derives_ground`
  handles all subsets of a checked schedule. `derives_cohen` constructs
  the grid from an ordinal alone with the checked Add(ω,ω) at each
  selected coordinate, including a row for every subset of that ordinal.
  These conclusions concern the actual iterations, with no choice of
  a generic extension in the statements.

* `MatrixSuborder` 至 `MatrixLimit` 处理纵向完备子序与横向拼接。
  归约能随列向前传递，极限步用模型内部的有限支撑。
* `MatrixFilters` 至 `MatrixCoherence` 用小行名称测试小行扩张里的
  稠密集。将两步泛型分解、回拉、重组并对照实际行编码。
  `Matrix.derives_coherence` 只在前一列已经完备嵌入时使用后继条件。
  编码共用省去的顶名称，并要求名称库包含，允许小行在该坐标不动。
  对照 [Mejía 第 2 节](https://arxiv.org/abs/1803.05102)。
* `MatrixShared` 至 `MatrixGrid` 证明共用名称时自动得到名称库包含
  和相对稠密性。`derives_grids` 按名称表的包含序同时构造所有行。
  每项给出坐标、底集名称、序名称与顶名称。递归也在无关历史上有定义。
  `Loaded_d` 保证终列之前指定的坐标都已执行。
* `MatrixChain` 至 `MatrixProducts` 从来源行的 σ-linked 证明推出
  整张矩阵的执行和逐列 ccc，见 `derives_sources`。
  `derives_ground` 处理地模型名称表的所有子表。
  `derives_cohen` 只需输入序数，就在每个选中的坐标使用
  Add(ω,ω) 的标准名称，给该序数的每个子集构造一行。
  这些是对象 ZFC 中的迭代构造定理。

### Vertical direct limits and names / 纵向直极限与名称

* `VerticalEntry` → `VerticalSmall`. In a grid of shared names the union
  of the executing lower rows is **dense** in the row for their directed
  union. Mixed names at a successor may require strengthening. Literal
  equality of the condition sets is unnecessary.
* `VerticalVotes` → `VerticalFunctions`. `Matrix.derives_reading` chooses
  one row and one name before the condition. Its graph agrees wherever
  each argument has densely many readings from lower rows. The proof
  uses a maximal antichain for each argument and two directed bounds.
  In an actual generic extension, `appears_function` only needs each
  value separately in the union of the intermediate extensions.
  `VerticalSets` supplies `Matrix.appears_family`
  for a small family of subsets of ω. Compare
  [Mejía, Lemma 2.4](https://arxiv.org/abs/1803.05102).
* `VerticalSupports` → `VerticalCohen`. For all subplans of an executed
  ccc schedule, any name for a map on a ground set of size ≤ μ into
  **any** ground set has a reading supported by ≤ μ entries, for every
  infinite ground cardinal μ. `derives_support` needs no access
  assumption. `derives_cohen_support` constructs the Cohen matrix of
  arbitrary ordinal length with this property at every column.

* `VerticalEntry` 至 `VerticalSmall` 证明下层各行之并在并表对应的行里
  稠密。后继步可以加强条件决定混合名称，不要求条件集逐字相等。
* `VerticalVotes` 至 `VerticalFunctions` 对每个自变量取极大反链，
  两次用定向性，先统一行和名称，再对条件量化。
  `Matrix.derives_reading` 适用于每个函数值均可稠密地在下层读出的条件。
  实际扩张中的 `appears_function` 允许各值来自不同行。
  `VerticalSets` 的 `Matrix.appears_family` 把 ω 的子集所成的小族
  一起放入某个中间扩张。对照
  [Mejía 引理 2.4](https://arxiv.org/abs/1803.05102)。
* `VerticalSupports` 至 `VerticalCohen` 处理执行了全部子表的 ccc 矩阵。
  任意无限地基数 μ，大小至多 μ 的地集到任何地集的函数名都能在至多 μ 项上读出。
  `derives_support` 无需另给取值稠密性。`derives_cohen_support`
  构造任意序数长度的 Cohen 矩阵并逐列证明该估计。

### Disjoint rows and coordinate filters / 不交子表与坐标泛型

* `MatrixRectangle` to `RectangleLaw` prove `Matrix.derives_rectangles`.
  For two disjoint subplans of a third plan each upper condition has
  a reduction to a rectangle. The two tails can grow cofinally in the
  same limit. The proof first transports *fixed* reductions by internal
  induction and only then constructs new ones at the limit.
* `RectangleDense` to `RectanglePull` prove the product test
  (`derives_projection`), mutual genericity of the restrictions
  (`paired`) and pullback along a regular embedding. For a checked
  iterand the coordinate map over the empty prefix is such an embedding,
  including when top is omitted.
* `RectangleOutside` to `RectangleProducts` prove the test with one
  arbitrary outside coordinate. `derives_axes` combines this with small
  supports and `derives_cohen_matrix` constructs the entire example in ZFC.
* `RectangleNames` to `RectangleCapture` work in actual extensions.
  `simultaneous` supplies one relation of coordinate filters for a full
  constant matrix. For any infinite ground cardinal μ, a family of size
  ≤ μ of subsets of a ground set of size ≤ μ in the extension belongs
  to one lower row. Outside ≤ μ ground indices every coordinate filter
  is generic over that row. For a general checked poset this refers to
  the image of the ground order.

* `MatrixRectangle` 至 `RectangleLaw` 证明 `Matrix.derives_rectangles`。
  对同一上表的两个不交子表，每个上层条件都可归约到一个矩形。
  两行的支撑可以在同一极限列共尾增长。先用内部归纳传递给定的归约，
  再在极限列构造新归约。
* `RectangleDense` 至 `RectanglePull` 证明乘积稠密集测试、两行泛型的
  相互泛型性和正规嵌入下的回拉。对标准名称的迭代因子，空前缀上插入
  坐标得到正规嵌入，包含顶条件被省略的情形。
* `RectangleOutside` 至 `RectangleProducts` 将测试落实到行外单坐标。
  `derives_axes` 合并支撑估计，`derives_cohen_matrix` 在对象 ZFC
  中构造同时满足这些结论的 Cohen 矩阵。
* `RectangleNames` 至 `RectangleCapture` 在实际扩张中处理固定的
  坐标滤子族。常值全子表矩阵中，任意无限地基数 μ，大小至多 μ 的地集
  的子集所成的大小至多 μ 的新族落在同一小行。除去至多 μ 个地模型指标，
  所有坐标滤子都在这条小行上泛型。一般情况下偏序指地模型偏序的像。

### Strong Cohen families / Cohen 强无界族

* `MatrixBits` to `MatrixStrong` read a Baire real from each copy of
  the upstream binary Cohen poset. For every ground infinite cardinal
  μ, all but at most μ coordinates match **every** member of a given
  new family of size ≤ μ infinitely often. This is one sequence for
  all μ. The exceptional set may depend on the family.
* `MatrixTail` to `MatrixCohenLCU` give
  `Matrix.derives_cohen_family`. Every initial segment of uncountable
  cofinality is linearly cofinally unbounded for both eventual difference
  and eventual domination. `MatrixSmallFamily` uses the actual internal
  range of the restriction to ω₁.
* `MatrixPure` to `MatrixOutcome` give `Matrix.derives_cohen_cardinal`.
  For an infinite initial ordinal γ the forced continuum equals the
  checked ground cardinal of the ground function space ω → γ.
  The upper bound counts dense finite graphs of check names and uses
  `proper_continuum_of_codes`. The lower bound uses the matching
  property. Neither regularity nor γ^ω = γ is assumed.
* `MatrixPowers` to `MatrixBuild` specialize to CH and γ = ω₂.
  `derives_cohen_two` proves the construction sentence in ZFC.
  `model_of_build` realizes its conclusion using a countable CH ground,
  the terminal row and the forcing truth theorem.

`MatrixBits` 至 `MatrixStrong` 在上游二进制 Cohen 偏序上逐坐标读取函数。
对任一旧无限基数 μ 和终扩张中大小至多 μ 的新函数族，至多 μ 个例外坐标
之外，每个坐标函数都与该族每个成员无穷多次相等。同一序列适用于所有 μ。
`MatrixTail` 至 `MatrixCohenLCU` 在每个共尾数不可数的初段上同时给出
最终不同与最终支配的线性共尾无界见证。`MatrixSmallFamily` 取其前 ω₁ 项
的内部值域。`MatrixPure` 至 `MatrixOutcome` 用检查名构成的有限图稠密集
以及 proper 力迫读码定理给出上界，用同时相等性质给出下界。对无限基数 γ，
新连续统恰为旧模型中 γ^ω 的检查像，允许 γ 奇异。
`MatrixPowers` 至 `MatrixBuild` 证明 CH 下取 γ = ω₂ 的对象 ZFC 构造定理，
并用可数 CH 地模型、终行泛型及真值定理实现其结论。

### Cones and linear witnesses / 界锥与线性见证

* `ConeSystems` through `ConeLaws` identify a cone of bounds
  (COB) with a Galois–Tukey connection to its index order. Linear
  cofinal unboundedness (LCU) is the dual cone on a limit ordinal.
  `Cones.derives_laws` includes cofinal restriction, change of length
  to cofinality, the four cardinal bounds and the exact pair from
  **two** LCU lengths and a cone. `Cones.derives_transport` transfers
  COB and LCU in opposite directions along Tukey reductions.
* `Cones.derives_matrix` consumes the Cohen matrix family and produces
  both LCU statements on Baire space at every uncountable cofinality
  of an initial segment. The two relations are eventual domination
  and eventual difference.
* `Cones.derives_preservation` preserves the two index estimates if
  antichains have a uniform size bound below κ. `Cones.derives_ground_index`
  uses only the κ-chain condition and <κ-directedness to select a
  **single** old point forced into a nonempty upward closed set.
  These are different uses of the chain condition.
* See [Goldstern et al., §1](https://arxiv.org/abs/1906.06608)
  for the forcing formulation. These lemmas do not require a
  large cardinal or an externally well-founded ground.

`ConeSystems` 至 `ConeLaws` 在对象 ZFC 中把 COB 化为到指标序的
Tukey 归约，把极限序数上的 LCU 化为对偶界锥。可限制到共尾子集，
也可把序数长度换成共尾度。两种 LCU 长度配合一个 COB 给出两侧精确
取值。`ConeBaire` 直接使用 Cohen 矩阵，对每个具有不可数共尾度的
初段同时得到最终支配与最终不同两种关系的 LCU。

`ConeCover` 和 `ConePreservation` 对任意新小族作地模型覆盖。保持
指标序的两个界用到严格小于 κ 的统一反链大小上界。`ConeAntichain`
至 `ConeChoice` 则只用 κ-链条件和 ＜κ 有向性，为被强迫非空的上闭集
选出同一个地模型元素，使每个条件都强迫它属于该集合。

### Restricting forcing assertions / 限制力迫断言

* `SuborderClosure` through `SubmatrixOrder` replace elementarity
  by explicit closure operations on sets of size at most ν, where
  ν bounds the sizes of antichains. Stable sets are closed under
  intersection. One can combine rules before taking a trace.
* `NiceDecisions` and `NiceValues` normalize a name on a checked
  set of size at most ν. They work even when the value happens
  to be a subset only in the particular extension being read.
  `NiceTrace` computes exactly which nice names remain.
* `Submatrix.derives_equivalence` identifies a forced cone on
  **all** subsets in the extension with a ground cone on two sets
  of nice names. The converse uses the maximum principle for
  the family, each row and the cutoff set, followed by `Cones.ground_index` on the name of the set of
  cutoffs. It needs a <κ-directed preorder with ν < κ.
* `Submatrix.derives_preservation` transfers that forcing assertion
  to the regular suborder and the trace of the index set. The
  formula must be absolute for full membership embeddings. This
  includes bounded formulas. `SubmatrixOpposite` applies the same
  theorem with the arguments exchanged and negation **inside**
  the forcing operator. Compare [Goldstern et al., §1](https://arxiv.org/abs/1906.06608).

`SuborderClosure` 至 `SubmatrixOrder` 用大小至多 ν 的输入集上的封闭
运算构造正则子序。这里 ν 是反链大小的统一上界。封闭条件可合并，
封闭集可取交。`NiceDecisions`、`NiceValues` 与 `NiceTrace` 分别
给出小名称、在泛扩张中对所有子集的覆盖以及它们在子序中的精确限制。

`Submatrix.derives_equivalence` 将扩张中对所有子集量化的 COB 与地
模型中两套名称之间的 COB 联系起来。反向先用最大值原理选出整族及其
各行的名称，再对所有可用截点的上闭集应用 `Cones.ground_index`。
此处要求指标预序为 ＜κ 有向且 ν ＜ κ。`derives_preservation` 把原
力迫断言转移到正则子序和指标序的迹，要求关系公式对保留全部成员的
嵌入绝对。`SubmatrixOpposite` 处理对偶，否定放在力迫算子内部。

### Simultaneous intersections / 同时取交

The `Submatrix` namespace uses the following route through
[Goldstern, Kellner, Mejía and Shelah, §§1 and 3](https://arxiv.org/abs/1906.06608).

1. `HullSubsets` to `HullPromotion` prove `derives_hulls`. For
   μ < θ and θ^μ = θ an internal μ⁺-sequence closes a seed of size
   at most θ under operations with at most μ inputs and θ outputs.
2. `HullOrders` to `HullThinning` add simultaneous upper bounds and
   reflect all solvable requests on the individual rows.
   `HullOneRound` gives `derives_thinning` for one regular length δ.
3. `HullPieces` to `HullSplit` keep a cover by highly directed
   pieces. Intersect each piece with each new row. At the designated
   round take the union of small cofinal sets on these traces.
   All later rounds keep such a cofinal set.
4. `HullPosition` to `HullSimultaneous` prove
   `derives_simultaneous` for four systems on the same intersection.
   Each has one order for the cone and two for the dual cones.
   `HullTargets` supplies all intermediate cardinals in
   `derives_preparation` using successive (2^μ)⁺. The eight
   uncountable regular targets may coincide. The continuum target
   γ needs γ^ω = γ and may be singular.

The intersection theorem takes the orders as data. It does not
construct the preliminary forcing that supplies the cones.

`Submatrix` 中的实现用显式封闭运算取代初等子模型假设。先以 μ⁺ 步
构造封闭集，再作正则长度 δ 的递增链。每次与新的一行取交，保留由
高有向度子集构成的覆盖。到指定轮次后，合并各块的小共尾集，往后的
轮次将该共尾集纳入初始集合。

`derives_simultaneous` 在同一个交上控制四组指标序。每组有一个 COB
指标序和两个对偶指标序。`derives_preparation` 在对象 ZFC 内依次取
(2^μ)⁺ 得到中间正则基数。八个不可数正则目标值可相等，连续统目标
γ 满足 γ^ω = γ 即可，允许奇异。初始力迫提供这些界锥是单独的数学义务。

### Forcing a prescribed diagram / 指定图值的力迫

* `ConeStock` to `ConeReductionLaw` apply the simultaneous
  intersection to the nice names for four relations. A dual cone
  for domination supplies a sequence of γ distinct reals. The
  size of the restricted order and γ^ω = γ give the other bound.
* `DiagramGraphs` to `DiagramAbsolute` code eventual difference,
  domination, avoidance of a null test and localization. Invalid
  graphs and tables are included in the proof of absoluteness.
* `DiagramPadding` to `DiagramIdentities` transfer the codes in
  both directions to the usual systems. `DiagramSuborder` proves
  `DiagramCodes.derives_suborder` in object ZFC. From a ccc order
  satisfying `Preliminary_d` it extracts **one complete suborder**
  forcing the following values simultaneously.

| add 𝒩 | cov 𝒩 | 𝔟 = add ℳ | non ℳ | cov ℳ | 𝔡 = cof ℳ | non 𝒩 | cof 𝒩 | 𝔠 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| ℓ₇ | ℓ₅ | ℓ₃ | ℓ₁ | ℓ₀ | ℓ₂ | ℓ₄ | ℓ₆ | γ |

Here `Preliminary_d` asks for a direct cone and two dual cones
per system. Existence of this input order is a separate step.

`ConeStock` 至 `ConeReductionLaw` 将同时取交用于四组关系的好名称。
支配关系的对偶锥给出 γ 个不同的实数，子序大小与 γ^ω = γ 给出上界。
`DiagramGraphs` 至 `DiagramIdentities` 编码最终相异、支配、避开零测检验
与局部化，处理无效编码，证明绝对性并双向转回经典系统。
`DiagramCodes.derives_suborder` 在对象 ZFC 中从满足 `Preliminary_d`
的 ccc 力迫抽取同一个完备子序，迫使上表的所有等式。输入力迫需为每组
关系提供一个正向锥和两个对偶锥，其存在性需单独证明。

### Preliminary forcing and Fréchet–Knaster / 初步力迫与 Fréchet–Knaster 保持

* `PreliminaryOrder` through `PreliminaryLevels` replace the
  cone hypotheses by two linearly cofinally unbounded sequences
  and boundedness of all families of size at most β for each
  system. The LCU lengths and β can be read in `Input_d`.
  `MaximumReduction` proves the reduction in ZFC.
  `DiagramCodes.relative_to_inputs` in `MaximumModel`
  needs consistency of ZFC **with** the preliminary forcing
  sentence. The mixed iteration in `MixedInputs` discharges this premise.
* `Guardrail.derives_extension` gives total colorings extending all
  small partial assignments. `derives_delta` and `derives_knaster`
  turn the limit property for each coloring into Fréchet–Knaster.
  `Guardrail.derives_preservation` proves preservation of linear
  cofinal unboundedness for eventual domination. It suffices to
  thin conditions in a dense set. The cutoff in `name_tail` works
  simultaneously for all generics interpreting a given name as a real.

`PreliminaryOrder` 至 `PreliminaryLevels` 将每种关系的锥条件归约为
两列线性共尾无界见证以及大小至多 β 的族都有界。各参数见 `Input_d`。
`DiagramCodes.relative_to_inputs` 的前提是 ZFC **加上初步力迫存在句**
的一致性。`MixedInputs` 已构造该力迫并消去此额外前提。`Guardrail` 从小部分赋值的延拓、带颜色的
Δ 系统和极限条件推出 Fréchet–Knaster 性，再证明其保持最终支配关系的
线性共尾无界列。对每个实数名称，截点可在选择泛型之前统一确定。

[Goldstern–Kellner–Mejía–Shelah](https://arxiv.org/abs/1906.06608) ·
[Goldstern–Kellner–Shelah](https://arxiv.org/abs/1708.03691)

### Ultrafilter limits in finite-support rows / 有限支撑迭代中的超滤子极限

* `Guardrail.derives_truth` identifies finite simultaneous trials with a forced free ultrafilter containing every activated hit set. `correct` transfers the one-coordinate test back to the row. `derives_maintenance` carries one and the same trial index across successors and limits.
* `Guardrail.derives_iteration` uses those local tests and finitely supported root assignments to obtain a dense set of exact rows with sequence limits, Fréchet–Knaster for each uncountable regular κ above the number of colors. Use `derives_preservation` for ground eventual-domination witnesses. Choosing the orders and verifying the tests for each factor remain separate obligations. Compare [Goldstern–Kellner–Shelah](https://arxiv.org/abs/1708.03691).
* `derives_truth` 把有限同时命中与强迫存在满足全部已激活要求的自由超滤子联系起来。`correct` 把单坐标检验传回地模型。`derives_maintenance` 在后继和极限阶段保留同一个试验下标。
* `derives_iteration` 从局部检验和有限支撑根赋值得到一个同时见证序列极限与 Fréchet–Knaster 性质的稠密集，适用于大于颜色数的所有不可数正则 κ。地模型的最终支配见证由 `derives_preservation` 保持。具体因子的序关系选择和局部检验仍须分别证明。

### Adaptive finite-support schedules / 自适应有限支撑迭代

* `Matrix.adaptive` applies YesMetaZFC's transfinite dependent choice to the actual plan of names. `initial_run` shows that later choices leave the original prefix tables literally unchanged. `Schedule.executes` proves execution and ccc at every column.
* `Guardrail.derives_adaptive ψ` fixes the ground labels and builds an iteration for every rule on previous plans satisfying `Continue_d`. `derives_choice φ` supplies the successor from a forced `Offers_d` for an arbitrary name parameter. It chooses one order meeting φ and all guardrails simultaneously. Ground monochromatic sequences are transferred individually. The labels must be supplied and each factor must verify its local hypotheses.
* `Matrix.adaptive` 用 YesMetaZFC 的超限依赖选择递归选出力迫名称。`initial_run` 证明后续选择不改变原有前缀表，`Schedule.executes` 证明所有选择都被执行且每列都满足 ccc。
* `Guardrail.derives_adaptive ψ` 允许下一步依赖整个前缀，要求对已满足规范的前缀证明 `Continue_d`。`derives_choice φ` 从强迫成立的局部 `Offers_d` 一次选出同时满足 φ 和全部 guardrail 的序关系。参数可以是前缀上的任意名称。只逐条搬运选好的旧同色序列。具体标签构造与各因子的局部检验另证。

### Guardrails for indexed eventually different forcing / 带编号的最终不同力迫

* `Guardrail.Eventual.derives_law` constructs labels, colours and the response selector before the iteration. For regular μ > ω with μ^ω = μ, the carrier has size at most μ. The number of colours is bounded by a chosen infinite θ ≤ μ. The guardrail family has size at most μ for an index set of size at most μ⁺.
* In each prefix extension, a γ-list of reals (γ < μ) and a family of free ultrafilters determine a σ-centered ED factor. Reserved indices lie strictly above their inputs. The recursion extends the given list and meets every old guardrail request. The generic real differs eventually from **every** input. `derives_stage` installs one such name over an adaptive prefix, and `read_stage` recovers its specification. The bookkeeping for meeting every small family is a separate obligation.
* `Guardrail.Eventual.derives_law` 在迭代前构造标签、着色和响应选择函数。若 μ > ω 正则且 μ^ω = μ，条件集大小至多为 μ，颜色数至多为预选的无穷基数 θ ≤ μ。指标集大小至多为 μ⁺ 时，guardrail 族大小至多为 μ。
* 在前缀扩张中，给定 γ 项实数序列（γ < μ）和一族自由超滤子，递归构造 σ-中心的最终不同力迫。预留的极限编号严格大于各输入编号。递归保留给定序列并满足全部旧 guardrail 请求。泛型实数与每个输入实数最终不同。`derives_stage` 将该偏序的名称装入自适应迭代，`read_stage` 读取其性质。使所有小族都被处理还需另证调度定理。

### Small iterands on the same labels / 同一标签集上的小力迫

* `Guardrail.Small.derives_law` pulls an arbitrary small ccc order back to the preassigned labels by a surjection constant on each colour, preserving the top, compatibility and a small dense set. The image filter is generic for the original order (`image_generic`). Dense σ-centered decompositions also transfer.
* `derives_stage` chooses the name in the prefix extension for any definable candidate. `derives_cohen` fixes one ground coding of Add(ω,ω), one countable dense set and a book of freely decidable letters. Its checked name works with every eligible ledger.
* `Guardrail.Small.derives_law` 将任意满足大小限制的 ccc 偏序通过逐色常值的满射拉回预定的标签集，保留最大元、相容性和小稠密集。像滤子是原偏序的泛型滤子（`image_generic`）。稠密 σ-中心分解也可以搬运。
* `derives_stage` 对可定义的候选偏序在前缀扩张中选取名称。`derives_cohen` 在地模型中固定一套 Add(ω,ω) 编码、可数稠密集与可自由决定的字母表，对所有满足条件的账本使用同一个检查名称。

### Cohen coordinates in a mixed iteration / 混合迭代中的 Cohen 坐标

* `Guardrail.Escape.derives_block` proves in ZFC that a checked initial block of κ copies of a poset with a free letter book supplies an LCU sequence for eventual domination in **each** later column. Here κ is regular uncountable and exceeds the palette size. The whole iteration must satisfy the finite support and guardrail requirements in `blockLaw`. The sequence consists of readings of the actual coordinate generics.
* `EscapeDigit` changes one entry while keeping every later entry literally fixed. `EscapeDrift` thins before changing digits, so no root colour needs to change. `EscapeObstacle` obtains one cutoff per name by taking a bound over its countably many input digits.
* `Guardrail.Escape.derives_block` 在对象 ZFC 中证明，若前 κ 步使用同一个带自由字母表的检查偏序，且整个有限支撑迭代满足 `blockLaw` 的 guardrail 条件，则在每个后续阶段，实际坐标泛型读出的实数序列对于最终支配构成 LCU 见证。这里 κ 为大于颜色数的正则不可数基数。
* `EscapeDigit` 改写一项时原样保留全部后续条目。`EscapeDrift` 先取公共根再改数字，保持根上颜色。`EscapeObstacle` 对可数多个输入位的界取共同上界，为每个名称得到一个截点。

### Preserving a tail of successful predictions / 保持尾段预测

* `Guardrail.Prediction.derives_law` starts with a block of κ checked factors with free digits, for regular uncountable κ. At later finite support stages it uses the forced local response rule `Good_d`. In every subsequent column the actual readings beat each internal opponent on a tail of κ. `Prediction.tail` in `PredictionVictory` synchronizes all cutoffs for one opponent.
* `PredictionSuccessor` passes a cofinal set of active labels to the preceding extension. `PredictionLimit` handles countable cofinality by reflecting cofinally many attachments and uncountable cofinality by bounding deciding antichains. `derives_good` verifies the local rule for density below κ or for a dense union of countably many centered pieces with coordinatewise compact responses.
* `Guardrail.Prediction.derives_law` 从 κ 个具有自由读数的检查因子出发，κ 正则不可数。若有限支撑迭代的后续各步强迫局部条件 `Good_d`，则每个后续列的实际读数对任意内部对手都在 κ 的尾段获胜。`Prediction.tail` 统一同一对手的所有截点。
* `PredictionSuccessor` 在前一扩张中得到共尾多的活跃标签。可数共尾极限把共尾多的附着条件收进一个前缀，不可数共尾极限则同时控制决定位值的反链。`derives_good` 验证两类情形，即稠密度小于 κ，或具有稠密的 σ-centered 子集并且每个坐标的应答满足紧致条件。

### LCU systems and the random step / 四个 LCU 系统与随机因子

* `Guardrail.Prediction.derives_systems` supplies the three ground prediction tests accompanying the unbounded Cohen sequence. In the same extension they read out LCU for eventual difference, domination, avoidance of null codes, and localization. `image_tests` transports the data even when the extension has new reals. Only a single finite slalom entry is pulled back at a time.
* `positive_count` double counts labels, including repetitions. For any internal finite list of measurable events of mass above 2⁻ᵏ and any natural l > k, a uniform bound W on sublists with positive intersection bounds the whole list by |𝒫(l) × W|. It uses a common clopen approximation outside one error and removes all null intersections. `measured_good` spends this one finite factor uniformly along a slalom.
* `derives_familyLaw` applies the estimate to positive families closed under non-null binary intersections. It proves ccc and localization preservation on the actual many-to-one guardrail code, without requiring a complete subalgebra.
* `Guardrail.Prediction.derives_systems` 给出与无界 Cohen 序列配合的三组地面预测测试，在同一扩张中读出最终不同、支配、避开零测编码和局部化四个关系的 LCU。`image_tests` 只回拉单个有限槽位，允许整个 slalom 是新的。
* `positive_count` 对允许重复的内部有限列表作双计数。每个事件的测度都大于 2⁻ᵏ 时，对任意自然数 l > k，若正测度相交子列表的大小都不超过 W，原列表大小就不超过 |𝒫(l) × W|。证明在一个小例外集外作共同开闭近似，同时移除所有零测交集。`measured_good` 在每一位使用相同的有限放大倍数。
* `derives_familyLaw` 将估计用于对正测度二元交封闭的条件族，证明 ccc 和实际 guardrail 编码的局部化保持，无需完备子代数假设。

### Restricted random forcing / 限制随机力迫

* `Guardrail.Random.derives_law` builds a ccc factor for an internal μ-list of null codes, with μ any infinite cardinal below or equal to the palette bound. Take the positive finite intersections of clopens and complements of tails of the coded geometric series. The order is literal inclusion and the dense size bound is μ.
* The coded factor forces one Cantor real to avoid **all** listed null tests. `RestrictedRandomPoint` reads its prefix in every condition of the generic. `Guardrail.Random.generic` also applies in the final extension. `RandomCode.code_series` is shared with the original proof that the code defines a null set.
* `Guardrail.Random.derives_law` 为内部 μ 长的零测编码列表构造 ccc 因子，μ 可为不超过颜色上界的任意无限基数。取开闭集和编码几何级数尾并之补的所有正测度有限交，按实际包含排序，稠密度至多 μ。
* 编码后的因子强迫存在一个同时避开全表的 Cantor 实数。`RestrictedRandomPoint` 在泛型滤子的每个条件中读取它的任意有限前缀，`Guardrail.Random.generic` 也可直接用于终扩张。`RandomCode.code_series` 与原有的编码零测性证明共用。

### Restricted stem factors / 限制茎力迫

* `Guardrail.Restricted.derives_law` works for any internal μ-list of Baire reals, with μ infinite and at most the palette bound. It constructs both requests. Their coded orders have dense size at most μ. Hechler is σ-centered and adds a common eventual upper bound. Localization adds a single slalom of width at most i at coordinate i, eventually capturing each listed real.
* `RestrictedTrim` intersects the promises with the actual range, preserving the stem and all comparisons with weaker restricted conditions. This transfers ccc and the dense demands from the full factors. `hechler_generic` and `loc_generic` read the same filter inside further extensions. The directedness and slot lemmas in `LocalizationGeneric` serve both the full and restricted orders.
* `Guardrail.Restricted.derives_law` 处理任意内部 μ 长的 Baire 实数列表，其中 μ 为不超过颜色上界的无限基数。两种编码偏序都有大小至多 μ 的稠密集。Hechler 是 σ-centered 并添加共同的最终上界。Localization 添加一个逐位宽度至多为 i 的 slalom，最终捕获列表中每个实数。
* `RestrictedTrim` 把承诺集与实际值域取交，保留茎以及对较弱限制条件的所有延伸关系，由此从原力迫继承 ccc 和稠密要求。`hechler_generic` 与 `loc_generic` 可在后续扩张中读取原滤子。限制与完整偏序共用 `LocalizationGeneric` 的有向性和槽位引理。

### Mixed finite support bookkeeping / 混合有限支撑迭代的记账

* `Guardrail.Bookkeeping.derives_law` sets the length π = α · μ and computes cf(π) = μ, for μ regular uncountable, μ ≤ α and α^ν = α with ω ≤ ν < μ. Reserve the first α stages and a cofinal μ-sequence. The remaining slots handle every task arbitrarily late. The schedule precedes the choice of iterands.
* `Submatrix.pack_in` takes positive decision antichains inside a specified dense set. Every name agrees on all checked members of the small domain, at **every** condition, with a scheduled name already valid in the scheduled prefix. `Bookkeeping.family` and `recover` apply this to arbitrary families in the terminal extension, including the empty family. Only malformed sections can be filled freely.
* `Guardrail.Bookkeeping.derives_law` 在 μ 正则不可数、μ ≤ α、α^ν = α 且 ω ≤ ν < μ 时取长度 π = α · μ，证明 cf(π) = μ。首 α 步和一列共尾的 μ 步预留给 Cohen 力迫，其余位置在任意晚的阶段处理每个任务。该调度先于各步力迫的选择。
* `Submatrix.pack_in` 在指定稠密集中选取决定正成员关系的反链。对小定义域的全部检查元素和**每个条件**，任一名字都与某个按时出现且已在该前缀合法的名字一致。`Bookkeeping.family`、`recover` 将此用于终扩张中的任意小族，包括空族。仅不合法的截面允许任意填充。

### Cichoń’s maximum / Cichoń 图的最大分离

[MixedBuild](MixedBuild.lean) → [MixedBands](MixedBands.lean) → [MixedInputs](MixedInputs.lean) → [MaximumBuild](MaximumBuild.lean) → [CichonMaximum](CichonMaximum.lean)

| Size / 大小 | Characteristics in one extension / 同一扩张中的取值 |
| --- | --- |
| ℵ₂ | add(𝒩) |
| ℵ₃ | cov(𝒩) |
| ℵ₄ | 𝔟 = add(ℳ) |
| ℵ₅ | non(ℳ) |
| ℵ₆ | cov(ℳ) |
| ℵ₇ | 𝔡 = cof(ℳ) |
| ℵ₈ | non(𝒩) |
| ℵ₉ | cof(𝒩) |
| > ℵ₉ | 𝔠 |

* `Guardrail.Preliminary.derives_inputs` supplies the mixed finite-support iteration. The initial and cofinal Cohen stages, four restricted factors and all bookkeeping decisions live in a single history. `Frame.bounds` handles arbitrary small families of the final model. `Frame.bands` pairs those bounds with both lengths of each LCU sequence.
* `Guardrail.Preliminary.derives_construction` then applies the complete suborder reduction for every `Targets_d`. The eight targets may coincide. They are regular uncountable in the displayed order. The continuum target γ is at least the last one and satisfies γ^ω = γ.
* `DiagramCodes.derives_maximumAleph` proves **in ZFC** that a ccc forcing forces the displayed table. The ground chooses γ = 2^ℵ₉. `read_aleph` preserves nine Hartogs steps, including the strict gap above ℵ₁. No CH, GCH or large cardinal assumption is used.
* `DiagramCodes.maximumAleph_relative` transfers syntactic consistency from ZFC via an enumerable Henkin ground. `maximum_model` and `maximumAleph_consistent` instead use the upstream small graph model in the Lean metatheory. The shorter sentence `maximum` forgets the numbered alephs.

* `Guardrail.Preliminary.derives_inputs` 构造混合有限支撑迭代。首段与共尾的 Cohen 阶段、四类限制力迫和记账选择共用同一条历史。`Frame.bounds` 处理终模型中任意满足大小限制的族，`Frame.bands` 再为每个关系同时提供两个长度的线性共尾无界列。
* `Guardrail.Preliminary.derives_construction` 对每一组 `Targets_d` 应用完备子序归约。表中八个目标可取相等，须按表中顺序非递减且均为不可数正则基数。连续统目标 γ 不小于最后一个目标，满足 γ^ω = γ。
* `DiagramCodes.derives_maximumAleph` 是**对象 ZFC 中**存在 ccc 力迫迫使整表成立的推导。地模型取 γ = 2^ℵ₉。`read_aleph` 保持九步 Hartogs 数，包括 ℵ₁ 与 add(𝒩) 之间的严格不等式。无需 CH、GCH 或大基数假设。
* `DiagramCodes.maximumAleph_relative` 通过外部可枚举的 Henkin 地模型，从 ZFC 的语法一致性推出扩充理论的语法一致性。`maximum_model` 与 `maximumAleph_consistent` 在 Lean 元理论中调用上游小图模型。较短的句子 `maximum` 省略了具体的阿列夫下标。

[Goldstern–Kellner–Shelah](https://arxiv.org/abs/1708.03691) · [Brendle–Cardona–Mejía](https://arxiv.org/abs/1809.05004) · [Goldstern–Kellner–Mejía–Shelah](https://arxiv.org/abs/1906.06608)

### Strict towers and finite selection · 严格塔与有限选择

[`StrictTower`](StrictTower.lean) defines the minimum size of a strictly decreasing tower modulo finite with no infinite pseudointersection. A presentation can use a subset of any ordinal. [`TowerBounds`](TowerBounds.lean) proves `Characteristics.Towers.derives_bounds` in object ZFC, including existence and 𝔭 ≤ 𝔱 ≤ 𝔥. The proof uses first occurrences to pass from weak descent to strict descent.

[`TowerSelection`](TowerSelection.lean) separates centered selection below 𝔭 from nested selection below 𝔱. [`TowerFusion`](TowerFusion.lean) combines them using transfinite dependent choice. The supports, finite sets of exceptions, functions and histories are internal to the model. [`TowerGap`](TowerGap.lean) converts 𝔭 < 𝔱 into a gap between paths in finite linear orders that persists after every infinite refinement. Read [`TowerTableStep`](TowerTableStep.lean) for the finite extension and [`TowerEndpoints`](TowerEndpoints.lean) for the last valid column. Compare [Ulrich, §§2–4](https://arxiv.org/abs/1810.09426).

[`StrictTower`](StrictTower.lean) 对一切良序长度的模有限严格递降塔取最小基数。[`TowerBounds`](TowerBounds.lean) 的 `derives_bounds` 在对象 ZFC 中证明三个数存在，且 𝔭 ≤ 𝔱 ≤ 𝔥。弱递降列只需保留各模有限等价类的首次出现。

[`TowerSelection`](TowerSelection.lean) 区分小于 𝔭 的中心族选择与小于 𝔱 的递降链选择。[`TowerFusion`](TowerFusion.lean) 通过超限依赖选择将二者合并，支撑、有限例外集、函数和递归历史均取自模型内部。[`TowerGap`](TowerGap.lean) 将 𝔭 < 𝔱 化为在任意无限细化上均不能插值的有限线序乘积空隙。[`TowerTableStep`](TowerTableStep.lean) 给出有限表的延伸，[`TowerEndpoints`](TowerEndpoints.lean) 取每项要求仍连续有效的最后一列。

### 𝔭 = 𝔱 in object ZFC · 对象 ZFC 中的塔数等式

[`TowerEquality`](TowerEquality.lean) proves `Characteristics.Towers.derives_pseudoTower : Derives ZFC pseudoTower`. The sentence gives a common witness, pointwise equivalence of `PAt_d` with `TAt_d`, and equality for every pair of witnesses. The [native theorem](../../InfinitaryCombinatorics/Invariants/PseudoTower.lean) is available from the main library.

* [Coinitial sequences](TowerCoinitial.lean) → [equal or finite lengths](TowerBalanced.lean). The proof first decides comparisons on an infinite refinement.
* [Coloring](TowerColor.lean) → [finite extension](TowerPairExtension.lean) → [nested selection](TowerPairFusion.lean) → [bounds](TowerPairBounds.lean) → [interpolation](TowerAsymmetric.lean). For infinite κ < 𝔭, each edge bounds the smaller of two vertex values by one of κ right endpoints. If every vertex overshoots some endpoint, the coloring on κ⁺ produces an edge violating its bound. This uses regularity of κ⁺ only.

[`TowerEquality`](TowerEquality.lean) 在原推导核中证明 `Derives ZFC pseudoTower`。闭句同时给出共同见证、对每个候选值的 `PAt_d ↔ TAt_d`，以及任取两个见证所得的等式。主库直接提供 [Mathlib 原生定理](../../InfinitaryCombinatorics/Invariants/PseudoTower.lean)。

* [共始列](TowerCoinitial.lean) → [等长或有限情形](TowerBalanced.lean)。先在一个无穷细化上决定比较关系。
* [染色](TowerColor.lean) → [有限延伸](TowerPairExtension.lean) → [递降选择](TowerPairFusion.lean) → [二元上界](TowerPairBounds.lean) → [插值](TowerAsymmetric.lean)。对无限 κ < 𝔭，每条边用 κ 个右端点之一限制两个顶点值的较小者。如果每个顶点都超过某个右端点，κ⁺ 上的染色会产生一条违反上界的边。此处只用 κ⁺ 的正则性。

[Malliaris–Shelah](https://arxiv.org/abs/1208.5424) · [Ulrich, §§2–4](https://arxiv.org/abs/1810.09426) · [Proof outline · 证明路线](../../docs/Invariants.md)
