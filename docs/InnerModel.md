# Dodd–Jensen 覆盖与无穷组合 · Covering and infinitary combinatorics

[中文](#中文) · [English](#english) · [Lean](../InfinitaryCombinatorics/InnerModel.lean) · [Examples / 示例](../CheckInnerModel.lean)

```lean
import InfinitaryCombinatorics.InnerModel
open InfinitaryCombinatorics.DoddJensen
#check covering_derives
#check covering_ssh_iff
#check ssh
#check coreBounds_derives
#check core_regular_cof
#check successorCharts_native_iff
#check comparisonCapture_derives
#check powerAgreement_derives
#check singularSquares_transfer_derives
#check squareFailure_native_iff
#check Guessing.singularWeakSquares_derives
#check Guessing.singularWeakSquares_lower_bound
#check Guessing.singularWeakSquares_native_iff
#check Guessing.singular_weak_squares_of_no_inner_measurable
#check Guessing.inner_measurable_of_singular_weak_square_failure
#check Guessing.successorLists_derives
#check Guessing.successor_lists_of_no_inner_measurable
#check Guessing.activeLists_derives
#check Guessing.successorW_derives
#check Guessing.successorPr_derives
#check Guessing.successorW_native_iff
#check Guessing.successorLocal_native_iff
#check Guessing.successor_pr_of_no_inner_measurable
#check Products.tails_derives
#check Products.pp_derives
#check Products.pp_native_iff
#check Spectrum.spectra_derives
#check Spectrum.ultraLength
#check Spectrum.pp_spectra_derives
#check Spectrum.spectra_pp_derives
#check Spectrum.pp_systems_derives
#check Spectrum.systems_pp_derives
#check Spectrum.pcf_failure_derives
#check Spectrum.systems_native_iff
#check Spectrum.covPP_from_derivation
#check powers_native_iff
#check innerMeasurable_of_pcf_counterexample
#check stars_from_derivation
#check tsaban_from_derivations
#check Tables.factor_derives
#check Tables.table_below_from_derivation
#check Tables.tsaban_3_2_from_derivations
```

## 中文

**前提**　不存在含有可测基数的内模型。对象理论 `noMeasurableTheory` 在 ZFC 上加入一个否定闭句。原生定理接收 `¬ HasInnerMeasurable.{u}`。只使用已有的纯 PCF 结论时，直接导入 [PCF.Core](../InfinitaryCombinatorics/PCF/Core.lean) 即可。

### 从内模型到奇异基数

1. [正规测度与层级](../InfinitaryCombinatorics/InnerModel/MeasuredLevel.lean)和[内模型闭句](../InfinitaryCombinatorics/InnerModel/InnerMeasurable.lean)在任意 ZF 模型中证明 `innerMeasurable` 的满足关系恰好是上游的 `Im_measurable_d`。正向由可定义的内类给出见证，反向把正规测度的逐层检验搬过含所有序数的内类嵌入。
2. [核心模型中的覆盖族](../InfinitaryCombinatorics/InnerModel/CoreFamily.lean)把 Dodd–Jensen 覆盖与核心模型中的 GCH 结合。对 ℵ₀ < μ < κ，用至多 κ⁺ 个大小至多 μ 的块，逐个包含 κ 的每个大小至多 μ 的子集。[覆盖闭句](../InfinitaryCombinatorics/InnerModel/CoverSentence.lean)和 [SCH](../InfinitaryCombinatorics/InnerModel/SingularArithmetic.lean) 都有原推导核中的证明。
3. [满集合图模型](../InfinitaryCombinatorics/InnerModel/NativeCover.lean)中，在奇异 κ 处取 μ = (cf κ)⁺ < κ。[原生 PCF 比较](../InfinitaryCombinatorics/PCF/CoverCharacterization.lean)给出 pp(κ) = κ⁺。逆向复用库中的 SSH 单块覆盖定理，得到闭句与 SSH 的等价。这一步同时覆盖可数共尾和 aleph 不动点。
4. [严格覆盖数](../InfinitaryCombinatorics/InnerModel/StrictSentence.lean)在 1 < σ ≤ cf κ < θ ≤ κ 时为 cov(κ,κ,θ,σ) = κ⁺。块、请求、所选子族的大小分别严格小于 κ、θ、σ。对 ℵ₀ ≤ μ < κ，[包含共尾性](../InfinitaryCombinatorics/InnerModel/InclusionSentence.lean)在 cf κ ≤ μ 时为 κ⁺，否则为 κ。μ = ω 的上界通过分段和组装得到。

### 核心模型、图表与平方

记 $K$ 为 Dodd–Jensen 核心模型。以下带额外前提的结论均明确指出前提。

* [共尾数比较](../InfinitaryCombinatorics/InnerModel/CoreBounds.lean)与[原生读回](../InfinitaryCombinatorics/InnerModel/NativeCore.lean)在无含可测基数的内模型时，证明每个极限序数满足
  $\operatorname{cf}^V(\alpha)\le |\operatorname{cf}^K(\alpha)|^V\le\max(\aleph_1,\operatorname{cf}^V(\alpha))$。若 $\alpha$ 在 $K$ 中正则，且 $|\alpha|^V>\aleph_1$，则其外部共尾数等于外部基数。每个奇异基数在 $K$ 中仍奇异且后继正确。
* 同一前提下，[后继区域](../InfinitaryCombinatorics/InnerModel/SuccessorCharts.lean)在奇异 $\kappa$ 处给出 $H=H^K_{\kappa^+}$ 和两张属于 $K$ 的表。每一行及每个真前缀属于 $H$。在非零指标 $\beta$ 处，第二行函数是第一行单射 $\beta\to\kappa$ 的左逆。[逐图解释](../InfinitaryCombinatorics/InnerModel/NativeCharts.lean)保留两张表和同一承载结构。
* [幂集比较](../InfinitaryCombinatorics/InnerModel/PowerAgreement.lean)在 ZFC 内证明，对不可数基数 $\kappa$ 和 $\theta=(\kappa^+)^K$，$\mathcal P(\kappa)^K\subseteq L$、$H^K_\theta\subseteq L$ 和 $H^K_\theta\in L$ 等价。任一条件给出 $\theta=(\kappa^+)^L$ 及此处的 $L$ 平方图。[比较层捕获](../InfinitaryCombinatorics/InnerModel/ComparisonCapture.lean)在 ZFC 内将 $K\ne L$ 化为任意指定界之上存在同一含参可迭代层，其生成的内类对给定集合中的全部参数与 $K$ 成员关系一致。
* [相对化](../InfinitaryCombinatorics/InnerModel/CoreRelativization.lean)作用于任意闭句。[平方传输](../InfinitaryCombinatorics/InnerModel/SingularSquare.lean)在无含可测基数的内模型时使用 $K$ 内部的奇异平方作为前提。另可逐点由上述幂集条件直接获得平方。[平方失败的见证](../InfinitaryCombinatorics/InnerModel/NativeObstruction.lean)包含 $K\setminus L$ 中的 $\kappa$ 子集和同一指标 $(\kappa^+)^L$ 上的两张非构造函数图。这里没有断言 $K$ 在所有奇异基数处都满足平方。

### 大小比较与弱平方

[大小比较](../InfinitaryCombinatorics/InnerModel/SizeComparison.lean) 给出 ZFC 内部的等价。对每个 $A∈K$，两边的 Hartogs 数一致，当且仅当每个 $B∈K$ 在外部能嵌入 $A$ 时，在 $K$ 内也有这样的单射。证明先在 $K$ 内取 $B$ 的基数代表。在无含可测基数的内模型的前提下，这适用于每个奇异基数 $A$。见 [原生双向解释](../InfinitaryCombinatorics/InnerModel/NativeSizes.lean)。

[弱平方搬运](../InfinitaryCombinatorics/InnerModel/Lists/WeakTransfer.lean) 保留族序列的整张图。向上只需两个 ZF 模型之间的传递满嵌入，向下需在源模型有各行的宽度见证。源模型满足选择、两边的 Hartogs 数相同即可恢复这些见证。[在 K 中读回](../InfinitaryCombinatorics/InnerModel/Lists/NativeCoreWeak.lean) 对任意序数高度使用实际的 $K$ 内单射。
`singularCoreWeakSquares_derives` 把“$K$ 内所有奇异基数都有弱平方”作为显式前提，结论给出每个外部奇异基数上的一张属于 $K$ 的弱平方图。`weakLists_derives` 在 ZF 中把这张图直接用作任意指定共尾度上的列表。

**在外部宇宙直接构造弱平方。** [对象推导](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/SingularWeak.lean)
`singularWeakSquares_derives` 在 ZFC 加“不存在含可测基数的内模型”下证明每个奇异
$χ$ 上的 $\square^*_χ$。每个非零极限 $γ<χ^+$ 上有非空的 club 族，大小至多为 $χ$，
每条 club 的序型至多为 $χ$，在每个真积点的截面都属于该点的族。
[原生接口](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/NativeSingularWeak.lean)
复用 `singularWeakSquares_native_iff`。由 `singularWeakSquares_lower_bound`，在一个奇异基数上失败就推出含可测基数的内模型。
这个构造没有要求所得的图属于 $K$，也没有将宽度缩成一。
[入口示例](../CheckInnerModel.lean) 还把逆否的原生读法接到
[坏尺度排除弱平方](../InfinitaryCombinatorics/PCF/SquareScale.lean)。
给定奇异 $κ$、满足 `Factors a κ` 的因子和长 $κ^+$ 的 `TailScale`，
若这条尺度是坏的，就有含可测基数的内模型。这个应用在原生层检查，指标可以是任意同宇宙的线序。

关键是[同一张表](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/PullClub.lean)
同时适用于所有不可数共尾度。可数共尾度点选一条没有真积点的共尾 $\omega$ 序列。
[逐行筛选](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/Prune.lean)时只保留截面全在原表中的条目，
再为每个极限点添一条合格的 club。截面的截面就是更短的截面，所以每条保留或新增的 club
都满足[筛选后的相干性](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/PrunedSquare.lean)。

### 后继基数上的相干列表与局部猜测

[对象闭句](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/ExactLists.lean)
`successorLists_derives` 从 ZFC 加“不存在含可测基数的内模型”推出每个
$χ>ℵ_1$ 的 [相干列表](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/NativeLists.lean)。
对每个 $χ^+$ 以下共尾度为 $ω_1$ 的点，有一条序型至多为 $χ$ 的 club。
其每个积点的截面都在该点自己的列表里，每行的大小至多为 $χ$。
`successorLists_native_iff` 双向对应原生表述。单个失败已推出含可测基数的内模型。

在奇异基数处，`singular_board` 用局部图表的二分。
[有界谓词分支](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/PowerLocal.lean)
在首次增加 $χ$ 的子集之前使用部分函数界，从新子集取得生成性。
这允许谓词的支撑序数超过 $χ$，也允许截点就是层高。

在 ZFC 加“不存在含可测基数的内模型”下，对每个 $χ>ℵ_1$，包括奇异基数，
[对象推导](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/Successor.lean)
`successorW_derives` 与 `successorPr_derives` 给出 $W(χ)$ 和 $\Pr(χ^+,ℵ_1)$。
[原生接口](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/NativeSuccessor.lean)
同时给出 $G(χ)$。因此在 ZFC 中，只要有一个这样的 $χ$ 使局部猜测失败，就有含可测基数的内模型。
这条证明不需要 $K$ 中的平方或弱平方。

[单测度分支](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/ActiveLists.lean)
`activeLists_derives` 在 ZFC 中从共同的可迭代载体和编号表推出更精确的列表结论。
`exact_board` 的表同时覆盖某个 club 上所有不可数共尾点。
`ExactOn.lists` 沿正规列取原像，保留序型界，并将每个截面登记到积点自己的行。
这里仍然明列载体假设，未假设内模型中有平方。

下文的失败见证属于反证的中间步骤。
短 club 在某些情形下允许延迟登记，结论没有断言得到弱平方。

### 有界谓词和后继猜测

[猜测与 ccc 保持](ShelahGuessing.md)比较 $H$、$W$、$G$、$\Pr$ 和强几乎不交梯系。
[延迟列表](../InfinitaryCombinatorics/InnerModel/Lists/Late.lean)允许在 $\beta$
取到的截面稍后才编入表，仍须严格早于目标 $\gamma$。
[序型界](../InfinitaryCombinatorics/InnerModel/Guessing/WeakLists.lean)可以是任一固定的
$\chi\leq\rho<\chi^+$，计数仍只用 $\chi$。

在任意 ZFC 模型内固定 $\mu=\chi^+$，其中 $\chi\geq\aleph_1$。对
$i<\mu$ 上的二元关系 $A$，[比较定理](../InfinitaryCombinatorics/InnerModel/Lists/PredicateLevels.lean)
把截断层的首次单射缺失与整个 $J[A]$ 的 Hartogs 数对齐。
[有界谓词](../InfinitaryCombinatorics/InnerModel/Lists/PredicateApproach.lean)
通过 YesMetaZFC 的小图捕获与短 club 构造证明 `predicateLevels_derives`。
[二分](../InfinitaryCombinatorics/InnerModel/Lists/PredicateConsequences.lean)
因而是 ZFC 定理。若 $W$ 失败，所有这些 $J[A]$ 都把同一个 $\mu$ 看成极限基数。
若另有 $H_{\omega_1}(\chi)$，可改用 $\Pr$ 失败。

* 在没有含可测基数的内模型、$\chi>\aleph_1$ 的情形，
  [活跃层](../InfinitaryCombinatorics/InnerModel/Lists/ActiveDerivation.lean)
  给出两张编号表的共同可迭代层。对任一大小至多 $\chi$ 的传递集，原来的单射表和
  满射表从同一处开始避开其中每个种子生成的内类。
  [原生解释](../InfinitaryCombinatorics/InnerModel/Lists/NativeActive.lean)保留两张图。
* [强极限性](../InfinitaryCombinatorics/InnerModel/Lists/PredicateInaccessible.lean)
  也在每个这样的 $J[A]$ 内成立。
  [截面](../InfinitaryCombinatorics/InnerModel/Lists/RankWitness.lean)给出包含指定小传递集为元素的
  高度 $\mu$ 的传递 ZFC 模型，并保留分离和收集模式的内部证书。
  [相对一致性](../InfinitaryCombinatorics/InnerModel/Lists/Consistency.lean)用
  [对象推导](../InfinitaryCombinatorics/InnerModel/Lists/PredicateObstruction.lean)消去
  `failure_strength` 的推导前提。两种失败理论中任一种相容，就能推出
  ZFC 加“存在不可达基数”相容。这里没有断言环境宇宙的 $\mu$ 不可达。

### 在同一张表里收集有界子集

[临界点移动](../InfinitaryCombinatorics/InnerModel/Lists/TerminalComparison.lean)
排除比较终层中给根临界点编号的小图。比较高度因而严格增加。
[对角交](../InfinitaryCombinatorics/InnerModel/Lists/ArchiveDiagonal.lean)
让所有较早的编号图同时落到真初段，并对部分函数的值给出界。

给定一个含两张编号图所有行的共同可迭代层，
[earlyCatalogue_derives](../InfinitaryCombinatorics/InnerModel/Lists/Catalogue.lean)
在 ZFC 中给出一张表，每行大小至多 $\chi$。在 club 多个 $\beta<\chi^+$，
存在一个含 $\chi^+$ 和所有较早编号图的可迭代层 $W$。
若 $x\in W$ 且 $x\subseteq v<\beta$，则 $x$ 已在某个极限行 $v<d<\beta$。
[取壳](../InfinitaryCombinatorics/InnerModel/Lists/MouseBound.lean)后用无降落比较高度。
[首次失去有界性](../InfinitaryCombinatorics/InnerModel/Lists/FirstLoss.lean)
时保留前驱层。若一直没有失去有界性，极限处用原层，后继处用前驱层。

[驻集障碍](../InfinitaryCombinatorics/InnerModel/Lists/CatalogueDerivation.lean)在没有含可测基数的
内模型、$\chi$ 奇异时成立。若 $W(\chi)$ 失败，驻集多个共尾度 $\omega_1$ 的点
没有所有积点截面都能在该点以前登记的短 club。

[正则截点](../InfinitaryCombinatorics/InnerModel/Lists/RegularComparison.lean)
在生成根中用递增部分枚举构造短 club，并把截面沿实际比较映射送回表中。
[排除过早失界](../InfinitaryCombinatorics/InnerModel/Lists/NoEarlyLoss.lean)
用单射反射固定整个初段。若含有较早各行的真初段能给出无界偏函数，取壳会违反
首达高度的最小性。因此 [terminalFailure_derives](../InfinitaryCombinatorics/InnerModel/Lists/TerminalObstruction.lean)
将驻集障碍限制在比较的最后一个后继步。仍须处理该步才能由此推出 $W$。
[traceFailure_derives](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/Obstruction.lean)
进一步给出一张同时容纳原有登记和全部比较层读数的表。每行宽度至多 $χ$。
若 $W$ 失败，仍有驻集多个终步反例避开整张表。
[读数](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/Unavoidable.lean)
只记录在每条种子 club 下都出现的低序数。把层、两张运算图和参数一起打包，
[反拉](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/Pullback.lean)
保持读数，再用上游的有限支撑基
[证明宽度](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/Width.lean)。

[gradeClubs_derives](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/Derivation.lean)
给出一条 ZFC 内的充分条件。若相邻两级在可动输入 $χ$ 时能覆盖 $β$，在空输入时任取参数
都不能覆盖，便有一条序型至多 $χ$ 的 club，每个积点的截面都在该点所在行。
先取[与 club 无关的最短输入](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/Uniform.lean)，
再用[同一条临界尾列](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/Stable.lean)
同时固定较早的读数。[逆坍塌](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/Projection.lean)
只在高阶壳上保持下一等级。行内的满射与目标点的正则性给出
[严格高度界](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/Fit.lean)。
这里仍以两个等级间的覆盖差异为前提。

[resistance_derives](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/Resistance.lean)
在 ZFC 中证明，终端点若漏掉了表中的所有短 club，则前驱层的每个普通有限等级都不能
生成该点以下的全部序数。[同时压缩临界点](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/Block.lean)
和[压缩参数](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/Parameter.lean)
把空输入时的覆盖降回前一级。[零级](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/Base.lean)
的覆盖会给出更早到达的短鼠。这里的等级取遍模型自己的自然数。后继层还可查询新集合是否
属于 club 滤子，不能直接把该滤子替换为前驱层上的迹。

[有限测度程序的归纳](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/ProgramInduction.lean)
解决这一步。把已有图和新增图的输出配对，令两张图在同一闭壳上比较。
[测度量词与序数读回](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/Measurement.lean)
只在下层像中的不动点 club 上比较纤维，上层壳只需包含实际答案。
因而[部分函数的值仍有界](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/ProgramRegular.lean)，
[有界子集仍属前驱层](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/ProgramSubsets.lean)。
在[终端后继](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/Terminal.lean)
重用短鼠上的原构造，就排除了最后一种失败情形。


### 乘积、伪幂和幂运算

- 直接在对象语言中从包含共尾性出发。[逐坐标对角化](../InfinitaryCombinatorics/InnerModel/Products/Diagonal.lean)给任意至多 μ 个截面构造严格上界。[递归](../InfinitaryCombinatorics/InnerModel/Products/Scale.lean)在 μ⁺ 的每一步同时超过此前所有截面和小共尾族的当前项。对大小小于奇异 μ、正则标签在 μ 中无界的乘积，得到按标签尾部严格递增的共尾尺度。
- [表示定理](../InfinitaryCombinatorics/InnerModel/Products/Representation.lean)在任意内部模型中处理包含所有标签尾部的真滤子。对任意基数 ρ < μ，可表示长度在 ρ < cf μ 时为空，在 cf μ ≤ ρ 时恰为单点 {μ⁺}。后一种情形构造了见证，故上确界实际达到。
- [原生真共尾性](../InfinitaryCombinatorics/InnerModel/Products/Native.lean)可使用调用者给定的理想。[伪幂读回](../InfinitaryCombinatorics/InnerModel/Products/ReadPseudopower.lean)逐个对应原生 `Represented`。两个全称闭句在满图模型中分别等价于 SSH。
- [一般幂公式](../InfinitaryCombinatorics/InnerModel/NativePowers.lean)取 ℵ₀ ≤ μ < κ。在 cf κ ≤ μ 时 κ^μ = max(κ⁺, 2^μ)，否则 κ^μ = max(κ, 2^μ)。这里允许 2^μ ≥ κ。

### 原生定理与双向解释

| 接口 | 结论 |
|---|---|
| [`strictCovering_native_iff`](../InfinitaryCombinatorics/InnerModel/NativeStrict.lean)、[`inclusion_native_iff`](../InfinitaryCombinatorics/InnerModel/NativeInclusion.lean)、[`sch_native_iff`](../InfinitaryCombinatorics/InnerModel/NativeArithmetic.lean) | 两向读出覆盖数、包含共尾性与 SCH，包括模型内任意选取的子族和函数 |
| [`progressive_spectrum_iff`、`initial_systems_iff`、`all_tails_iff`](../InfinitaryCombinatorics/InnerModel/PcfConsequences.lean) | 在满图模型中用同一覆盖闭句刻画完整谱、闭合嵌套的初段生成元和给定尾部乘积的真共尾性 |
| [`spectrum_card`、`complete_spectrum`、`singular_cov_pp`、`power`](../InfinitaryCombinatorics/InnerModel/PcfConsequences.lean) | 谱大小按不同因子计数。σ 完备谱保留 cf μ ≥ σ 的聚点 μ 所贡献的 μ⁺。一般幂公式为 κ^μ = max(cof([κ]^μ,⊆), 2^μ) |
| [大基数下界](../InfinitaryCombinatorics/InnerModel/PcfConsequences.lean) | 一例 progressive 谱大小反例、额外谱值、尾部乘积尺度失败、覆盖数或幂公式失败都足以推出含可测基数的内模型 |

**对象层与原生层**　`Derives` 的证明在任意模型中进行。带 `V.SatisfiesSentence` 的双向读回使用完整的 SmallGraph 宇宙。[集合](../InfinitaryCombinatorics/InnerModel/SmallFamilies.lean)、[共尾性](../InfinitaryCombinatorics/InnerModel/SmallCofinality.lean)与[函数](../InfinitaryCombinatorics/InnerModel/SmallPowers.lean)通过实际编码对应。索引、坐标和尺度层仍在原来的宇宙。谱与生成元接口使用 SSH 的全称等价刻画，不能把任意模型的内部基数替换成外部基数。

### 对象层 PCF 谱与生成元

这里的 X 是索引集，a(i) 是正则基数，|X| < a(i)。允许标签重复，计数时只取不同的值。

1. [最小初段](../InfinitaryCombinatorics/InnerModel/Spectrum/LeastCut.lean)在模型的超滤子里找到最小的标签上界。超滤子要么集中在一个因子上，要么集中在严格聚点 μ 的下方并包含所有相应尾部。[分类](../InfinitaryCombinatorics/InnerModel/Spectrum/Classification.lean)与[实现](../InfinitaryCombinatorics/InnerModel/Spectrum/Realization.lean)给出两向等价。谱恰由因子和这些 μ⁺ 组成。
2. [谱大小](../InfinitaryCombinatorics/InnerModel/Spectrum/SizeSentence.lean)先在 ZFC 中证明谱可收集成集合。不同聚点能由介于两者之间的因子区分。[读回](../InfinitaryCombinatorics/InnerModel/Spectrum/ReadSize.lean)得到 |pcf(a)| = |ran(a)|。一例反例就足以推出含可测基数的内模型。这里没有使用 PCF 猜想推出 SSH 的逆命题。
3. [同时生成元](../InfinitaryCombinatorics/InnerModel/Spectrum/Systems.lean)把任意一组正则阈值 τ 的初段 {i | a(i) ≤ τ} 收集为模型内同一张函数图。每个初段生成相应的理想商，对支撑谱闭合，并含有其支撑谱中所有阈值的初段。[原生读回](../InfinitaryCombinatorics/InnerModel/Spectrum/Native.lean)给出 `SpectralSystem`。
4. [σ 完备谱](../InfinitaryCombinatorics/InnerModel/Spectrum/ReadComplete.lean)保留因子，额外值 μ⁺ 要求 σ ≤ cf μ。证明在每个超滤扩张中使用同一条尺度，再把初段判据反映回原滤子，最后才用其完备性。
5. [严格 Γ 表示](../InfinitaryCombinatorics/InnerModel/Spectrum/ReadGamma.lean)在原乘积上验证可表示长度是全谱的最大元。对 1 < σ ≤ cf μ < θ ≤ μ，[覆盖数与伪幂](../InfinitaryCombinatorics/InnerModel/Spectrum/NativeCovPP.lean)在同一闭句中给出最小值、上确界和达到上确界的表示。

### ZFC 内部的互推

[六个方向](../InfinitaryCombinatorics/InnerModel/Spectrum/Equivalences.lean)把 `Products.pseudopowers` 分别与 `spectra`、`generators`、`systems` 相互推出。这里无需内模型假设。对每个奇异 μ、每个基数 ρ < μ 及任意 τ，伪幂句子断言

`Rep(μ, ρ, τ) ↔ cf μ ≤ ρ ∧ τ = μ⁺`。

* [真共尾性存在](../InfinitaryCombinatorics/InnerModel/Spectrum/UltraLength.lean)只用 ZFC。正则因子沿超滤子从下方趋于 μ 时，对角上界排除了长度至多 μ 的共尾表。对最短共尾表作递归得到严格递增的共尾链。最短性还给出长度的正则性。
* [从伪幂出发](../InfinitaryCombinatorics/InnerModel/Spectrum/Compressed.lean)，先限制到超滤子中的初段，再将超滤子推到互异的因子上。伪幂句子确定刚得到的链长。由渐进性，每个纤维小于对应的正则因子，因而[拉回](../InfinitaryCombinatorics/InnerModel/Spectrum/PullScale.lean)仍然共尾。
* [反向](../InfinitaryCombinatorics/InnerModel/Spectrum/FromSpectrum.lean)从精确谱或初段生成元得到 μ⁺ 上界。再构造宽度至多 cf μ 的乘积及其尾超滤子，得到每个允许宽度上的表示。单独的谱基数等式不参与反推。

### Ψ 空间

[对象测试](../InfinitaryCombinatorics/InnerModel/StarTests.lean)把有限选取编码成一张可数列表和逐次宽度。[对角化](../InfinitaryCombinatorics/InnerModel/StarLarge.lean)为每个列表、函数和有限截断分配一块独立的候选指标，从中选出列表外的指标。[读回](../InfinitaryCombinatorics/InnerModel/ReadOrdinary.lean)把孤立点替换为包含它的行，再由原生行判据返回任意开覆盖。

- [完整星选择判据](../InfinitaryCombinatorics/InnerModel/NativeStars.lean)适用于 cf |𝒜| > ω 的 AD 族。star-Menger 等价于 |𝒜| < 𝔡，star-Hurewicz 等价于 |𝒜| < 𝔟。
- [Tsaban 推论 2.6](../InfinitaryCombinatorics/InnerModel/NativeSeparation.lean)给出 𝔟 < 𝔡 当且仅当存在 strongly star-Menger 但非 star-Hurewicz 的 Ψ 空间。[必要性只用 ZFC](../InfinitaryCombinatorics/InnerModel/StarSeparation.lean)，反向只需 𝔟 处的支撑上界，可构造大小恰为 𝔟 的 AD 见证。
- [纯 SSH 结果](../InfinitaryCombinatorics/MAD/PsiStarSSH.lean)给出普通性质成立但强性质失败时的共尾性限制。[有限表](../InfinitaryCombinatorics/MAD/PsiTableSSH.lean)还给出 Tsaban 定理 3.2 的原生证明。不能把上述两个普通星选择判据直接外推到可数共尾。

### 有限表与连续统之间的间隔

[有限表](../InfinitaryCombinatorics/InnerModel/Tables/Rows.lean)的每一行是 κ 的有限子集，行由 ω 编号，逐行按包含排序。[上下界](../InfinitaryCombinatorics/InnerModel/Tables/Upper.lean)分别使用可数支撑与支配函数。用一个有限参数补足最终支配遗漏的行。反方向从共尾表族提取支撑基和支配族。

[对象推导](../InfinitaryCombinatorics/InnerModel/Tables/Statements.lean)在 ZFC 中证明 𝔟 ≤ cf 𝔡。若所有无限 κ ≤ 𝔠 都满足 cof(Fin(κ)^ω) = 𝔡 · κ，则区间 [𝔡,𝔠) 中只有有限个基数。反向使用包含共尾性公式。[双向读回](../InfinitaryCombinatorics/InnerModel/Tables/Native.lean)把这两条推导还原成 Tsaban 定理 3.2 的有限后继判据，也包括 κ = ω。


[因子公式](../InfinitaryCombinatorics/InnerModel/Tables/Factorization.lean)在 ZFC 中给出 cof(Fin(κ)^ω) = max(𝔡, cof([κ]^ω, ⊆))。当 ℵ₀ ≤ κ ≤ 𝔡 时，用包含共尾性公式将它化为 𝔡，得到定理 3.2(1)。[原生接口](../InfinitaryCombinatorics/InnerModel/Tables/ReadFactorization.lean)复用 `CoverBound.pullback`，所以底集可以是任意给定的无限类型。

## English

**Hypothesis.** There is no inner model with a measurable cardinal. The [sentence](../InfinitaryCombinatorics/InnerModel/InnerMeasurable.lean) is equivalent to the upstream class predicate in every ZF model. The object theory adds its negation to ZFC. The native hypothesis uses that same predicate in the full small-graph universe.

### Reading order

1. [Core families](../InfinitaryCombinatorics/InnerModel/CoreFamily.lean) uses Dodd–Jensen covering and GCH in the core model. For ℵ₀ < μ < κ at most κ⁺ blocks of size at most μ cover each request of size at most μ by one block. [Covering](../InfinitaryCombinatorics/InnerModel/CoverSentence.lean) and [SCH](../InfinitaryCombinatorics/InnerModel/SingularArithmetic.lean) have object derivations.
2. [Native covering](../InfinitaryCombinatorics/InnerModel/NativeCover.lean) interprets the sentence in both directions. At singular κ, take μ = (cf κ)⁺ and use the [existing pseudopower bounds](../InfinitaryCombinatorics/PCF/CoverCharacterization.lean) to get pp(κ) = κ⁺. This includes countable cofinality and aleph fixed points. The converse uses the global one-block theorem.
3. [Strict covers](../InfinitaryCombinatorics/InnerModel/NativeStrict.lean) have value κ⁺ for 1 < σ ≤ cf κ < θ ≤ κ, with strict cutoffs κ, θ, σ. For ℵ₀ ≤ μ < κ, [inclusion cofinality](../InfinitaryCombinatorics/InnerModel/NativeInclusion.lean) is κ⁺ if cf κ ≤ μ and κ otherwise. The countable case uses internal slicing and assembly.
4. [PCF applications](../InfinitaryCombinatorics/InnerModel/PcfConsequences.lean) use global equivalences with the cover sentence for the full progressive spectrum, nested closed initial generators, and true cofinalities modulo proper ideals seeing the tails. Distinct factors determine the spectrum size. One counterexample to this size law already implies an inner model with a measurable. In arbitrary models all cardinal and function-space assertions remain internal. The native equivalences use the full graph universe.
5. [Star selection](../InfinitaryCombinatorics/InnerModel/NativeStars.lean) treats arbitrary open covers of Ψ-spaces of AD families with uncountable size cofinality. The star-Menger and star-Hurewicz thresholds are 𝔡 and 𝔟 respectively. The [two implications of the separation](../InfinitaryCombinatorics/InnerModel/NativeSeparation.lean) transfer separately. Existence of a strongly star-Menger space failing star-Hurewicz implies 𝔟 < 𝔡 in ZFC. For the converse the support bound at 𝔟 suffices. The witness has size 𝔟. It need not be maximal.

### The core model, enumeration tables and square

Let $K$ be the Dodd–Jensen core model.

* [Cofinality bounds](../InfinitaryCombinatorics/InnerModel/CoreBounds.lean) and [their native interpretation](../InfinitaryCombinatorics/InnerModel/NativeCore.lean) give
  $\operatorname{cf}^V(\alpha)\le |\operatorname{cf}^K(\alpha)|^V\le\max(\aleph_1,\operatorname{cf}^V(\alpha))$ for all limit ordinals if there is no inner model with a measurable. In particular, a regular of $K$ of ambient size above $\aleph_1$ has ambient cofinality equal to that size. Every singular cardinal stays singular in $K$ with the correct successor.
* Under the same hypothesis, [successor charts](../InfinitaryCombinatorics/InnerModel/SuccessorCharts.lean) provide $H=H^K_{\kappa^+}$ and two tables in $K$ at each singular $\kappa$. All entries and proper prefixes belong to $H$. At every nonzero $\beta$ the second map retracts the injection $\beta\to\kappa$ from the first table. [Readback](../InfinitaryCombinatorics/InnerModel/NativeCharts.lean) keeps the same graphs and carrier throughout.
* [Power agreement](../InfinitaryCombinatorics/InnerModel/PowerAgreement.lean) proves in ZFC that for uncountable $\kappa$ and $\theta=(\kappa^+)^K$, the conditions $\mathcal P(\kappa)^K\subseteq L$, $H^K_\theta\subseteq L$ and $H^K_\theta\in L$ are equivalent. Any of them gives $\theta=(\kappa^+)^L$ and a square graph there in $L$. [Comparison capture](../InfinitaryCombinatorics/InnerModel/ComparisonCapture.lean) characterizes $K\ne L$ over ZFC by agreement with a single class generated by an iterable stage, on any given set of parameters and above any given ordinal bound.
* [Relativization](../InfinitaryCombinatorics/InnerModel/CoreRelativization.lean) applies to arbitrary sentences. In the absence of an inner model with a measurable, [transfer](../InfinitaryCombinatorics/InnerModel/SingularSquare.lean) uses singular square **inside** $K$ as a premise. Power agreement suffices for a local conclusion. [Failure witnesses](../InfinitaryCombinatorics/InnerModel/NativeObstruction.lean) include a subset of $\kappa$ in $K\setminus L$ and two nonconstructible graphs at the same index $(\kappa^+)^L$. This leaves open the general construction of square in $K$.

### Sizes and weak square

[SizeComparison](../InfinitaryCombinatorics/InnerModel/SizeComparison.lean) proves a ZFC equivalence for each $A∈K$. Its Hartogs number is correct exactly when every set $B∈K$ that embeds into $A$ in the ambient universe has such an embedding in $K$. Represent $B$ by a cardinal in $K$ before testing its size outside. Without an inner model with a measurable, this applies to every singular cardinal. [NativeSizes](../InfinitaryCombinatorics/InnerModel/NativeSizes.lean) reads both directions on small index sets.

[WeakTransfer](../InfinitaryCombinatorics/InnerModel/Lists/WeakTransfer.lean) preserves the entire graph of the sequence of families. Upward transfer uses just a full transitive embedding of ZF models. Reflection needs width witnesses in the source, which follow from source choice and agreement on the Hartogs number. [NativeCoreWeak](../InfinitaryCombinatorics/InnerModel/Lists/NativeCoreWeak.lean) retains the actual injections in $K$ at arbitrary ordinal heights.

`singularCoreWeakSquares_derives` assumes weak square at the singulars of $K$ explicitly. It produces a graph in $K$ at each ambient singular cardinal. The ZF derivation `weakLists_derives` uses that graph for lists at any specified cofinality.

**Weak square in the ambient universe.** The [derivation](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/SingularWeak.lean)
`singularWeakSquares_derives` proves $\square^*_χ$ for every singular $χ$ over ZFC
with no inner model containing a measurable. At each nonzero limit $γ<χ^+$ the family
is nonempty and has size at most $χ$. Every club has order type at most $χ$ and its cut
at each proper accumulation point belongs to the family at that point. The
[native theorems](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/NativeSingularWeak.lean)
reuse `singularWeakSquares_native_iff`. The ZFC derivation `singularWeakSquares_lower_bound`
turns failure at a single singular into an inner model with a measurable. This construction
makes no assertion that the graph belongs to $K$ or that the width is one.
The [public example](../CheckInnerModel.lean) applies the native contrapositive to
[bad scales](../InfinitaryCombinatorics/PCF/SquareScale.lean). Given a singular $κ$,
factors satisfying `Factors a κ`, and a `TailScale` of length $κ^+$, badness of this
scale implies an inner model with a measurable. This native application allows any
linear index order in the same universe.

A [single table](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/PullClub.lean) works
for all uncountable cofinalities. At countable cofinality choose a cofinal $\omega$-sequence
with no proper accumulation points. [Prune each row](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/Prune.lean)
to entries whose cuts are listed in the original table, then add one suitable club at each limit.
A cut of a cut is the shorter cut, so both retained and added clubs satisfy
[coherence after pruning](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/PrunedSquare.lean).

### Coherent lists and local guessing at successor cardinals

The [kernel derivation](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/ExactLists.lean)
`successorLists_derives` gives [coherent lists](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/NativeLists.lean)
for every $χ>ℵ_1$ over ZFC with no inner model containing a measurable cardinal.
Every point of cofinality $ω_1$ below $χ^+$ has a club of order type at most $χ$.
Its cut at each accumulation point belongs to that point's own list of size at most $χ$.
`successorLists_native_iff` gives both directions of the native reading.
A failure at a single such cardinal implies an inner model with a measurable.

At singulars, `singular_board` uses the two alternatives for the local charts.
The [bounded predicate case](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/PowerLocal.lean)
uses the partial function bound just before the first new subset of $χ$, then generation
from that subset. The support ordinal can exceed $χ$ and the cut may be the level height.

Assume ZFC and that no inner model contains a measurable cardinal. For every
$χ>ℵ_1$, including singular $χ$, the [kernel proofs](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/Successor.lean)
`successorW_derives` and `successorPr_derives` give $W(χ)$ and $\Pr(χ^+,ℵ_1)$.
The [native interface](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/NativeSuccessor.lean)
also gives $G(χ)$. Thus a single failure of local guessing at such a successor implies
an inner model with a measurable over ZFC. This proof uses neither square nor weak square in $K$.

The [one-measure case](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/ActiveLists.lean)
`activeLists_derives` assumes a common iterable carrier for the charts over ZFC.
The single table in `exact_board` works on a club at all points of uncountable cofinality.
The normal preimages in `ExactOn.lists` preserve the order type bound and place each
cut on the row of the accumulation point itself. No inner-model square is assumed.

The failure witnesses below are intermediate steps of a proof by contradiction.
Some short clubs allow late registration. The conclusion does not assert weak square.

### Bounded predicates at a successor

[Guessing and ccc preservation](ShelahGuessing.md) compares $H$, $W$, $G$, $\Pr$ and strong AD ladders.
A [delayed list](../InfinitaryCombinatorics/InnerModel/Lists/Late.lean) may record a trace from
$\beta$ later, still strictly before the target $\gamma$. The rank bound may be any fixed
$\chi\leq\rho<\chi^+$ while the [counting argument](../InfinitaryCombinatorics/InnerModel/Guessing/WeakLists.lean)
uses only $\chi$.

Fix $\chi\geq\aleph_1$ and $\mu=\chi^+$ in the ambient ZFC model.
For each binary relation $A$ on an ordinal $i<\mu$, compare injections in the truncated hierarchy
to the [actual Hartogs number](../InfinitaryCombinatorics/InnerModel/Lists/PredicateLevels.lean)
in $J[A]$. [Bounded predicates](../InfinitaryCombinatorics/InnerModel/Lists/PredicateApproach.lean)
use small graph capture and short clubs in YesMetaZFC to discharge `predicateLevels`.
The [dichotomy](../InfinitaryCombinatorics/InnerModel/Lists/PredicateConsequences.lean)
is thus a theorem of ZFC. Failure of $W$ implies that every such $J[A]$ sees $\mu$ as a
limit cardinal. Under $H_{\omega_1}(\chi)$ one may use failure of $\Pr$ instead.

* With no inner model with a measurable and $\chi>\aleph_1$, the
  [active case](../InfinitaryCombinatorics/InnerModel/Lists/ActiveDerivation.lean)
  gives an iterable stage containing both charts. For every transitive set of size at
  most $\chi$, a common tail of the [original charts](../InfinitaryCombinatorics/InnerModel/Lists/NativeActive.lean)
  lies outside the relative constructible classes for all seeds in that set.
* [Strong limit](../InfinitaryCombinatorics/InnerModel/Lists/PredicateInaccessible.lean)
  holds in each such $J[A]$. A [rank section](../InfinitaryCombinatorics/InnerModel/Lists/RankWitness.lean)
  gives a transitive ZFC model of height $\mu$ containing any specified small transitive set.
  The [consistency transfer](../InfinitaryCombinatorics/InnerModel/Lists/Consistency.lean)
  now uses an [object derivation](../InfinitaryCombinatorics/InnerModel/Lists/PredicateObstruction.lean)
  to discharge the extra premise of `failure_strength`. Consistency of either failure theory
  implies consistency of ZFC with an inaccessible. Inaccessibility of $\mu$ here is internal
  to the predicate universes.

### A common catalogue for bounded subsets

[Moving a critical point](../InfinitaryCombinatorics/InnerModel/Lists/TerminalComparison.lean)
rules out a numbering of the root index by a smaller ordinal in the terminal iterate.
This gives strict height comparison. [Diagonal intersection](../InfinitaryCombinatorics/InnerModel/Lists/ArchiveDiagonal.lean)
puts the earlier numberings in proper segments with simultaneous bounds on partial functions.

Given a common iterable stage containing the rows of both charts,
[earlyCatalogue_derives](../InfinitaryCombinatorics/InnerModel/Lists/Catalogue.lean)
produces a table of width at most $\chi$ in ZFC. At club many $\beta<\chi^+$,
one iterable level $W$ contains $\chi^+$ and all the earlier numberings.
Whenever $x\in W$ and $x\subseteq v<\beta$, some limit row $v<d<\beta$ contains $x$.
The [hull comparison](../InfinitaryCombinatorics/InnerModel/Lists/MouseBound.lean)
uses the no-drop theorem. Take the predecessor at the [first loss of boundedness](../InfinitaryCombinatorics/InnerModel/Lists/FirstLoss.lean).
When there is no loss, use the limit level itself or the predecessor of a successor.

At singular $\chi$, assuming no inner model with a measurable, [failure of $W(\chi)$](../InfinitaryCombinatorics/InnerModel/Lists/CatalogueDerivation.lean)
gives stationarily many points of cofinality $\omega_1$ with no short club whose accumulation
cuts are catalogued before that point.

At a [regular cut](../InfinitaryCombinatorics/InnerModel/Lists/RegularComparison.lean) the
increasing partial enumeration in the generated root gives a short club, and the comparison
map transfers its cuts into the catalogue. [Reflecting injections](../InfinitaryCombinatorics/InnerModel/Lists/NoEarlyLoss.lean)
fixes entire initial segments. An unbounded partial function in a proper segment containing
the earlier charts would give a hull reaching the cut too soon. Hence
[terminalFailure_derives](../InfinitaryCombinatorics/InnerModel/Lists/TerminalObstruction.lean)
confines the stationary obstruction to the final successor step. That step remains open.
[traceFailure_derives](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/Obstruction.lean)
adjoins all the comparison readings to the original table at once. Each row still
has size at most $χ$, and failure of $W$ still leaves stationarily many terminal
counterexamples to that table. A
[reading](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/Unavoidable.lean)
records the low ordinals obtained for every club of seeds. The level, both
operations and the parameter travel as a single code.
[Pullback](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/Pullback.lean)
preserves the reading, so the finite support basis of the iterate gives the
[width bound](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/Width.lean).

[gradeClubs_derives](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/Derivation.lean)
proves a sufficient condition in ZFC. If two consecutive grades cover $β$ with moving
input $χ$ and no choice of parameter works with empty input, there is a club of order
type at most $χ$ whose cuts are registered at the accumulation points themselves.
Choose the [least input](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/Uniform.lean)
before choosing a club. A [single critical tail](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/Stable.lean)
then stabilizes the earlier readings. The [inverse collapse](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/Projection.lean)
need only preserve the next grade on the upper hull. The surjection in the row and
regularity of the target cut give a [strict height bound](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/Fit.lean).
The change in coverage between the two grades is a hypothesis here.

[resistance_derives](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/Resistance.lean)
proves in ZFC that no ordinary finite grade of the predecessor generates all ordinals
below a terminal point at which every short club misses the table.
[Compressing critical points](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/Block.lean)
and [packing parameters](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/Parameter.lean)
reduce empty-input coverage to the preceding grade. At
[grade zero](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/Base.lean) a cover
would give an earlier short mouse. Grades range over the model's own natural numbers.
The successor can query the club filter on new sets, so its predicate cannot simply be
replaced by the trace on the predecessor.

[Induction on finite measured programs](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/ProgramInduction.lean)
handles the new queries. Pairing the old and new outputs compares both graphs on one hull.
[Measure quantifiers and ordinal returns](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/Measurement.lean)
compare fibres on a club of fixed points in the lower image. Only the actual answer needs
to lie in the upper hull. Thus [partial functions stay bounded](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/ProgramRegular.lean)
and [bounded subsets already belong to the predecessor](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/ProgramSubsets.lean).
At the [terminal successor](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/Terminal.lean)
the original short-mouse argument now excludes the last case of failure.

### Products, pseudopowers and powers

The object derivations factor through `inclusion → Products.tails → Products.pseudopowers`. [Diagonal bounds](../InfinitaryCombinatorics/InnerModel/Products/Diagonal.lean) handle up to μ sections. A [recursion of length μ⁺](../InfinitaryCombinatorics/InnerModel/Products/Scale.lean) dominates both the history and a cofinal enumeration for regular factors unbounded in singular μ on fewer than μ coordinates. The scale works modulo every proper ideal seeing all label tails.

For any cardinal ρ < μ the [set of represented lengths](../InfinitaryCombinatorics/InnerModel/Products/Pseudopower.lean) is empty below cf μ and exactly {μ⁺} otherwise. The latter includes attainment. The [filter interpretation](../InfinitaryCombinatorics/InnerModel/Products/ReadFilter.lean) and [pointwise representation equivalence](../InfinitaryCombinatorics/InnerModel/Products/ReadRepresentation.lean) identify this with native PCF. Both universal sentences independently characterize SSH in the full graph universe.

A separate [power calculation](../InfinitaryCombinatorics/InnerModel/Powers.lean) for ℵ₀ ≤ μ < κ gives κ^μ = max(κ⁺, 2^μ) if cf κ ≤ μ, and max(κ, 2^μ) otherwise. [Both readings](../InfinitaryCombinatorics/InnerModel/NativePowers.lean) allow the binary power to dominate.

### Internal PCF spectra and generators

For a family a of regular cardinals indexed by X with |X| < a(i), find the [least cut](../InfinitaryCombinatorics/InnerModel/Spectrum/LeastCut.lean) belonging to each ultrafilter. The [classification](../InfinitaryCombinatorics/InnerModel/Spectrum/Classification.lean) and [realization](../InfinitaryCombinatorics/InnerModel/Spectrum/Realization.lean) give exactly the factors and successors μ⁺ of strict accumulation points. Distinct accumulation points have a factor between them. [Counting](../InfinitaryCombinatorics/InnerModel/Spectrum/Cardinality.lean) and [size readback](../InfinitaryCombinatorics/InnerModel/Spectrum/ReadSize.lean) give |pcf(a)| = |ran(a)| even with repetitions. The proof of the lower bound from a counterexample requires no converse from the PCF conjecture to SSH.

[Systems](../InfinitaryCombinatorics/InnerModel/Spectrum/Systems.lean) collects a single graph of the initial generators {i | a(i) ≤ τ} for a given family of regular thresholds. [Readback](../InfinitaryCombinatorics/InnerModel/Spectrum/Native.lean) gives generation, closure and nesting in the original `SpectralSystem` API.

For the [σ-complete spectrum](../InfinitaryCombinatorics/InnerModel/Spectrum/ReadComplete.lean) the additional values require σ ≤ cf μ. The scale persists in every ultrafilter extension. The [cut tests](../InfinitaryCombinatorics/InnerModel/Spectrum/CompleteCuts.lean) reflect back to the given filter, where its completeness applies. The [Γ representation](../InfinitaryCombinatorics/InnerModel/Spectrum/GammaFactors.lean) uses distinct factors and an actual maximum of the same spectrum. For 1 < σ ≤ cf μ < θ ≤ μ, [one sentence](../InfinitaryCombinatorics/InnerModel/Spectrum/CovPP.lean) gives both the strict covering minimum and the attained pseudopower μ⁺.

### Equivalences over ZFC

[The implications](../InfinitaryCombinatorics/InnerModel/Spectrum/Equivalences.lean) identify `Products.pseudopowers` with each of `spectra`, `generators` and `systems` in arbitrary ZFC models, without an inner-model assumption. The pseudopower sentence states `Rep(μ, ρ, τ) ↔ cf μ ≤ ρ ∧ τ = μ⁺` for every singular μ, cardinal ρ < μ and every τ.

* [Existence of true cofinality](../InfinitaryCombinatorics/InnerModel/Spectrum/UltraLength.lean) uses ZFC alone. For regular factors converging from below to μ along an ultrafilter, diagonal bounds rule out cofinal lists of length at most μ. Recursion on a shortest list gives a strictly increasing cofinal chain. Minimality also gives regularity of its length.
* [From pseudopowers](../InfinitaryCombinatorics/InnerModel/Spectrum/Compressed.lean), restrict to a cut in the ultrafilter and push it onto the distinct factors. The sentence determines the length of the chain just constructed. Progressivity bounds the size of each fibre strictly below its regular factor, so the [pullback](../InfinitaryCombinatorics/InnerModel/Spectrum/PullScale.lean) remains cofinal.
* [Conversely](../InfinitaryCombinatorics/InnerModel/Spectrum/FromSpectrum.lean), the exact spectrum or the initial generators give the upper bound μ⁺. A product of width at most cf μ and an ultrafilter extending its tails supply a representation at every admissible width. No reverse implication uses the cardinality of the spectrum alone.

### Finite tables and the gap to the continuum

The [table order](../InfinitaryCombinatorics/InnerModel/Tables/Rows.lean) uses inclusion in every row. [Both bounds](../InfinitaryCombinatorics/InnerModel/Tables/Upper.lean) separate countable supports from dominating functions. Finite padding accounts for the rows missed by eventual domination. A cofinal family gives back a support base and a dominating family.

The [object proofs](../InfinitaryCombinatorics/InnerModel/Tables/Statements.lean) give 𝔟 ≤ cf 𝔡 and the necessity of a finite successor gap from 𝔡 to 𝔠 in ZFC. The converse uses the inclusion formula. [Two-sided interpretation](../InfinitaryCombinatorics/InnerModel/Tables/Native.lean) identifies the criterion with Tsaban's Theorem 3.2 for every infinite cardinal up to the continuum, including ℵ₀.


[Factorization](../InfinitaryCombinatorics/InnerModel/Tables/Factorization.lean) gives cof(Fin(κ)^ω) = max(𝔡, cof([κ]^ω, ⊆)) in ZFC. For ℵ₀ ≤ κ ≤ 𝔡 the inclusion law reduces this to 𝔡, as in Theorem 3.2(1). [Readback](../InfinitaryCombinatorics/InnerModel/Tables/ReadFactorization.lean) reuses `CoverBound.pullback` to work over arbitrary infinite carriers.

### Sources · 来源

- A. J. Dodd, *The Core Model* (1982), [§17, Definition 17.24 and Lemma 17.25](https://doi.org/10.1017/CBO9780511600586.023), [§21, Corollary 21.4](https://doi.org/10.1017/CBO9780511600586.028).
  The book uses square in $K$ to obtain square at singular cardinals. The proof here does not assume square in $K$.
  书中以 $K$ 内的平方推出奇异基数上的平方。这里的推导没有假设 $K$ 内的平方。

- [YesMetaZFC, Dodd–Jensen covering](https://github.com/lanxinge/YesMetaZFC/blob/e7fb9012b45134b4428302a5e3398064c94c596b/YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoveringTheorem.lean) · [GCH in the core model](https://github.com/lanxinge/YesMetaZFC/blob/e7fb9012b45134b4428302a5e3398064c94c596b/YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoreGCH.lean)
- [Tsaban, Combinatorial aspects of selective star covering properties in Ψ-spaces](https://arxiv.org/abs/1405.7208), Theorems 2.1 and 2.2, Corollary 2.6 and Theorem 3.2.
- [Native PCF library and provenance · 原生 PCF 及来源](PCF.md) · [MAD and Ψ-spaces · MAD 与 Ψ 空间](MAD.md)

### Verification · 验收

`python tools/check_bridge.py inner-model` builds this import, checks the public examples and audits the imported declarations. `./verify.ps1` also checks isolation of the native import and the four dependency locks.

局部验收使用 `python tools/check_bridge.py inner-model`。全库验收使用 `./verify.ps1`，另查原生入口隔离与四套工程锁。
