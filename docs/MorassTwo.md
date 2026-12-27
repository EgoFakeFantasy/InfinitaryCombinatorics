# Simplified gap-two morasses · 简化二阶 morass

[Lean entry · 总入口](../InfinitaryCombinatorics/MorassTwo.lean) ·
[Native laws · 原生条件](../InfinitaryCombinatorics/Principles/MorassTwo/Stages.lean) ·
[Object sentence · 对象句子](../Jensen/MorassTwoStatement.lean)

## 中文

目标句为 `Derives ZF (Thinning.inL Jensen.MorassTwo.statement)`。在模型内依次取
$\theta=\kappa^+$、$\mu=\theta^+$。同一套系统使用一张高为 $\theta$、顶行序型为 $\mu$
的下图，以及高为 $\kappa$、末阶段截到 $\theta$ 的上层嵌入族。**完整存在性仍未证明。**

### 同步延长上下两张图

[后继定理](../Jensen/MorassTwoTowerStep.lean)在 ZFC 中从
`Tower_d` 及指定的下层箭头 $t:i\to a$ 构造下一对表。$a<\kappa$ 是当前上层末行的宽度，
也是当前下图的最后一行。结论保留两表的旧单元，给出 $a<b<\kappa$ 及以 $i$ 为临界层、
在 $i$ 上逐点等于 $t$ 的右支。新塔仍满足原条件。没有预设右支或预设下一张下图。

1. [切口作用](../Jensen/MorassTwoCutAction.lean)取
   $f_*(c)=\sup_{x<c}(f(x)+1)$。对 $y<\varphi_a$ 置
   $r_y=\{x:t(x)\le y\}$。[复制行](../Jensen/MorassTwoCopyRank.lean)按字典序枚举
   $(f_*(r_y),y)$，其中 $f:i\to j$。$i=j$ 时取恒等。相同的对只算一次。
2. [同步分裂](../Jensen/MorassTwoCopyFork.lean)使用点 $x$ 在 $i$ 的唯一祖先 $z$。
   右支把 $x$ 送到 $(x+1,t(z))$ 的秩。这个标签是该切口的最小标签，
   所以移动支恰从旧分裂点的像开始移动。
3. [延长下图](../Jensen/MorassTwoTailDiagram.lean)时，经过接缝的箭头先在 $a$ 分解。
   对两个进入新极限行的箭头，在旧图取共同末因子并提升。
   [右支](../Jensen/MorassTwoRightExtension.lean)的尾段作用覆盖每个新箭头族。
4. [上层后继](../Jensen/MorassTwoUpperSuccessor.lean)在模型内部选取左支和复合码，
   保留指定右支的原码。[保留旧行](../Jensen/MorassTwoKeepUpper.lean)同时搬运原有的极限覆盖见证。
   [双向读回](../InfinitaryCombinatorics/Constructible/MorassTwoTowers.lean)保留同一对表，
   箭头数和行宽的小性仍在模型内计算。

[有限高度](../Jensen/MorassTwoFiniteTowers.lean)用模型自己的 $\omega$ 归纳。
`finiteTowers_in_L_derives` 断言对每个内部自然数 $n$，存在上层末指标为 $n$ 的塔。

### 同步的连续极限

[连续极限定理](../Jensen/MorassTwoContinuous.lean)假设已有上表的长度 $H$ 和下图的高度
$\theta$ 都是小于 $\kappa$ 的非零极限序数。上表的旧端点在 $\theta$ 中严格递增且共尾，
每对旧端点间都具有全部左支。两表满足原来的小性界。结论同时添上第 $H$ 行和
第 $\theta$ 行，保留原来每个单元和全部左支。允许可数共尾数。

- [下图的包含映射](../Jensen/MorassTwoInitialMaps.lean)直接从有向性与初段唯一性推出。
  在极限行把命中两个点的箭头分解到同一行，即可证明固定初段的覆盖。
- [上图的共同分解](../Jensen/MorassTwoUpperCommon.lean)先把两个旧表示移到同一较晚行，
  再用该行到极限行的包含嵌入。[覆盖证明](../Jensen/MorassTwoUpperLimit.lean)
  也包含终点为新行的下层箭头。将它在旧端点分解，后因子决定左支。
- [小性](../Jensen/MorassTwoUpperWidth.lean)计数模型内选出的实际编码。
  [双向读回](../InfinitaryCombinatorics/Constructible/MorassTwoContinuous.lean)用同一张图
  比较点的标号及下层箭头在整个源行上的函数。每条旧嵌入的[延长](../InfinitaryCombinatorics/Principles/MorassTwo/Direct.lean)在新目标处唯一。

### 同一对表实现全部真阶段

[长塔定理](../Jensen/MorassTwoLongTowers.lean)在 ZFC 中对每个不可数正则
$\kappa$ 和任意内部请求表 $P$，同时构造长度为 $\kappa$ 的下表 $D$ 和上表 $U$。
对每个 $j<\kappa$，直接截取这两个集合就能得到末指标为 $j$ 的塔。
也可从含全部左支、端点严格递增的任一给定塔继续延长，保留旧单元。

- [后继请求](../Jensen/MorassTwoTowerRequests.lean)把 $P$ 的第 $j$ 行读成若干对
  $(i,t)$。只要有合法对，就采用其中一对作为右支的临界层和入口箭头。
  只有临界层可用时，取该层的包含映射。没有可用临界层时，取第零层的包含映射。
- [取并](../Jensen/MorassTwoTowerChain.lean)只读每个阶段已经覆盖的单元。
  [高度证明](../Jensen/MorassTwoTowerHeights.lean)在真极限处使用正则性，
  在长度 $\kappa$ 处利用严格递增性得到上端点的上确界恰为 $\kappa$。
  [超限依赖选择](../Jensen/MorassTwoTowerRun.lean)在模型内部完成一次递归。
- [原生读回](../InfinitaryCombinatorics/Constructible/MorassTwoLongTowers.lean)
  在同一张图上逐行核对[后继与极限规则](../InfinitaryCombinatorics/Constructible/MorassTwoRowRules.lean)。
  `Universe.long_tower_in_L` 以 L 的正则性为准。

这里两张表的索引都严格小于 $\kappa$。连续选择没有提供覆盖 $\kappa^+$ 的末阶段，
也没有给出宽度为 $\kappa^{++}$ 的下图终行。要接上二者，还须安排与终行相容的跳跃和比较。

### 上层的层投影

[层图](../Jensen/MorassTwoProjectMap.lean)只保留 $x<\theta_i$ 的取值，省去端点。
[投影表](../Jensen/MorassTwoProjectTable.lean)在模型内收集所有这些箭头。
[共同分解](../Jensen/MorassTwoProjectTriangles.lean)由原嵌入的分解降下，
[后继覆盖](../Jensen/MorassTwoProjectRows.lean)分别来自左支和右支。
首行宽度为一时，`projectionLaw_derives` 在 ZF 中给出普通图。

- [应用](../Jensen/MorassTwoLevelProjection.lean)中的 `projected_towers` 从递归起点验证首行，
  在同一组真初段上给出第三张表。对于给定的完整系统，`System_d.project` 在首行条件下
  得到普通的简化 morass，且其行宽在一个 club 上严格大于下图相应行宽。
- [原生投影](../InfinitaryCombinatorics/Principles/MorassTwo/Projected.lean)按源行上的限制比较箭头。
  [双向读回](../InfinitaryCombinatorics/Constructible/MorassTwoProjection.lean)无须模型外良基性。
  [三表入口](../InfinitaryCombinatorics/Constructible/MorassTwoProjectedTowers.lean)
  为 `Universe.projected_tower_in_L`。

### 左支和首个移动层

- [自动得到左支](../Jensen/MorassTwoAutomaticSpans.lean)。
  在极限层先用[共同分解](../Jensen/MorassTwoSpanLimit.lean)证明旧层上的满射性，
  再由[刚性](../Jensen/MorassTwoRigidOld.lean)得到恒等作用。
  [箭头覆盖](../Jensen/MorassTwoSpanArrows.lean)随即给出端点间每条下层箭头对应的左支。
  这一证明在 ZF 中成立，无须首行归一化。
- [首个移动层](../Jensen/MorassTwoPivot.lean)可为源端点。
  [两因子](../Jensen/MorassTwoUpperFactors.lean)都固定更低各层。
  [点作用的复合](../Jensen/MorassTwoPointStep.lean)给出唯一一条实现整行作用的下层箭头。
  参见[原生定义](../InfinitaryCombinatorics/Principles/MorassTwo/Pivot.lean)
  和[双向读回](../InfinitaryCombinatorics/Constructible/MorassTwoPivot.lean)。
- [任意给定的塔](../Jensen/MorassTwoPivotLaw.lean)现在都能继续到全部真初段。
  [原生扩张](../InfinitaryCombinatorics/Constructible/MorassTwoExtendTower.lean)
  保留起始两张表的旧单元，不再单独假设 `Spans`。

### 同一 club 上的下层箭头

- 在正则不可数 κ 处，若上层第 κ 行宽度超过 κ、先前各行宽度小于 κ，
  则在[同一 club](../Jensen/MorassTwoExactCuts.lean) 上，命中 κ 的映射都在源坐标 i 首次移动。
  [这条下层箭头](../Jensen/MorassTwoCentre.lean)不依赖选用的映射。
- [相容性和最终分解](../Jensen/MorassTwoCentreFactors.lean)给出[一张内部表](../Jensen/MorassTwoSpine.lean)。
  每个进入 κ 的下层箭头最终经表中各项分解，每个点最终都被覆盖。
  参见[原生陈述](../InfinitaryCombinatorics/Principles/MorassTwo/Spine.lean)和[同表双向读回](../InfinitaryCombinatorics/Constructible/MorassTwoSpine.lean)。
- [端点跳跃](../Jensen/MorassTwoSpineLaw.lean)是必要条件。
  在上述 club 中每个 i 处，较早端点的上确界为 i，而当前端点严格大于 i。
  因此 `TowerExtension_d` 给出的最终连续端点序列不能保留到这样的第 κ 行。

### 跳过的层与极限处的新下层图

- [共同末因子](../Jensen/MorassTwoSuffixLaw.lean)同时适用于一整行点和全部入箭头的像。
  若上层图把 x 以下各层送到 r 以下，且 r 严格小于 x 的像，便有一条从 r 到该像的下层箭头，
  在各新源行的整个定义域上给出分解。见[复合](../Jensen/MorassTwoVerticalGap.lean)、
  [原生陈述](../InfinitaryCombinatorics/Principles/MorassTwo/Suffix.lean)与
  [同一图上的双向解释](../InfinitaryCombinatorics/Constructible/MorassTwoSuffix.lean)。
- [下层图判据](../Jensen/MorassTwoAtlasLaw.lean)只在片段来源处要求已建好下层图。
  指定保分裂点、可共同细化并覆盖层、点和箭头的片段族后，目标端只需验证序数行和函数图。
  [极限有向性](../Jensen/MorassTwoAtlasJoin.lean)在原像是后继时用共同末因子。
  [顺序](../Jensen/MorassTwoAtlasOrder.lean)和[两支分裂](../Jensen/MorassTwoAtlasFork.lean)
  都在共同片段中检查。[原生图](../InfinitaryCombinatorics/Constructible/MorassTwoAtlasDiagram.lean)
  使用同一批编码。判据仍需要实际构造片段族和良序的目标行。

### 同时补齐两张表的末行

- [新判据](../Jensen/MorassTwoLargeAtlas.lean)保留 κ 以下的下层图、直到 κ⁺ 以前的函数图、
  相容且覆盖目标的上层片段族，以及同一张下层表上多于 κ⁺ 条不同的完整路径。
  [行宽](../Jensen/MorassTwoAtlasWidths.lean)由来源和点作用唯一性控制。
  [路径自动可比](../Jensen/MorassTwoCommonPaths.lean)使用正则不可数高度上的闭点，
  不要求在可数共尾的中间高度也成立。
- [双末行构造](../InfinitaryCombinatorics/Constructible/MorassTwoBothRows.lean)先用已有的大链定理
  接上 κ⁺⁺ 宽的下末行，再在保留旧单元的情况下完成上末行。
  反向用[祖先路径](../Jensen/MorassTwoAncestorChain.lean)把任一极限行注入可比路径族。
  [原生路径](../InfinitaryCombinatorics/Principles/MorassTwo/Paths.lean)的
  [逐点解释](../InfinitaryCombinatorics/Constructible/MorassTwoPaths.lean)要求每个矩形用同一条箭头。
  [双向桥接](../InfinitaryCombinatorics/Constructible/MorassTwoLargeAtlas.lean)在模型内计算基数。
  `large_in_L_derives_iff` 给出原核中的等价归约，仍待构造满足条件的同一张表。

### 投影极限的点行

- [沿祖先路径](../Jensen/MorassTwoAlong.lean)把旧点送至后续各层，
  [在共同后继层比较](../Jensen/MorassTwoColumnOrder.lean)所得等价类。
  [点行判据](../Jensen/MorassTwoColumnLaw.lean)在 ZF 内给出整张秩表存在的充要条件，
  并证明在所有旧点上保留原宽度和取值。
- 在 ZFC 中，如果所有内部 ω 序列在高度中有界，
  [下降列论证](../Jensen/MorassTwoColumnDescent.lean)推出各行良序。
  可数共尾时[最终常值路径](../Jensen/MorassTwoConstantColumns.lean)仍可直接处理。
  [本地直极限](../InfinitaryCombinatorics/Principles/MorassTwo/VerticalRow.lean)
  和[整表双向解释](../InfinitaryCombinatorics/Constructible/MorassTwoColumns.lean)使用同一张模型内的表。
  点行本身没有指定行间箭头或分支数。

### 从层投影恢复箭头与相容片段

- 在[共同看到两端的阶段](../Jensen/MorassTwoPanels.lean)开始搬运旧箭头。
  [极限函数](../Jensen/MorassTwoPanelGraph.lean)定义在整个源行上。
  [横向复合](../Jensen/MorassTwoPanelProduct.lean)把三边沿同一条上层映射搬运。
  [旧行](../Jensen/MorassTwoOldPanels.lean)保留原箭头和登记表。
- [分裂点](../Jensen/MorassTwoPanelCritical.lean)由两条分支在后续阶段的取值确定。
  [同一个普通图的所有截断](../Jensen/MorassTwoPanelCut.lean)给出真嵌入，
  [同一次分解](../Jensen/MorassTwoPanelFits.lean)同时处理层、点和完整箭头。
  [覆盖与共同细化](../Jensen/MorassTwoPanelAtlas.lean)给出整个下层真初段。
- [对象定理](../Jensen/MorassTwoPanelLaw.lean)在 ZF 中把这项构造归约到点行良序，
  并证明所得下层单元唯一。ZFC 中内部可数序列有界就足够。
  [双向解释](../InfinitaryCombinatorics/Constructible/MorassTwoPanels.lean)
  读出新图的箭头和每个截断。在不可数正则上极限无需另验良序。
  该定理尚未指定新端行或给出足够多的路径。

### 用一个早期点判定路径数

- 令 θ = κ⁺。固定早期点和两处位置，在[同一个较晚阶段](../Jensen/MorassTwoMarkEdge.lean)
  用一条旧箭头检验两处点值能否接起来。[无界支撑](../Jensen/MorassTwoMarkBranch.lean)
  决定唯一完整路径。两条路径不同恰好对应一次跨支撑检验失败。
- 反向先在[任给驻集上固定每条路径的读法](../Jensen/MorassTwoMarkIndex.lean)，
  再借助 θ⁺ 的正则性[统一早期点](../Jensen/MorassTwoMarkFibre.lean)。
  对给定投影，[对象定理](../Jensen/MorassTwoMarkLaw.lean)把超过 θ 条路径
  等价地换成同一点的超过 θ 个两两不相容的驻集支撑。
- [两层末行](../InfinitaryCombinatorics/Constructible/MorassTwoMarkedCompletion.lean)
  由上述条件给出并保留两张旧表。[原生读法](../InfinitaryCombinatorics/Constructible/MorassTwoMarks.lean)
  用实际的上层嵌入和下层箭头，支撑族和大小比较都在模型内。
  在 L 中找到具有这族支撑的投影仍是存在性问题。

### 共尾重置处的极限和小性

- 重置发生在普通**层投影**上。任一末映射都能[经过一次重置的包含分支](../Jensen/MorassTwoFactorReset.lean)。
  改走右支会[同时抬高各点](../Jensen/MorassTwoRaiseReset.lean)，保留包含则能
  [实现指定的整张映射](../Jensen/MorassTwoLiftTerminal.lean)。
  [反向读出](../Jensen/MorassTwoPanelRow.lean)保证没有多余的层映射。
- [ZF 中的极限步骤](../InfinitaryCombinatorics/Constructible/MorassTwoResetLift.lean)
  接受任意合法下层延拓，也可以直接取并。点列必须良序。
  在 ZFC 中，极限高度内每条可数序列有界足以保证这一点。
- 对 κ 以下的小阶段，[点行宽度](../Jensen/MorassTwoSmallPanels.lean)由旧行覆盖。
  [末映射的作用](../Jensen/MorassTwoTerminalKey.lean)由中间阶段、旧上层映射、目标位置和末条下层箭头确定。
  [选择代表元](../Jensen/MorassTwoTrimEnd.lean)后，实际编码数小于 κ。
  [原生接口](../InfinitaryCombinatorics/Constructible/MorassTwoReducedLift.lean)保留同一投影。
  [所得塔](../InfinitaryCombinatorics/Constructible/MorassTwoSmallLift.lean)能继续下一次指定入口的后继步。
  这里没有假设所有可数共尾极限自动通过良序检验。

### 沿给定层投影的递归

- [后继行](../Jensen/MorassTwoMatchStep.lean)保留指定的下层入口。旧宽度与分裂点
  [唯一决定右支的层映射和目标宽度](../Jensen/MorassTwoShift.lean)。
  [三角形的两个方向](../Jensen/MorassTwoMatchTriangle.lean)给出所有早行的精确投影。
- [任意请求关系](../Jensen/MorassTwoRequestPlan.lean)都可在给定分裂点上使用。
  有合法请求就选其中一条，否则用该分裂点上的包含映射。
- 在普通图的每个相关极限都有共尾重置且各行宽度小于 κ 时，
  [内部递归](../Jensen/MorassTwoAlignedRun.lean)给出[两种可能](../InfinitaryCombinatorics/Constructible/MorassTwoRoute.lean)。
  或者同一对表覆盖所有真级，或者某个相容前缀在可数共尾极限的宽度跳跃里
  出现[首个不良基列](../Jensen/MorassTwoColumnGap.lean)。
  若宽度在所有可数共尾极限连续，第二项不可能发生。
  [原生读写](../InfinitaryCombinatorics/Constructible/MorassTwoRouted.lean)保留具体入口与投影。
  某次选择失败不能排除其他选择成功。递归本身还没有给出 κ 处的两层末行。

### 可数共尾处的列与直接并

- [水平箭头的跳跃](../Jensen/MorassTwoArrowGaps.lean)是指某个输入的值与此前的像之间有空隙。
  [区间反射](../Jensen/MorassTwoGapReflection.lean)和[上层归纳](../Jensen/MorassTwoUpperGaps.lean)
  把像箭头的跳跃拉回源箭头。后继处只要求右支在非零分裂点保留标号，零分裂处可自由选取入口。
- [最小列定理](../Jensen/MorassTwoMinimum.lean)在 ZF 中对任意极限共尾数成立。
  若某列序不良基，取无最小元的[末段](../Jensen/MorassTwoFinalCut.lean)。
  [行内最小值首次严格下降](../Jensen/MorassTwoFirstDrop.lean)只能发生在后继步。
  [连续读值](../Jensen/MorassTwoReadDrop.lean)与[列下降](../Jensen/MorassTwoReadDescent.lean)
  将失败传到更低的投影坐标，与最小性矛盾。最小性始终在模型内部检验。
- [零分裂请求](../Jensen/MorassTwoZeroPlan.lean)在有合法请求时选取其中一条。
  在 ZFC 中，对有共尾重置的指定普通 morass，构造可一直推进到上层末行，允许可数共尾处跳跃。
  [在 L 中](../InfinitaryCombinatorics/Constructible/MorassTwoDirectSystem.lean)先取一个这样的普通 morass，
  再对每个请求关系给出实际两层图。上层末行仍投影到指定图，且任何保留全部下层真行的合法末行扩展都能配上新的上层末行。
- [双向读写](../InfinitaryCombinatorics/Constructible/MorassTwoDirectPresentation.lean)使用同一个上层表。
  对 θ = (κ⁺)ᴸ，[直接并的末宽](../Jensen/MorassTwoDirectWidth.lean)精确为 θ。
  `System_d κ θ θ` 与所求的 `System_d κ θ (θ⁺)ᴸ` 有不同的末宽。仍需构造足够多的相容分支。

### 从旧图判断新点行的良序性

- [跳跃记录](../Jensen/MorassTwoGapRecord.lean)只看轨迹实际经过的右支。记下行号、投影支撑与读值。
  分裂点处的入口必须真的跳过一个点。沿水平箭头继续读时，要求这条箭头在该输入连续。
  [比较两条记录](../Jensen/MorassTwoJumpTest.lean)时，后一条必须更晚，读值严格低于前一条的像，
  支撑严格上升或两者都在终点。判据要求模型内每个非空记录子集都有极小元。
- [极限传递](../Jensen/MorassTwoQuietLimit.lean)在同一次细化中抓住行内最小值和任意一个可能被跳过的点。
  若出现最早的坏行，[共尾性引理](../Jensen/MorassTwoCofinalJumps.lean)保证总能在指定阶段以后、
  指定较低支撑之上找到跳跃。[ZF 中的充要条件](../Jensen/MorassTwoJumpMinimum.lean)适用于下层高度为极限序数的投影，
  不限制上层极限的共尾性，也不要求正入口为包含。
- [小塔提升与指定分裂](../InfinitaryCombinatorics/Constructible/MorassTwoJumpLift.lean)复用同一判据。
  对固定小塔，判据与能提升等价。一条构造历史失败，并不排除其他历史。
  [在 L 中](../InfinitaryCombinatorics/Constructible/MorassTwoJumpOrder.lean)，
  用列秩将内部判据与外部 `WellFounded` 双向转换，再读成原生的诱导极限。该步骤没有增加末行宽度。

### 每个序号可以各用一张图

- 固定 θ = κ⁺、μ = θ⁺。[三种关联](../Jensen/MorassTwoIncidenceCode.lean)把 κ 以下的下层边、竖向点作用和投影矩形
  记为 κ 的一个子集。[顶行刚性](../Jensen/MorassTwoSharedTop.lean)和[路径搬运](../Jensen/MorassTwoSharedPaths.lean)
  表明，同一编码的诱导极限具有相同的完整路径。[序号](../Jensen/MorassTwoPathBook.lean)计入模型内的全部前驱。
  同一路径在两张图里的序号[相同](../Jensen/MorassTwoSharedRank.lean)。
- 在 2^κ ≤ θ 下，超过 θ 条分别可实现的路径中，[超过 θ 条可以同时实现](../Jensen/MorassTwoConcentration.lean)。
  也可以只要求对每个 ξ < μ，某张图上某一条路径的序号至少为 ξ。
  [集中序号](../Jensen/MorassTwoCollectRanks.lean)给出一张具有超过 θ 条路径的诱导极限图。反推无需幂集界。
- [对象推导](../InfinitaryCombinatorics/Constructible/MorassTwoRankCompletion.lean)用 L 内的幂集界消去基数算术前提，
  并由此判据推出完整系统。[原生序同构](../InfinitaryCombinatorics/Constructible/MorassTwoPosition.lean)只比较在 L 有编码的前驱。
  [双向接口](../InfinitaryCombinatorics/Constructible/MorassTwoIndividualRank.lean)使用 L 内计算的两次后继。
  仍需构造序号任意高的路径。未断言每个完整系统都来自这种诱导极限。

### 用驻集上的单个标记检验序号

- 在不可数正则高度 θ，[读出前驱](../Jensen/MorassTwoRankTrace.lean)得到连续递增的迹。
  [在 club 上比较](../Jensen/MorassTwoRankClub.lean)只用到较小序号所在图的行宽界。
  对两张窄图，[序号比较](../Jensen/MorassTwoRankOrder.lean)等价于驻集上逐点比较，也等价于 club 上逐点比较。
  两侧都在模型中量化 club。[原生接口](../InfinitaryCombinatorics/Constructible/MorassTwoRankFilter.lean)保留这个限制。
- 普通 morass 的[顶点祖先路径](../Jensen/MorassTwoReferenceRank.lean)在全部路径中的序号等于顶点坐标。
  对任意给定驻集 S 和任意一个参考序号，找一个[旧标记](../Jensen/MorassTwoStationaryMark.lean)，使其在 S 的某个驻子集上
  两两相容，并在每个选中高度容纳不短于参考值的[列链](../Jensen/MorassTwoTallMark.lean)。
  [充要性](../Jensen/MorassTwoReferenceTests.lean)在 ZFC 中证明。不同序号可以各换图、标记和驻子集。
  [外部递增链](../InfinitaryCombinatorics/Constructible/MorassTwoColumnChain.lean)无须在 L 内成集，链的每一列都要有 L 编码。
- [直接末行](../Jensen/MorassTwoInitialRanks.lean)给出每个 ξ < θ 的路径，在所有 i > ξ 处取值 ξ。
  在 L 内取 θ = κ⁺，[对象推导](../InfinitaryCombinatorics/Constructible/MorassTwoLocalCompletion.lean)已实现这整个初段。
  [第一个界点](../Jensen/MorassTwoClimbing.lean) θ 本身要求一个能够容纳任意长于给定 ξ < θ 的列链的标记。
  [本地等价](../InfinitaryCombinatorics/Constructible/MorassTwoMeetsPath.lean)保留驻集和标记坐标。

### 在一张图中实现闭区间 [0, θ]

1. [水平图](../Jensen/MorassTwoTipDiagram.lean)在第 i 层取 i+1，固定 i 以下的点，允许端点 i 移到闭区间 [i,j] 内的任意点。
   对普通箭头 f : a → b，给出一个严格界 t ≤ b 后，[提升](../Jensen/MorassTwoCapAction.lean)在层上把 a 送到 b，在点上把 a 送到 t。
   [竖向乘积](../Jensen/MorassTwoCapProduct.lean)完全由普通乘积和端点的像决定。
2. [投影](../Jensen/MorassTwoCapProjection.lean)恰好恢复原图。[计数](../Jensen/MorassTwoCapCount.lean)直接约束实际编码。
   [后继层](../Jensen/MorassTwoCapStep.lean)的右支只能取 t = b。
   在极限处[同时拉回两个端点](../Jensen/MorassTwoCapJoin.lean)，再用[三个目标值](../Jensen/MorassTwoCapUnion.lean)覆盖水平箭头。
   [逐层分解](../Jensen/MorassTwoCapStages.lean)对任意序数高度成立。
3. [列坍缩](../Jensen/MorassTwoCapPoint.lean)的值等于普通图的像。
   θ = κ⁺ 时，[实际诱导图的谱](../Jensen/MorassTwoCapSpectrum.lean)恰为 [0, θ]，恒等路径的序号为 θ。
   [对象推导](../Jensen/MorassTwoEndpointLaw.lean)给出 ZF 中的一般提升、ZFC 中从普通 morass 出发的构造及其在 L 内的无条件实例。
   [双向读法](../InfinitaryCombinatorics/Constructible/MorassTwoEndpointPresentation.lean)对前驱路径保留 L 编码要求。
   这里得到的完整表末宽是序数后继 θ+1。要达到 κ⁺⁺，仍须在 (θ, κ⁺⁺) 内实现共尾多的序号。

### 一条右支同时实现任意有限空隙集

在任何已建塔上取旧行 $i<a$。给定该行中模型内部有限的点集 $X$，可以延长两张表，
使某条后继右支在 $i$ 开始移动，入口箭头 $t$ 恰在 $X$ 的点处有空隙。
这里 $x$ 处有空隙指存在 $y<t(x)$，使每个 $z<x$ 都满足 $t(z)<y$。

1. [零切口](../Jensen/MorassTwoBottomPivot.lean)把下一次水平分裂放到指定像 $s(q)$。
   [移动支](../Jensen/MorassTwoPush.lean)保留 $q$ 以下的读值，把 $q$ 送到旧行宽，
   空隙集从原来的集合精确变成它与 $\{q\}$ 的并。
2. [整段构造](../Jensen/MorassTwoRun.lean)能以任意旧箭头为起点，允许重复或乱序的请求。
   每次实际分裂都能在[同一条末箭头的分解](../Jensen/MorassTwoReplays.lean)中找到。
   [最后一步](../Jensen/MorassTwoCutBlock.lean)将它用作上层入口。若普通投影在这段先逐次重置、再在 $i$ 分裂，提升保持该投影。
3. [有限集归纳](../Jensen/MorassTwoCutCalendar.lean)在模型内排定请求。从包含出发得到
   [精确空隙定理](../Jensen/MorassTwoFiniteEntrances.lean)，包括空集。此后两表可保留到全部真阶段。
   [原生读法](../InfinitaryCombinatorics/Constructible/MorassTwoCutWitness.lean)保留同一条右支与箭头的编码。
   前接任何左支后，所有终止于 $i$ 的箭头都按同一个 $t$ 后复合。

任意有限次操作都能实现，不推出可数列有共同延长。此处没有从有限逼近推断极限行的良序性。

### 连续极限处保留指定的下层末行

设 $H$ 是小于 $κ$ 的极限，上层从宽度一出发，各行端点的上确界为 $θ<κ$。
在 $H$ 以下无界多次有嵌入把第零层送到当时的端点。
[重置判据](../Jensen/MorassTwoResetView.lean)证明这等价于普通投影在 $H$ 共尾地重置。

* [箭头界](../Jensen/MorassTwoResetBound.lean)把通往 $H$ 的每条普通箭头整体压在 $θ$ 内的一个点以下。
  因此箭头已经出现在旧行，且所有末宽为 $θ$ 的相容普通投影在 $H$ 的箭头完全相同。
* [公共数据](../Jensen/MorassTwoFreeFront.lean)只用 ZF 选出。每个水平层已在某个旧端点以下，
  因而可以沿常尾给列排序。这一步不要求 $H$ 的共尾性不可数。
* 在 ZFC 或 $L$ 内，[延长定理](../InfinitaryCombinatorics/Constructible/MorassTwoFreeFront.lean)允许随后任取一张保留旧行的合法窄下层图，
  包括其给定的末行。只需为这张图选一次上层末行，所有相容的连续投影都能共用。
  给定任一入射箭头后，下一次右支在全部适用的早期行上有同一入口，还保留分裂位置相符的投影。
  [原生接口](../InfinitaryCombinatorics/Constructible/MorassTwoFlexibleTower.lean)按同一张图读回全部入射箭头。

结论依赖下层末行满足原图公理。它把这项检验与上层的同步分开，尚未构造一般无限请求的下层末行。

### 在可数共尾极限也能保留的映射族

在水平图的共尾多行之间选取满足复合律的[映射](../Jensen/MorassTwoTransport.lean)。
这里有两项独立的条件。

1. 对选定的 $f:i→j$ 与 $g:j→k$，若 $z<f(x)$ 且 $z$ 不在 $f$ 的值域中，则 $g(z)=z$。
   只用这项条件，在 ZF 内就能证明最终沿所选映射前进的路径构成良序。
   [初段论证](../Jensen/MorassTwoMobileSegment.lean)从非空路径集中任取一条。
   若在其起始行看不到集合中某条更低的路径，那条更低的路径将固定下来，
   届时它以下的整段都能在同一行看见。因此总能在一行的标号中取最小值。
2. 对每个标记行，存在一个更晚的标记行，其中有一个标号大于或等于该映射的全部像。
   [共同界](../Jensen/MorassTwoCarryRoom.lean)保证整条箭头能进入末行。
   若行宽和极限高度均小于不可数正则 $κ$，则[新行](../Jensen/MorassTwoTransportRows.lean)仍窄于 $κ$。

来自各标记行的末箭头同时交换。略去任意有界初段后它们仍覆盖末行，
所以每条末箭头的[空隙恰为先前空隙的并](../Jensen/MorassTwoLimitBindings.lean)。
[双层延长](../InfinitaryCombinatorics/Constructible/MorassTwoTransportLift.lean)在上节条件下将这张下层图接回上层。
[原生等价](../InfinitaryCombinatorics/Constructible/MorassTwoTransportArrows.lean)只对同一来源的指定箭头取并。
以上定理不预设共尾性不可数，但要求已给出满足两项条件的映射族。

### 沿同一入口逐步实现缺口

固定源行 $i$ 与请求集合 $X$。当旧入口的缺口都在 $X$ 中且还有未实现的请求时，
[后继步](../Jensen/MorassTwoGrowFork.lean)实现最小的未满足请求。
这里要求当前水平末行的下方至少有两行。
[比较映射](../Jensen/MorassTwoGrowingMap.lean)固定这个请求的像以下的点，
并在余下请求的像以上、比较映射的值域所及范围内不留空隙。

极限处只给定共尾多行的入口，要求每个入口仍有未满足的请求，且任意两行之间都存在这样的比较映射。
[唯一性与复合](../Jensen/MorassTwoGrowComposition.lean)给出一族相容映射。
[末行入口](../Jensen/MorassTwoMarkedLimit.lean)的缺口恰好是各旧入口缺口的并。
末行允许恰好完成全部请求。若上层有根且共尾多次从底行移动，
[上层映射](../InfinitaryCombinatorics/Constructible/MorassTwoGrowingLift.lean)可在选定入口族前统一选好。
[原生读法](../InfinitaryCombinatorics/Constructible/MorassTwoGrowingArrows.lean)在同一张图上双向解释这个并集等式。

### 在有根塔上实现任意内部缺口集合

给定一座有根的真初段塔、低于其水平末行的源行 $i$ 和模型内的任意标签子集 $X$，
[入口定理](../InfinitaryCombinatorics/Constructible/MorassTwoAllEntrances.lean)给出较晚右支上的一条入口箭头，
其缺口集合恰为 $X$。这座塔随后仍能按任意请求表延长到全部真阶段。
有限集合的原定理保留，无需有根条件。

1. [递归记录](../Jensen/MorassTwoTrackRule.lean)保留原来的两张表，同时记下末行和入口。
   [投影到塔链](../Jensen/MorassTwoTrackTowers.lean)后直接使用原有的并塔定理。
2. 在每个真极限，[两侧的共尾性](../Jensen/MorassTwoTrackMoves.lean)使上节的
   [共同延长](../InfinitaryCombinatorics/Constructible/MorassTwoTrackClosure.lean)适用。
3. 若始终未完成，则[超限依赖选择](../Jensen/MorassTwoTrackChoice.lean)产生长 $κ$ 的记录。
   [最小未满足请求](../Jensen/MorassTwoTrackBounds.lean)将活跃阶段单射入 $X$，
   与[源行宽度小于 $κ$](../Jensen/MorassTwoTrackStops.lean)矛盾。
4. [原生见证](../InfinitaryCombinatorics/Constructible/MorassTwoNativeEntrances.lean)沿用同一内部编码。
   结论允许为不同请求另选延长，尚未给出在同一终图上实现全部请求的结论。

### 实现有序扩张并保留全部缺口

在同样的有根塔中，设源行 $i$ 的宽度为 $u$，给定内部序嵌入 $t: u ↪ α$，其中 $α < κ$。
[有序插值定理](../InfinitaryCombinatorics/Constructible/MorassTwoInterpolatedEntrance.lean)
在较晚右支上安装一条真实入口 $m$，并给出从 $α$ 到该入口目标行的序嵌入 $g$，
满足 $g ∘ t = m$，且 $m$ 与 $t$ 有完全相同的缺口。$g$ 不要求是水平图中的箭头。

1. [替代箭头判据](../Jensen/MorassTwoAlternateLaw.lean)在 ZF 内刻画 $x$ 处的缺口。
   另一箭头与原箭头在 $x$ 之前一致，且值域完全低于原箭头在 $x$ 处的值。
2. [加宽中间行](../Jensen/MorassTwoWideRow.lean)后在旧标签之上留出 $α$ 的副本。
   [按次序插入](../Jensen/MorassTwoInsertOrder.lean)遗漏点，再限制回原行。
3. [本地序嵌入](../InfinitaryCombinatorics/Constructible/MorassTwoDrawingInterpolation.lean)
   使用模型中有编码的输入，给出分解和缺口的双向翻译。这里每次给定一张图，
   尚未把所有图放入同一终层。

### 在同一入口上同时实现有界长度的标记图

在有根的真初段塔上固定源行 $i$，允许它就是原端行。记该行宽度为 $u$。
给定 $α < κ$ 和 $X ⊆ u$，[共同入口定理](../InfinitaryCombinatorics/Constructible/MorassTwoCommonFactor.lean)
先选好一座延长塔和入口 $m:u ↪ w$。缺口恰为 $X$。
每个缺口及像集之后的尾段都容得下 $α$。

* 给定两张内部标记 $f:σ ↪ u$、$t:σ ↪ β$，其中 $β ≤ α$，要求 $g ∘ t = m ∘ f$。
  对 $t$ 遗漏的位置，将它放在下一标记对应的旧点之前、所有更早旧点之后。
  没有下一标记时放在末尾。按这个约定，[充要条件](../Jensen/MorassTwoMarkOrder.lean)
  是 $t$ 每个缺口的 $f$ 像都在 $X$ 中。两个像集恰在公共标记上相交。
* [统一函数表](../Jensen/MorassTwoMarkTable.lean)在模型内同时给出所有相容请求的答案。
  相同的物理切口和遗漏位置读出同一标签。这一步由 ZF 推出。
* 取 $X=u$ 时，[同一个上嵌入](../Jensen/MorassTwoEarlierMarks.lean)把每条旧入箭头 $f$
  送到实际复合 $m ∘ f$，表中每个相应答案都给出它的分解。
  [本地接口](../InfinitaryCombinatorics/Constructible/MorassTwoFactorMarks.lean)
  使用有内部图编码的序嵌入。这里固定了一行和一个长度界，还需要处理不同行的相容性与极限。

### 极限行上的可移动标记

给定一族共尾选出的行和沿这些行相容的映射，考虑从某行起沿选定映射前进的路径。
如果路径在某个这样的阶段位于 $x$，而某条后续映射 $f$ 使 $f(x)$ 下方有一点严格高于所有
$f(y)$（$y<x$），就把该路径纳入[跳点检验](../Jensen/MorassTwoGapMinimum.lean)。

* [ZF 的判据](../Jensen/MorassTwoTransportCriterion.lean)给出三个等价条件。
  全体路径按最终比较良序，只检验上述路径也良序，或存在来自同一序数的相容标记。
  标记在各行保持并反映次序，随映射移动，覆盖每一处跳点，允许新标记中途加入。
* 设 $κ$ 不可数正则，高度是 $κ$ 以下的极限序数，各行宽度小于 $κ$，
  每个选定行在某个更晚的选定行中有有界像。
  在 ZFC 中及 ZF 的 $L$ 中，上述条件等价于存在[一行共同的极限](../Jensen/MorassTwoGuideLimit.lean)，
  对全部相容标记同时有效。没有共尾数限制。
* [极限图](../Jensen/MorassTwoGuideFront.lean)的定义域恰为出现过的标记。
  各步若还反映标记，极限箭头也反映。标记遍历整个序数时，
  [本地读出](../InfinitaryCombinatorics/Constructible/MorassTwoNativeGuide.lean)给出相应的序嵌入。
  这个判据处理一条已选出的链，整座塔仍须构造相容的链。

### 用投影末箭头缩小极限检查范围

考虑上层极限处的层投影，设原水平高度也是极限。若 $z$ 是第一个列序非良序的坐标，
则 $z>0$，且对命中 $z$ 的**每一条**末箭头 $f$，任意区间 $(w,z]$（$w<z$）
都包含 $f$ 的某个跳点像。旧图中较晚的一次跳跃，其支撑 $e$ 可能被 $f$ 略过。
这时取第一个跨过它的输入，[所得跳点像在 $[e,z]$ 内](../Jensen/MorassTwoGapInterval.lean)。

* [ZF 中的检验](../Jensen/MorassTwoExposedLaw.lean)只需检查满足上述条件的坐标。
  更具体地，给每个坐标选一条经过它的箭头，设跳点像都在 $T$ 内。
  只需检验 $T$ 内的正坐标及其从下方逼近的极限。上一节的极限标记图提供这样的覆盖。
* 在小性和共尾重置等原有假设下，[提升定理](../InfinitaryCombinatorics/Constructible/MorassTwoSparseLift.lean)
  给出相应的充要条件。若登记的末箭头只有一个可能的跳点像 $e$，且给定它的祖先路径，
  则存在完整的这一步提升当且仅当该路径上的列良序。
  [本地检验](../InfinitaryCombinatorics/Constructible/MorassTwoNativeExposure.lean)双向读取每条箭头上的区间条件。

### 第一条新水平行上的两种构造一致

设原水平高度为 $N$。沿投影中 $N$ 的祖先路径 $p$ 选取共尾多个上层阶段。
要求相应的 $p(i)$ 严格递增且在 $N$ 中共尾，水平选定箭头在标签上的作用与上层嵌入相同。
这是 [FoldRows](../Jensen/MorassTwoFoldRows.lean) 的条件。

* [列与水平路径的配对](../Jensen/MorassTwoFoldColumn.lean)只需在一个已经沿链前进的阶段取到同一标签。
  配对给出保序双射。ZF 证明列良序当且仅当存在水平序数标记。
* 加上水平行界后，提升生成的[入箭头](../Jensen/MorassTwoFoldToGate.lean)都有水平路径表示。
  反过来，[每个这样的表示](../Jensen/MorassTwoFoldFromGate.lean)都由提升生成。
  [同一个终行表](../Jensen/MorassTwoFoldRegistry.lean)给出水平补全，宽度和逐点序号都与列枚举一致。
* 在原有小性、共尾重置条件下，若选定的投影末箭头只可能在 $N$ 处取到跳点像，
  [完整的一步提升](../InfinitaryCombinatorics/Constructible/MorassTwoLinkedLift.lean)等价于存在上述水平标记。
  [本地读出](../InfinitaryCombinatorics/Constructible/MorassTwoLinkedDrawing.lean)直接使用提升所得图中的箭头。
  这里还需要给定投影末行与对应链。

### 从一个移动坐标构造投影终行

设 $H,N<κ$ 是开塔的两个极限高度，投影从根开始，底部移动共尾。
在共尾多个上层阶段 $i$ 选出坐标 $x_i$，严格递增且在 $N$ 中共尾。
[移动条件](../Jensen/MorassTwoSingleLevel.lean)只要求每对 $i<j$ 间有一个嵌入，
使其真初段上的层映射固定 $x_i$ 以下，将 $x_i$ 送到 $x_j$，且跳跃只能发生在 $x_i$。

* 这些层映射自动复合。[越过重置阶段的不动点](../Jensen/MorassTwoSingleBounds.lean)
  给出像的界，一个标记足以[完成普通投影](../Jensen/MorassTwoSingleEnd.lean)。
  [终行](../Jensen/MorassTwoSinglePoint.lean)把每个 $x_i$ 恰好送到 $N$。
* 提取全部对应的[水平映射](../Jensen/MorassTwoShiftGraph.lean)。
  上层嵌入在旧初段上的一致性给出[复合律](../Jensen/MorassTwoShiftTrace.lean)。
* [提升判据](../InfinitaryCombinatorics/Constructible/MorassTwoProjectedShift.lean)
  证明存在提升当且仅当这条水平链有序数标记。只在要求整行与水平完成一致时
  才用到水平像有界。可按[原生序数映射](../InfinitaryCombinatorics/Constructible/MorassTwoNativeShift.lean)
  双向读取移动条件。这里仍以旧塔和所选移动为前提。

### 一个移动层上的带标记比较

给定两个序数之间的严格保序映射 $t:σ→β$，把旧标记 $f$ 沿实际水平箭头
$m$ 送到新标记 $g$。要求 $g∘t=m∘f$，两幅像只在这些共同标记处相交，
并且 $m$ 的跳跃集恰好是 $t$ 的跳跃集在 $f$ 下的像。

* [后继步](../InfinitaryCombinatorics/Constructible/MorassTwoChange.lean)
  对任意 $β<κ$ 实现指定的比较，在原上层阶段之后立即安排一次底部移动。
  [精确跳跃条件](../Jensen/MorassTwoChangeProduct.lean)
  在复合下保持，水平箭头在新行有界。
* [极限步](../InfinitaryCombinatorics/Constructible/MorassTwoLimitChange.lean)
  从小开塔和[一族相容比较](../Jensen/MorassTwoMarkedSites.lean)出发。
  若比较到一个共同序数的像覆盖该序数，同一张扩张图上的同一个新标记同时实现
  全部旧比较。共同序数的[每个跳跃](../Jensen/MorassTwoMarkedCover.lean)
  都已在更早的转移中出现。证明适用于可数共尾度。
* [终行读值](../Jensen/MorassTwoShiftMatch.lean)确实来自上层嵌入。
  [原生读法](../InfinitaryCombinatorics/Constructible/MorassTwoNativeChange.lean)
  用有内部图的序数嵌入双向表达相交与跳跃等式。此处处理一条链上一个移动层，
  未同时构造不同分支。

### 在同一张塔中同时实现整条比较链

[输入](../Jensen/MorassTwoOrdinalPlan.lean)是长度 $Γ≤κ$ 的序数系统，
各行宽度小于 $κ$。每对严格递增的指标给出唯一的保序嵌入，复合相容，
到每个非零极限行的像共同覆盖该行。另给一个带初始标记的有根塔。

* [递归](../InfinitaryCombinatorics/Constructible/MorassTwoSiteRun.lean)在
  ZFC 中以及 ZF 的 $L$ 内构造同一个序列，同时记录所有早期比较。
  每个极限处取[第一个到达指定高度的阶段](../Jensen/MorassTwoSiteCeiling.lean)，
  补齐跳过的层。由先前数据直接构造[比较锥](../Jensen/MorassTwoSiteCone.lean)。
* [长度达到 $κ$ 时](../Jensen/MorassTwoSiteLaw.lean)，整条链给出共用的上下两张表，
  所选阶段和坐标分别共尾，全部比较仍由表中的真实嵌入实现。
* [原生序数表述](../InfinitaryCombinatorics/Principles/MorassTwo/OrdinalDiagram.lean)
  与[内部编码](../InfinitaryCombinatorics/Constructible/MorassTwoSiteDecode.lean)
  的对应以模型中的表为准。[同一组标记](../InfinitaryCombinatorics/Constructible/MorassTwoNativeSites.lean)
  对所有比较给出精确的交和跳跃集。这一步处理单链，多分支的相容构造仍待证明。

### 在同一座塔上实现分支比较

[分支方案](../Jensen/MorassTwoForestPlan.lean)每个指标放一个节点，长度 $Γ≤κ$。
指向同一目标的比较必须经较晚的前驱分解。后继节点有最后一个前驱，
可以跳过中间节点。每个非零极限节点的前驱在其下共尾，比较的像覆盖该节点。

* [初始标记](../InfinitaryCombinatorics/Constructible/MorassTwoForestStart.lean)
  由空序上的嵌入构造。[后继步](../Jensen/MorassTwoForestNext.lean)从当前塔顶
  取回旧父节点的标记。极限步[只保留实际前驱](../Jensen/MorassTwoForestClimb.lean)
  以形成共尾比较锥。
* [对象推导](../InfinitaryCombinatorics/Constructible/MorassTwoForest.lean)同时给出
  ZFC 版和 ZF 中的 $L$ 版。整条链的构造是这个递归的特例。
  [原生分支方案](../InfinitaryCombinatorics/Principles/MorassTwo/OrdinalForest.lean)
  与[模型内的表](../InfinitaryCombinatorics/Constructible/MorassTwoBranchDecode.lean)双向对应。
  [同一批标记](../InfinitaryCombinatorics/Constructible/MorassTwoBranchRealize.lean)
  对每条指定边满足交和跳跃集等式。
* 这里尚未构造 $κ^{++}$ 条共用一张窄图的路径。

### 第 κ 行可容纳哪些标记

固定 $θ=κ^+$。在上层指标和所选下层坐标都等于 $κ$、新行宽度小于 $θ$ 的塔中，
序数 $δ$ 能嵌入所选的下层行，当且仅当 $δ<θ$。允许随 $δ$ 选择不同的塔。

* 从模型内任意单射 $r:δ→κ$ 出发，[坍缩各个初段的原像](../Jensen/MorassTwoRankSlice.lean)。
  同一个元素的两个序号确定[比较映射](../Jensen/MorassTwoSliceComparison.lean)。
  [极限处的覆盖](../Jensen/MorassTwoSlicePlan.lean)给出一条在 $κ$ 处以 $δ$ 为终点的连续链。
* [提升大小界](../Jensen/MorassTwoSiteGrowth.lean)时保留原来的表。
  [对象推导](../InfinitaryCombinatorics/Constructible/MorassTwoCrown.lean)
  还允许从任意这样的内部方案及其已实现的真初段出发，保留先前每次比较，
  将所有终端比较接到同一个标记。真初段继续满足 $κ$ 界。
* [原生锥](../InfinitaryCombinatorics/Principles/MorassTwo/OrdinalCone.lean)
  与[内部方案](../InfinitaryCombinatorics/Constructible/MorassTwoCrownEncode.lean)
  按同一张表双向对应。[在 L 中](../InfinitaryCombinatorics/Constructible/MorassTwoCrownL.lean)
  对最终塔上的所有指定比较同时得到精确交和跳跃集等式。
  这里的 $δ$ 是嵌入一行的序型，整个下图的终行路径数仍待解决。

### 同一条上层嵌入同时移动两个坐标

给定塔顶以下两个坐标 $x<z$，在两行上分别给出标记和任意保序比较。
[双坐标延拓](../InfinitaryCombinatorics/Constructible/MorassTwoTwinChange.lean)
构造同一条上层嵌入，把两个坐标送到原塔顶之上的两个新坐标。
[层映射](../Jensen/MorassTwoTwinLeg.lean)的跳跃集恰为 $\{x,z\}$。

* 第一次移动按指定方式改变 $x$ 行，同时在 $z$ 行诱导一个保序映射 $u$。
  [第二次移动](../Jensen/MorassTwoTwinFirst.lean)使用经 $u$ 搬运的标记，
  保持第一处已经实现的全部点作用。
* 在 $z$ 行，若 $p$ 是旧标记，$t$ 是指定比较，$v$ 是合成后的点作用，
  则[精确公式](../Jensen/MorassTwoMarkSurplus.lean)为
  $G(v)=G(u)∪p[G(t)]$。两个方块都满足精确交等式。
  [原生接口](../InfinitaryCombinatorics/Constructible/MorassTwoTwinRead.lean)
  双向保留同一批内部见证。要去掉第一项，需要 $G(u)⊆p[G(t)]$。
* 这是两次移动的一次共同延拓。沿共尾多次双坐标移动取极限还需要控制继承的跳跃。

### 两条共尾轨迹的投影极限

给定开塔、根、共尾的底部移动和两条同指标轨迹，在每对指标之间只要求
有一条实际的上层嵌入，层映射恰在这两个坐标跳跃且实现指定读值。
[投影定理](../InfinitaryCombinatorics/Constructible/MorassTwoProjectedTwin.lean)
在 ZFC 及 L 中构造窄的投影终行，不要求指标具有不可数共尾性。

* [选取映射](../Jensen/MorassTwoTagTable.lean)使用可变的序数标号集。
  若像上的标号双向保持且所有跳跃都有标号，最小分歧点给出唯一性，
  复合封闭给出同一套相容映射。不需要预先选出相容的见证。
* 旧高度为 $N$ 时，[终端映射](../Jensen/MorassTwoTwinArrival.lean)
  的跳跃值恰好是 $N$ 与同一个 $ξ>N$。
  [原生读回](../InfinitaryCombinatorics/Constructible/MorassTwoNativeTwinShift.lean)
  使用同一条腿的两个像和完整跳跃集。
* [提升判据](../Jensen/MorassTwoTwinFront.lean)把所有列的良序检验约化到这两列。
  第一列可直接检查水平链上的保序标号，第二列仍须证明竖向直极限良序。
  这里给出的是指定投影的充要条件，未假定或推出任意一对轨迹都能提升。

### 让两次分裂穿过极限

[两步构造](../InfinitaryCombinatorics/Constructible/MorassTwoTwinChange.lean)
保留两次右分裂发生的实际后继阶段。给定共尾的双坐标轨迹，若每条轨迹的
标记由相容的保序方块搬运，且指标尾段被这样的两步区间覆盖，
[提升定理](../InfinitaryCombinatorics/Constructible/MorassTwoWindowLift.lean)
直接给出窄塔延拓。结论包括可数共尾极限，没有额外的列良序假设。

* 在首个坏列中，没有最小元的上段在任意晚的阶段之后仍有行最小值上的高支撑跳跃。
  [有序标号](../Jensen/MorassTwoTailJumps.lean)使其中带标号的列有最小元。
  先取更小的一列，再取足够晚的高支撑跳跃就得到矛盾。
* [分裂区间](../Jensen/MorassTwoTwinWindow.lean)中，第一步可能在第二条轨迹上
  产生额外点跳跃，但对应分裂记录的支撑恰为第一条轨迹的终值 $N$。
  第二列只须控制支撑严格大于 $N$ 的记录。这些记录由第二步的原标记读出。
* [原生接口](../InfinitaryCombinatorics/Constructible/MorassTwoNativeWindow.lean)
  双向读出点映射方块，并给出两个终值与新高度之间的严格序。
  该定理的输入仍包括整条相容的标记序列。它没有断言任意开塔都带有这样的序列。

### 同一个上层嵌入上的两个极限标记

[极限定理](../InfinitaryCombinatorics/Constructible/MorassTwoClosedWindow.lean)
在上述双坐标运动中再要求每个目标标号都已在某一旧阶段出现。
先固定两个极限标记，再对每一个旧阶段找到**同一个上层嵌入**，
使两列点映射的方块同时为拉回。两列的标号序型可以不同。

1. 用[带标号的列的秩](../Jensen/MorassTwoColumnMark.lean)定义极限标记。
   对从不同阶段读出的同秩点，在共同的更晚阶段用单射性认同它们，
   再把标号拉回原阶段。
2. [终端嵌入的点映射](../Jensen/MorassTwoTerminalRead.lean)
   在严格低于源高度的每一层都等于该列的秩映射。
   这一步对实现给定层映射的每一个终端代表成立。
3. 在[同一条终端边](../Jensen/MorassTwoCrownMarks.lean)上应用两次。
   [原生接口](../InfinitaryCombinatorics/Constructible/MorassTwoNativeClosedMarks.lean)
   双向读出两张方块，保留共用嵌入的量词。这里仍以相容的共尾运动为输入。

### 同一对表中实现两个独立的连续序数系统

[递归定理](../InfinitaryCombinatorics/Constructible/MorassTwoPairRun.lean)
接受两个等长的[连续序数系统](../Jensen/MorassTwoOrdinalPlan.lean)，长度 $Γ≤κ$。
每行宽度小于 $κ$，两张图的行宽和比较映射都可以不同。
构造同时确定两列标记和一张共用的上层表。对任意 $l<h$，
一条上层边同时给出两个拉回方块，层映射的跳跃集恰为这两个源坐标。
长度为 $κ$ 时两个坐标序列共尾，选定的物理阶段也共尾。

* [初始对](../InfinitaryCombinatorics/Constructible/MorassTwoPairStart.lean)
  由两次放置得到。也允许用户指定合格的初始塔和两个标记。
  [后继步](../Jensen/MorassTwoPairNext.lean)同时保留最后两次分裂的记录和全部早期比较。
* [极限步](../Jensen/MorassTwoPairWindows.lean)取第一个严格越过指定阶段的节点。
  连续性排除了非零极限节点，故先前的两步区间覆盖尾段。
  [两列的比较锥](../Jensen/MorassTwoPairCone.lean)从对应输入图分别读出，共用同一次并塔。
  读取行宽时可忘掉比较，最终[记录](../Jensen/MorassTwoPairTable.lean)对原图的全部比较量化。
* [原生接口](../InfinitaryCombinatorics/Constructible/MorassTwoNativePair.lean)
  给出同时放置、交错次序和两列的拉回等式。输入图须在所读的模型中有编码。
  双坐标运动现在由递归产生。两个连续系统的实现本身尚未给出 $κ^{++}$ 条完整路径。

### 同一座塔在 κ 时刻的双端点

对不可数正则基数 $κ$，令 $θ=κ^+$。两个序数 $δ,γ$ 能在时刻 $κ$
同时作为标记的定义域，当且仅当 $δ<θ$ 且 $γ<θ$。第一个坐标正好是 $κ$，
第二个坐标 $ξ$ 满足 $κ<ξ<θ$。这一结论允许 $δ$ 和 $γ$ 的大小次序任意，
也允许空标记。标记是到相应行内的序嵌入，并不要求行的序型恰为标记的长度。

* [对象定理](../InfinitaryCombinatorics/Constructible/MorassTwoPairTop.lean)
  允许预先给定两个连续比较锥，甚至指定已完成的早期序列和两张表。
  [改变大小界](../Jensen/MorassTwoPairGrowth.lean)保留旧表及两列坐标。
  [端点记录](../Jensen/MorassTwoPairCap.lean)把旧比较和指向两个新坐标的比较都放在扩充后的同一对表中。
* [原生接口](../InfinitaryCombinatorics/Constructible/MorassTwoPairEndpoint.lean)
  在所有旧时刻对以及各旧时刻到终点之间，同时给出两个拉回方块。
  [在 L 中读出](../InfinitaryCombinatorics/Constructible/MorassTwoPairEndpointL.lean)时使用 L 内部的后继基数。
  塔可以随输入的两个锥改变。

### 两列之间的全部水平映射

固定先前构造的同一座塔。给定两个时刻之间的上层边，同时跟踪
两个严格低于源顶层的坐标。对源坐标间的**每一条**水平映射，
它的像只依赖这两对坐标和时刻。这个操作是单射，与复合相容。

* [点的拉回](../Jensen/MorassTwoNaturalSquare.lean)也适用于带末行的下层表。
  [同一条上层边](../Jensen/MorassTwoRungComposition.lean)给出两个标记的拉回
  和所有水平映射的拉回。第一个坐标的点映射本身是水平映射。
* 在每个极限时刻，包括最后的 $κ$，任意终点水平映射都从某个较早时刻来。
  [分解](../Jensen/MorassTwoRungLimit.lean)和上层初段相同定理确定
  它在之后每个时刻的唯一代表。[内部替换](../Jensen/MorassTwoRungHistory.lean)
  沿最早出现的时刻起的整个尾段收集代表，再把所有映射收成[一张表](../Jensen/MorassTwoRungAtLimit.lean)。
* 给定塔上的[连续性定理](../Jensen/MorassTwoRailLaw.lean)可在 ZF 中推导。
  [构造定理](../InfinitaryCombinatorics/Constructible/MorassTwoRailLaw.lean)在 ZFC 中实现这两个锥，
  同时得到端点 $κ$ 到 $ξ$ 的整个水平映射族。两者都有 ZF 中相对化到 L 的证明。
  [原生读法](../InfinitaryCombinatorics/Constructible/MorassTwoRungL.lean)
  对模型内该族的全部成员量化。仍须另证大批不同路径能共用同一座塔。

### 水平映射首次分开的点

设 $e,f$ 是两列间的水平映射，$e',f'$ 是它们在同一对新坐标间的像，
$d$ 是左列上的点映射。用 $B(e,f)$ 表示首次分开的点组成的集合
（两映射相同时为空），用 $G(e)$ 表示有空隙的输入，即存在一个点在
$e(x)$ 下方且严格高于所有 $e(y)$，其中 $y<x$。那么

$$ B(e',f')=d[B(e,f)],\qquad d[G(e)]\subseteq G(e'). $$

* [首次分开](../Jensen/MorassTwoFirstDifference.lean)时较大的值给出空隙。
  [右移](../Jensen/MorassTwoBranchSource.lean)的入口下方输入不动，在尾段用区间空隙反射。
  这里不要求入口是包含映射。
* [上层极限](../Jensen/MorassTwoBranchLimit.lean)只需把首次分开的输入提到一条共同的末段映射。
  由此得到首次分开位置的[精确等式](../Jensen/MorassTwoBranchHistory.lean)。
  取原图的另一条水平映射作比较，即可[向上保持空隙](../Jensen/MorassTwoBranchGaps.lean)。
  空隙反向包含不在结论中。
* [对象句](../Jensen/MorassTwoBranchLaw.lean)对下图高度为极限的情形用 ZF。
  对带末行的塔用 ZFC [延长再限制](../Jensen/MorassTwoBranchExtension.lean)。
  两者都有 ZF 中相对化到 L 的推导。[双向读法](../InfinitaryCombinatorics/Constructible/MorassTwoBranchEquivalence.lean)
  固定水平映射的编码，在原生序数上使用同一个点映射。

### 一条水平映射能容纳多长的空隙序列

固定正则不可数的 $κ$，记 $θ=κ^+$。对每个 $γ<θ$，可以构造一座在
上层时刻 $κ$ 收口的塔、下图坐标 $κ<ξ<θ$、一条水平映射
$d\in G_{κξ}$ 和严格递增的 $g:γ\to φ_κ$，使每个 $g(i)$
都是 $d$ 的空隙输入。第二列标记正好是 $d\circ g$。
反过来，行宽界给出 $γ<θ$。

* [起点](../InfinitaryCombinatorics/Constructible/MorassTwoAnchorStart.lean)
  固定一条水平映射。在[后继步](../Jensen/MorassTwoDelayedGaps.lean)
  用第二次移动在每个旧标记处开出空隙。辅助标记只负责选择这些切口，
  [递归](../InfinitaryCombinatorics/Constructible/MorassTwoAnchorBuild.lean)
  保留的标记是第一列标记与水平映射的复合。
* [任意极限](../Jensen/MorassTwoAnchorLimit.lean)上的每个标记都在较早一行出现。
  从该行再走一步就有空隙，之后由首次分开定理保持。
  [终点](../Jensen/MorassTwoAnchorClosure.lean)的同一条水平映射在每个早期时刻都有代表。
* [ZFC 构造和 ZF 中相对化到 L 的推导](../InfinitaryCombinatorics/Constructible/MorassTwoAnchorLaw.lean)
  可直接使用给定的连续序数图。[序数读法](../InfinitaryCombinatorics/Constructible/MorassTwoNativeAnchor.lean)
  保留两个坐标及三张函数图。这里先给定 $γ$ 再选塔。

### 同一条水平映射上的任意子序

先固定 $γ<κ^+$。可以一次选好连续图 $C$、塔、水平映射
$d\in G_{κξ}$、标记 $g:γ\to φ_κ$、$q=d\circ g$ 和备用点列 $v$。
随后给出任意内部序嵌入 $m:δ\to γ$，令 $p=g\circ m$，
在 $\operatorname{ran}(m)$ 上取 $t=q$，其余位置取 $t=v$。于是

$$d(x)=t(j)\iff \exists i\ (p(i)=x\land m(i)=j).$$

* [子序的逐层限制](../Jensen/MorassTwoViewSlices.lean)把 $C$ 的秩函数沿 $m$
  拉回，得到以 $m$ 收尾、每个比较方块都是拉回的连续图。
* [备用点](../Jensen/MorassTwoGapSlot.lean)取在 $d(g(j))$ 之下，严格大于
  所有更早的 $d$ 值，且是满足该条件的最小点。[切换](../Jensen/MorassTwoSwitchSquare.lean)
  后的 $t$ 严格递增。两列标记唯一确定，反过来也唯一确定 $m$。
* [对象推导](../InfinitaryCombinatorics/Constructible/MorassTwoUniversalLaw.lean)
  与[双向读法](../InfinitaryCombinatorics/Constructible/MorassTwoNativeUniversal.lean)
  保留同一组图。在 $L$ 里量化的是 $L$ 编码的嵌入。塔仍然可以依赖 $γ$。

### 可数共尾极限处的区间判据

[区间判据](../Jensen/MorassTwoRowIntervalLaw.lean)不要求指标 $H$ 的每个可数子集有界。
固定一个投影，设下层高度 $N$ 是极限序数。在每个可能首先失去良序的坐标 $y$
（即 `Exposed_d`）上，给列的一个子集配上相容、保序的序数标记。可以分别规定
阶段和支撑的下界。下文的跳跃记录须同时超过这两个下界。

* [末段](../Jensen/MorassTwoIntervalMinimum.lean)若没有最小元，取其中第一个
  有标记的列 $t$。若没有标记，就取末段内产生跳跃记录的列 $t$。
  在 $t$ 下方还能找到产生跳跃记录的 $r$，且 $[r,t)$ 没有标记。
  因此只需检查这种区间的右端点。若每条记录都被某个标记从上方控制，
  [只需检查有标记的端点](../Jensen/MorassTwoChargedIntervals.lean)。
* 对每个待查端点固定一个 $x<y$。在共尾多个阶段，要求端点与下方同一区间的
  每个点能经由 $x$ 的祖先一同行进。[共同像处的一致性](../Jensen/MorassTwoJointColumns.lean)
  允许各对点使用不同箭头。对精确转移跳跃的比较方块，
  [连续点](../Jensen/MorassTwoChargedLeg.lean)给出这个局部条件。
* [双向读法](../InfinitaryCombinatorics/Constructible/MorassTwoIntervalL.lean)在原图上
  检查箭头，保留模型编码的列和跳跃记录。ZF 证明满足判据的投影有诱导极限。
  在 ZFC 下加上原来的小性、正则性和后继条件，还得到实际的小塔扩张。
  上述结论仍要求逐行给出满足判据的标记与比较。

### 在同一条终端箭头上反复产生跳跃

给定正则不可数 $κ$ 和 $θ=κ^+$。对任意 $γ<θ$ 和给定的终端计划，
[构造](../InfinitaryCombinatorics/Constructible/MorassTwoLateBuild.lean)给出同一座塔、
两个有序标记 $g,q$ 及水平箭头 $d:κ\to ξ$，满足 $q=d\circ g$。

* 固定任一早期计划阶段和任意 $c<ξ$。
  [递归构造](../Jensen/MorassTwoLateLimit.lean)允许把 $d$ 经由 $c<e<ξ$ 分解，
  后一段在这个阶段已有的所有标记处同时跳跃。
  因而任一到达 $q(i)$ 的入箭头都在相应原像处跳跃。
* 对跳跃点 $y$，在每层取与 $y$ 同时出现在某条入箭头中的较小值的最小严格上界。
  [这些界](../Jensen/MorassTwoGapCofinality.lean)形成一个非递减共尾序列。
  先对上层投影用一次，再对下层各标记用一次，得到
  $\operatorname{cf}(ξ)=\operatorname{cf}(q(i))=κ$。
* [原生双向接口](../InfinitaryCombinatorics/Constructible/MorassTwoLateNative.lean)
  保留同一张图和同一批箭头。上式在模型内部成立。外部三者的共尾性相等，
  外部无需假设 $κ$ 正则。这个谱刻画只涉及一座塔上的标记，
  尚未给出高度 $κ^{++}$ 的二阶 morass。

### 固定一座塔后再选择连续图

[时序定理](../InfinitaryCombinatorics/Constructible/MorassTwoClockLaw.lean)的量词顺序是
先给 $γ<κ^+$，再取一座塔、两个标记和一条 $d:κ\to ξ$。
此后给出任意一份终宽为 $γ$ 的连续计划，长 $κ$，各早期宽度小于 $κ$。
可以在 $(κ,ξ)$ 中取严格递增、连续且共尾的层序列 $p$，并给出终端标记 $t$
和同一张逐层标记表 $R$，满足以下结论。

* [前缀](../Jensen/MorassTwoStemLaw.lean)是 $d$ 在中间层分解的第一因子。
  它唯一。保持这些前缀的连接映射对复合和任意中间分解封闭。
  这个结论在 ZF 中已成立。到极限行的任意两条箭头，经充分晚的每一层
  都能分解出保持前缀的共同末段。
* [标记的出现时刻](../Jensen/MorassTwoTimedCuts.lean)由最小联合上界控制。
  从起点就出现的标签维持原值。其余标签首次出现于后继步，改用前一步的切口。
  用 $\operatorname{cf}(ξ)=κ$ 同时满足一步内少于 $κ$ 个请求。
* [表内任意两行](../Jensen/MorassTwoClockLinks.lean)以及任一行到终行，
  所有保持前缀的连接映射都给出拉回方块。若计划的映射是 $m$、连接映射是 $n$，
  则 $n(x)=R_j(y)$ 当且仅当存在 $z$ 使 $R_i(z)=x$ 且 $m(z)=y$。
  [原生方块](../InfinitaryCombinatorics/Constructible/MorassTwoClockFaces.lean)与模型内的方块互推，
  [反向构造](../InfinitaryCombinatorics/Constructible/MorassTwoClockPlan.lean)恢复原表。
  在 L 中量化的是 L 编码的计划。$p,t,R$ 可随计划改变，塔仍可随 $γ$ 改变。
  尚未构造出任意高的路径秩。

### 将永久空隙反射到全部中间极限层

固定上节的塔和计划。第一张表记录按首次出现选取的点，第二张表则追踪
原标记 $q$ 的祖先。两张表共用时刻、物理层和各层的宽度。

* [ZF 中的判据](../Jensen/MorassTwoCutFrontLaw.lean)适用于任意水平图。
  设 $n:b\to c$ 把 $x$ 送到 $y$。从 $a<b$ 进入 $x$ 的箭头在原像处有空隙，
  当且仅当从 $a$ 与 $y$ 一起读出的较小点有一个严格上界 $v<y$，
  而 $v,y$ 能从 $b$ 一起读出。若能读出最小上界，其原像就是 $x$ 处的最小上界。
* 若标签在 $i+1$ 已出现，则从 $p_i$ 求得的最小上界在之后各层都可见。
  [任意搬动对应祖先的箭头](../Jensen/MorassTwoClockTrace.lean)都搬动这个切口。
  沿时刻取的切口由此严格增长，并在极限处连续。
* 在[每个极限时刻](../Jensen/MorassTwoClockProfile.lean) $j<κ$，第二张表中每个点
  都有永久空隙，且与 $p_j$ 和 $j$ 同共尾性。这包括可数共尾的时刻。
  [对象推导](../InfinitaryCombinatorics/Constructible/MorassTwoClockCutLaw.lean)和
  [原生读法](../InfinitaryCombinatorics/Constructible/MorassTwoClockCutRead.lean)
  使用同一张内部表。读到外部的是共尾性相等。这里仍只处理一个终宽 $γ<κ^+$。

### 哪些初段不能用

[行宽分离](../Jensen/MorassTwoWidthGap.lean)给出 ZFC 中的必要条件。
设 $D$ 有完整上层，$V$ 是任意高为 $\kappa$、顶行宽为 $\kappa^+$ 的普通
gap-one 图。则在 $\kappa$ 的某个 club 上，$D$ 第 $i$ 行的宽度严格小于 $V$ 第 $i$ 行。
[原生定理](../InfinitaryCombinatorics/Principles/MorassTwo/WidthGap.lean)
`Stages.Simplified.width_gap_club` 按层的序数秩对齐，容许两套标号类型不同。

证明固定 $D$ 第 $\kappa$ 行的宽度 $\alpha<\kappa^+$，在 $V$ 的顶行跟踪标号
$\alpha$。由[同一嵌入的像](../Jensen/MorassTwoTraces.lean)和
[同时闭包](../Jensen/MorassTwoReflection.lean)，在 club 多个极限 $i$ 处，
命中层 $\kappa$ 的上层嵌入也命中每个 $t<i$。所以 $\kappa$ 的原像 $x$ 至少为 $i$。
第 $x$ 行的点像都能在 $V$ 的同一条箭头上拉回到 $\alpha$ 的原像以下。
[保序比较](../Jensen/MorassTwoTraceOrder.lean)由此给出严格的宽度差。

[应用](../InfinitaryCombinatorics/Constructible/MorassTwoObstruction.lean)
`blocked_in_L_derives` 证明了 L 中存在同时具有标记与停顿、却不能接上层的下图。
凡与完整 $V$ 共享前 $\kappa$ 行的见证都被排除，包括 `prepared_pair`。
后续构造可单独使用 `Seed_d.extend_with_marks`，必须另证所选种子与上层相容。

### 先读哪条证明

- [图与嵌入](../InfinitaryCombinatorics/Principles/MorassTwo/README.md)。
  `Stages.common_square` 同时提升两个可复合箭头、三个关联点和复合箭头，并保留指定的入射嵌入。
  [对象层](../Jensen/MorassTwoFinite.lean) 在模型自己的 $\omega$ 上用分离归纳，
  `finite_derives` 处理任意内部有限的请求列。每个请求可以独立指定一个严格较低的层、
  一个点和一条箭头。点和箭头允许在末行。
- [下图构造](../Jensen/MorassTwoExtension.lean)。
  `extension_in_L_derives` 在原核中证明可以保全任意满足 `Seed_d` 的 $\kappa$ 长初段。
  种子要求行公理、窄度、直化以及极限后的固定停顿。
  `seed_exists` 同时构造种子和以它为初段的普通 gap-one morass。
  延迟的 Jensen 网络把标签截断取为 $\kappa$，故旧行上比较需求为空。
  受保护的递归先逐段读取旧行，再延伸到 $\theta$ 并接上 $\mu$。
  两图的旧格连同全部入射映射相同。构造上层三分量作用仍需要额外证明。
- [安排临界点](../Jensen/MorassTwoPrepare.lean)。
  `prepare_in_L_derives` 同时构造两张具有额外性质的普通 morass。
  [可重复的请求](../Jensen/MorassTwoRequests.lean)来自模型内的 `ord_repeat_l`
  和 club 上的递增取值。对极限指标 $i$，在 $i+2$ 处把请求点的一个像
  选作分裂临界点。其余自由步骤在最小标号处分裂。受保护的初段不改动。
  [内部递归](../Jensen/MorassTwoScheduledRun.lean)在每个真阶段保留先前的响应。
  于是每个旧点在任意界以上都有临界后继，同时每个极限（包括顶层）前都有共尾的刚性步骤。
- [终行组装](../InfinitaryCombinatorics/Principles/MorassTwo/Assembly.lean)。
  原生等价条件 `Atlas.criterion` 把上层存在性归约到真阶段系统和
  [有界片段](../InfinitaryCombinatorics/Principles/MorassTwo/Refinement.lean)。
  片段只涉及下图的真初段。给定两个片段，在任意规定的旧阶段之后必须能通过
  同一个片段细化。点、箭头与层都要覆盖。各阶段和局部层坐标的对至多
  $\kappa$ 个，因此在 $\kappa^+$ 的某个界以上，每个出现的坐标都再次出现。
  `Stages.separates` 对两次出现间的任意下层箭头作分解，由此构造完整的终行族。
- [解释](../InfinitaryCombinatorics/Constructible/MorassTwoNative.lean)。
  `two_code_iff` 对固定表码双向转换。`Universe.native_morass_two_in_L_iff`
  解释相对化句子，保留模型中的两个 Hartogs 数。
  `Universe.lower_of_successors` 和 `Universe.simplified_two_of_successors` 在读成环境中的
  基数断言时显式要求两次后继一致。后者需要已给出的完整系统。
  [从有界片段组装](../InfinitaryCombinatorics/Constructible/MorassTwoAtlas.lean)
  给出环境中的系统。另有[模型内组装](../InfinitaryCombinatorics/Constructible/MorassTwoCriterion.lean)，
  用模型自己的序数成员关系作坐标，将终行的全部合法复合码从模型中的集合分离出来。
  `fill_derives` 保留旧表和指定下图，不要求模型在外部良基。
- [推导归约](../InfinitaryCombinatorics/Constructible/MorassTwoDerives.lean)。
  `bounded_in_L_derives_iff` 在原推导核中把完整存在性等价地化到 `boundedStatement`。
  [只覆盖层的判据](../Jensen/MorassTwoLimits.lean)适用于每个旧点都通向某个后继分裂临界点的下图。
  若每个极限前都有共尾多个[刚性停顿](../Jensen/MorassTwoPauses.lean)，则所有进入极限的箭头都有界。
  [原核等价定理](../InfinitaryCombinatorics/Constructible/MorassTwoLevelCompletion.lean)
  `levelCompletion_in_L_derives` 作用于这张固定下图。有向片段只需覆盖层，点和箭头的覆盖可推出。
  [双向读回](../InfinitaryCombinatorics/Constructible/MorassTwoPattern.lean)
  和 [`prepared_pair`](../InfinitaryCombinatorics/Constructible/MorassTwoPrepared.lean)
  保留实际标签、映射以及两个内部后继。这对图说明上述判据两侧可以同时为假。

## English

The target is the original-kernel judgment
`Derives ZF (Thinning.inL Jensen.MorassTwo.statement)`. The two Hartogs numbers
are computed in the model. One lower diagram reaches $\kappa^{++}$ at
$\kappa^+$, which is also the height of the last upper truncation.
**The full existence assertion is open in this development.**

### Extending both tables together

The [successor theorem](../Jensen/MorassTwoTowerStep.lean) takes a
`Tower_d` and a lower arrow $t:i\to a$ in ZFC. Here $a<\kappa$ is both
the last upper width and the last index of the lower table. It constructs
$a<b<\kappa$, retains both old tables, and builds the right branch with
critical index $i$ and point action $t$ at $i$. The new pair again
satisfies the same invariant.

1. [Act on cuts](../Jensen/MorassTwoCutAction.lean) by
   $f_*(c)=\sup_{x<c}(f(x)+1)$. For $y<\varphi_a$ put
   $r_y=\{x:t(x)\le y\}$. [Rank the pairs](../Jensen/MorassTwoCopyRank.lean)
   $(f_*(r_y),y)$ lexicographically for all $f:i\to j$, using the identity
   at $i=j$. Equal pairs are counted once.
2. [Synchronize the splits](../Jensen/MorassTwoCopyFork.lean). For $x$ in
   row $j$, let $z$ be its unique ancestor at $i$. The image of $x$ is
   the rank of $(x+1,t(z))$. The minimality of this tag in its cut
   identifies the first point moved by the copied split.
3. [Extend the lower diagram](../Jensen/MorassTwoTailDiagram.lean).
   Arrows crossing the junction factor at $a$. For two arrows into a
   copied limit, lift a common last factor from the old diagram. The
   [right branch](../Jensen/MorassTwoRightExtension.lean) covers every
   arrow family on the new tail.
4. [Extend the upper table](../Jensen/MorassTwoUpperSuccessor.lean).
   Select left branches and products in the model, keeping the right
   branch code literally. [Transfer the old rows](../Jensen/MorassTwoKeepUpper.lean)
   with their original limit witnesses. The [native equivalence](../InfinitaryCombinatorics/Constructible/MorassTwoTowers.lean)
   uses the same tables and retains internal cardinal bounds.

[Finite towers](../Jensen/MorassTwoFiniteTowers.lean) uses induction on the
model's own $\omega$. The sentence in `finiteTowers_in_L_derives` gives a
tower with last upper index $n$ for each internal natural number $n$.

### Simultaneous continuous limits

The [continuous limit theorem](../Jensen/MorassTwoContinuous.lean) takes
two nonzero limit heights $H,\theta<\kappa$. The upper endpoints increase
strictly and are cofinal in $\theta$. Assume all left branches between
old endpoints and the usual smallness bounds. Both rows are appended,
preserving every old cell and all left branches. Countable cofinality is allowed.

- [Lower inclusions](../Jensen/MorassTwoInitialMaps.lean) follow from
  directedness and initial agreement. At a limit, factor the two hits
  through a common later row to cover a whole initial interval.
- [Common upper factors](../Jensen/MorassTwoUpperCommon.lean) move
  the old representatives to one later row, then use the inclusion into
  the limit. For [coverage](../Jensen/MorassTwoUpperLimit.lean) of an
  arrow ending at the new row, factor it at an old endpoint. The second
  factor determines the left embedding.
- [Smallness](../Jensen/MorassTwoUpperWidth.lean) counts selected codes
  inside the model. The [two-way reading](../InfinitaryCombinatorics/Constructible/MorassTwoContinuous.lean)
  compares labels and full lower arrow functions on one drawing.
  Each old embedding has a [unique prolongation](../InfinitaryCombinatorics/Principles/MorassTwo/Direct.lean)
  to the new target.

### One pair of tables for all proper stages

The [long tower theorem](../Jensen/MorassTwoLongTowers.lean) constructs
two tables of length $\kappa$ simultaneously in ZFC for each uncountable
regular $\kappa$ and each internal request table $P$. The same sets give a
tower with last index $j$ for every $j<\kappa$. One may also extend any
given tower with strictly increasing endpoints and all left branches,
keeping its old cells.

- [Successor requests](../Jensen/MorassTwoTowerRequests.lean) at $j$
  are pairs $(i,t)$. Choose a legal pair if there is one. If only a
  level is usable, take the inclusion there. Otherwise take the inclusion
  at zero.
- [Unions](../Jensen/MorassTwoTowerChain.lean) use only cells in range
  at each stage. [Heights](../Jensen/MorassTwoTowerHeights.lean) stay
  small at proper limits by regularity. At length $\kappa$, strict growth
  makes the supremum exactly $\kappa$. The [recursion](../Jensen/MorassTwoTowerRun.lean)
  uses transfinite dependent choice inside the model.
- The [native reading](../InfinitaryCombinatorics/Constructible/MorassTwoLongTowers.lean)
  checks the [row rules](../InfinitaryCombinatorics/Constructible/MorassTwoRowRules.lean)
  on the same drawing. `Universe.long_tower_in_L` uses regularity in L.

Both tables here have indices strictly below $\kappa$. The continuous
choices supply neither the terminal upper stage covering $\kappa^+$ nor the
last lower row of width $\kappa^{++}$. The jumps and comparison data must
still be made compatible with both targets.

### Projection to the level coordinates

The [level graph](../Jensen/MorassTwoProjectMap.lean) records values on $x<\theta_i$,
omitting the endpoint. The [projection table](../Jensen/MorassTwoProjectTable.lean)
collects these graphs in the model. [Common factors](../Jensen/MorassTwoProjectTriangles.lean)
descend from the original embeddings. [Successor covering](../Jensen/MorassTwoProjectRows.lean)
uses both branches. With first width one, `projectionLaw_derives` gives an ordinary diagram in ZF.

- The [applications](../Jensen/MorassTwoLevelProjection.lean) include `projected_towers`,
  which checks the first row at the start of the recursion and builds a third table on
  the same proper stages. Given a full system with first upper width one, `System_d.project`
  gives a simplified gap-one morass whose widths strictly exceed the corresponding lower
  widths on a club.
- The [native projection](../InfinitaryCombinatorics/Principles/MorassTwo/Projected.lean)
  compares maps on their source rows. The [two-way reading](../InfinitaryCombinatorics/Constructible/MorassTwoProjection.lean)
  works without external well-foundedness. Use `Universe.projected_tower_in_L` for the
  [three tables in L](../InfinitaryCombinatorics/Constructible/MorassTwoProjectedTowers.lean).

### Left branches and the first moved level

- [All left branches](../Jensen/MorassTwoAutomaticSpans.lean) follow in ZF
  without first-row normalization. At a limit use [common factors](../Jensen/MorassTwoSpanLimit.lean)
  and [rigidity](../Jensen/MorassTwoRigidOld.lean) on old source levels.
  [Arrow covering](../Jensen/MorassTwoSpanArrows.lean) then supplies the branch for each lower arrow.
- The [first moved level](../Jensen/MorassTwoPivot.lean) can be the source endpoint.
  [Both factors](../Jensen/MorassTwoUpperFactors.lean) fix the earlier levels.
  [Composition of the point actions](../Jensen/MorassTwoPointStep.lean) gives one unique lower
  arrow realizing the action on the whole row. See the [native statements](../InfinitaryCombinatorics/Principles/MorassTwo/Pivot.lean)
  and the [two-way reading](../InfinitaryCombinatorics/Constructible/MorassTwoPivot.lean).
- [Any given tower](../Jensen/MorassTwoPivotLaw.lean) now extends through all proper indices.
  The [native extension](../InfinitaryCombinatorics/Constructible/MorassTwoExtendTower.lean)
  retains the original cells and needs no separate `Spans` hypothesis.

### Compatible lower arrows along a club

- Suppose the upper endpoint at an uncountable regular κ exceeds κ and earlier endpoints are below κ.
  On [one club](../Jensen/MorassTwoExactCuts.lean) every embedding hitting κ first moves the source
  coordinate i. Its [lower arrow](../Jensen/MorassTwoCentre.lean) is independent of which hit we use.
- [Compatibility and eventual factorization](../Jensen/MorassTwoCentreFactors.lean) give
  [one internal table](../Jensen/MorassTwoSpine.lean). Each lower arrow into κ eventually factors
  through the selected arrows, and each label is eventually covered. See the
  [native statement](../InfinitaryCombinatorics/Principles/MorassTwo/Spine.lean) and
  [both readings of the same table](../InfinitaryCombinatorics/Constructible/MorassTwoSpine.lean).
- [Jumps are necessary](../Jensen/MorassTwoSpineLaw.lean). At every i on the club the earlier
  endpoints have supremum i while the endpoint at i exceeds i. The eventually continuous endpoints
  supplied by `TowerExtension_d` cannot be retained through such a row at κ.

### Skipped levels and the lower diagram at a limit

- [Common suffixes](../Jensen/MorassTwoSuffixLaw.lean) work simultaneously for all point and
  incoming arrow images. If every level below x maps below r and r lies strictly below the image
  of x, one lower arrow from r to the image of x works on the entire new source rows.
  See [vertical products](../Jensen/MorassTwoVerticalGap.lean), the
  [native statement](../InfinitaryCombinatorics/Principles/MorassTwo/Suffix.lean) and the
  [two-way reading](../InfinitaryCombinatorics/Constructible/MorassTwoSuffix.lean).
- The [diagram criterion](../Jensen/MorassTwoAtlasLaw.lean) assumes the lower laws only on the
  sources of the pieces. Given a directed atlas preserving critical points and covering levels,
  points and arrows, the target only needs ordinal rows and function graphs.
  [Directedness at limits](../Jensen/MorassTwoAtlasJoin.lean) uses the common suffix when
  the representative is a successor. [Order](../Jensen/MorassTwoAtlasOrder.lean) and
  [forks](../Jensen/MorassTwoAtlasFork.lean) are checked in joint pieces. The
  [native diagram](../InfinitaryCombinatorics/Constructible/MorassTwoAtlasDiagram.lean)
  retains the codes. The pieces and well-ordered target rows still have to be constructed.

### Filling both terminal rows

- The [criterion](../Jensen/MorassTwoLargeAtlas.lean) retains the lower diagram below κ,
  function graphs up to but excluding κ⁺, a compatible covering atlas and more than κ⁺
  distinct paths through the same table. [Width control](../Jensen/MorassTwoAtlasWidths.lean)
  uses the unique action at each contributing source. [Automatic comparison](../Jensen/MorassTwoCommonPaths.lean)
  uses closure points at regular uncountable height. It is not asserted at intermediate
  stages of countable cofinality.
- [Both terminal rows](../InfinitaryCombinatorics/Constructible/MorassTwoBothRows.lean)
  are adjoined by first using the existing large-chain theorem for width κ⁺⁺, then filling the
  upper table while preserving its proper cells. Conversely [ancestor paths](../Jensen/MorassTwoAncestorChain.lean)
  inject any limit row into a chain. The [native paths](../InfinitaryCombinatorics/Principles/MorassTwo/Paths.lean)
  and their [pointwise reading](../InfinitaryCombinatorics/Constructible/MorassTwoPaths.lean)
  require one common map in each rectangle. The [two-way bridge](../InfinitaryCombinatorics/Constructible/MorassTwoLargeAtlas.lean)
  keeps sizes internal. `large_in_L_derives_iff` is a proof equivalence. A simultaneous
  construction of the atlas and the many paths is still needed.

### Point rows at a projected limit

- Transport points [along the ancestor path](../Jensen/MorassTwoAlong.lean) and
  [compare their classes at a common later stage](../Jensen/MorassTwoColumnOrder.lean).
  The [ZF criterion](../Jensen/MorassTwoColumnLaw.lean) characterizes when the entire rank table
  exists and proves that old widths and point values are preserved.
- In ZFC, boundedness of all internal ω-sequences in the height rules out
  [descending chains](../Jensen/MorassTwoColumnDescent.lean).
  [Eventually constant paths](../Jensen/MorassTwoConstantColumns.lean) also work at countable cofinality.
  The [native direct limits](../InfinitaryCombinatorics/Principles/MorassTwo/VerticalRow.lean)
  and [both readings of the table](../InfinitaryCombinatorics/Constructible/MorassTwoColumns.lean)
  use the same internal codes. Point rows alone specify neither arrows between rows nor the number of paths.

### Recovering the arrows and the atlas from the level projection

- Start the transport of an old arrow when
  [one map sees both endpoints](../Jensen/MorassTwoPanels.lean).
  Its [induced graph](../Jensen/MorassTwoPanelGraph.lean) is total on the source row.
  [Horizontal composition](../Jensen/MorassTwoPanelProduct.lean) moves the entire triangle
  through a single upper map. [Old levels](../Jensen/MorassTwoOldPanels.lean) retain their registries.
- Compare the two branches at later stages to identify the
  [critical point](../Jensen/MorassTwoPanelCritical.lean).
  [Every cut](../Jensen/MorassTwoPanelCut.lean) of one projected map is an embedding.
  [One factorization](../Jensen/MorassTwoPanelFits.lean) works for levels, points and whole arrows.
  [Coverage and directedness](../Jensen/MorassTwoPanelAtlas.lean) give the proper lower diagram.
- The [object theorem](../Jensen/MorassTwoPanelLaw.lean) reduces this construction in ZF to
  well-ordering the point rows and proves uniqueness of the lower cells. In ZFC boundedness
  of internal countable sequences suffices. The
  [two-way reading](../InfinitaryCombinatorics/Constructible/MorassTwoPanels.lean) recovers
  arrows and every cut. At regular uncountable height there is no further well-order test.
  The new endpoint and the large family of paths are separate construction problems.

### Counting paths with one early point

- Write θ = κ⁺. At a [common later stage](../Jensen/MorassTwoMarkEdge.lean) test two images
  of the point with one old arrow. An [unbounded support](../Jensen/MorassTwoMarkBranch.lean)
  determines a unique path. Two paths differ exactly when a test across their supports fails.
- Conversely, [press down inside the prescribed stationary set](../Jensen/MorassTwoMarkIndex.lean)
  for each path, then use regularity of θ⁺ to [fix one point](../Jensen/MorassTwoMarkFibre.lean).
  For a given projection, the [object law](../Jensen/MorassTwoMarkLaw.lean) equates having
  more than θ paths with having more than θ pairwise incompatible stationary supports for one point.
- [Both terminal rows](../InfinitaryCombinatorics/Constructible/MorassTwoMarkedCompletion.lean)
  then extend the actual old tables. The [native test](../InfinitaryCombinatorics/Constructible/MorassTwoMarks.lean)
  uses upper embeddings and lower arrows. The supports and size comparison stay internal.
  The existence of a projection with such supports in L remains to be proved.

### Lifting a limit with cofinal resets and controlling its size

- The resets occur in the ordinary **level projection**. Every terminal map factors
  [through an inclusion at a reset](../Jensen/MorassTwoFactorReset.lean).
  Switching branches [raises all values](../Jensen/MorassTwoRaiseReset.lean).
  Keeping the inclusion [lifts the given map](../Jensen/MorassTwoLiftTerminal.lean).
  The [reverse reading](../Jensen/MorassTwoPanelRow.lean) excludes extra projections.
- The [ZF construction](../InfinitaryCombinatorics/Constructible/MorassTwoResetLift.lean)
  works over any legal lower extension or builds the direct union. The point columns
  must be well ordered. In ZFC boundedness of all internal countable sequences suffices.
- Below κ, old rows cover the [new point ranks](../Jensen/MorassTwoSmallPanels.lean).
  A later stage, an old upper map, a target coordinate and a final lower arrow determine
  [each action](../Jensen/MorassTwoTerminalKey.lean).
  [Selecting representatives](../Jensen/MorassTwoTrimEnd.lean) leaves fewer than κ codes.
  The [native reading](../InfinitaryCombinatorics/Constructible/MorassTwoReducedLift.lean)
  preserves the same projection. The [output tower](../InfinitaryCombinatorics/Constructible/MorassTwoSmallLift.lean)
  accepts another prescribed successor step. Well-ordering at countable cofinality remains
  a separate obligation.

### Recursion over a prescribed projection

- The [successor step](../Jensen/MorassTwoMatchStep.lean) keeps the given lower entrance.
  The old width and split [determine the shifted graph and new width](../Jensen/MorassTwoShift.lean).
  [Both triangle laws](../Jensen/MorassTwoMatchTriangle.lean) give exact projection for every earlier row.
- [Arbitrary requests](../Jensen/MorassTwoRequestPlan.lean) are filtered at the prescribed split.
  A legal request wins if one exists. Otherwise the inclusion at that split is used.
- Assume the ordinary diagram has widths below κ and cofinal resets at the relevant limits.
  [Internal recursion](../Jensen/MorassTwoAlignedRun.lean) yields
  [an alternative](../InfinitaryCombinatorics/Constructible/MorassTwoRoute.lean).
  A single pair of tables covers all proper stages, or some coherent prefix has a
  [first ill-founded column](../Jensen/MorassTwoColumnGap.lean) in a width jump at a limit
  of countable cofinality. Continuity at those limits rules out the second case.
  The [native equivalence](../InfinitaryCombinatorics/Constructible/MorassTwoRouted.lean)
  retains the entrances and projection. A failed prefix leaves other choices open.
  These statements do not supply the two terminal rows.

### Columns at countable cofinality and the direct union

- A [gap in a horizontal arrow](../Jensen/MorassTwoArrowGaps.lean) skips a point below its value
  and above every earlier value. [Interval reflection](../Jensen/MorassTwoGapReflection.lean)
  and [upper induction](../Jensen/MorassTwoUpperGaps.lean) pull such gaps back.
  The right branch preserves labels at positive splits. The zero entrance is free.
- The [minimum theorem](../Jensen/MorassTwoMinimum.lean) works in ZF at every limit cofinality.
  A failure gives a [final segment](../Jensen/MorassTwoFinalCut.lean) with no least member.
  The [first strict drop](../Jensen/MorassTwoFirstDrop.lean) of its row minima occurs at a successor.
  A [continuous reading](../Jensen/MorassTwoReadDrop.lean) and [column descent](../Jensen/MorassTwoReadDescent.lean)
  force failure at a smaller projected point. All minima are internal.
- At a [zero split](../Jensen/MorassTwoZeroPlan.lean) a legal request is honored whenever available.
  ZFC lifts a given ordinary morass with cofinal resets through the last upper row, even at jumps
  of countable cofinality. [In L](../InfinitaryCombinatorics/Constructible/MorassTwoDirectSystem.lean)
  one ordinary morass works for every request relation. The projection includes its last row.
  Every alternative horizontal end preserving the proper rows also admits an upper end.
- The [native equivalence](../InfinitaryCombinatorics/Constructible/MorassTwoDirectPresentation.lean)
  uses the same upper codes. For θ = (κ⁺)ᴸ the [direct union](../Jensen/MorassTwoDirectWidth.lean)
  has terminal width exactly θ. The gap-two goal requires (θ⁺)ᴸ. Constructing sufficiently many
  compatible paths remains open in this development.

### Testing the new point orders on the old diagram

- A [record](../Jensen/MorassTwoGapRecord.lean) consists of a row, a projected support and a value.
  It uses an actual right branch and a gap at a point of its entrance. Further horizontal reading
  must be continuous at that input. A [smaller record](../Jensen/MorassTwoJumpTest.lean) occurs
  later, below the transported value, with strictly larger support or both supports at the endpoint.
  Every nonempty internal subset of records must have a minimal element.
- [Limit transport](../Jensen/MorassTwoQuietLimit.lean) catches the floor and any proposed gap
  witness in one refinement. At the first bad point, [recorded floors](../Jensen/MorassTwoCofinalJumps.lean)
  occur after any given stage and above any given lower support. The [equivalence in ZF](../Jensen/MorassTwoJumpMinimum.lean)
  assumes a limit lower height. It allows every upper limit cofinality and arbitrary positive entrances.
- [Small lifts and prescribed splits](../InfinitaryCombinatorics/Constructible/MorassTwoJumpLift.lean)
  use the same test. For a specified small lift it is exact. Failure for one routing history leaves other
  histories open. [In L](../InfinitaryCombinatorics/Constructible/MorassTwoJumpOrder.lean) column ranks
  identify the internal test with external `WellFounded` and hence with the native induced limit.
  The test does not enlarge the terminal width.

### A separate diagram for each rank

- Write θ = κ⁺ and μ = θ⁺. [Three relations](../Jensen/MorassTwoIncidenceCode.lean) record lower edges,
  vertical point actions and projected rectangles below κ in a subset of κ.
  [Rigidity at the top](../Jensen/MorassTwoSharedTop.lean) and [path transport](../Jensen/MorassTwoSharedPaths.lean)
  give the same full paths on all induced limits with a common code. Their [ranks](../Jensen/MorassTwoPathBook.lean)
  count all predecessors in the model and [agree](../Jensen/MorassTwoSharedRank.lean) across these diagrams.
- Assume 2^κ ≤ θ. From more than θ individually realizable paths one can
  [realize more than θ together](../Jensen/MorassTwoConcentration.lean). It also suffices that for each
  ξ < μ some diagram admits one path of rank at least ξ. [Concentrating the ranks](../Jensen/MorassTwoCollectRanks.lean)
  gives a single induced limit with more than θ paths. The converse needs no power bound.
- The [object proof](../InfinitaryCombinatorics/Constructible/MorassTwoRankCompletion.lean) discharges the
  power bound in L and derives a full system from this criterion. The [native order isomorphism](../InfinitaryCombinatorics/Constructible/MorassTwoPosition.lean)
  uses only predecessors coded in L. The [two-way interface](../InfinitaryCombinatorics/Constructible/MorassTwoIndividualRank.lean)
  computes both successors in L. Constructing paths of unbounded rank remains open here.
  We do not assert that every full system arises from an induced limit.

### Testing each rank on one stationary set of readings

- At regular uncountable height θ, the [predecessor traces](../Jensen/MorassTwoRankTrace.lean)
  are increasing and continuous. [Club inclusion](../Jensen/MorassTwoRankClub.lean) uses narrowness only
  on the side of the smaller rank. For two narrow diagrams [rank comparison](../Jensen/MorassTwoRankOrder.lean)
  is equivalent to pointwise comparison on a stationary set, hence on a club.
  The [native interface](../InfinitaryCombinatorics/Constructible/MorassTwoRankFilter.lean) quantifies over the clubs of L.
- The [ancestor path](../Jensen/MorassTwoReferenceRank.lean) of a top point of an ordinary morass
  has that point's rank among all paths. For a prescribed stationary S and one such reference,
  find a [single old mark](../Jensen/MorassTwoStationaryMark.lean) coherent on a stationary subset
  of S, carrying [chains of columns](../Jensen/MorassTwoTallMark.lean) at least as long as the reference values there.
  [Both directions](../Jensen/MorassTwoReferenceTests.lean) hold in ZFC. Each reference can use its own
  diagram, mark and stationary subset. [External chains](../InfinitaryCombinatorics/Constructible/MorassTwoColumnChain.lean)
  may be used as long as their individual columns are coded in L.
- The [direct row](../Jensen/MorassTwoInitialRanks.lean) realizes each ξ < θ by a path equal to ξ
  at all i > ξ. For θ = κ⁺ in L, the [object proof](../InfinitaryCombinatorics/Constructible/MorassTwoLocalCompletion.lean)
  gives this whole initial interval. [Reaching θ](../Jensen/MorassTwoClimbing.lean) requires a mark
  supporting chains of unbounded length below θ. The [native equivalence](../InfinitaryCombinatorics/Constructible/MorassTwoMeetsPath.lean)
  retains the stationary set and mark coordinates.

### Realizing [0, θ] in one diagram

1. The [horizontal diagram](../Jensen/MorassTwoTipDiagram.lean) has row i+1 at i. Only i can move, to any point in [i,j].
   Given an ordinary f : a → b and a strict bound t ≤ b on its range, the
   [lift](../Jensen/MorassTwoCapAction.lean) sends a to b on levels and to t on points.
   The ordinary product and the image of the endpoint determine the [vertical product](../Jensen/MorassTwoCapProduct.lean).
2. [Projection](../Jensen/MorassTwoCapProjection.lean) recovers the original table. The
   [fibre bound](../Jensen/MorassTwoCapCount.lean) counts actual codes.
   At [successors](../Jensen/MorassTwoCapStep.lean) the right branch forces t = b.
   At limits [pull back both endpoints together](../Jensen/MorassTwoCapJoin.lean) and use
   [three values](../Jensen/MorassTwoCapUnion.lean) to cover a horizontal arrow.
   [Factorization](../Jensen/MorassTwoCapStages.lean) works at arbitrary ordinal heights.
3. The [column collapse](../Jensen/MorassTwoCapPoint.lean) reads the ordinary image literally.
   At θ = κ⁺ the [induced spectrum](../Jensen/MorassTwoCapSpectrum.lean) is exactly [0, θ], with identity path at θ.
   The [object proofs](../Jensen/MorassTwoEndpointLaw.lean) give the general lift in ZF, the construction
   from a gap-one morass in ZFC and its unconditional instance in L.
   The [native equivalences](../InfinitaryCombinatorics/Constructible/MorassTwoEndpointPresentation.lean) count predecessors coded in L.
   The completed table has ordinal last width θ+1. Ranks cofinal in (θ, κ⁺⁺) are still needed.

### Arbitrary finite gap sets at a single entrance

Fix a row $i<a$ in any tower and an internally finite set $X$ of its points.
A later right branch starts moving at $i$ and has an entrance $t$ with gap set exactly $X$.
A gap at $x$ means that some $y<t(x)$ strictly bounds all $t(z)$ with $z<x$.

1. A [zero cut](../Jensen/MorassTwoBottomPivot.lean) puts the next horizontal fork at the selected image $s(q)$.
   The [moving branch](../Jensen/MorassTwoPush.lean) preserves values below $q$, takes $q$ to the old width
   and adds precisely $\{q\}$ to the set of gaps.
2. A [run](../Jensen/MorassTwoRun.lean) starts from any old arrow and allows repetitions in any order.
   Each fork occurs in a [factorization of the same final arrow](../Jensen/MorassTwoReplays.lean).
   The [last step](../Jensen/MorassTwoCutBlock.lean) installs it as the entrance, preserving any ordinary
   projection that resets throughout the run and then splits at $i$.
3. [Finite-set induction](../Jensen/MorassTwoCutCalendar.lean) schedules the requests internally.
   Starting with an inclusion gives the [exact gap theorem](../Jensen/MorassTwoFiniteEntrances.lean),
   including the empty set. Both tables can be prolonged through the proper stages.
   The [native equivalence](../InfinitaryCombinatorics/Constructible/MorassTwoCutWitness.lean)
   keeps the codes of the branch and the arrow. After any earlier left branch,
   all arrows into $i$ are postcomposed with the same $t$.

Finite realizations alone do not imply a common extension of a countable sequence or well-foundedness at a limit.

### Keeping a prescribed lower row at a continuous limit

Let the upper table start at width one and let its endpoints below a limit $H<κ$ have supremum $θ<κ$.
Suppose cofinally many successors move level zero to the current endpoint. The
[reset test](../Jensen/MorassTwoResetView.lean) identifies this condition with cofinal resets in the ordinary projection.

* The [range bound](../Jensen/MorassTwoResetBound.lean) places every ordinary arrow into $H$ below one point of $θ$.
  The whole graph already occurs at an earlier row. All compatible ordinary projections of width $θ$ agree on the arrows into $H$.
* The [common panels](../Jensen/MorassTwoFreeFront.lean) are constructed in ZF. Each horizontal level lies below
  some old endpoint, so its column has a constant tail. This works at countable cofinality.
* In ZFC and in $L$, the [completion theorem](../InfinitaryCombinatorics/Constructible/MorassTwoFreeFront.lean)
  then accepts any narrow lower diagram that keeps the old rows, including its specified last row.
  One upper family for that diagram serves every compatible continuous projection. Any incoming lower arrow
  can be installed next with the same entrance after every applicable earlier left embedding.
  Projections with the corresponding next split are preserved. The
  [native interface](../InfinitaryCombinatorics/Constructible/MorassTwoFlexibleTower.lean) reads back all incoming arrows on the same drawing.

The last lower row must still satisfy the diagram axioms. Its construction for an infinite list of requests is a separate step.

### A family of maps that survives limits of countable cofinality

Choose [commuting maps](../Jensen/MorassTwoTransport.lean) between cofinally many marked horizontal rows.
Two separate hypotheses enter the construction.

1. For selected maps $f:i→j$ and $g:j→k$, require $g(z)=z$ whenever $z<f(x)$ and $z$ is outside the image of $f$.
   This condition alone gives a well-order in ZF on the paths that eventually follow the chosen maps.
   In the [initial segment argument](../Jensen/MorassTwoMobileSegment.lean), take a path in a nonempty set.
   If a lower member is missing at its starting row, that lower path eventually stays fixed.
   At that point the entire segment below it is represented on one row. Either way we can minimize on one row.
2. From each mark, some later selected map must have its entire range bounded by a label of the target, allowing equality.
   This [bound](../Jensen/MorassTwoCarryRoom.lean) lets the whole arrow enter the terminal row.
   If the height and all widths are below an uncountable regular $κ$, the
   [new row](../Jensen/MorassTwoTransportRows.lean) also has width below $κ$.

All the terminal arrows commute, and their images cover the last row on every tail.
Thus the [gaps are exactly the union of the earlier gaps](../Jensen/MorassTwoLimitBindings.lean).
The [simultaneous lift](../InfinitaryCombinatorics/Constructible/MorassTwoTransportLift.lean) combines this
row with the upper construction under the preceding hypotheses.
The [native equivalence](../InfinitaryCombinatorics/Constructible/MorassTwoTransportArrows.lean)
takes the union only over the selected arrows from the same source. These theorems accept countable cofinality
and require the indicated system of maps as input.

### Adding gaps to a single entrance

Fix a source row $i$ and a set $X$ of requested gaps. If every existing gap belongs to $X$
and some label is still missing, the [successor step](../Jensen/MorassTwoGrowFork.lean)
adds the least missing gap. The current horizontal endpoint must have at least two rows below it.
The [comparison map](../Jensen/MorassTwoGrowingMap.lean) fixes the points below the image of this
label and omits no point above the images of outstanding labels within the reach of its range.

At a limit, start with entrances on cofinally many rows, each with an outstanding request.
Assume a comparison exists between each pair. [Uniqueness and composition](../Jensen/MorassTwoGrowComposition.lean)
yield a commuting family. The gaps of the [last entrance](../Jensen/MorassTwoMarkedLimit.lean)
are exactly the union of the earlier gaps. All requests may now be satisfied.
For a rooted tower with cofinally many bottom moves, the [upper panels](../InfinitaryCombinatorics/Constructible/MorassTwoGrowingLift.lean)
can be chosen before the family of entrances. The [native reading](../InfinitaryCombinatorics/Constructible/MorassTwoGrowingArrows.lean)
gives both directions of this union formula on a single diagram.

### Realizing an arbitrary internal gap set on a rooted tower

Take a rooted tower at a proper stage, a source row $i$ below the horizontal endpoint
and any internal set $X$ of labels there. The [entrance theorem](../InfinitaryCombinatorics/Constructible/MorassTwoAllEntrances.lean)
produces an entrance on a later right branch with gap set exactly $X$.
The tower can then follow any further request table through all proper stages.
The original finite theorem still applies without rootedness.

1. The [recursive records](../Jensen/MorassTwoTrackRule.lean) store an endpoint and entrance alongside
   the two original tables. [Projection to the tower chain](../Jensen/MorassTwoTrackTowers.lean)
   lets us use the same union construction.
2. At every proper limit, [cofinality on both sides](../Jensen/MorassTwoTrackMoves.lean) supplies
   the hypotheses for [joint completion](../InfinitaryCombinatorics/Constructible/MorassTwoTrackClosure.lean).
3. If no stage finishes, [transfinite dependent choice](../Jensen/MorassTwoTrackChoice.lean)
   produces a run of length $κ$. The [least outstanding request](../Jensen/MorassTwoTrackBounds.lean)
   injects the active stages into $X$, contradicting the [width bound](../Jensen/MorassTwoTrackStops.lean).
4. The [native witness](../InfinitaryCombinatorics/Constructible/MorassTwoNativeEntrances.lean)
   uses the same internal code. Different requests can give different extensions.
   Simultaneous realization in a single terminal diagram is a separate issue.

### Representing ordered extensions with precisely their gaps

For the same rooted tower, let $u$ be the width at row $i$ and fix an internal order embedding
$t: u ↪ α$ with $α < κ$. The [interpolation theorem](../InfinitaryCombinatorics/Constructible/MorassTwoInterpolatedEntrance.lean)
installs an actual entrance $m$ on a later right branch. It supplies an order embedding $g$
from $α$ into the target row with $g ∘ t = m$ and identical gap sets for $m$ and $t$.
The factor $g$ need not be a horizontal arrow.

1. The [alternative arrow criterion](../Jensen/MorassTwoAlternateLaw.lean) characterizes a gap
   at $x$ in ZF. Another arrow agrees below $x$ and its whole range lies below the original value at $x$.
2. A [wider intermediate row](../Jensen/MorassTwoWideRow.lean) reserves a copy of $α$ above
   the old labels. [Insert the missing points in order](../Jensen/MorassTwoInsertOrder.lean)
   before restricting to the original row.
3. The [native ordinal interface](../InfinitaryCombinatorics/Constructible/MorassTwoDrawingInterpolation.lean)
   takes an internally represented input and translates the two identities both ways.
   This realizes one prescribed chart at a time. A common terminal layer remains a separate problem.

### One entrance for all marked charts of bounded length

Fix a row $i$ of width $u$ in a rooted proper tower. This can be the old endpoint.
Given $α < κ$ and $X ⊆ u$, the [common branch theorem](../InfinitaryCombinatorics/Constructible/MorassTwoCommonFactor.lean)
chooses an extension and an entrance $m:u ↪ w$ with gap set $X$.
Each gap and the remaining tail contain a copy of $α$.

* For internal markings $f:σ ↪ u$ and $t:σ ↪ β$ with $β ≤ α$, require $g ∘ t = m ∘ f$.
  Place an unmarked position before the old point at the next mark and above all earlier old points.
  Use the tail if there is no next mark. With this convention the [exact criterion](../Jensen/MorassTwoMarkOrder.lean)
  is that $f$ sends each gap of $t$ into $X$. The two images meet precisely at the shared marks.
* The [single function table](../Jensen/MorassTwoMarkTable.lean) answers all compatible keys inside the model.
  Equal physical cuts and equal omitted positions give equal values. This part holds in ZF.
* For $X=u$ the [same upper embedding](../Jensen/MorassTwoEarlierMarks.lean)
  sends each incoming arrow $f$ to the genuine composite $m ∘ f$.
  Every applicable table entry factors this composite.
  The [ordinal interface](../InfinitaryCombinatorics/Constructible/MorassTwoFactorMarks.lean)
  uses internally represented embeddings. Coherence across different rows and limits is a further requirement.

### Moving labels at limit rows

Take a cofinal set of rows with coherent selected maps. Consider paths
that follow the maps from some selected row on. The [gap test](../Jensen/MorassTwoGapMinimum.lean)
keeps a path if at such a row it has value $x$ and some later map $f$ leaves
a point below $f(x)$ strictly above all $f(y)$ for $y<x$.

* [ZF proves](../Jensen/MorassTwoTransportCriterion.lean) that the eventual order
  on these paths is a well-order iff it is so on the paths kept by the test,
  equivalently iff ordinal labels can be assigned coherently.
  The labels preserve and reflect order in each row, travel with the maps
  and cover all jumps. New labels may appear at any stage.
* Let $κ$ be uncountable regular. Suppose the limit height and row widths
  are below $κ$ and each selected row has bounded image in some later selected row.
  In ZFC and in $L$ over ZF the tests characterize the existence of
  [one completion for all guides](../Jensen/MorassTwoGuideLimit.lean), even at countable cofinality.
* The [limit chart](../Jensen/MorassTwoGuideFront.lean) uses exactly the labels
  that occur. If the maps also reflect labels, the terminal maps do too.
  With full coverage the [native interface](../InfinitaryCombinatorics/Constructible/MorassTwoNativeGuide.lean)
  recovers an order embedding of the entire ordinal. Constructing the chains
  coherently across a tower is a separate step.

### Restricting the column test using the terminal level maps

Consider a limit of the upper projection with limit lower height. If $z$ is
the first coordinate with an ill-ordered column order, then $z>0$ and for
**every** terminal map $f$ reaching $z$, each interval $(w,z]$ with $w<z$
contains a jump value of $f$. A support $e$ recorded later need not itself
lie in the image. The [first crossing](../Jensen/MorassTwoGapInterval.lean)
still gives a jump value in $[e,z]$.

* The [ZF test](../Jensen/MorassTwoExposedLaw.lean) needs only the coordinates
  just described. Alternatively, cover the row by terminal maps whose jump
  values lie in $T$. Test the positive members of $T$ and their limits from
  below. The preceding limit chart gives such a cover.
* With the original smallness and cofinal reset assumptions the
  [lift criterion](../InfinitaryCombinatorics/Constructible/MorassTwoSparseLift.lean)
  is an equivalence. If the registered terminal arrows have just one possible
  jump value $e$ and an ancestor path for $e$ is given, the lift exists iff
  the columns on this single path are well-ordered. The
  [native test](../InfinitaryCombinatorics/Constructible/MorassTwoNativeExposure.lean)
  reads the interval condition in both directions.

### Two descriptions of the first new horizontal row

At the old horizontal height $N$, take the ancestor path $p$ of $N$ in
the projection. Select cofinally many upper stages with $p(i)$ strictly
increasing and cofinal in $N$. The selected horizontal maps must agree
on labels with the upper embeddings. See [FoldRows](../Jensen/MorassTwoFoldRows.lean).

* A [column and a path](../Jensen/MorassTwoFoldColumn.lean) match when they
  have the same label at one selected stage from which the path follows
  the maps. This is an order isomorphism. In ZF, the columns are well-ordered
  iff a horizontal ordinal guide exists.
* Under the horizontal row bound, every [generated arrow](../Jensen/MorassTwoFoldToGate.lean)
  has a path view and [every view](../Jensen/MorassTwoFoldFromGate.lean) is generated.
  Hence the [actual row of the lift](../Jensen/MorassTwoFoldRegistry.lean)
  realizes the horizontal completion with exactly the column ranks.
* Under the smallness and cofinal reset assumptions, suppose the registered
  terminal maps of the projection have no jump value other than $N$.
  The [linked lift](../InfinitaryCombinatorics/Constructible/MorassTwoLinkedLift.lean)
  then exists iff the horizontal guide exists. The [native reading](../InfinitaryCombinatorics/Constructible/MorassTwoLinkedDrawing.lean)
  uses the arrows of this lift. The projected terminal row and the matching chain are inputs here.

### Constructing a projected terminal row from one moving coordinate

Let $H,N<κ$ be the two limit heights of an open tower with a rooted
projection and cofinally many bottom moves. On cofinally many upper
stages choose coordinates $x_i$ increasing strictly and cofinally in $N$.
The [shift condition](../Jensen/MorassTwoSingleLevel.lean) asks for an
embedding for each selected pair $i<j$. On the proper initial segment
its level map fixes the points below $x_i$, sends $x_i$ to $x_j$ and can
jump only at $x_i$.

* The level maps compose automatically. A [fixed point across a reset](../Jensen/MorassTwoSingleBounds.lean)
  gives an image bound. A single mark suffices to [complete the projection](../Jensen/MorassTwoSingleEnd.lean).
  Each $x_i$ goes [exactly to $N$](../Jensen/MorassTwoSinglePoint.lean).
* Extract all the corresponding [horizontal arrows](../Jensen/MorassTwoShiftGraph.lean).
  Agreement of upper embeddings gives the [product law](../Jensen/MorassTwoShiftTrace.lean).
* The [lift criterion](../InfinitaryCombinatorics/Constructible/MorassTwoProjectedShift.lean)
  equates existence of a lift with an ordinal guide on that horizontal
  transport. The horizontal image bound is used only to identify the
  entire new row with the horizontal completion. Read the shift in
  [native coordinates](../InfinitaryCombinatorics/Constructible/MorassTwoNativeShift.lean)
  in both directions. The old tower and its selected shifts are still inputs.

### Marked comparisons at one moving level

For a strict order embedding $t:σ→β$ and an old marking $f$, seek a
horizontal arrow $m$ and a new marking $g$ with $g∘t=m∘f$. Require
the images to meet exactly at these shared marks and the gap set of
$m$ to be the image under $f$ of the gap set of $t$.

* The [successor step](../InfinitaryCombinatorics/Constructible/MorassTwoChange.lean)
  realizes any such comparison with $β<κ$. It places a bottom move
  immediately after the original upper stage. The [exact gap condition](../Jensen/MorassTwoChangeProduct.lean)
  survives composition, and the horizontal arrow has bounded range.
* The [limit step](../InfinitaryCombinatorics/Constructible/MorassTwoLimitChange.lean)
  starts with a small open tower and [compatible comparisons](../Jensen/MorassTwoMarkedSites.lean).
  If the comparisons into a common ordinal cover that ordinal, one
  marking in one extension realizes all of them. Each [gap into the common order](../Jensen/MorassTwoMarkedCover.lean)
  already occurs on a proper transition. This includes countable cofinality.
* The [terminal actions](../Jensen/MorassTwoShiftMatch.lean) are those of
  actual upper embeddings. The [native reading](../InfinitaryCombinatorics/Constructible/MorassTwoNativeChange.lean)
  expresses the intersections and gap equality in both directions for
  internally represented ordinal embeddings. The result concerns one
  moving level on a chain. Simultaneous branching remains separate.

### Realizing an entire chain of comparisons in one tower

The [input](../Jensen/MorassTwoOrdinalPlan.lean) is a system of ordinals
of length $Γ≤κ$ and widths below $κ$. Each ordered pair of stages has a
unique increasing comparison. These compose, and their images cover each
nonzero limit row. Supply a rooted tower with a marking at the initial stage.

* The [recursion](../InfinitaryCombinatorics/Constructible/MorassTwoSiteRun.lean)
  works in ZFC and in $L$ over ZF. At a limit it fills skipped levels
  using the [first site reaching each level](../Jensen/MorassTwoSiteCeiling.lean)
  and constructs the [comparison cone](../Jensen/MorassTwoSiteCone.lean)
  from the previous states.
* [At length $κ$](../Jensen/MorassTwoSiteLaw.lean) the resulting lower
  and upper tables carry all comparisons. The selected stages and lower
  coordinates are both cofinal.
* The [native ordinal system](../InfinitaryCombinatorics/Principles/MorassTwo/OrdinalDiagram.lean)
  and the [internal plan](../InfinitaryCombinatorics/Constructible/MorassTwoSiteDecode.lean)
  correspond for a table in the model. [One family of markings](../InfinitaryCombinatorics/Constructible/MorassTwoNativeSites.lean)
  satisfies the exact intersection and gap laws for every pair. A common
  realization for branching diagrams remains open here.

### Realizing branching comparisons in one tower

A [branching plan](../Jensen/MorassTwoForestPlan.lean) has one vertex per
index, with length $Γ≤κ$. Maps to a common vertex factor through the later
predecessor. A successor vertex has a last predecessor, possibly far below it.
At a nonzero limit vertex the predecessors are cofinal below it and their
images cover the vertex.

* The [first marking](../InfinitaryCombinatorics/Constructible/MorassTwoForestStart.lean)
  is constructed from a map out of the empty order. A
  [successor step](../Jensen/MorassTwoForestNext.lean) reads the old parent's
  marking at the current top. A limit step
  [retains just the actual predecessors](../Jensen/MorassTwoForestClimb.lean)
  for the cofinal comparison cone.
* The [object proofs](../InfinitaryCombinatorics/Constructible/MorassTwoForest.lean)
  give both ZFC and $L$ over ZF. The chain construction now uses this recursion.
  The [native forests](../InfinitaryCombinatorics/Principles/MorassTwo/OrdinalForest.lean)
  correspond to [tables in the model](../InfinitaryCombinatorics/Constructible/MorassTwoBranchDecode.lean).
  [One family of markings](../InfinitaryCombinatorics/Constructible/MorassTwoBranchRealize.lean)
  satisfies the intersection and gap equalities for all requested edges.
* The construction of $κ^{++}$ paths sharing a narrow diagram remains open.

### Which orders can be marked at row κ?

Let $θ=κ^+$. When the upper index and the distinguished lower coordinate
are both $κ$ and the new widths are below $θ$, the orders embeddable in
that lower row are exactly the ordinals $δ<θ$. The tower can depend on $δ$.

* Starting with any internal injection $r:δ→κ$,
  [collapse the preimages of initial segments](../Jensen/MorassTwoRankSlice.lean).
  Two ranks of a single element determine the
  [comparison map](../Jensen/MorassTwoSliceComparison.lean).
  [Coverage at limits](../Jensen/MorassTwoSlicePlan.lean) yields a continuous
  chain with last order $δ$ at $κ$.
* [Raising the bound](../Jensen/MorassTwoSiteGrowth.lean) keeps the tables.
  The [object proofs](../InfinitaryCombinatorics/Constructible/MorassTwoCrown.lean)
  also start from any such internal plan with a realized proper part, retain
  every earlier comparison, and realize all terminal maps at one marking.
  The proper rows still satisfy the original $κ$ bounds.
* The [native cone](../InfinitaryCombinatorics/Principles/MorassTwo/OrdinalCone.lean)
  and the [internal plan](../InfinitaryCombinatorics/Constructible/MorassTwoCrownEncode.lean)
  correspond in both directions on the same table.
  [In L](../InfinitaryCombinatorics/Constructible/MorassTwoCrownL.lean) all requested
  comparisons satisfy the intersection and gap equalities on the final tower.
  This determines the order types embedded in one row. The terminal path
  count for the full lower diagram remains open.

### Moving two coordinates on a single upper embedding

Choose $x<z$ below the tower top and an arbitrary marking and comparison
at each row. The [joint extension](../InfinitaryCombinatorics/Constructible/MorassTwoTwinChange.lean)
gives one upper embedding carrying the two coordinates beyond the old top.
Its [level map](../Jensen/MorassTwoTwinLeg.lean) has jump set exactly $\{x,z\}$.

* The first move realizes the requested change at $x$ and induces an
  increasing map $u$ at $z$. The [second move](../Jensen/MorassTwoTwinFirst.lean)
  acts on the marking transported by $u$ and leaves the first point action intact.
* At $z$, let $p$ be the original marking, $t$ the requested comparison, and
  $v$ the composite point action. The [jump set](../Jensen/MorassTwoMarkSurplus.lean)
  is $G(v)=G(u)∪p[G(t)]$. Both squares are pullbacks.
  The [native equivalence](../InfinitaryCombinatorics/Constructible/MorassTwoTwinRead.lean)
  keeps the same internal witnesses. Omitting the first term is valid exactly
  when $G(u)⊆p[G(t)]$.
* This gives a single joint extension. Limits of cofinally many such moves
  still require control of the inherited jumps.

### Projected limit of two cofinal tracks

Start with an open rooted tower, cofinal bottom moves and two tracks on
the same indices. At each pair of indices require an actual upper leg
realizing the prescribed images with exactly these two level jumps.
The [projection theorem](../InfinitaryCombinatorics/Constructible/MorassTwoProjectedTwin.lean)
constructs a narrow final row in ZFC and in L, including countable cofinality.

* [Selection](../Jensen/MorassTwoTagTable.lean) works with varying sets of
  ordinal labels. If labels are preserved and reflected on the image and
  cover all jumps, a least discrepancy gives uniqueness. Closure under
  composition forces coherence without a prior choice of compatible witnesses.
* With old height $N$, the [terminal legs](../Jensen/MorassTwoTwinArrival.lean)
  jump exactly to $N$ and a common $ξ>N$. The
  [native equivalence](../InfinitaryCombinatorics/Constructible/MorassTwoNativeTwinShift.lean)
  reads both images and the full gap set from the same leg.
* The [lift criterion](../Jensen/MorassTwoTwinFront.lean) reduces the
  well-order test for all columns to those two. The first can be tested
  by an order guide on the horizontal chain. The second still needs a
  well-founded vertical limit. This is an equivalence for the chosen
  projection. It does not assert that every pair of tracks lifts.

### Lifting two successive splits through a limit

The [joint extension](../InfinitaryCombinatorics/Constructible/MorassTwoTwinChange.lean)
retains the actual successors of the two right splits. Consider a cofinal
two-track motion with compatible marked squares on each track and a
tail covered by such two-move intervals. The
[lift theorem](../InfinitaryCombinatorics/Constructible/MorassTwoWindowLift.lean)
constructs a narrow tower extension, including at countable cofinality.
No column minimum assumption remains.

* In a first bad column, a final segment without a least element has
  arbitrarily late high-support jumps at row minima. Its labelled columns
  have a [least one](../Jensen/MorassTwoTailJumps.lean). Take a smaller
  column in the segment and then a sufficiently late high jump to contradict this.
* The first move in an [interval](../Jensen/MorassTwoTwinWindow.lean)
  may introduce additional point jumps on the second track. The corresponding
  split records have support exactly the first terminal value $N$.
  On the second track only records supported strictly above $N$ need
  labels. These come from the original marks for the second move.
* The [native interface](../InfinitaryCombinatorics/Constructible/MorassTwoNativeWindow.lean)
  reads point squares in both directions and locates the two terminal
  values below the new height. The coherent marked run is still an input.
  The theorem does not assert that an arbitrary open tower carries one.

### Two terminal marks on the same upper embedding

The [closure theorem](../InfinitaryCombinatorics/Constructible/MorassTwoClosedWindow.lean)
assumes the preceding paired motion and that each desired label occurs
at some old site. Fix both terminal marks first. For each old site there
is **one upper embedding** making both point squares pullbacks.
The label orders may be different.

1. Define the terminal marks by [ranks of labelled columns](../Jensen/MorassTwoColumnMark.lean).
   Compare two presentations of the same rank by injectivity at a common
   later site, then pull the label back to the original site.
2. On each level strictly below the source height, the
   [point action of a terminal code](../Jensen/MorassTwoTerminalRead.lean)
   agrees with the column rank. This holds for every terminal
   representative of the prescribed level map.
3. Apply the computation twice on [one terminal leg](../Jensen/MorassTwoCrownMarks.lean).
   The [native interface](../InfinitaryCombinatorics/Constructible/MorassTwoNativeClosedMarks.lean)
   reads both pullbacks in either direction, keeping the common embedding
   outside the conjunction. A coherent cofinal motion remains an input.

### Realizing two independent continuous diagrams in the same tables

The [recursion](../InfinitaryCombinatorics/Constructible/MorassTwoPairRun.lean)
takes two [continuous ordinal diagrams](../Jensen/MorassTwoOrdinalPlan.lean)
of equal length $Γ≤κ$ and row widths below $κ$. Their widths and comparison
maps may differ. It builds both families of marks on the same tower.
For every $l<h$, one upper leg realizes both pullbacks. Its level map has
gaps exactly at the two source coordinates. At length $κ$ both coordinates
are cofinal, as are the selected physical stages.

* [Initialization](../InfinitaryCombinatorics/Constructible/MorassTwoPairStart.lean)
  uses two placements. A valid initial pair may also be prescribed.
  The [successor](../Jensen/MorassTwoPairNext.lean) keeps the two actual
  splits over the last interval and all earlier comparisons.
* At a [limit](../Jensen/MorassTwoPairWindows.lean), the first site strictly
  above a given time cannot be a nonzero limit by continuity. The successor
  intervals therefore cover a tail. The [cones](../Jensen/MorassTwoPairCone.lean)
  use the original diagrams separately on a common tower union.
  Comparisons may be forgotten when reading widths. The final
  [record](../Jensen/MorassTwoPairTable.lean) quantifies over every original comparison.
* The [native statement](../InfinitaryCombinatorics/Constructible/MorassTwoNativePair.lean)
  gives interleaving and both pullback identities for diagrams coded in
  the model. The paired motion is now constructed. Realizing two diagrams
  alone does not give $κ^{++}$ full paths.

### Two endpoints at time κ in a common tower

Let $κ$ be uncountable regular and $θ=κ^+$. Ordinals $δ,γ$ occur jointly
as domains of marks at time $κ$ exactly when both are below $θ$. The
first coordinate is $κ$ and the second satisfies $κ<ξ<θ$. The order of
the two sizes is unrestricted and empty marks are allowed. A mark embeds
into the row, whose full order type may be larger.

* The [object theorem](../InfinitaryCombinatorics/Constructible/MorassTwoPairTop.lean)
  allows two prescribed continuous cones and even a previously chosen run and
  tables. [Changing the bound](../Jensen/MorassTwoPairGrowth.lean) preserves
  the earlier tables and both lists of coordinates. The [endpoint record](../Jensen/MorassTwoPairCap.lean)
  keeps all old comparisons and all comparisons to the two endpoints in the same extended tables.
* The [native interface](../InfinitaryCombinatorics/Constructible/MorassTwoPairEndpoint.lean)
  gives both pullbacks between earlier sites and from each earlier site to the endpoint.
  The [reading in L](../InfinitaryCombinatorics/Constructible/MorassTwoPairEndpointL.lean)
  uses the internal successor cardinal. The tower may depend on the two input cones.

### All horizontal maps between the two columns

Fix the same tower as above. Follow two coordinates strictly below the
source top along an upper leg. Every horizontal map between them has an
image independent of the leg once the times and coordinates are fixed.
The resulting action is injective and respects composition.

* [Point reflection](../Jensen/MorassTwoNaturalSquare.lean) also applies to
  lower tables with a last row. [One upper leg](../Jensen/MorassTwoRungComposition.lean)
  gives the two mark pullbacks and the pullbacks for all horizontal maps.
  The first point map is itself a horizontal map.
* At each limit site, including the final $κ$, every terminal horizontal
  map comes from an earlier site. [Factorization](../Jensen/MorassTwoRungLimit.lean)
  and upper agreement force its unique representative at every later site.
  [Internal replacement](../Jensen/MorassTwoRungHistory.lean) collects the
  entire tail from the first occurrence and then [one table](../Jensen/MorassTwoRungAtLimit.lean)
  collects the histories of all the maps.
* The [continuity theorem](../Jensen/MorassTwoRailLaw.lean) on a given tower
  is derivable in ZF. The [construction](../InfinitaryCombinatorics/Constructible/MorassTwoRailLaw.lean)
  in ZFC realizes both cones with the whole family from $κ$ to $ξ$.
  Both have proofs relativized to L over ZF. The [native reading](../InfinitaryCombinatorics/Constructible/MorassTwoRungL.lean)
  quantifies over every member of the coded family. Simultaneously realizing
  a large family of distinct paths on one tower remains a separate problem.

### First differences of horizontal maps

Let $e,f$ be two horizontal maps, $e',f'$ their images between the
same two new coordinates, and $d$ the point map in the left column.
Write $B(e,f)$ for the set of first differences, empty when the maps
agree. An input $x$ belongs to $G(e)$ if some point below $e(x)$
strictly bounds all $e(y)$ for $y<x$. Then

$$ B(e',f')=d[B(e,f)],\qquad d[G(e)]\subseteq G(e'). $$

* At the [first difference](../Jensen/MorassTwoFirstDifference.lean)
  the larger value leaves a gap. A [right move](../Jensen/MorassTwoBranchSource.lean)
  fixes inputs below the entrance and admits interval gap reflection on
  its tail. The entrance map need not be an inclusion.
* At an [upper limit](../Jensen/MorassTwoBranchLimit.lean) it suffices to catch
  the first differing input in one common last factor. This gives an
  [exact equality](../Jensen/MorassTwoBranchHistory.lean). Comparing with an
  alternate horizontal map then [preserves gaps](../Jensen/MorassTwoBranchGaps.lean).
  There is no reverse inclusion for gaps in this statement.
* The [object sentences](../Jensen/MorassTwoBranchLaw.lean) use ZF for a
  lower diagram of limit height and ZFC to [extend and restrict](../Jensen/MorassTwoBranchExtension.lean)
  a tower with a last row. Both have proofs over ZF relativized to L.
  The [equivalence](../InfinitaryCombinatorics/Constructible/MorassTwoBranchEquivalence.lean)
  on native ordinals keeps the horizontal graph codes and the same point map.

### Order types of gaps on one horizontal map

Fix an uncountable regular $κ$ and put $θ=κ^+$. For every $γ<θ$
there is a tower ending at upper time $κ$ with lower coordinates
$κ<ξ<θ$, a horizontal map $d\in G_{κξ}$ and an order embedding
$g:γ\to φ_κ$ whose range consists of gap inputs of $d$.
The second mark is exactly $d\circ g$. The width bound gives the
converse $γ<θ$.

* [Start](../InfinitaryCombinatorics/Constructible/MorassTwoAnchorStart.lean)
  with a distinguished horizontal map. At a [successor](../Jensen/MorassTwoDelayedGaps.lean)
  the second move opens a gap at every old mark. Its auxiliary mark
  chooses the cuts. The [recursion](../InfinitaryCombinatorics/Constructible/MorassTwoAnchorBuild.lean)
  keeps the composite of the first mark with the horizontal map.
* At [any limit](../Jensen/MorassTwoAnchorLimit.lean) each input has
  appeared at an earlier stage. The next step opens a gap and the first
  difference theorem preserves it. The [same terminal map](../Jensen/MorassTwoAnchorClosure.lean)
  has representatives at every earlier site.
* The [ZFC construction and its relativization to L over ZF](../InfinitaryCombinatorics/Constructible/MorassTwoAnchorLaw.lean)
  accept a prescribed continuous ordinal diagram. The [native reading](../InfinitaryCombinatorics/Constructible/MorassTwoNativeAnchor.lean)
  retains both coordinates and the three graphs. The tower can depend on $γ$.

### All suborders on a single horizontal map

Fix $γ<κ^+$. Choose a continuous diagram $C$, a tower, a horizontal
map $d\in G_{κξ}$, the marks $g:γ\to φ_κ$ and $q=d\circ g$, and
a second sequence $v$. Given any internal order embedding $m:δ\to γ$,
put $p=g\circ m$ and let $t$ agree with $q$ on $\operatorname{ran}(m)$
and with $v$ elsewhere. Then

$$d(x)=t(j)\iff \exists i\ (p(i)=x\land m(i)=j).$$

* [Restriction at each site](../Jensen/MorassTwoViewSlices.lean) pulls
  the rank function for $C$ back along $m$. This gives a continuous
  diagram with comparison squares that are pullbacks, ending in $m$.
* The [unused point](../Jensen/MorassTwoGapSlot.lean) below $d(g(j))$
  is the least point strictly above every earlier value of $d$.
  [Switching](../Jensen/MorassTwoSwitchSquare.lean) preserves strict
  increase. Each embedding determines the pair of marks and conversely.
* The [object derivations](../InfinitaryCombinatorics/Constructible/MorassTwoUniversalLaw.lean)
  and [native equivalence](../InfinitaryCombinatorics/Constructible/MorassTwoNativeUniversal.lean)
  retain all the graphs. In $L$ the quantifier ranges over embeddings
  coded in $L$. The tower may depend on $γ$.

### An interval test at limits of countable cofinality

The [test](../Jensen/MorassTwoRowIntervalLaw.lean) does not require countable
subsets of the index $H$ to be bounded. Fix a projection of limit lower
height $N$. At each possible first failure of well ordering (`Exposed_d`),
mark some columns coherently in ordinal order. Choose thresholds for
the stage and support. A late jump record exceeds both thresholds.

* In a [final segment](../Jensen/MorassTwoIntervalMinimum.lean) with no
  least element take its first marked column $t$, or a column with a
  late record if the segment contains no mark. There is a late record
  at some $r<t$ with no marks in $[r,t)$. Only right endpoints of such
  intervals need to be tested. If a mark bounds each late record from
  above, [only marked endpoints remain](../Jensen/MorassTwoChargedIntervals.lean).
* Fix $x<y$ for one such endpoint. Cofinally often the endpoint and
  each lower point in the same interval must be read together through
  the ancestor of $x$. [Agreement at common images](../Jensen/MorassTwoJointColumns.lean)
  allows the arrow to depend on the pair. [Continuity](../Jensen/MorassTwoChargedLeg.lean)
  in a comparison with exact jump transfer gives this local test.
* The [native equivalence](../InfinitaryCombinatorics/Constructible/MorassTwoIntervalL.lean)
  uses arrows of the original drawing and retains the columns and
  records coded by the model. ZF gives an induced limit. In ZFC the
  original smallness, regularity and successor hypotheses also give a
  small tower extension. The markings and comparisons satisfying the
  test still have to be supplied row by row.

### Arbitrarily late jumps on the same terminal arrow

Let $κ$ be regular uncountable and $θ=κ^+$. For every $γ<θ$ and supplied
terminal plan the [construction](../InfinitaryCombinatorics/Constructible/MorassTwoLateBuild.lean)
produces one tower, increasing marks $g,q$ and one horizontal arrow
$d:κ\to ξ$ with $q=d\circ g$.

* Fix any earlier stage of the plan and any $c<ξ$.
  [Recurrence](../Jensen/MorassTwoLateLimit.lean) factors $d$ through some
  $c<e<ξ$ so that the last factor jumps simultaneously at the transported
  marks from that stage. Every incoming arrow reaching $q(i)$ must jump
  at its preimage.
* At such a point $y$, take the least strict bound on the smaller
  values that occur together with $y$ on an arrow from a given level.
  [These bounds](../Jensen/MorassTwoGapCofinality.lean) form a nondecreasing
  cofinal sequence. Apply this calculation to the upper projection and
  then to each lower mark to get $\operatorname{cf}(ξ)=\operatorname{cf}(q(i))=κ$.
* The [native equivalence](../InfinitaryCombinatorics/Constructible/MorassTwoLateNative.lean)
  keeps the actual diagram and arrows. The displayed equation holds
  internally. Externally the three ordinals have equal cofinality even
  when $κ$ loses regularity. This describes the spectrum of marks on one
  tower. A gap-two morass with top height $κ^{++}$ still requires a global construction.

### Choosing a continuous diagram after fixing the tower

The [clock theorem](../InfinitaryCombinatorics/Constructible/MorassTwoClockLaw.lean)
first fixes $γ<κ^+$ and chooses a tower, two lists of marks and an arrow $d:κ\to ξ$.
Then supply any continuous plan of length $κ$ with earlier widths below $κ$ and
terminal width $γ$. There is a strictly increasing continuous cofinal sequence $p$
of levels in $(κ,ξ)$, a final list $t$ and a single table $R$ of lifted lists.

* The [prefix](../Jensen/MorassTwoStemLaw.lean) of $d$ at an intermediate level
  is its unique first factor. All arrows preserving these prefixes are closed
  under composition and arbitrary factorization. Already in ZF, any two arrows
  into a limit row admit a common prefix-preserving last factor through each
  sufficiently late level.
* [First appearance](../Jensen/MorassTwoTimedCuts.lean) determines which cut to
  use. Keep the marks visible from the start. For each new mark take the least
  strict bound of its joint predecessors at the preceding stage. The equality
  $\operatorname{cf}(ξ)=κ$ handles fewer than $κ$ requests simultaneously.
* For [any two rows](../Jensen/MorassTwoClockLinks.lean), including the final
  row, every prefix-preserving arrow gives a pullback. With plan map $m$ and
  connecting map $n$, the equality $n(x)=R_j(y)$ holds precisely when
  $R_i(z)=x$ and $m(z)=y$ for some $z$.
  The [native squares](../InfinitaryCombinatorics/Constructible/MorassTwoClockFaces.lean)
  are equivalent to the internal ones and the [reverse construction](../InfinitaryCombinatorics/Constructible/MorassTwoClockPlan.lean)
  recovers the same table. In L the plans range over the codes in L. The
  witnesses $p,t,R$ can depend on the plan and the tower can still depend on
  $γ$. Existence of paths of arbitrarily high rank remains to be proved.

### Reflecting permanent gaps at all intermediate limits

Keep the tower and plan above. The first table records the points chosen
at first appearance. The second follows ancestors of the original marks
$q$. Both use the same times, physical levels and row widths.

* The [ZF test](../Jensen/MorassTwoCutFrontLaw.lean) works on any horizontal
  diagram. Suppose $n:b\to c$ takes $x$ to $y$. A map from $a<b$ hitting
  $x$ has a gap at its preimage exactly when there is a strict bound $v<y$
  for all smaller points read jointly with $y$ from $a$, with $v,y$ read
  jointly from $b$. If the least bound is visible, its preimage is the
  least bound at $x$.
* If the label is present by $i+1$, the least bound at $p_i$ is visible
  at all subsequent levels. [Every map carrying the corresponding ancestor](../Jensen/MorassTwoClockTrace.lean)
  carries this cut. The cuts along the clock increase strictly from then on
  and are continuous at limits.
* At [each limit time](../Jensen/MorassTwoClockProfile.lean) $j<κ$ every
  endpoint in the second table has a permanent gap and has the same
  cofinality as $p_j$ and $j$, including at countable cofinality.
  The [object derivation](../InfinitaryCombinatorics/Constructible/MorassTwoClockCutLaw.lean)
  and the [native reading](../InfinitaryCombinatorics/Constructible/MorassTwoClockCutRead.lean)
  share the same internal table. Equality of cofinalities transfers to
  the outside. The target width $γ<κ^+$ is still fixed.

### Obstruction to a shared initial segment

[Width separation](../Jensen/MorassTwoWidthGap.lean) gives a necessary
condition in ZFC. If $D$ carries a full upper table, its row widths are
strictly smaller on a club than those of **any** ordinary gap-one diagram
$V$ of height $\kappa$ and terminal width $\kappa^+$.
The [native theorem](../InfinitaryCombinatorics/Principles/MorassTwo/WidthGap.lean)
`Stages.Simplified.width_gap_club` matches levels by ordinal rank.

Fix $\alpha<\kappa^+$ equal to the width of row $\kappa$ in $D$. Use
$\alpha$ as a label on the top row of $V$. By [agreement of traces](../Jensen/MorassTwoTraces.lean)
and [simultaneous closure](../Jensen/MorassTwoReflection.lean), on a club
of limit stages $i$ an embedding hitting $\kappa$ also hits every $t<i$.
The preimage $x$ of $\kappa$ is thus at least $i$. The point image of
row $x$ pulls back through one arrow of $V$ strictly below the preimage
of $\alpha$. [Ordinal comparison](../Jensen/MorassTwoTraceOrder.lean) gives
the strict inequality.

[Application](../InfinitaryCombinatorics/Constructible/MorassTwoObstruction.lean).
`blocked_in_L_derives` exhibits marked lower diagrams in L admitting
neither an upper table nor directed level pieces. All witnesses of
`prepared_pair` are excluded by their shared first $\kappa$ rows.
`Seed_d.extend_with_marks` remains available independently. A new
seed needs a proof of compatibility with the upper stages.

### Guide to the construction

1. [Three sorts](../InfinitaryCombinatorics/Principles/MorassTwo/README.md).
   `Stages.common_square` lifts a composable pair, its composite and three
   incident points through one factor of an incoming embedding.
   [Finite factorization](../Jensen/MorassTwoFinite.lean) uses the model's own
   induction on $\omega$, including externally nonstandard lengths.
2. [Protected lower construction](../Jensen/MorassTwoExtension.lean).
   `extension_in_L_derives` extends every seed with narrow rows,
   straightening and the rigid pauses at limits. The ordinary Jensen
   construction produces such a seed. Setting the comparison cutoff to
   $\kappa$ leaves the old segment free of demands. The recursion preserves
   every old cell, including all its incoming maps, and reaches the entire
   lower top. A gap-one companion shares those same cells.
3. [Scheduled splits](../Jensen/MorassTwoPrepare.lean).
   `prepare_in_L_derives` builds the two compatible gap-one diagrams.
   [Repeated requests](../Jensen/MorassTwoRequests.lean) combine the model's
   cofinal schedule with an increasing enumeration inside a club. For limit
   indices $i$, use a lift of the requested point as the cut at $i+2$.
   Other free steps split at the least label. The
   [internal recursion](../Jensen/MorassTwoScheduledRun.lean) preserves the
   seed and the responses at all earlier indices. Every proper point has
   arbitrarily late critical descendants, and every limit, including the
   final one, has cofinally many rigid steps below it.
4. [Terminal assembly](../InfinitaryCombinatorics/Principles/MorassTwo/Assembly.lean).
   `Atlas.criterion` reduces the native assertion to proper stages and
   [bounded pieces](../InfinitaryCombinatorics/Principles/MorassTwo/Refinement.lean).
   Pairs of pieces must admit common refinements above any prescribed
   earlier stage. Each proper sort must be covered. At most $\kappa$ pairs
   of an upper stage and a local coordinate occur. Regularity of $\kappa^+$
   bounds their last occurrences. The separation lemma factors arbitrary
   lower arrows between repetitions of a coordinate and yields the
   terminal directed family.
5. [Interpretation](../InfinitaryCombinatorics/Constructible/MorassTwoNative.lean).
   `two_code_iff` works on the given codes in both directions.
   `Universe.native_morass_two_in_L_iff` keeps both internal successors.
   Ambient size statements in `Universe.lower_of_successors` and
   `Universe.simplified_two_of_successors` require both successor agreements.
   The latter theorem starts from a full system.
   [Assembly from coded pieces](../InfinitaryCombinatorics/Constructible/MorassTwoAtlas.lean)
   gives an ambient family. [Internal assembly](../InfinitaryCombinatorics/Constructible/MorassTwoCriterion.lean)
   uses the membership orders of the model as coordinates. Separation in the
   model collects all eligible composite codes. `fill_derives` retains the
   proper table and the given lower diagram without external well-foundedness.
6. [Reduction in the proof kernel](../InfinitaryCombinatorics/Constructible/MorassTwoDerives.lean).
   `bounded_in_L_derives_iff` reduces the original existence target to
   `boundedStatement` in both directions. If every point lies below a later
   critical point and [rigid pauses](../Jensen/MorassTwoPauses.lean) occur
   cofinally before every proper limit, then all arrows to these limits have
   bounded range. [Directed pieces covering levels](../Jensen/MorassTwoLimits.lean)
   already cover points and arrows in this case.
   [The original-kernel equivalence](../InfinitaryCombinatorics/Constructible/MorassTwoLevelCompletion.lean)
   `levelCompletion_in_L_derives` applies to this fixed diagram. The
   [code equivalences](../InfinitaryCombinatorics/Constructible/MorassTwoPattern.lean)
   and [`prepared_pair`](../InfinitaryCombinatorics/Constructible/MorassTwoPrepared.lean)
   retain the actual labels, arrows and both internal successors.
   Both sides of the level criterion are false for this pair.

## Sources · 文献

The definitions and agreement lemma follow [Irrgang, §2](https://www.math.uni-bonn.de/ag/logik/members/irrgang/Forcings.pdf#page=6).
[Morgan, *Higher gap morasses, Ia*](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/higher-gap-morasses-ia-gaptwo-morasses-and-condensation/B5C642770BCA9DC271A3AB535239E0B9)
describes the converse direction in its abstract. The existence theorem
quoted by Irrgang serves as a specification. No literature assertion is
imported as an axiom.
