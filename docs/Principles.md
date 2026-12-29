# Stationary sets and trees · 驻集与树

Use the public import `InfinitaryCombinatorics`. The underlying well order is X, with labels in the same universe.
统一入口为 `InfinitaryCombinatorics`。良序底集 X 与树的标签处于同一宇宙层级。

| Source / 源码 | Results / 结论 |
| --- | --- |
| [Approachability](../InfinitaryCombinatorics/Principles/Approachability.lean) | The ideal of sets approachable modulo a club contains NS, is normal and closed under unions of size below cf(X). Its being improper is equivalent to the existing PCF approachability property. / 模 club 可达的集合构成包含非驻理想的正规理想，对小于 cf(X) 项的并封闭。全集属于该理想恰好等价于 PCF 库的 AP。 |
| [SquareApproachability](../InfinitaryCombinatorics/Principles/SquareApproachability.lean) | Weak square implies AP at every infinite κ. Code all cuts before a club of stages, thin by the same ranks for each order type, and combine the resulting classes using completeness of the approachability ideal. / 任意无限 κ 上，弱平方推出 AP。先让所有初段在 club 多阶段之前获得编码，再按序型统一抽取共尾秩，最后由可达理想完备性合并。 |
| [NSSaturation](../InfinitaryCombinatorics/Principles/NSSaturation.lean) | Under ◇(S), NS restricted to any T ⊇ S is κ-saturated iff 2^#X < κ. The same holds for NS itself. Here X is a well order without a maximum and cf(X) ≠ ω. / 在无最大元、共尾度不为 ω 的良序 X 上，◇(S) 推出非驻理想及其对任意 T ⊇ S 的限制为 κ 饱和当且仅当 2^#X < κ。 |
| [Guessing](../InfinitaryCombinatorics/Principles/Guessing.lean) | ◇⁺ guesses the club as well as the target. ◇* gives simultaneous initial-segment guesses and implies ◇ via ◇⁻ on every stationary subdomain. One-set reflection recovers the PCF definition. Common reflection points are stationary under simultaneous reflection. / ◇⁺ 同时猜测目标和 club，◇* 在对角交上同时猜测初段，并经 ◇⁻ 推出每个驻子域上的 ◇。单集反射与 PCF 版本等价，同时反射给出驻多共同反射点。 |
| [Trees.Structure](../InfinitaryCombinatorics/Trees/Structure.lean) | Level-preserving embeddings, branch cardinalities of products, Aronszajn products, Kurepa to weak Kurepa, and specialization iff partition into fewer than the height cardinal many antichains. / 保层嵌入、树积分支数、Aronszajn 积、Kurepa 推出弱 Kurepa、特殊化与少于高度基数个反链的分解等价。 |

The approachability and diagonal coding arguments assume uncountable cofinality, no last point and small initial segments. Reflection points have uncountable cofinality. The ideal need not be proper. Products require infinite height for the width bound.
可达理想和对角编码要求不可数共尾度、无末元和小初段。反射点要求不可数共尾度。理想允许非真。树积的宽度界要求高度无限。

[Existing square and scale results / 既有平方原则与尺度结果](SquareCichon.md) · [Sealing criterion / 封闭反链的判据](../InfinitaryCombinatorics/Principles/Sealing.lean).

## Pruning and club levels · 剪枝与俱乐部层

[Pruning](../InfinitaryCombinatorics/Principles/Pruning.lean) keeps precisely the nodes with extensions at every higher level. If each level has size below cf(X), the surviving tree is pruned. All full branches survive and the chain condition passes to the subtree. For height and cofinality ℵ₁, the corresponding Martin axiom rules out any Suslin tree, including trees with dead ends.

剪枝保留可延长到任意更高层的节点。各层大小低于 cf(X) 时，剪枝后的节点在子树内仍能逐层延长。原来的共尾分支全部保留，链条件传给子树。高度的基数及共尾度均为 ℵ₁ 时，对应的 Martin 公理排除所有 Suslin 树，允许原树含终端节点。

[ClubLevels](../InfinitaryCombinatorics/Principles/ClubLevels.lean) proves unique extension of branches from cofinal levels. At regular uncountable initial ordinal height, every Suslin tree can be pruned and restricted to a club so that each node has two distinct extensions at every higher retained level. [Normalization](../InfinitaryCombinatorics/Principles/Normalization.lean) records the successor-level history of each node. This gives a unique root and separates nodes at limits while preserving splitting, extension and the chain condition.

在共尾层上给出的分支唯一延长到全树。对正则不可数初始序数高度的 Suslin 树，剪枝后可取一个 club，使每个节点在每个保留的更高层都有两个不同延伸。正规化用后继层历史编码节点，得到唯一根和由前驱唯一确定的极限层节点，保留分裂、延长性质与链条件。

## A Suslin tree from diamond · 从钻石原理构造 Suslin 树

[DiamondOn.suslin](../InfinitaryCombinatorics/Principles/DiamondSuslin.lean) takes ◇(S) for any S ⊆ ω₁. It produces a pruned, splitting Suslin tree. [Paths](../InfinitaryCombinatorics/Principles/SuslinPath.lean) extend old nodes along a countable enumeration of earlier levels. [Stages](../InfinitaryCombinatorics/Principles/SuslinStage.lean) split at successors and meet predense guesses at limits. [Recursion](../InfinitaryCombinatorics/Principles/SuslinRecursion.lean) uses only earlier levels to decode nodes. The final construction verifies the local sealing condition and applies the chain condition theorem. Compare [Marks, Set Theory, Theorem 17.9](https://math.berkeley.edu/~marks/notes/set_theory_notes_4.pdf#page=73).

对任意 S ⊆ ω₁，从 ◇(S) 逐层构造一棵可逐层延长且分裂的 Suslin 树。沿可数枚举延长旧节点，后继层加入两个分支，极限层穿过猜中的预稠密集。解码只读取已经完成的层。最后证明局部封闭条件，应用反链判据得到链条件。

`DiamondOn.not_martin` rules out the corresponding instance of `MartinFor`. The [Suslin subproject](../Principles/Suslin/README.md) proves independence for a single tree sentence in YesMetaZFC. Diamond gives a counterexample in L. The MA extension of L satisfies the sentence. [Equivalence](../Principles/Suslin/Equivalence.lean) proves ZFC ⊢ SH(tree) ↔ SH(line) and transfers the models. See `sh_independent` and `line_independent`.

`DiamondOn.not_martin` 排除相应的 `MartinFor` 实例。[Suslin 子项目](../Principles/Suslin/README.md) 在 YesMetaZFC 中证明同一个树版本闭句的独立性。L 中由钻石原理构造反例，L 的 MA 扩张满足该闭句。[Equivalence](../Principles/Suslin/Equivalence.lean) 证明 ZFC ⊢ SH(树) ↔ SH(线)，将两个模型转到线版本。两种表述的独立性分别见 `sh_independent` 和 `line_independent`。

## Club guessing · Club 猜测

For infinite regular κ and λ with κ⁺ < λ, let S be any stationary subset of the points of cofinality κ in λ. [shelah_club_guessing](../InfinitaryCombinatorics/Principles/ClubGuessing.lean) gives a sequence of clubs Cδ in δ of order type κ for δ ∈ S. Every club E in λ contains Cδ for stationarily many δ ∈ S. The proof uses [stationary_drop_guess](../InfinitaryCombinatorics/PCF/ClubGuess.lean), then thins to a cofinal subset of minimum order type and closes it inside δ. The same descent proof still supplies `PCF.large_club_guess` with its original signature.

设 κ、λ 为无限正则基数，κ⁺ < λ，S 为 λ 中共尾度等于 κ 的点组成的任一驻子集。在每个 δ ∈ S 取 δ 内序型为 κ 的 club Cδ。对每个 λ 的 club E，满足 Cδ ⊆ E 的 δ 构成驻集。证明将已有 PCF 下降论证推广到指定驻集，然后取最小序型的共尾子集并在 δ 内闭包。直接后继 λ = κ⁺ 的情形需要另作处理。

[Inamdar & Rinot, A club guessing toolbox I](https://www.cambridge.org/core/journals/bulletin-of-symbolic-logic/article/club-guessing-toolbox-i/CD84F40098D0B3A2BD43560A4067751A).

[CofinalitySplitting](../InfinitaryCombinatorics/Principles/CofinalitySplitting.lean) splits a stationary set in a regular λ into λ disjoint stationary pieces if its cofinalities are bounded by a fixed κ < λ. This step allows λ = κ⁺. With κ regular and κ⁺ < λ, [PartitionedClubGuessing](../InfinitaryCombinatorics/Principles/PartitionedClubGuessing.lean) gives one sequence on S as above. In **each** piece, stationarily many rows lie in every member of any given family of fewer than λ clubs. Distinct rows intersect in fewer than κ points, hence finitely many when κ = ℵ₀.

[共尾度有界时的驻集分拆](../InfinitaryCombinatorics/Principles/CofinalitySplitting.lean)把正则 λ 上共尾度均不超过某个固定 κ < λ 的驻集分成 λ 个两两不交的驻集。这一步允许 λ = κ⁺。当 κ 正则且 κ⁺ < λ 时，[分块猜测](../InfinitaryCombinatorics/Principles/PartitionedClubGuessing.lean)在上面的 S 上给出同一条序列。任给少于 λ 个 club，**每一块**中都有驻集多行同时包含于所有这些 club。两条不同行的交小于 κ，故 κ = ℵ₀ 时交有限。

For rows cofinal below their indices, both failure ideals extend NS and are closed under unions of fewer than λ small sets. [Full guessing](../InfinitaryCombinatorics/Principles/ClubGuessingIdeal.lean) requires Cδ ⊆ E. Its ideal is nonnormal on every positive restriction. [Tail guessing](../InfinitaryCombinatorics/Principles/TailGuessingIdeal.lean) allows a cutoff below δ depending on E and δ. Its ideal is normal. Every tail-positive set contains a tail-positive subset small for full guessing. For the partitioned sequence, the [disjoint positive pieces](../InfinitaryCombinatorics/Filters/DisjointPositive.lean) witness failure of λ-saturation and give quotient cardinality 2^λ for both ideals.

当各行在自己的指标下共尾时，两种失败理想都包含非驻理想，都对少于 λ 个小集的并封闭。[整行猜测](../InfinitaryCombinatorics/Principles/ClubGuessingIdeal.lean)要求 Cδ ⊆ E，其理想在任何正限制上都不正规。[尾段猜测](../InfinitaryCombinatorics/Principles/TailGuessingIdeal.lean)允许按 E、δ 选择小于 δ 的截点，其理想正规。每个尾段正集都包含一个仍为尾段正集、但对整行理想为小的子集。分块序列的[两两不交正集](../InfinitaryCombinatorics/Filters/DisjointPositive.lean)同时见证两个理想都不 λ 饱和，且两个商的基数均为 2^λ。

### Diamond and the immediate successor · 钻石与直接后继

Under ◇(S), [simultaneous columns](../InfinitaryCombinatorics/Principles/DiamondColumns.lean) guess a cell label, a club and a further subset of λ. [DiamondClubGuessing](../InfinitaryCombinatorics/Principles/DiamondClubGuessing.lean) works also at λ = κ⁺. One partition, one club sequence and one sequence of subset guesses suffice. In each cell, stationarily many rows guess any prescribed club in full and get the subset's initial segment right at the same time. On any subdomain of S containing a whole cell, each of the two [failure ideals is μ-saturated exactly when 2^λ < μ](../InfinitaryCombinatorics/Principles/DiamondClubSaturation.lean).

假设 ◇(S)，可用[同时猜测的各列](../InfinitaryCombinatorics/Principles/DiamondColumns.lean)分别记录分块标号、club 和任意给定的 λ 的子集。[联合猜测](../InfinitaryCombinatorics/Principles/DiamondClubGuessing.lean)也适用于 λ = κ⁺。固定分拆、club 序列和子集猜测序列后，任给目标 club 和子集，每一块中都有驻集多行同时猜中整行和相应初段。在 S 中任何包含至少一整块的子域上，两种[失败理想恰在 2^λ < μ 时 μ 饱和](../InfinitaryCombinatorics/Principles/DiamondClubSaturation.lean)。

### 直接后继上的弱 club 猜测 / Weak club guessing at a direct successor

若 κ 不可数正则、τ > κ 正则，S 是 τ 中共尾数为 κ 的驻集，就能**先固定**每个 δ ∈ S 上序型为 κ 的 club 枚举 fδ。对任意目标 club E ⊆ τ，有驻集多个 δ ∈ S 满足 {i < κ | fδ(i+1) ∈ E} 在 κ 中驻定。允许 τ = κ⁺。τ = κ⁺ 时对应 [Soukup–Soukup 定理 2.1](https://arxiv.org/abs/1003.4670)。整行包含的旧定理仍要求 κ⁺ < τ。

Let κ be uncountable regular and τ > κ regular. On any stationary S of points of cofinality κ in τ, fix club enumerations fδ of order type κ. For **every** club E in τ, stationarily many δ in S have a stationary set of i in κ with fδ(i+1) in E. The case τ = κ⁺ recovers Shelah's theorem as presented by Soukup and Soukup. Full-row guessing retains its separate cardinal gap.

1. [ClubEnumeration](../InfinitaryCombinatorics/Principles/ClubEnumeration.lean) → [ClubCuts](../InfinitaryCombinatorics/Principles/ClubCuts.lean) → [ClubGapDescent](../InfinitaryCombinatorics/Principles/ClubGapDescent.lean) → [StationaryGaps](../InfinitaryCombinatorics/Principles/StationaryGaps.lean). Thin and re-enumerate at club indices. A common cut and pressing down rule out indefinite refinement. / 在 club 指标上细化并重新枚举，用共同截点和压低引理排除无限次失败。
2. [ClubGapSelection](../InfinitaryCombinatorics/Principles/ClubGapSelection.lean) + [ClubSuccessors](../InfinitaryCombinatorics/Principles/ClubSuccessors.lean) → [WeakClubGuessing](../InfinitaryCombinatorics/Principles/WeakClubGuessing.lean). Fix one point in each half-open gap, then move the successor entries. / 每个半开区间预先选一点，替换后继项并证明新值域仍然闭且共尾。入口为 `shelah_weak_club_guessing` 和 `weak_club_guessing_succ`。
3. [SuccessorGuessingIdeal](../InfinitaryCombinatorics/Principles/SuccessorGuessingIdeal.lean) → [PartitionedSuccessorGuessing](../InfinitaryCombinatorics/Principles/PartitionedSuccessorGuessing.lean). The failure ideal is normal. A single sequence works on all cells of a stationary partition, with quotient cardinality 2^τ. / 失败理想正规。对一个驻集分割，能令所有块共用同一枚举族。商的势为 2^τ。

`diagonal_hits` 给出长度 τ 的 club 序列版本。在正多行上，每行有同一驻集指标集，使得对每个 i < δ，沿这组指标最终命中第 i 个 club。`separate_full` 在每个正限制中找到一个仍为正的子族，其中各行经过同一个固定点，因而整行猜测失败。

For a sequence of τ clubs, `diagonal_hits` yields a positive set of rows. Each has a stationary set of indices along which it eventually meets every target indexed below δ. In every positive restriction, `separate_full` gives a positive subfamily whose rows share one fixed point, precluding full-row guessing there.

## Coloring successor hits / 给猜中的后继位置着色

[Splitting](../InfinitaryCombinatorics/Principles/Splitting.lean) → [StationaryColors](../InfinitaryCombinatorics/Principles/StationaryColors.lean) → [ColoredSuccessorGuessing](../InfinitaryCombinatorics/Principles/ColoredSuccessorGuessing.lean) → [PartitionedColors](../InfinitaryCombinatorics/Principles/PartitionedColors.lean).

Let κ = ν⁺ for infinite ν, τ > κ regular, and S stationary in the points of cofinality κ of τ. If 0 < |I| ≤ κ and κ^|I| < τ, one coloring works for every club E. On stationarily many rows in S, every color occurs at stationarily many indices j whose successor entry lies in E. Finite palettes work even at τ = κ⁺. / 设 ν 无限，κ = ν⁺，τ > κ 正则，S 是 τ 中共尾数为 κ 的点组成的驻子集。若 0 < |I| ≤ κ 且 κ^|I| < τ，可预先选定适用于所有 club E 的着色。驻集多行上，每种颜色都有驻集多个指标 j 使该行第 j+1 项落在 E 中。非空有限色时无需另加幂界，τ = κ⁺ 时也适用。

For prescribed disjoint stationary cells the coloring is fixed within each cell and may vary between cells. The successful rows in each cell are positive for the guessing ideal on the entire domain. / 若指定两两不交的驻集片，每片内使用统一着色，不同片允许不同着色。每片的成功行集相对于全域的猜测理想仍为正。

## Minimal walks · 最小行走

1. [WalkRows and ClubSequence](../InfinitaryCombinatorics/Principles/WalkRows.lean) use cofinal rows below their indices. Club sequences have closed cofinal limit rows and singleton successor rows. [Ordinal ladders](../InfinitaryCombinatorics/Principles/LadderWalks.lean) reuse `CSequence κ` on `κ.ToType`. 共尾行已足够定义最小步。一般 club 序列在极限层取闭共尾集，后继层取前驱单点集。原有 ω-阶梯通过 `CSequence.toClubSequence` 接入。
2. [MinimalWalk](../InfinitaryCombinatorics/Principles/MinimalWalk.lean) gives the unique decreasing path from z to i for i ≤ z. `walk i z` includes both endpoints and `upper i z` omits i. 两种列表均按下降次序记录。起讫相同时完整路径是单点，上迹为空。反向区间的两个列表均为空。
3. [LowerTrace](../InfinitaryCombinatorics/Principles/LowerTrace.lean) records the supremum of each cut in `fullLower`. The reduced list `lower` keeps strict record highs, following [Moore, §2](https://pi.math.cornell.edu/~justin/Ftp/Lspace.pdf#page=4) on finite nonempty cuts. 空截段取底点，有限非空截段取最大值，一般截段取上确界。对非最小的目标点，下迹包含目标点当且仅当沿途某行在该点聚积。
4. [WalkTraces](../InfinitaryCombinatorics/Principles/WalkTraces.lean) connects the same path to the word and tape used in the special-tree construction. It also gives an example attaining the target at a limit cut. 新旧行走共用同一个最小步。特殊树使用的字长等于上迹长度，记录的截段与上迹逐项对应。

[Consumer examples](../Examples.lean) include colouring pairs by the length of the upper trace. [使用示例](../Examples.lean)包括以上迹长度着色及有限截段下迹的严格上界。

### Countable colors and the first singular barrier / 可数多色与第一个可能的奇异基数障碍

[CountableColors](../InfinitaryCombinatorics/Invariants/CountableColors.lean) → [MeetingColors](../InfinitaryCombinatorics/Principles/MeetingColors.lean) → [CountableSuccessorGuessing](../InfinitaryCombinatorics/Principles/CountableSuccessorGuessing.lean) → [ColorInitialSegment](../InfinitaryCombinatorics/Principles/ColorInitialSegment.lean).

For κ = ν⁺ as above, replace the exponentiation bound by H(ℵ₁,κ) and min(𝔡, non(𝓜)) ≤ κ. For any nonempty countable palette one coloring works at every club, including at τ = κ⁺. A dominating or nonmeagre family colors the meeting tables. The Ulam matrix transfers this to stationary sets of positions. / 沿用上节的 κ = ν⁺，把幂界换成 H(ℵ₁,κ) 和 min(𝔡, non(𝓜)) ≤ κ。对任意非空可数调色板，都能预先选定对所有 club 有效的着色，允许 τ = κ⁺。先用支配族或非贫族给相遇表着色，再用 Ulam 矩阵转成位置上的驻集着色。

[ColoredGuessIdeal](../InfinitaryCombinatorics/Principles/ColoredGuessIdeal.lean) gives a proper normal ideal for the simultaneous hits. For any sequence of clubs and any positive set of rows, positively many of its rows admit a single stationary set of positions for each color. For each earlier club one cutoff works for all colors on that row. / 同时命中的理想是真正规理想。给定一列 club 和任意正行集，正多行上每色可以固定同一组驻集位置，且对每个较早的 club，行内所有颜色共用一个截断指标。

[LocalGuessingObstruction](../InfinitaryCombinatorics/PCF/LocalGuessingObstruction.lean) supplies the meeting hypothesis if SSH holds, or just if ν < ℵ_{ω₁}. It also gives Pr(μ,κ) for ℵ₁ < κ < μ ≤ ℵ_{ω₁} with cf(κ) > ω, allowing singular μ. In [CompleteInitialSegment](../InfinitaryCombinatorics/MAD/CompleteInitialSegment.lean), ℵ₁ < 𝔟 and 𝔰 ≤ ℵ_{ω₁} suffice to extend every countably infinite AD seed to a completely separable MAD family of size 𝔠. / SSH 或 ν < ℵ_{ω₁} 均可给出所需的相遇族。当 ℵ₁ < κ < μ ≤ ℵ_{ω₁} 且 cf(κ) > ω 时，得到 Pr(μ,κ)，允许奇异 μ。应用到普通 MAD，ℵ₁ < 𝔟 且 𝔰 ≤ ℵ_{ω₁} 就足以将每个可数无限 AD 种子扩张为大小为 𝔠 的完全可分 MAD。

### Simultaneous partitions for fixed colors / 固定着色下的同时划分

[IdealRowSplitting](../InfinitaryCombinatorics/Principles/IdealRowSplitting.lean) → [FixedColorSplitting](../InfinitaryCombinatorics/Principles/FixedColorSplitting.lean) → [FixedColorApplications](../InfinitaryCombinatorics/Principles/FixedColorApplications.lean). [SimultaneousSplitting](../InfinitaryCombinatorics/Principles/SimultaneousSplitting.lean) → [SimultaneousColors](../InfinitaryCombinatorics/Principles/SimultaneousColors.lean).

On regular τ, let a normal ideal contain all bounded sets, and give each point of a positive domain a short cofinal row. One column already has τ positive fibers. For monotone rows and up to τ such requests, one map on τ with label(b) ≤ b labels every sufficiently late column of each request with all τ values on positive sets. The ideals can differ. The cutoff can be common for fewer requests than the cofinality of the row length. / 在正则 τ 上，设正规理想包含有界集，正域中每一点都带有短共尾行。某一列已有 τ 个正纤维。对单调行和至多 τ 项这类要求，可统一取满足 label(b) ≤ b 的标号函数，使每项要求的每个充分靠后的列都在正集上取遍 τ 个标号。理想可以不同。若要求数小于行长的共尾数，起点也可统一。

For the colored guessing ideal the row enumerations and the coloring of positions stay fixed on all cells, even on overlapping positive domains. For countably many colors the diagonal conclusion keeps the earlier cardinal hypotheses and holds positively in every cell. The [representative lemma](../InfinitaryCombinatorics/Foundations/Representatives.lean) is also used for saturation and base trees. / 对着色猜测理想，所有片上都沿用原行枚举和位置着色，也允许多个正域重叠。可数多色的对角结论保留原有基数假设，且在每片中都得到正的成功集。不同代表元引理同时供饱和性和基树使用。

### Colorings without a local meeting hypothesis / 免局部命中假设的着色

[InfiniteImagePalette](../InfinitaryCombinatorics/Principles/InfiniteImagePalette.lean) → [SmallStationaryPalettes](../InfinitaryCombinatorics/Principles/SmallStationaryPalettes.lean) → [PaletteSuccessors](../InfinitaryCombinatorics/Principles/PaletteSuccessors.lean) → [IndependentSuccessors](../InfinitaryCombinatorics/Principles/IndependentSuccessors.lean)

Let ν be infinite, κ = ν⁺ and τ > κ regular. Start with a stationary subset of the points of cofinality κ in τ. For any nonempty countable palette it suffices that min(𝔡, non(𝓜)) < τ. For a regular infinite palette size λ ≤ κ one may instead assume 2^λ < τ. The construction first chooses the rows, then a common coloring independent of the target club. On stationarily many successful rows every color occurs stationarily often at positions whose successors hit the club. The associated guessing ideal is normal. This removes the local meeting premise in the earlier countable-color application. / 设 ν 无限，κ = ν⁺，τ > κ 正则。从 τ 内共尾数 κ 的点组成的任意驻集出发。对非空可数调色板，只需 min(𝔡, non(𝓜)) < τ。对无限正则色数 λ ≤ κ，另一个充分条件是 2^λ < τ。先固定行，再固定与目标 club 无关的公共着色。对驻集多条成功行，每种颜色都在后继命中目标 club 的位置中出现驻集多次。对应猜测理想正规。先前可数着色应用的局部命中前提在这里可以去掉。

Under the countable bound one can choose 𝔠 distinct ℕ-valued colorings simultaneously. On the same successful rows every finite prescription has stationarily many witnesses. In the diagonal test one cutoff for each earlier club suffices for all the finite prescriptions. This conclusion concerns finite patterns only. / 在可数色的基数界下，可一次选择 𝔠 个不同的自然数值着色。在同一批成功行上，所有有限配色要求都各有驻集多个见证。对角检验中，每个较早的 club 的一个截点适用于全部有限要求。这里只断言有限模式。

### One sequence for overlapping domains / 重叠驻集共用的猜测列

[FirstCrossing](../InfinitaryCombinatorics/Principles/FirstCrossing.lean) → [StationaryRefinement](../InfinitaryCombinatorics/Principles/StationaryRefinement.lean) → [OverlappingSuccessors](../InfinitaryCombinatorics/Principles/OverlappingSuccessors.lean) → [CrossingColors](../InfinitaryCombinatorics/Principles/CrossingColors.lean) → [OverlappingPalettes](../InfinitaryCombinatorics/Principles/OverlappingPalettes.lean) → [FirstCrossingPalette](../InfinitaryCombinatorics/Principles/FirstCrossingPalette.lean) → [SharedSuccessorColors](../InfinitaryCombinatorics/Principles/SharedSuccessorColors.lean) → [MovingCrossing](../InfinitaryCombinatorics/Principles/MovingCrossing.lean) → [PrescribedCrossings](../InfinitaryCombinatorics/Principles/PrescribedCrossings.lean) → [MarkedSuccessors](../InfinitaryCombinatorics/Principles/MarkedSuccessors.lean)

Let κ < τ be uncountable regular cardinals. On fewer than τ prescribed stationary domains of cofinality κ, one sequence guesses on all the domains, even if they overlap. First crossings of one threshold distinguish τ pairwise disjoint positive cells per domain. The cells are disjoint across domains as well. The diagonal club tests keep the original sequence. / 设 κ < τ 都是不可数正则基数。给定少于 τ 个共尾为 κ 的驻集域，即使有重叠，也有一列同时在所有域上猜测。行首次越过同一阈值的点区分每个域的 τ 个正片，不同域的片也两两不交。对角 club 检验沿用同一列。

At κ = ν⁺ each domain may use its own fixed coloring from the finite, countable or regular palettes above under their respective hypotheses. A single coloring works for all A-indexed domains when |A| < κ, 0 < |I| ≤ κ and κ^|A × I| < τ. This includes finite A and finite nonempty I at τ = κ⁺. / 在 κ = ν⁺ 时，各域可按前述相应假设使用各自固定的有限、可数或正则色板。若域集 A 及颜色集 I 满足 |A| < κ、0 < |I| ≤ κ 及 κ^|A × I| < τ，所有域还可共用一个着色。包括 τ = κ⁺ 且域集与非空颜色集都有限的情形。

Changing at most one position per row preserves both guessing ideals. Fix the new sequence and a single threshold a. For each domain and each b > a, a disjoint guessing cell has b as a nonaccumulation point in every row, with no points in [a,b). Alternatively, after fixing the sequence one can request different clubs and regular cofinalities below τ for the distinct marks. / 每行最多改一处保持两个猜测理想。固定新列及统一阈值 a 后，每个域内每个 b > a 都有各自不交的猜测片，片中每行以 b 为非积点，在 [a,b) 内留空。也可在列固定后逐片指定不同的 club 和低于 τ 的正则共尾数，选取互异的标记点。
