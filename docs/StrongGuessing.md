# 构造宇宙中的猜测原则 · Guessing principles in L

```lean
import InfinitaryCombinatorics.StrongGuessing
open InfinitaryCombinatorics InfinitaryCombinatorics.Constructible.Universe

#check Jensen.Diamond.statement_in_L_derives
#check Jensen.DiamondPlus.statement_in_L_derives
#check Jensen.DiamondPlus.starStatement_in_L_derives
#check diamond_in_L
#check diamondPlus_in_L
#check diamondStar_in_L
#check Jensen.StrongGuessing.localStatement_derives
#check Jensen.StrongGuessing.statement_derives
#check Jensen.StrongGuessing.statement_in_L_derives
#check ostaszewski_in_L
#check ostaszewski_from_ZFC
#check ostaszewski_from_ZFL
```

## 结论 · Statements

* 对每个在 $L$ 中不可数且正则的序数 $κ$，以及每个在 $L$ 中驻的 $S ⊆ κ$，有 $◇(S)$。一个猜测序列在每个属于 $L$ 的 club 内，都能在 $S$ 的某点猜中指定的 $L$ 中目标。
* 对每个在 $L$ 中无限的基数 $μ$，令 $κ=(μ^+)^L$。在 $κ$ 上有 $◇^+$，因而也有 $◇^*$。每行 $A_i$ 是 $i$ 的子集所成的族，有属于 $L$ 的单射 $A_i ↪ i$。对每个目标 $x$，存在一个 club $C$，使得每个 $i ∈ C$ 都同时满足 $x ∩ i ∈ A_i$ 和 $C ∩ i ∈ A_i$。$◇^*$ 只保留第一项。前驱 $μ$ 可以是 $ω$ 或奇异基数。
* 模型内的序数、集合和图均在同一个模型中量化。外部序数上的 `StationaryInL` 只检验可构造 club，且要求驻集本身可构造。`DiamondInL`、`DiamondPlusInL` 和 `DiamondStarInL` 要求整个序列图可构造。没有假设 $L$ 算出的后继在外部仍是后继。

For each ordinal regular and uncountable in $L$, Jensen's diamond holds
on every stationary set there. At the successor in $L$ of any infinite
cardinal, including $ω$ and singular cardinals, one graph of small
families witnesses diamond plus. Each row embeds into its own index.
For each target, one club witnesses the guesses of both the target
section and the club section at every point of that club. Diamond star
retains the target requirement. All targets, clubs, graphs and width
witnesses are evaluated in the same model. An ordinal serving as a
successor in $L$ need not still be a cardinal outside it.

## 证明路径 · Proof paths

| 阶段 · Stage | 文件 · Modules | 核心步骤 · Argument |
| --- | --- | --- |
| 驻集钻石 · Stationary diamond | [Statement](../Jensen/DiamondStatement.lean) → [Recursion](../Jensen/DiamondRecursion.lean) | 内部递归选择首个漏猜对。The recursion chooses the least missed target and club pair. |
| 凝聚 · Condensation | [Collapse](../Jensen/DiamondCollapse.lean) → [Stationary](../Jensen/DiamondStationary.lean) → [Existence](../Jensen/DiamondExistence.lean) | 取落在驻集中的闭包点，凝聚保留最小性。At a closure point in the stationary set, the collapse preserves leastness. |
| 后继的界 · Successor bounds | [Bound](../Jensen/DiamondPlusBound.lean) → [Count](../Jensen/DiamondPlusCount.lean) → [Profiles](../Jensen/DiamondPlusProfiles.lean) | 过高的凝聚会反射出 $κ ↪ μ$。固定层与有限参数至多确定一个 club 截面。Excess height would reflect an injection of the successor into its predecessor. A level and a finite parameter determine at most one club section. |
| 同时猜测 · Joint guesses | [Capture](../Jensen/DiamondPlusCapture.lean) → [Existence](../Jensen/DiamondPlusExistence.lean) | 完整日程的输运给出 club 截面。Transport of the full schedule recovers the club section. |
| 原生读回 · Native reading | [DiamondInL](../InfinitaryCombinatorics/Constructible/DiamondInL.lean) · [DiamondPlusInL](../InfinitaryCombinatorics/StrongGuessing/DiamondPlusInL.lean) · [NativeDiamond](../InfinitaryCombinatorics/StrongGuessing/NativeDiamond.lean) · [NativeDiamondPlus](../InfinitaryCombinatorics/StrongGuessing/NativeDiamondPlus.lean) | 保留同一图，双向比较集合、单射和 club。Compare sets, injections and clubs in both directions while preserving the same graph. |

## 证明层次 · Proof levels

Each sentence has a derivation in `ZFL` and a derivation of its
relativization in `ZF`. The `*_statement_in_L_iff` lemmas identify
the relativizations with the native predicates over constructible
data. The `*_statement_iff` lemmas identify the unrelativized sentences
in the full graph universe with `DiamondOn`, `DiamondPlusOn` and
`DiamondStarOn`. The `*_of_V_eq_L` corollaries require the explicit
constructibility hypothesis for that universe.

每条闭句在 `ZFL` 中有推导，其对 $L$ 的相对化在 `ZF` 中有推导。
原生结论经可靠性和对应等价式读出。
`square_with_diamondPlus_at_cardinal` 在同一个内部后继上给出平方与增强钻石的分别见证。
它没有断言平方序列本身带猜测。

## 同一条平方序列 · A single guessing square

For every uncountable $κ$, `StrongGuessing.ostaszewski_of_square`
combines $2^κ = κ^+$ and Jensen square at $κ$. Its conclusion uses
one coherent sequence. For every family $\langle A_i:i<κ\rangle$
of cofinal subsets of $κ^+$, every club $D$ and every nonzero limit
$δ<κ$, stationarily many rows have order type $δ$. On every such
row, the point at rank $i+1$ belongs to $A_i$ and the gap from rank
$i$ to $i+1$ meets $D$. The full witness set is nonreflecting.
See [Rinot, Definition 1.3](https://arxiv.org/abs/1105.2944) and
the [published version](https://papers.assafrinot.com/rinot11.pdf).

对任意不可数 $κ$，只需该处的基数等式和 Jensen 平方。正则、奇异前驱分别给出
在截面上不变的分组。每组选一个 club 使小行猜中整条目标 club。
同时编码反例，再在单行少于 $κ$ 个候选中找到没有进一步删除的一步。
删取与移动孤立点都保持相干，按秩截取得到所要求的序型。
`ostaszewski_of_V_eq_L` 用同一个小图宇宙中的 $V=L$，
由后继上的钻石取得幂集界，再与 Jensen 平方相接。

| 依赖顺序 · Reading order | 入口 · Modules |
| --- | --- |
| 目标与截面 · Statement and traces | [Subrows](../InfinitaryCombinatorics/StrongGuessing/Subrows.lean) → [Positions](../InfinitaryCombinatorics/StrongGuessing/Positions.lean) → [Ostaszewski](../InfinitaryCombinatorics/StrongGuessing/Ostaszewski.lean) |
| 保持相干 · Preserving coherence | [GapMap](../InfinitaryCombinatorics/StrongGuessing/GapMap.lean) → [Trials](../InfinitaryCombinatorics/StrongGuessing/Trials.lean) → [Assembly](../InfinitaryCombinatorics/StrongGuessing/Assembly.lean) |
| 同时排除反例 · Simultaneous counterexamples | [Exclusions](../InfinitaryCombinatorics/StrongGuessing/Exclusions.lean) → [Capacity](../InfinitaryCombinatorics/StrongGuessing/Capacity.lean), [Codebook](../InfinitaryCombinatorics/StrongGuessing/Codebook.lean) → [DiagonalTrial](../InfinitaryCombinatorics/StrongGuessing/DiagonalTrial.lean) |
| 前驱分情形 · Partition by predecessor | [Reservoir](../InfinitaryCombinatorics/StrongGuessing/Reservoir.lean), [RankCuts](../InfinitaryCombinatorics/StrongGuessing/RankCuts.lean) → [RegularSplit](../InfinitaryCombinatorics/StrongGuessing/RegularSplit.lean), [SingularSplit](../InfinitaryCombinatorics/StrongGuessing/SingularSplit.lean) |
| 主结论 · Main results | [SquareTheorem](../InfinitaryCombinatorics/StrongGuessing/SquareTheorem.lean) → [NativeOstaszewski](../InfinitaryCombinatorics/StrongGuessing/NativeOstaszewski.lean) |
| 供树构造使用的插入 · Insertion for tree construction | [Insertion](../InfinitaryCombinatorics/StrongGuessing/Insertion.lean) → [InsertionTraces](../InfinitaryCombinatorics/StrongGuessing/InsertionTraces.lean) |

The insertion lemmas classify new accumulation points and bound the
number of traces by $κ$. They do not by themselves assert a Souslin tree.
插入引理给出新聚点的截面分类和宽度界，齐性树仍需另行构造。

## 对象层的平方带猜测 · Object proof of the guessing square

| 理论 · Theory | 原核结论 · Kernel theorem | 宿主层双向读回 · Exact native reading |
| --- | --- | --- |
| ZFC | `Jensen.StrongGuessing.localStatement_derives` | `ostaszewski_localStatement_iff` |
| ZF + V=L | `Jensen.StrongGuessing.statement_derives` | `ostaszewski_statement_iff` |
| ZF | `Jensen.StrongGuessing.statement_in_L_derives` | `ostaszewski_statement_in_L_iff` |

对象闭句的目标是存在命中行。它对每个给定的不可数 $κ$ 先选定一张平方图，
再量化整族无界目标、club 和非零极限序型。前驱允许奇异。
在任意 ZFC 模型内，$2^κ=κ^+$ 只用于将三个指标的答案表编码成一个字。
平稳命中和不反射是上文原生版本的加强结论。

The object sentence asks for a witnessing row. It chooses **one**
square graph before quantifying over target families, clubs and
nonzero limit lengths. The proof in arbitrary ZFC models uses the
power-set equation to encode arrays of answers with three indices.
The native version above also gives stationary, nonreflecting
sets of witnesses.

| 对象证明的依赖顺序 · Object proof | 关键步骤 · Main step |
| --- | --- |
| [Statement](../Jensen/StrongGuessStatement.lean) → [Witness](../Jensen/StrongGuessWitness.lean) → [Rows](../Jensen/StrongGuessRows.lean) | 秩、逐项命中和按序型截取。Read ranks, test consecutive points and cut to the exact length. |
| [Trim](../Jensen/StrongGuessTrim.lean) → [Shift](../Jensen/StrongGuessShift.lean) → [Assemble](../Jensen/StrongGuessAssemble.lean) | 相干地删取与移动，逐片选取策略。Choose a trial per piece and preserve traces while trimming and moving isolated points. |
| [Exclusions](../Jensen/StrongGuessExclusions.lean) → [Reservoir](../Jensen/StrongGuessReservoir.lean) → [Split](../Jensen/StrongGuessSplit.lean) | 内部递归产生逐步排除，取交升级为包含。Internal recursion upgrades cofinal intersections to inclusion. |
| [Regular](../Jensen/StrongGuessRegular.lean) · [Stamp](../Jensen/StrongGuessStamp.lean) → [Singular](../Jensen/StrongGuessSingular.lean) | 正则情形标记固定秩，奇异情形用首个缺失的标记秩。Use a fixed rank in the regular case and the first missing marked rank in the singular case. |
| [Book](../Jensen/StrongGuessBook.lean) → [Runs](../Jensen/StrongGuessRuns.lean) → [Capture](../Jensen/StrongGuessCapture.lean) → [Local](../Jensen/StrongGuessLocal.lean) | 同时回答所有反例，排除最后一步失败。An array answers all scheduled tests. One stage removes no remaining key on the chosen row. |
| [Existence](../Jensen/StrongGuessExistence.lean) → [ReadSentences](../InfinitaryCombinatorics/StrongGuessing/ReadSentences.lean) → [OstaszewskiInL](../InfinitaryCombinatorics/StrongGuessing/OstaszewskiInL.lean) | 由完备性取得推导，再经可靠性和等价式读回。Recover derivations by completeness and read them through soundness and the equivalences. |

`ostaszewski_in_L` 取任意序数 $α,θ$，分别要求 $L$ 中的不可数基数及其
$L$ 中后继。序列图、目标关系和 club 都以完整的可构造集合表示。
`ostaszewski_at_cardinal` 从外部不可数基数 $κ$ 出发，得到某个
$θ\le (κ^+)^V$ 满足 $θ=(κ^+)^L$。`ostaszewski_from_ZFC` 和
`ostaszewski_from_ZFL` 在整个小图宇宙中直接消费对象推导。

In the relativized result the two ordinal parameters are an
uncountable cardinal and its successor **as computed in L**. The
whole target relation must belong to L, as must the club and the
square graph. The full-universe readings separately use the local
hypotheses or the assumption that the full graph universe satisfies
V=L.
