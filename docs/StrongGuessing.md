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
