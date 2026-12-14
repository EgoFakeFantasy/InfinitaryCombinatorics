# MAD 族的构造与应用 · MAD constructions and applications

[中文](#中文) | [English](#english)

## 中文

导入 `InfinitaryCombinatorics`，打开 `InfinitaryCombinatorics.MADTheory`。例子见 [Examples](../Examples.lean)。这里 MAD 要求族本身无限。正集指不属于生成理想 I(A) 的集合。完全可分要求正集包含一个完整成员。

| 假设 | 结论 | 入口 |
|---|---|---|
| 𝔰 ≤ 𝔞 | 给定可数无限 AD 族，可以扩张为完全可分 MAD。特别地，𝔰 = ℵ₁ 足够。 | [completely_separable_extension_of_s_le_a](../InfinitaryCombinatorics/MAD/CompleteSeparation.lean) |
| 𝔞 = 𝔠 | 可指定任意大小小于 𝔠 的无限 AD 族。 | [completely_separable_extension](../InfinitaryCombinatorics/MAD/Tight.lean) |
| 𝔟 = 𝔠 | 同样可指定初始族。扩张同时完全可分且 tight。对每列正集可取一个成员，它包含于这些正集的并且与每项有无穷交。 | [tight_separable_extension](../InfinitaryCombinatorics/MAD/Tight.lean) |
| 完全可分 | 每个正集包含恰好 𝔠 个完整成员，因而全族大小也是 𝔠。 | [CompletelySeparable.many](../InfinitaryCombinatorics/MAD/Abundance.lean) |

### 可复用步骤

1. [Bookkeeping](../InfinitaryCombinatorics/MAD/Bookkeeping.lean) 在 𝔠 的初始序数上枚举任务，保留两两关系和向上持久的结论。控制每一步的既有族大小无需 𝔠 正则。
2. [Escape](../InfinitaryCombinatorics/MAD/Escape.lean) 在无穷交迹少于 𝔞 时抽取正交子集。[Tight](../InfinitaryCombinatorics/MAD/Tight.lean) 在 𝔟 以下用一个共同上界同时对角化。
3. [块分裂](../InfinitaryCombinatorics/MAD/BlockSplitting.lean) 与 [正分裂](../InfinitaryCombinatorics/MAD/PositiveSplitting.lean) 给出长度 𝔰 的统一分裂序列。[新分支](../InfinitaryCombinatorics/MAD/SplitBranch.lean) 使用每个旧成员至多排除一条分支的事实。[正对角集](../InfinitaryCombinatorics/MAD/PositiveDiagonal.lean)、[指标上界](../InfinitaryCombinatorics/MAD/SplitCofinality.lean) 和 [早期迹计数](../InfinitaryCombinatorics/MAD/EarlyTraces.lean) 使 [node_escape](../InfinitaryCombinatorics/MAD/NodeEscape.lean) 得到新的正交成员和未用节点。最后一步用到 𝔰 ≤ 𝔞，未覆盖 𝔞 < 𝔰 < ℵω。

### 单次 Miller 与 Cohen 不可毁灭性

[Brendle–Yatabe (2005)，定义 2.1.3、引理 2.2.3](https://www.matmor.unam.mx/~michael/preprints_files/brendle_yatabe.pdf#page=6)；
[Chodounský–Guzmán (2021)，命题 21](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=9) 的 Cohen 推论。
`Forcing.MadMiller` 在非空超完美树的 Boolean 完成中工作。有限串以最新项在左存储，序是子树包含。
`reading` 从原条件下的无穷名字选出分裂骨架，每个地址附加强条件和不小于深度的命中点。
`child_dense` 与 `Reading.sparse` 用真子树排除标记子骨架，允许命中早于下次分裂。
`destruction_transfer` 将非零部分上的 Miller 破坏转成单个 Cohen 实数在顶元的破坏，有限界可依赖成员及条件。
`of_cohen`、`preserves_tight` 给出 Cohen 不可毁或 tight 的 MAD 经受单次 Miller。
这里没有断言所有无界实力迫的等价判据、任意迭代保持或完整的单射读名定理。

### Miller 迹理想与 𝔡 界

[Brendle–Yatabe (2005)，定义 2.1.3(2)、引理 3.1.2、推论 3.1.3](https://www.matmor.unam.mx/~michael/preprints_files/brendle_yatabe.pdf#page=17)；
[Chodounský–Guzmán (2021)，定义 5、命题 21 和 32(2)](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=11)。
`Forcing.MadMiller.trace` 以无穷多个初段落入给定集的分支族为准，证明最终有界等价于可数个逐点有界盒覆盖。
`marked_of_positive` 一次删除全部有界锥，再从无界锥交替取标记与无穷分裂；结合读名得 Miller 破坏 ⇒ I ≤K tr(Kσ)。
`dominating_le_of_reduction` 对任意约化证明 MAD 族大小至少 𝔡，单独处理沿枝标签有界的情形。
因此 `of_lt_d` 在任意 Boolean 部分排除大小小于 𝔡 的 MAD 被单次 Miller 破坏。此界不要求 tight。

### Miller 破坏的三个判据

[Brendle–Yatabe (2005)，定理 2.4.6(i)、(v)、(vi)](https://www.matmor.unam.mx/~michael/preprints_files/brendle_yatabe.pdf#page=15)；
[Chodounský–Guzmán (2021)，命题 21](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=9)。
对 ℕ 上的可容许理想，`Forcing.MadMiller` 证明以下三者等价：
单次 Miller 在某个非零部分破坏理想；理想 ≤K tr(Kσ)；每个加入无界实数的非平凡完备 Boolean 代数均在顶元破坏它。
`digit_unbounded` 证明实际树偏序有这样的无界名。
反向 `from_unbounded` 还保留同一局部条件，收集该名所有初段的标签。
`trace_avoidance` 若失败，沿递降非零条件逐次决定一个坐标、一个超过固定界的晚坐标和一个高分初段，
得到违背地模最终界的地模路径。没有假设递降列有非零下界。
`mad_iff_trace` 在原生成理想上给出单次 Miller 不可毁的充要条件。范围是本库 `Type` 中的集合大小 Boolean 代数与名字，并非任意类力迫。

### 函数、谱与拓扑

- [van Douwen 族](../InfinitaryCombinatorics/MAD/VanDouwen.lean) 在无额外基数假设下构造大小为 𝔠 的两两最终不同函数族。用未使用的函数作为储备，每步处理一个无穷定义域上的部分函数。[Graphs](../InfinitaryCombinatorics/MAD/Graphs.lean) 给出真正的子类型定义域表述，并证明加入竖列后函数图像构成 MAD 当且仅当原族满足 van Douwen 条件。
- [谱](../InfinitaryCombinatorics/MAD/Spectrum.lean) 的最小元为 𝔞，最大元为 𝔠。把 MAD 族 A 的各成员细分成谱中大小 κₐ 的 MAD 族，得到大小 max(|A|, supₐ κₐ)。由此谱对可数上确界封闭。
- [Ψ 空间](../InfinitaryCombinatorics/MAD/Psi.lean) 中自然数子集的闭包紧当且仅当它属于 I(A)。tight 等价于对每列闭包非紧的自然数子集，存在同一个紧集与每项有无穷交。[经典应用](../Formalizations/Classics/Psi.lean) 用非空开集列的聚点判据表述伪紧性。

## English

Import `InfinitaryCombinatorics` and open `InfinitaryCombinatorics.MADTheory`. See [Examples](../Examples.lean). MAD families are infinite here. A positive set lies outside the generated ideal I(A). Complete separability requires literal containment of a member.

| Hypothesis | Result | Entry point |
|---|---|---|
| 𝔰 ≤ 𝔞 | Any countably infinite AD family extends to a completely separable MAD family. In particular 𝔰 = ℵ₁ suffices. | [completely_separable_extension_of_s_le_a](../InfinitaryCombinatorics/MAD/CompleteSeparation.lean) |
| 𝔞 = 𝔠 | Any infinite AD family of size below 𝔠 may be prescribed. | [completely_separable_extension](../InfinitaryCombinatorics/MAD/Tight.lean) |
| 𝔟 = 𝔠 | For the same range of seeds the extension is also tight. One member lies inside the union of any sequence of positive sets and meets each term infinitely. | [tight_separable_extension](../InfinitaryCombinatorics/MAD/Tight.lean) |
| Complete separability | Each positive set contains exactly 𝔠 members. The family has size 𝔠. | [CompletelySeparable.many](../InfinitaryCombinatorics/MAD/Abundance.lean) |

### Reusable steps

[Bookkeeping](../InfinitaryCombinatorics/MAD/Bookkeeping.lean) schedules persistent requirements on the initial ordinal of 𝔠 and preserves pairwise constraints even for singular 𝔠. [Escape](../InfinitaryCombinatorics/MAD/Escape.lean) extracts an orthogonal subset from a positive set with fewer than 𝔞 infinite traces. Below 𝔟 one common bound supports simultaneous diagonalization.

For 𝔰 ≤ 𝔞, use a sequence of 𝔰 positive splitters. Each old member rules out at most one branch. Along a fresh branch, take a positive diagonal and bound the countably many indices below 𝔰. Counting earlier traces leaves fewer than 𝔰, hence fewer than 𝔞. [NodeEscape](../InfinitaryCombinatorics/MAD/NodeEscape.lean) produces an orthogonal member with a fresh label. The argument leaves 𝔞 < 𝔰 < ℵω untreated.

### One Miller real and Cohen indestructibility

[Brendle–Yatabe (2005), Def. 2.1.3 and Lemma 2.2.3](https://www.matmor.unam.mx/~michael/preprints_files/brendle_yatabe.pdf#page=6);
the Cohen consequence of [Chodounský–Guzmán (2021), Prop. 21](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=9).
`Forcing.MadMiller` uses the Boolean completion of nonempty rational perfect trees ordered by inclusion.
Lists store the newest entry first. From a locally infinite name, `reading` extracts a splitting skeleton,
with stronger conditions deciding points at least as large as their depths.
`child_dense` and `Reading.sparse` rule out a marked subskeleton by an actual subtree; a hit may precede the next split.
`destruction_transfer` converts destruction below a nonzero Miller value into destruction at the top for one Cohen real;
cutoffs need not be uniform in either the member or the condition. Thus `of_cohen` and `preserves_tight` preserve
Cohen-indestructible and tight MAD families under one Miller forcing.
This is not an equivalence for arbitrary unbounded-real forcings, an iteration result or full injective name reading.

### Miller trace and the 𝔡 bound

[Brendle–Yatabe (2005), Def. 2.1.3(2), Lemma 3.1.2 and Cor. 3.1.3](https://www.matmor.unam.mx/~michael/preprints_files/brendle_yatabe.pdf#page=17);
[Chodounský–Guzmán (2021), Def. 5, Props. 21 and 32(2)](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=11).
`Forcing.MadMiller.trace` uses branches hitting infinitely many initial segments. Eventual boundedness is proved
equivalent to a countable cover by pointwise bounded boxes. `marked_of_positive` discards all bounded cones
at once, then alternates marks and infinite splitting in the remaining cones. Reading names gives Miller destruction
⇒ I ≤K tr(Kσ). `dominating_le_of_reduction` works for any reduction, treating bounded ranges of labels separately.
Consequently `of_lt_d` rules out destruction of MAD families smaller than 𝔡 on any nonzero Boolean part
of one Miller forcing; no tightness assumption is needed.

### Three tests for Miller destruction

[Brendle–Yatabe (2005), Theorem 2.4.6(i), (v), (vi)](https://www.matmor.unam.mx/~michael/preprints_files/brendle_yatabe.pdf#page=15);
[Chodounský–Guzmán (2021), Proposition 21](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=9).
For an admissible ideal on ℕ, `Forcing.MadMiller` identifies three conditions: destruction on a nonzero Miller part,
Katětov reducibility to tr(Kσ), and destruction at the top of every nontrivial complete Boolean algebra adding
an unbounded real. `digit_unbounded` supplies that name in the actual tree order.
Conversely `from_unbounded` retains the same local condition, reporting the labels of all prefixes of the name.
Failure of `trace_avoidance` would decide, along decreasing nonzero conditions, successive digits, late overshoots
and high-scoring prefixes, producing a ground path violating its ground eventual bound. No nonzero lower bound of
this chain is assumed. `mad_iff_trace` gives the biconditional for the original generated ideal. The interface uses
set-sized Boolean algebras and names in the project's `Type`, not class forcing.

### Functions, spectrum and topology

- [VanDouwen](../InfinitaryCombinatorics/MAD/VanDouwen.lean) spends one reserve function per task to construct a continuum-sized eventually different family meeting every infinite partial function infinitely often, without cardinal hypotheses. [Graphs](../InfinitaryCombinatorics/MAD/Graphs.lean) gives the subtype-domain version and the characterization by maximality of the graphs together with all vertical columns.
- [Spectrum](../InfinitaryCombinatorics/MAD/Spectrum.lean) proves minimum 𝔞, maximum 𝔠 and closure under countable suprema. Refining each member a of a MAD family A by a MAD family of size κₐ realizes max(|A|, supₐ κₐ).
- In [Ψ(A)](../InfinitaryCombinatorics/MAD/Psi.lean), a set of natural numbers has compact closure exactly when it belongs to I(A). Tightness means a single compact set meets every term of any sequence of such sets with noncompact closures infinitely often. The [classical application](../Formalizations/Classics/Psi.lean) uses the open-family criterion for pseudocompactness.

## 参考文献 · References

- [Mildenberger, Raghavan & Steprāns](https://arxiv.org/abs/1204.1810) · 𝔰 ≤ 𝔞.
- [Shelah](https://arxiv.org/abs/0904.0816) · The stronger small-splitting-number problem.
- [Raghavan](https://arxiv.org/abs/0711.4400) · Van Douwen families.
- [Topology by Example](TopologyByExample.md) · Ψ topology and the MAD ideal.
