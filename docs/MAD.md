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

### 单次 Sacks 力迫与紧 MAD 族

`MAD.SacksCells` 和 `MAD.SacksTight` 复用 `Forcing.SacksFusion` 中的完善集偏序和布尔完备化。下列名称在 `Forcing.Sacks` 中。

- `cell_reading` 从每位有限决定覆盖得到相对基本柱上的读名：若某一位在柱中可能为真，则可缩成使此位为真的非空子柱。并未假设 Sacks 偏序有可数稠密子集。
- `Cell.realize` 始终在相对基本柱中再次融合。极限闭集含 Cantor 空间的单射像，故含非空完善集。不能仅由相对开稠就断定原条件强迫结论。
- `hits_below` 对可数列正集名取同一个旧理想成员，使某个非零加强强迫逐行无限相交。`hits_value` 对整个条件成立，但旧见证置于布尔上确界之内。`no_orthogonal` 排除正交破坏。
- `preserves_tight`、`mad_below`、`preserves_mad` 用生成理想处理有限并与有限误差。`mad_of_tight` 和 `mad` 分别从大小至多 ℵ₁ 的紧 MAD 和 CH 得到 `MADValue Algebra ℵ₁` 的上下界。

文献对应：[Brendle–Guzmán–Hrušák–Raghavan，命题 30(3)](https://arxiv.org/pdf/2206.14936#page=11) 的 Shelah–Steprāns 理想对单次 Sacks 力迫不可毁灭这一支，只需把单点有限集族的可数同时命中结论交给 `no_orthogonal`。本模块直接以理想紧性为前提，不另设 SS 定义，不含一般 fin×fin-like、初等子模型强保持或迭代结论。

### 单次 Sacks 与连续统界

[Brendle–Yatabe (2005)，定理 2.4.5(i)、(v)](https://www.matmor.unam.mx/~michael/preprints_files/brendle_yatabe.pdf#page=14) 的破坏到迹约化方向，
以及 [Chodounský–Guzmán (2021)，命题 32(1)](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=11)。
`Forcing.Sacks.trace_reduction` 从任意非零 Boolean 部分的破坏名出发，
目标迹小指无穷次访问的分支至多可数，而非闭包的分支至多可数。
由相对柱集读出、融合与 Borel 不可数集的完美子集，得到连续标号所需的读出域。
Boolean 覆盖不必是逐点覆盖；每一层漏掉的点单独证为至多可数。
`continuum_le_of_reduction` 把全部分支按旧成员用可数集覆盖，另计有界标号的例外。
`of_lt_continuum` 因此排除在任何非零部分破坏大小小于 𝔠 的 MAD，不假设 𝔠 正则或家族 tight。

### 加入新实数的判据

[Brendle–Yatabe (2005)，定理 2.4.5(i)、(v)、(vi)](https://www.matmor.unam.mx/~michael/preprints_files/brendle_yatabe.pdf#page=14)；
[Chodounský–Guzmán (2021)，命题 20](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=9)。
`Forcing.Sacks` 对 ℕ 上的可容许理想证明：单次 Sacks 在某个非零部分可毁、可约化到二叉树可数迹、
以及每个加入新二进实数的非平凡完备 Boolean 代数都在顶元破坏它，三者等价。
`from_new_real` 保留加入实数的同一局部条件。对例外分支逐条要求不同，
由有限相容的决定构造一个地模分支，不取可数非零下界。
`of_cohen` 在单次普通 Cohen 名中读取“该位是否为零”，得到新二进实数。
由此同一个 Cohen 不可毁 MAD 在单次 Sacks 下也不可毁，无需 tight。
名字和 Boolean 代数均在本库的 `Type` 内；不声称任意迭代保持。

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

### Tight MAD families and a single Sacks algebra

`MAD.SacksCells` and `MAD.SacksTight` use the perfect-set order and Boolean completion in `Forcing.SacksFusion`. API names below are in `Forcing.Sacks`.

- `cell_reading` turns finite deciding covers into relative cylinder reading. A possible digit in a cell is true on a smaller nonempty cell. This is not countable density of the forcing order.
- `Cell.realize` fuses *inside* the relative cylinders. The closed limit contains an injection of Cantor space, hence contains a nonempty perfect set. Relative comeagerness alone would not force the conclusion.
- `hits_below` obtains a nonzero refinement and a single old ideal member hitting countably many positive names infinitely. In `hits_value` the whole condition suffices, with the witness under a Boolean join. `no_orthogonal` prevents destruction.
- `preserves_tight`, `mad_below`, `preserves_mad` use the generated ideal including finite errors. `mad_of_tight` and `mad` give both clauses of `MADValue Algebra ℵ₁` from a tight MAD of size at most ℵ₁ and from CH respectively.

Reference: [Brendle–Guzmán–Hrušák–Raghavan, Proposition 30(3)](https://arxiv.org/pdf/2206.14936#page=11), the Shelah–Steprāns ideal / single Sacks case. Feed simultaneous infinite hitting for singleton tests to `no_orthogonal`. This module takes ideal tightness directly, without a second definition of SS. It does not address general fin×fin-like ideals, strong preservation via elementary submodels, or iterations.

### Single Sacks forcing below the continuum

Destruction to trace reduction in [Brendle–Yatabe (2005), Theorem 2.4.5(i),(v)](https://www.matmor.unam.mx/~michael/preprints_files/brendle_yatabe.pdf#page=14),
and [Chodounský–Guzmán (2021), Proposition 32(1)](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=11).
`Forcing.Sacks.trace_reduction` starts from a destruction name on any nonzero Boolean part.
Smallness counts branches with infinitely many visits, not branches in the closure.
Relative cylinders, fusion and the perfect set property for uncountable Borel sets yield
the domain for cylinder labeling. A Boolean cover need not be a pointwise cover: for each level
we prove that its exceptions are countable. `continuum_le_of_reduction` covers all branches
by countable sets indexed by old members, allowing countably many exceptional bounded labels.
Thus `of_lt_continuum` rules out destruction of a MAD family of size below 𝔠 even on a
nonzero part. No regularity of 𝔠 or tightness assumption is used.

### The new-real test

[Brendle–Yatabe (2005), Theorem 2.4.5(i),(v),(vi)](https://www.matmor.unam.mx/~michael/preprints_files/brendle_yatabe.pdf#page=14);
[Chodounský–Guzmán (2021), Proposition 20](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=9).
For admissible ideals on ℕ, `Forcing.Sacks` identifies destruction on a nonzero Sacks part,
Katětov reducibility to the countable branch trace, and destruction at the top of every nontrivial
complete Boolean algebra adding a new binary real. `from_new_real` retains the same local condition.
Deciding one disagreement per exceptional branch produces a ground path by finite compatibility,
not by taking a nonzero countable meet. `of_cohen` reads a fresh binary name by testing each digit
of one Cohen real for zero, so single-Cohen indestructibility gives single-Sacks indestructibility
of the same MAD family. Tightness is not assumed. The names and algebras live in the project's
`Type`; there is no iteration claim.

### Functions, spectrum and topology

- [VanDouwen](../InfinitaryCombinatorics/MAD/VanDouwen.lean) spends one reserve function per task to construct a continuum-sized eventually different family meeting every infinite partial function infinitely often, without cardinal hypotheses. [Graphs](../InfinitaryCombinatorics/MAD/Graphs.lean) gives the subtype-domain version and the characterization by maximality of the graphs together with all vertical columns.
- [Spectrum](../InfinitaryCombinatorics/MAD/Spectrum.lean) proves minimum 𝔞, maximum 𝔠 and closure under countable suprema. Refining each member a of a MAD family A by a MAD family of size κₐ realizes max(|A|, supₐ κₐ).
- In [Ψ(A)](../InfinitaryCombinatorics/MAD/Psi.lean), a set of natural numbers has compact closure exactly when it belongs to I(A). Tightness means a single compact set meets every term of any sequence of such sets with noncompact closures infinitely often. The [classical application](../Formalizations/Classics/Psi.lean) uses the open-family criterion for pseudocompactness.

## 参考文献 · References

- [Mildenberger, Raghavan & Steprāns](https://arxiv.org/abs/1204.1810) · 𝔰 ≤ 𝔞.
- [Shelah](https://arxiv.org/abs/0904.0816) · The stronger small-splitting-number problem.
- [Raghavan](https://arxiv.org/abs/0711.4400) · Van Douwen families.
- [Topology by Example](TopologyByExample.md) · Ψ topology and the MAD ideal.
