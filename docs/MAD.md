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

### Mathias 的快乐族

[Happy](../InfinitaryCombinatorics/MAD/Happy.lean) 按 [Mathias 原文](https://people.math.wisc.edu/~awmille1/old/m873-09/bib/mathias-happy.pdf) 的定义 0.0–0.1 实现真自由理想的正集族。有限指标 u 的最大元在对角集 x 中，就要求 x 在该点之后的全部元素属于 V(u)，不要求整个 u 都在 x 中。空指标要求 x ⊆ V(∅)。`positiveBase_iff` 对接包括余有限集的生成滤子；`happy_iff_diagonal` 和 `happy_iff_successor` 给出下降列及命题 0.8 的函数刻画。

对任意无限 AD 族，`generated_happy` 先用 `positive_diagonal` 取正伪交，再用 `positive_gaps` 按给定间距保持正性。MAD 的生成理想还是真、稠密（tall）而非素的（`mathias_mad`，命题 0.7）。`SetIdeal.Happy.ramsey` 在任一正集内对每个有限色的无序对染色给出正的齐性集。这里只在超滤的对偶理想上把快乐性与滤子的选择性等同。

### 正集融合与解析 Ramsey 定理

- [Mathias, *Happy families* (1977)](https://people.math.wisc.edu/~awmille1/old/m873-09/bib/mathias-happy.pdf)，§1 的实世界条件及定理 4.3、4.4、命题 4.6。这里使用 Lean 的选择原理和直接的两次融合，不用布尔值扩张，亦不主张降低公理强度。
- [Galvin](../InfinitaryCombinatorics/MAD/Galvin.lean)：`SetIdeal.Happy.fusion` 同时处理各有限茎、编号不超过茎最大元的稠密要求；`Happy.galvin` 使给定有限集族在某个正子集上完全消失，或使每个无限子集有一个初段属于该族。
- [Souslin](../InfinitaryCombinatorics/MAD/Souslin.lean)：`CompletelyRamsey` 固定原茎，仅缩小储备。由 `CompletelyRamsey.compl`、`Happy.ramsey_iUnion` 和 `Happy.ramsey_souslin` 得补、可数并及 Souslin 运算封闭。分支标签包含根且无需下降。第一次融合决定各节点在正储备上能否避开；第二次借 Galvin 把下一个可达节点落实到每个无限延续的有限初段。
- [Silver](../InfinitaryCombinatorics/MAD/Silver.lean)：`Happy.analytic_ramsey` 对 Cantor 空间的实际解析谓词成立，空族也包括在内；由 Baire 空间连续参数化的有限输入/输出柱集构造 Souslin 表，不要求参数化一致连续。取 Fin 得 `SetIdeal.silver`。由 `frechet_of_ramsey`、`Happy.analytic_frechet`、`Happy.analytic_not_tall` 得 `MADTheory.mad_ideal_nonanalytic`：无限 MAD 族的**生成理想**既非解析也非余解析。此处判定的是理想而不是生成元族。
- 量词：对每个正集 x 和每个有限茎 s，有正集 y ⊆ x；对 y 的**所有无限子集** z（包括理想中的无限集），s ∪ z 同侧。允许先将 x 中不超过茎的有限初段去掉。

### 形成 MAD 族需要多少个解析块？

[Y. J. Castro 与 O. Guzmán, *How many analytic sets are needed to form a MAD family?*](https://www.matmor.unam.mx/~oguzman/many%20analytic%20MAD.pdf)（2025-04-17），定义 1–2、定理 3。这里块可以相交，只要求总并是本库意义下的无限 MAD 族；解析性按 Cantor 空间中的实际集合判定。

- [Neighbour](../InfinitaryCombinatorics/MAD/Neighbour.lean)（定义 10、引理 14）：`Next`、`hat`、`hat_almost` 编码递增枚举中的相邻对，证明有限改动只造成有限差。开参数域内的无限命中测试 `hit_analytic` 由 Borel 关系投影得到。
- [HitCore](../InfinitaryCombinatorics/MAD/HitCore.lean)（引理 13、子断言 16–17）：`uniform_thinning` 用 Silver 和 Fin 上的融合同时决定可数基上的全部命中测试；`separated` 用 Baire 定理给两片非空开集间的统一有限交界。取真实命中参数的闭包作核，结合二元 Ramsey 得 `witness_unique`；无需假定无叶树良基。
- [AnalyticCover](../InfinitaryCombinatorics/MAD/AnalyticCover.lean)（断言 15、定理 3）：`Neighbour.avoid_dense` 对 ⊆* 直接给稠密开集，`Neighbour.hit_null` 保留任意有限茎，`analytic_cover_escape` 在总族的每个正集内给无限正交子集，故 `nowhereMAD_of_analytic_cover`。不需额外引入 Ramsey 零理想的覆盖数定理。
- `distributivity_le_analytic_index` 是任意编号族的版本；`min_analytic_cover`、`min_borel_cover` 给出可达最小值，`analytic_cover_bounds` 得 ℵ₁ ≤ 𝔥 ≤ 𝔞(Σ¹₁) ≤ 𝔞(Borel) ≤ 𝔞。不可数性由证明推出，并未写入筛选条件。
- 与原文的归约差别：有限多无限迹时复用 `escape_of_small_traces`；否则选互异迹行 Aᵢ，在给定正集 x 内取 e(i,j) ∈ Aᵢ ∩ x 且 e(i,j) > j。任一目标至多有一个例外行；因此无需将原族正规化成包含某个分割的族，也不必删除解析块。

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

### Mathias's happy families

[Happy](../InfinitaryCombinatorics/MAD/Happy.lean) implements [Mathias's Definitions 0.0–0.1](https://people.math.wisc.edu/~awmille1/old/m873-09/bib/mathias-happy.pdf) for the positives of a proper free ideal. For every nonempty finite index u, **its maximum** being in x triggers containment of the tail of x in V(u); the entire u need not lie in x. The empty index requires x ⊆ V(∅). See `positiveBase_iff` for the generated filter including the cofinite sets, `happy_iff_diagonal` for decreasing sequences, and `happy_iff_successor` for Proposition 0.8.

For any infinite AD family, `generated_happy` combines `positive_diagonal` with the positive thinning lemma `positive_gaps`. For MAD families the generated ideal is proper, tall and nonprime as well (`mathias_mad`, Proposition 0.7). In any prescribed positive set, `SetIdeal.Happy.ramsey` gives a positive homogeneous subset for each finite coloring of pairs. The identification with filter selectivity is made only for ultrafilter duals.

### Positive fusion and analytic Ramsey theory

- [Mathias, *Happy families* (1977)](https://people.math.wisc.edu/~awmille1/old/m873-09/bib/mathias-happy.pdf), §1 and Theorems 4.3–4.4, Proposition 4.6. This is a direct two-fusion proof with classical choice, not a Boolean-valued extension or a claim about weaker foundations.
- [Galvin](../InfinitaryCombinatorics/MAD/Galvin.lean): `SetIdeal.Happy.fusion` handles dense thinning requirements indexed by stems and codes bounded by their maxima. `Happy.galvin` gives either total avoidance of a family of finite sets or an initial segment in that family on every infinite branch.
- [Souslin](../InfinitaryCombinatorics/MAD/Souslin.lean): `CompletelyRamsey` preserves the original stem. `CompletelyRamsey.compl`, `Happy.ramsey_iUnion` and `Happy.ramsey_souslin` close the class under complements, countable unions and the Souslin operation. Scheme labels include the root and need not be nested. The first fusion tests local avoidability of projections and decides the labels; the second uses Galvin's lemma to reach a live child on **each** infinite branch.
- [Silver](../InfinitaryCombinatorics/MAD/Silver.lean): `Happy.analytic_ramsey` applies to mathlib's analytic predicate on Cantor space, including the empty family. Finite input/output cylinders of a continuous Baire parametrization suffice; the proof uses pointwise, not uniform, continuity. Specializing to Fin gives `SetIdeal.silver`. Via `frechet_of_ramsey`, `Happy.analytic_frechet` and `Happy.analytic_not_tall`, `MADTheory.mad_ideal_nonanalytic` rules out both analytic and coanalytic **generated ideals** of infinite MAD families. This last conclusion concerns the ideal, not its generators.
- Quantifiers: for every positive x and finite stem s there is a positive y ⊆ x such that s ∪ z stays on the same side for **every infinite subset** z of y, even when z is small for the ideal. One may first discard the finite initial segment through the stem.

### Analytic covers of a MAD family

[Y. J. Castro and O. Guzmán, *How many analytic sets are needed to form a MAD family?*](https://www.matmor.unam.mx/~oguzman/many%20analytic%20MAD.pdf) (17 April 2025), Definitions 1–2 and Theorem 3. Blocks may overlap. Their union must be a MAD family under the library's infinite-family convention. Analyticity refers to the actual subset of Cantor space.

- [Neighbour](../InfinitaryCombinatorics/MAD/Neighbour.lean) (Definition 10, Lemma 14): `Next`, `hat`, and `hat_almost` code adjacent pairs and control finite changes. `hit_analytic` projects a Borel relation restricted to an open parameter domain.
- [HitCore](../InfinitaryCombinatorics/MAD/HitCore.lean) (Lemma 13, Subclaims 16–17): `uniform_thinning` uses Silver and fusion for Fin on a countable base. Baire category yields `separated`, a uniform finite bound on intersections across two nonempty open sets. Work on the closure of the actual hitting witnesses and use pair Ramsey to obtain `witness_unique`; no well-foundedness of a pruned tree is assumed.
- [AnalyticCover](../InfinitaryCombinatorics/MAD/AnalyticCover.lean) (Claim 15, Theorem 3): `Neighbour.avoid_dense` gives dense opens for almost inclusion directly; `Neighbour.hit_null` retains any finite stem. `analytic_cover_escape` gives an infinite orthogonal subset of **every** positive set of the union; hence `nowhereMAD_of_analytic_cover`. No additional covering theorem for the Ramsey null ideal is required.
- `distributivity_le_analytic_index` handles arbitrary indexed covers. `min_analytic_cover` and `min_borel_cover` prove attainment. `analytic_cover_bounds` gives ℵ₁ ≤ 𝔥 ≤ 𝔞(Σ¹₁) ≤ 𝔞(Borel) ≤ 𝔞. Uncountability is a consequence, not a restriction on candidates.
- Variation on the reduction in the paper: finitely many infinite traces use `escape_of_small_traces`. Otherwise take distinct trace rows Aᵢ, choosing e(i,j) ∈ Aᵢ ∩ x above j in the prescribed reservoir x. Each target has at most one exceptional row. This avoids normalizing the family to include a partition and avoids deleting any analytic blocks.

### Functions, spectrum and topology

- [VanDouwen](../InfinitaryCombinatorics/MAD/VanDouwen.lean) spends one reserve function per task to construct a continuum-sized eventually different family meeting every infinite partial function infinitely often, without cardinal hypotheses. [Graphs](../InfinitaryCombinatorics/MAD/Graphs.lean) gives the subtype-domain version and the characterization by maximality of the graphs together with all vertical columns.
- [Spectrum](../InfinitaryCombinatorics/MAD/Spectrum.lean) proves minimum 𝔞, maximum 𝔠 and closure under countable suprema. Refining each member a of a MAD family A by a MAD family of size κₐ realizes max(|A|, supₐ κₐ).
- In [Ψ(A)](../InfinitaryCombinatorics/MAD/Psi.lean), a set of natural numbers has compact closure exactly when it belongs to I(A). Tightness means a single compact set meets every term of any sequence of such sets with noncompact closures infinitely often. The [classical application](../Formalizations/Classics/Psi.lean) uses the open-family criterion for pseudocompactness.

## 参考文献 · References

- [Mildenberger, Raghavan & Steprāns](https://arxiv.org/abs/1204.1810) · 𝔰 ≤ 𝔞.
- [Shelah](https://arxiv.org/abs/0904.0816) · The stronger small-splitting-number problem.
- [Raghavan](https://arxiv.org/abs/0711.4400) · Van Douwen families.
- [Topology by Example](TopologyByExample.md) · Ψ topology and the MAD ideal.
