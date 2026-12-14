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

### 函数、谱与拓扑

- [van Douwen 族](../InfinitaryCombinatorics/MAD/VanDouwen.lean) 在无额外基数假设下构造大小为 𝔠 的两两最终不同函数族。用未使用的函数作为储备，每步处理一个无穷定义域上的部分函数。[Graphs](../InfinitaryCombinatorics/MAD/Graphs.lean) 给出真正的子类型定义域表述，并证明加入竖列后函数图像构成 MAD 当且仅当原族满足 van Douwen 条件。
- [谱](../InfinitaryCombinatorics/MAD/Spectrum.lean) 的最小元为 𝔞，最大元为 𝔠。把 MAD 族 A 的各成员细分成谱中大小 κₐ 的 MAD 族，得到大小 max(|A|, supₐ κₐ)。由此谱对可数上确界封闭。
- [Ψ 空间](../InfinitaryCombinatorics/MAD/Psi.lean) 中自然数子集的闭包紧当且仅当它属于 I(A)。tight 等价于对每列闭包非紧的自然数子集，存在同一个紧集与每项有无穷交。[经典应用](../Formalizations/Classics/Psi.lean) 用非空开集列的聚点判据表述伪紧性。

### 非空闭集的 Vietoris 超空间

- [Vietoris](../InfinitaryCombinatorics/MAD/Vietoris.lean) → [PsiBlocks](../InfinitaryCombinatorics/MAD/PsiBlocks.lean) → [VietorisTrace](../InfinitaryCombinatorics/MAD/VietorisTrace.lean) → [VietorisDiagonal](../InfinitaryCombinatorics/MAD/VietorisDiagonal.lean)。`Exp X` 采用 mathlib 幂集 Vietoris 拓扑诱导的子空间拓扑，对象为全部非空闭集，不限紧集。`Pseudocompact` 要求每个连续实函数有界。
- `TBE.PsiSpace.hyperspace_iff`：若每个成员无限，则超空间伪紧当且仅当每列两两不交的非空有限自然数集有聚点。证明先用超滤取逐点稳定部分，再抽互不交的余块；还原时必须加上稳定部分的闭包。见 [Rodrigues–Tomita 命题 2.1](https://arxiv.org/pdf/1806.01402#page=4)。
- `cluster_branches`、`cluster_branches_iff` 与 `blocks_tendsto_iff` 给出聚点形状、中心族与固定超滤的精确判据；`tendsto_of_captures` 只需一个自由超滤同时控制所有选择子。见 [Guzmán 等，预印本 v1，引理 2.2–2.3](https://arxiv.org/pdf/2004.08760v1#page=3)。上邻域对每个所选成员都只要求模有限包含。若照第 3 页文字改成真包含，`exact_tests_insufficient` 给出反例：在任意包含所有行的 MAD 扩张中，第 n 块取第 n 列的前 n+1 个点；每行终被击中，但各行各删一个对角点就排除了全部块。这里只排除指定的聚点，不是超空间非伪紧的证明。

### 有限相交型 MAD 与弱分离

- [WeakSeparation](../InfinitaryCombinatorics/MAD/WeakSeparation.lean) → [Simultaneous](../InfinitaryCombinatorics/MAD/Simultaneous.lean)：以有限近似和伪交给出 𝔭 ≤ 𝔞𝔭；用有限支撑分支与无界族给出不可弱分离的 AD 族，证明最小值取到且 𝔞𝔭 ≤ 𝔟。这里的 𝔞𝔭 是 [Brendle, p. 14](https://doi.org/10.4153/CMB-1999-002-2) 的弱分离数，两侧分别要求无限交和有限交，不要求几乎包含。`ad_refine_lt_b` 允许重复输入，给不同指标分配几乎不交的无限子集；`simultaneous_escape_lt_ap` 对两个分别小于 𝔞𝔭 的族，构造与旧 AD 族正交且同时无限命中全部正集的一个集合。
- [VietorisFI](../InfinitaryCombinatorics/MAD/VietorisFI.lean)：[Corral–Rodrigues, 引理 9、命题 10、推论 12](https://arxiv.org/pdf/2212.01484v2#page=6)。若有一条子列的块并在生成理想内，则可再取一条子列使保留的迹族中心化；若 MAD 有此有限相交性质，则其 Ψ 空间的非空闭集超空间伪紧。复用 R0 对定理 11 的证明，𝔞 < 𝔰 时见证大小为 𝔞。
- 两路合并至 [BlockExtension](../InfinitaryCombinatorics/MAD/BlockExtension.lean) → [FinIntersectionExtension](../InfinitaryCombinatorics/MAD/FinIntersectionExtension.lean)：[定理 14](https://arxiv.org/pdf/2212.01484v2#page=8) 中，若 𝔞𝔭 = 𝔰 = 𝔠，任意大小小于 𝔠 的无限 AD 种子都可扩张为大小 𝔠 的有限相交型 MAD，同一扩张的超空间伪紧。每个旧请求使用自身的稀疏指标集，未借用当前阶段的指标集；不要求 𝔠 正则。𝔭 = 𝔠 给出同一结论。不主张无条件存在或该性质必要。

### 只假设 𝔞𝔭 = 𝔠 的伪紧致超空间

- [GreedyTrace](../InfinitaryCombinatorics/MAD/GreedyTrace.lean) + [BlockExtension](../InfinitaryCombinatorics/MAD/BlockExtension.lean) → [PseudocompactExtension](../InfinitaryCombinatorics/MAD/PseudocompactExtension.lean)：[Corral–Rodrigues，定理 5](https://arxiv.org/pdf/2309.03405v2#page=4)。`pseudocompact_of_ap_eq_c` 仅由 𝔞𝔭 = 𝔠 得到大小 𝔠 的 MAD，其 Ψ 空间的 Vietoris 超空间伪紧；`pseudocompact_extension_of_ap_eq_c` 还保留预先指定的任意大小小于 𝔠 的无限 AD 种子。
- 这里不再要求 𝔰 = 𝔠，也不声称得到有限相交性。递归对每个 (块列, 候选上邻域) 和旧有限子族统一处理理想正的余集，所以可在递归后按新成员的加入次序贪心选择迹。每列的超滤可不同。若上邻域失效，每个已接受的有限测试对应的余集均为正；该阶段选出的新成员因此必须被接受，却在上邻域外有无穷多点，矛盾。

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

### Functions, spectrum and topology

- [VanDouwen](../InfinitaryCombinatorics/MAD/VanDouwen.lean) spends one reserve function per task to construct a continuum-sized eventually different family meeting every infinite partial function infinitely often, without cardinal hypotheses. [Graphs](../InfinitaryCombinatorics/MAD/Graphs.lean) gives the subtype-domain version and the characterization by maximality of the graphs together with all vertical columns.
- [Spectrum](../InfinitaryCombinatorics/MAD/Spectrum.lean) proves minimum 𝔞, maximum 𝔠 and closure under countable suprema. Refining each member a of a MAD family A by a MAD family of size κₐ realizes max(|A|, supₐ κₐ).
- In [Ψ(A)](../InfinitaryCombinatorics/MAD/Psi.lean), a set of natural numbers has compact closure exactly when it belongs to I(A). Tightness means a single compact set meets every term of any sequence of such sets with noncompact closures infinitely often. The [classical application](../Formalizations/Classics/Psi.lean) uses the open-family criterion for pseudocompactness.

### Vietoris hyperspaces of nonempty closed sets

- [Vietoris](../InfinitaryCombinatorics/MAD/Vietoris.lean) → [PsiBlocks](../InfinitaryCombinatorics/MAD/PsiBlocks.lean) → [VietorisTrace](../InfinitaryCombinatorics/MAD/VietorisTrace.lean) → [VietorisDiagonal](../InfinitaryCombinatorics/MAD/VietorisDiagonal.lean). `Exp X` inherits mathlib's Vietoris topology on the powerset and contains **all nonempty closed sets**, not only compact sets. `Pseudocompact` means that every continuous real-valued function is bounded.
- `TBE.PsiSpace.hyperspace_iff` proves the disjoint finite-block test of [Rodrigues–Tomita, Proposition 2.1](https://arxiv.org/pdf/1806.01402#page=4) for any family of infinite sets. In this proof an ultrafilter first identifies the persistent part. After extracting disjoint remainders we restore the **closure** of the persistent part.
- `cluster_branches`, `cluster_branches_iff` and `blocks_tendsto_iff` characterize the possible points, the centered tests and convergence along a fixed free ultrafilter. `tendsto_of_captures` uses the **same** free ultrafilter for all selectors. See [Guzmán et al., preprint v1, Lemmas 2.2–2.3](https://arxiv.org/pdf/2004.08760v1#page=3). The proof of 2.2 uses upper tests containing each selected member **modulo finite**. Literal containment, as printed on p. 3, does not suffice: `exact_tests_insufficient` completes the rows of ω × ω to a MAD family and tests column n through row n. Every row is eventually hit, but deleting just its diagonal point from each row excludes every block. This rules out one proposed cluster point, not pseudocompactness.

### Fin-intersecting MAD extensions and weak separation

- [WeakSeparation](../InfinitaryCombinatorics/MAD/WeakSeparation.lean) → [Simultaneous](../InfinitaryCombinatorics/MAD/Simultaneous.lean). The invariant ap has the infinite/finite intersection convention of [Brendle, p. 14 and Lemma 1.1](https://doi.org/10.4153/CMB-1999-002-2), not almost containment. `separation_attained` and `separation_bounds` prove attainment and 𝔭 ≤ ap ≤ 𝔟 directly. A pseudointersection of finite approximations gives the lower bound. For the upper bound a separator meeting all finite-support paths infinitely often is forced by `wide_blocks` to meet one path from an unbounded family infinitely often as well. `ad_refine_lt_b` handles indexed inputs with repeats by common intervals. This is the < 𝔟 refinement needed here, not the general < 𝔠 result quoted as Theorem 13 below. `simultaneous_escape_lt_ap` meets a list of < ap positive sets with one set orthogonal to the given AD family of size < ap.
- [VietorisFI](../InfinitaryCombinatorics/MAD/VietorisFI.lean): [Corral–Rodrigues, Lemma 9, Proposition 10 and Corollary 12](https://arxiv.org/pdf/2212.01484v2#page=6). `thin_covered_blocks` passes from an ideal-small block union to centered retained traces after thinning. `recurrent_cluster` uses maximality for upper neighborhoods and centeredness for the positive hits. `hyperspace_of_finIntersecting` concerns all nonempty closed sets; `hyperspace_of_a_lt_s` gives a witness of size 𝔞 by reusing R0's proof of Theorem 11.
- Both chains feed [BlockExtension](../InfinitaryCombinatorics/MAD/BlockExtension.lean) → [FinIntersectionExtension](../InfinitaryCombinatorics/MAD/FinIntersectionExtension.lean). `finIntersecting_extension` proves [Theorem 14](https://arxiv.org/pdf/2212.01484v2#page=8) under ap = 𝔰 = 𝔠 for every prescribed infinite AD seed of size < 𝔠. Recursion pays positive block requests for all earlier tests on **their own** thinnings. We remove the latest new member of each finite family to verify centeredness. The output has size 𝔠, with no regularity assumption. `finIntersecting_hyperspace_extension` proves pseudocompactness for this same extension, and `finIntersecting_extension_of_p_eq_c` specializes to 𝔭 = 𝔠. No unconditional existence or converse is claimed.

### Pseudocompact hyperspaces from ap = 𝔠 alone

- [GreedyTrace](../InfinitaryCombinatorics/MAD/GreedyTrace.lean) + [BlockExtension](../InfinitaryCombinatorics/MAD/BlockExtension.lean) → [PseudocompactExtension](../InfinitaryCombinatorics/MAD/PseudocompactExtension.lean): [Corral–Rodrigues, Theorem 5](https://arxiv.org/pdf/2309.03405v2#page=4). `pseudocompact_of_ap_eq_c` gives a MAD of size 𝔠 with pseudocompact Vietoris hyperspace. The formal proof also preserves a prescribed infinite AD seed of size < 𝔠 (`pseudocompact_extension_of_ap_eq_c`).
- We do **not** assume 𝔰 = 𝔠 or conclude fin-intersection. We handle every positive finite request for each pair (block sequence, proposed upper test). Thus one occurrence of a pair suffices, and `greedy_ultrafilter` can select traces in order after the recursion. A failed upper test leaves a positive remainder for every finite set of earlier accepted traces. This forces acceptance of the new member, which nevertheless has infinitely many points outside the test. The free ultrafilter can depend on the block sequence. This is not the assertion that a single ultrafilter works for all of them.

## 参考文献 · References

- [Mildenberger, Raghavan & Steprāns](https://arxiv.org/abs/1204.1810) · 𝔰 ≤ 𝔞.
- [Shelah](https://arxiv.org/abs/0904.0816) · The stronger small-splitting-number problem.
- [Raghavan](https://arxiv.org/abs/0711.4400) · Van Douwen families.
- [Topology by Example](TopologyByExample.md) · Ψ topology and the MAD ideal.
