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

### Borel 极大最终不同函数族

`MADTheory.exists_borel_maximalED` 证明 Baire 空间中存在大小为 𝔠 的 Borel 极大最终不同函数族，对应 [Horowitz–Shelah，定理 1](https://arxiv.org/abs/1605.07123)。这里要求击中每个**全**函数，而不是每个无限部分函数。

证明采用 [Schrittesser，§§2–3](https://arxiv.org/pdf/1703.01806#page=4) 的末端点构造。`EDCoherence` 给每个实数分配几乎不交的奇数地址。若末端点有限，`BorelMED.untangled` 沿递增相容链拼出同一分支；若末端点无限，它们与任何前缀编码至多一致一次。`BorelMED.modify` 只在后一种情形修改末端点。偶数地址仍可读回输入，故可用 Lusin–Souslin 定理证明像集为 Borel 集。不主张有效 Borel 等级或无选择公理的元理论结论。

### 从 Borel 族到同势闭族

`MADTheory.closed_lift_maximalED` 把任意 Borel 极大最终不同函数族提升为同势的闭极大最终不同函数族；`exists_closed_maximalED` 给出大小为 𝔠 的实例。这里的闭性是 Baire 空间的乘积拓扑闭性。

`ClosedWitness.of_borel` 先给 Borel 集建立闭关系，每个非空纤维恰含一个见证。可数并用首次成功的指标保证唯一。随后借用 [Schrittesser §4，Lemma 4.1](https://arxiv.org/pdf/1703.01806#page=6) 的奇偶编码思路：偶数位保留原函数以保证极大性，奇数位编码函数与见证的成对前缀。连续左逆证明编码像闭；不同函数的有限分歧前缀排除后续奇数位相等。此处不主张逐级计算有效 Borel 复杂度。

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

### A Borel maximal eventually different family

`MADTheory.exists_borel_maximalED` gives a Borel maximal eventually different family of size 𝔠 in Baire space, the existence conclusion of [Horowitz–Shelah, Theorem 1](https://arxiv.org/abs/1605.07123). Maximality tests **total** functions, not every infinite partial function.

The proof follows [Schrittesser, §§2–3](https://arxiv.org/pdf/1703.01806#page=4). `EDCoherence` assigns almost disjoint sets of odd addresses. With finitely many terminal addresses, `BorelMED.untangled` assembles one branch along an increasing chain of compatible codes. Infinitely many terminal addresses have at most one agreement with any prefix code. Only in the latter case does `BorelMED.modify` change those addresses. Even coordinates still recover the input; Lusin–Souslin gives Borelness of the actual range. No effective Borel rank or choice-free metatheoretic statement is claimed.

### From a Borel MED family to a closed family of the same size

`MADTheory.closed_lift_maximalED` takes any Borel maximal eventually different family to a closed one of the same cardinality. `exists_closed_maximalED` specializes this to size 𝔠. Closed means closed in Baire space with its product topology.

`ClosedWitness.of_borel` represents a Borel set by a closed relation with exactly one witness in every nonempty fibre. Countable unions use the least successful index. Following the parity coding idea in [Schrittesser §4, Lemma 4.1](https://arxiv.org/pdf/1703.01806#page=6), even coordinates preserve maximality and odd ones encode both prefixes. A continuous left inverse proves closedness of the image; any differing digit rules out all sufficiently late odd agreements. This direct topological proof does not assert the source's effective rank reductions.

### Functions, spectrum and topology

- [VanDouwen](../InfinitaryCombinatorics/MAD/VanDouwen.lean) spends one reserve function per task to construct a continuum-sized eventually different family meeting every infinite partial function infinitely often, without cardinal hypotheses. [Graphs](../InfinitaryCombinatorics/MAD/Graphs.lean) gives the subtype-domain version and the characterization by maximality of the graphs together with all vertical columns.
- [Spectrum](../InfinitaryCombinatorics/MAD/Spectrum.lean) proves minimum 𝔞, maximum 𝔠 and closure under countable suprema. Refining each member a of a MAD family A by a MAD family of size κₐ realizes max(|A|, supₐ κₐ).
- In [Ψ(A)](../InfinitaryCombinatorics/MAD/Psi.lean), a set of natural numbers has compact closure exactly when it belongs to I(A). Tightness means a single compact set meets every term of any sequence of such sets with noncompact closures infinitely often. The [classical application](../Formalizations/Classics/Psi.lean) uses the open-family criterion for pseudocompactness.

## 参考文献 · References

- [Mildenberger, Raghavan & Steprāns](https://arxiv.org/abs/1204.1810) · 𝔰 ≤ 𝔞.
- [Shelah](https://arxiv.org/abs/0904.0816) · The stronger small-splitting-number problem.
- [Raghavan](https://arxiv.org/abs/0711.4400) · Van Douwen families.
- [Topology by Example](TopologyByExample.md) · Ψ topology and the MAD ideal.
