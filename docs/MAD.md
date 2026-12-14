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

### 𝔰 ≤ 𝔟 时的完全可分弱紧族

- [Mildenberger–Raghavan–Steprāns，定理 6](https://arxiv.org/pdf/1204.1810#page=3)。`MAD/ColumnSplitting` 的 `ColumnSplitting.bound` 与 `exists_minimum_columnSplitting` 合给 𝔰_{ω,ω} = 𝔰：两侧各无穷命中无穷多行，两批行无需相同。不同于逐行都要分裂的 `OmegaSplitting`。在 𝔰 < 𝔟 时用公共截尾函数；在 𝔟 ≤ 𝔰 时复用已有逐行分裂界。
- [Raghavan–Steprāns，§2 定理 5](https://arxiv.org/pdf/1010.1226#page=4)，合并表述见 [Guzmán，定理 13](https://doi.org/10.1017/jsl.2023.25)。`MAD/FreshRoute` → `TaggedEscape` → `WeakColumns` → `WeakBookkeeping` → `WeakTight`。在生成理想和行理想上各用一次二叉树。每批有可数多个标签：在单行有无穷交的子集沿行标签，逐行有限交的子集沿总标签。只需显式避开短标签及对角化丢掉的有限覆盖；全程保留任意可数无限 AD 种子，不假设 𝔠 正则。结论 `weakly_tight_separable_extension`：同一个大小 𝔠 的 MAD 族完全可分且弱紧。对每列正集都有一个族员包含在其并中并无穷命中无穷多项；常值序列给出逐点包含而非模有限包含。这不声称紧性或 𝔰 > 𝔟 的存在性。

### Katětov 顶元的排除

[Guzmán，推论 28](https://doi.org/10.1017/jsl.2023.25)：若 𝔰 ≤ 𝔟，MAD 理想没有 Katětov **顶元**。这不排除极大元。约化 I(A) ≤K I(B) 由函数 f 将 A-小集拉回 B-小集。`MADTheory.exists_not_katetov_below` 对每个 B 造出一个完全可分且弱 tight 的 A，所有 f 都失败。

- `KatetovDiagonal` 直接处理全函数。若旧小集尚不能击败 f，删去任意有限多个 B 成员后，余集的像必为旧理想正集。在一个无限正交子集上取截面，以 B 的极大性得到未删成员，其像仍正。因此有无穷多个这样的成员。列构造加进一个新成员，命中其中无穷多行各无穷次；原像有无穷多无穷迹，不能 B-小。
- `NoKatetovTop` 复用弱 tight 的标记递归。至多 𝔠 个指定目标与所有函数配对后仍可一同安排。这里不假设所有函数单射，也没有形式化定理 27 的一般偏序假设或 𝔟 < 𝔰 的情形。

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

### Completely separable weakly tight families when 𝔰 ≤ 𝔟

- [Mildenberger–Raghavan–Steprāns, Theorem 6](https://arxiv.org/pdf/1204.1810#page=3). In `MAD/ColumnSplitting`, `ColumnSplitting.bound` and `exists_minimum_columnSplitting` give 𝔰_{ω,ω} = 𝔰. Each side has infinite intersection with infinitely many rows; the two sets of rows need not coincide. This differs from `OmegaSplitting`, which splits every row. Use a common cutoff if 𝔰 < 𝔟 and the existing simultaneous splitting bound if 𝔟 ≤ 𝔰.
- [Raghavan–Steprāns, §2, Theorem 5](https://arxiv.org/pdf/1010.1226#page=4); combined statement in [Guzmán, Theorem 13](https://doi.org/10.1017/jsl.2023.25). `MAD/FreshRoute` → `TaggedEscape` → `WeakColumns` → `WeakBookkeeping` → `WeakTight`. Use the binary tree for the generated ideal and again for the row ideal. A batch has countably many labels: infinite traces on individual rows inherit a row label; sets finite on every row follow a master label. Explicitly avoid short labels and finite covers lost on the diagonal. The recursion works at singular continuum as well. `weakly_tight_separable_extension` retains any countably infinite AD seed in one completely separable weakly tight MAD family of size 𝔠. Every positive sequence has one member inside its union meeting infinitely many terms infinitely; constant sequences enforce literal containment. No tightness or existence above 𝔟 is inferred.

### No greatest MAD ideal under 𝔰 ≤ 𝔟

[Guzmán, Corollary 28](https://doi.org/10.1017/jsl.2023.25): if 𝔰 ≤ 𝔟, the Katětov order on MAD ideals has no **top**. This does not rule out maximal elements. A map witnessing I(A) ≤K I(B) pulls A-small sets back to B-small sets. For any given B, `MADTheory.exists_not_katetov_below` constructs a completely separable weakly tight A defeating every such map.

- `KatetovDiagonal` deals directly with total maps. If the old small sets do not yet refute f, the image after deleting any finite union of B-members must be positive. Choose a section over an infinite orthogonal subset of this image and apply maximality of B. This gives an unremoved B-member with positive image, hence infinitely many such rows. The column argument adds one generator hitting infinitely many of those rows infinitely often. Its preimage has infinitely many infinite traces and cannot be B-small.
- `NoKatetovTop` uses weak tightness bookkeeping: a list of at most 𝔠 target families paired with all maps still fits the schedule. No injectivity restriction on the maps, no general forcing hypothesis of Theorem 27 and no conclusion for 𝔟 < 𝔰.

### Functions, spectrum and topology

- [VanDouwen](../InfinitaryCombinatorics/MAD/VanDouwen.lean) spends one reserve function per task to construct a continuum-sized eventually different family meeting every infinite partial function infinitely often, without cardinal hypotheses. [Graphs](../InfinitaryCombinatorics/MAD/Graphs.lean) gives the subtype-domain version and the characterization by maximality of the graphs together with all vertical columns.
- [Spectrum](../InfinitaryCombinatorics/MAD/Spectrum.lean) proves minimum 𝔞, maximum 𝔠 and closure under countable suprema. Refining each member a of a MAD family A by a MAD family of size κₐ realizes max(|A|, supₐ κₐ).
- In [Ψ(A)](../InfinitaryCombinatorics/MAD/Psi.lean), a set of natural numbers has compact closure exactly when it belongs to I(A). Tightness means a single compact set meets every term of any sequence of such sets with noncompact closures infinitely often. The [classical application](../Formalizations/Classics/Psi.lean) uses the open-family criterion for pseudocompactness.

## 参考文献 · References

- [Mildenberger, Raghavan & Steprāns](https://arxiv.org/abs/1204.1810) · 𝔰 ≤ 𝔞.
- [Shelah](https://arxiv.org/abs/0904.0816) · The stronger small-splitting-number problem.
- [Raghavan](https://arxiv.org/abs/0711.4400) · Van Douwen families.
- [Topology by Example](TopologyByExample.md) · Ψ topology and the MAD ideal.
