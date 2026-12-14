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

### 基树与全称超空间判据

- [BaseTree](../InfinitaryCombinatorics/MAD/BaseTree.lean) 依赖 `BaseTreeWidth`。`IsBase` 在 ([ω]^ω, ⊆*) 上按 𝔥 的初始序数分层。每层是极大反链，沿树严格模有限递减；`IsBase.ancestor_order` 识别一个节点的**全部**严格前驱，次序型正好是它的层号。每个节点有 𝔠 个直接后继，全树稠密。
- `routing` → `split_requirement` → `exists_refining`：给定任意 𝔥 列稠密集，第 i 层的每个成员都模有限包含于第 i 个稠密集的某个成员。稠密集不必向下封闭。这里没有假定 𝔥 = 𝔠，得到 [Hrušák 等，定理 4.1](https://www.matmor.unam.mx/~michael/reprints_files/pseudocompactness_of_hyperspaces.pdf#page=5) 的 Balcar–Pelant–Simon 基树定理，参照 [Balcar–Doucha–Hrušák 定理 2.1](https://arxiv.org/pdf/1211.3350#page=4)；不含一般偏序类。
- `fa_iff_cofinal`、`fa_iff_cardinal`、`all_hyperspaces_iff_cofinal`、`all_hyperspaces_iff_cardinal` 接上 [Guzmán 等，定理 2.4(c)](https://arxiv.org/pdf/2004.08760v1#page=4) 和 [Corral–Rodrigues，推论 16(7)](https://arxiv.org/pdf/2309.03405v2#page=15)。每个 MAD 的 Ψ 超空间伪紧，当且仅当 𝔥 = 𝔠 且**每棵**基树有共尾分支；也当且仅当 𝔥 = 𝔠 且每棵基树有势为 𝔠 的分支。分支定义为包含极大的链，不只是一个有穷相交性质的族。

### 分配数与宽反链

- [BaseTreeWidth](../InfinitaryCombinatorics/MAD/BaseTreeWidth.lean) 复用 `PsiForcingAxiom`、`PositiveDiagonal` 与 `Invariants.Cofinality`。对 ([ω]^ω, ⊆*)，`splitting_rows` → `wide_rows` → `allocation`：𝔥 行极大反链，每个无限集都与同一行内 𝔠 个成员无限交。每个无限集的 𝔠 种颜色在该行各取一个成员，所有配对所取成员两两不同。只用 𝔥 的正则性，不假定 𝔠 正则。参看 [Balcar–Doucha–Hrušák 定理 2.1 的宽度步骤](https://arxiv.org/pdf/1211.3350#page=4)；这里不要求这些行本身构成树。
- `fa_height`：同时命中 𝔠 个稠密集的力迫公理蕴含 𝔥 = 𝔠。`bad_hyperspace_of_gap`：若 𝔥 < 𝔠，存在势为 𝔠 的 MAD 族，其 Ψ 空间的非空闭集 Vietoris 超空间不伪紧。由稠密集编码得到 [Hrušák 等，定理 4.2](https://www.matmor.unam.mx/~michael/reprints_files/pseudocompactness_of_hyperspaces.pdf#page=5) 的结论，非断言所有 MAD 族都给出反例。

### 函数、谱与拓扑

- [van Douwen 族](../InfinitaryCombinatorics/MAD/VanDouwen.lean) 在无额外基数假设下构造大小为 𝔠 的两两最终不同函数族。用未使用的函数作为储备，每步处理一个无穷定义域上的部分函数。[Graphs](../InfinitaryCombinatorics/MAD/Graphs.lean) 给出真正的子类型定义域表述，并证明加入竖列后函数图像构成 MAD 当且仅当原族满足 van Douwen 条件。
- [谱](../InfinitaryCombinatorics/MAD/Spectrum.lean) 的最小元为 𝔞，最大元为 𝔠。把 MAD 族 A 的各成员细分成谱中大小 κₐ 的 MAD 族，得到大小 max(|A|, supₐ κₐ)。由此谱对可数上确界封闭。
- [Ψ 空间](../InfinitaryCombinatorics/MAD/Psi.lean) 中自然数子集的闭包紧当且仅当它属于 I(A)。tight 等价于对每列闭包非紧的自然数子集，存在同一个紧集与每项有无穷交。[经典应用](../Formalizations/Classics/Psi.lean) 用非空开集列的聚点判据表述伪紧性。

### ω*、同一超滤与全称伪紧致性

- [UltraPseudo](../InfinitaryCombinatorics/MAD/UltraPseudo.lean) → [OmegaStar](../InfinitaryCombinatorics/MAD/OmegaStar.lean) → [PsiUltra](../InfinitaryCombinatorics/MAD/PsiUltra.lean)（另用 `VietorisTrace`）→ [PsiForcingAxiom](../InfinitaryCombinatorics/MAD/PsiForcingAxiom.lean)（另用 `Extension`）。
- `Exp.pPseudo_iff`：固定同一自由超滤 p，对任意 T₁ 空间在 X 与 Exp X 之间双向转移开集序列的 p-伪紧致性。并不要求每个点序列都有 p-极限。ω* 用 mathlib 超滤拓扑的子空间，`novakOmegaStar` 以开稠集空交定义并证明最小值达到。`modFinFA_iff_lt_novak` 的稠集不必向下闭，滤子是按模有限包含的原偏序滤子。
- `simultaneous_of_lt_novak` 对少于 n(ω*) 行的开集序列给出一个共同的 p。`continuum_FA_iff`、`all_simultaneous_iff`、`all_p_psi_iff`、`all_p_exp_iff`、`all_hyperspaces_iff` 分别把 FA𝔠、每个 MAD 的 (𝔠,ω*) 性质、某 p 下的两个版本、每个 MAD 的超空间伪紧致性同 𝔠 < n(ω*) 等价起来。p 可依赖于 MAD；不能把“每个”替换成“存在”。
- 反向的 `encode_dense` 把任意连续统多条稠密要求编码成一个大小为 𝔠 的 MAD 和一列不交有限块。支撑这列极限的每个 p 本身都满足全部要求，所以只测试大小恰为 𝔠 的 MAD 也足够（`large_hyperspaces_iff`）。这里不建立基树等价项，不推出无条件存在性。

### 非空闭集的 Vietoris 超空间

- [Vietoris](../InfinitaryCombinatorics/MAD/Vietoris.lean) → [PsiBlocks](../InfinitaryCombinatorics/MAD/PsiBlocks.lean) → [VietorisTrace](../InfinitaryCombinatorics/MAD/VietorisTrace.lean) → [VietorisDiagonal](../InfinitaryCombinatorics/MAD/VietorisDiagonal.lean)。`Exp X` 采用 mathlib 幂集 Vietoris 拓扑诱导的子空间拓扑，对象为全部非空闭集，不限紧集。`Pseudocompact` 要求每个连续实函数有界。
- `TBE.PsiSpace.hyperspace_iff`：若每个成员无限，则超空间伪紧当且仅当每列两两不交的非空有限自然数集有聚点。证明先用超滤取逐点稳定部分，再抽互不交的余块；还原时必须加上稳定部分的闭包。见 [Rodrigues–Tomita 命题 2.1](https://arxiv.org/pdf/1806.01402#page=4)。
- `cluster_branches`、`cluster_branches_iff` 与 `blocks_tendsto_iff` 给出聚点形状、中心族与固定超滤的精确判据；`tendsto_of_captures` 只需一个自由超滤同时控制所有选择子。见 [Guzmán 等，预印本 v1，引理 2.2–2.3](https://arxiv.org/pdf/2004.08760v1#page=3)。上邻域对每个所选成员都只要求模有限包含。若照第 3 页文字改成真包含，`exact_tests_insufficient` 给出反例：在任意包含所有行的 MAD 扩张中，第 n 块取第 n 列的前 n+1 个点；每行终被击中，但各行各删一个对角点就排除了全部块。这里只排除指定的聚点，不是超空间非伪紧的证明。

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

### Base trees and the universal hyperspace criterion

- [BaseTree](../InfinitaryCombinatorics/MAD/BaseTree.lean) builds on `BaseTreeWidth`. `IsBase` is indexed by the initial ordinal of 𝔥. Each level is a maximal antichain, the order is strict reverse mod-finite containment, each node has 𝔠 immediate successors and the union is dense. `IsBase.ancestor_order` identifies **all** strict predecessors with the initial segment below the node's level.
- `routing` → `split_requirement` → `exists_refining` builds such a tree refining 𝔥 prescribed dense sets: each node at level i refines a condition of the i-th set. These sets need not be downward closed. This is the Balcar–Pelant–Simon theorem for ([ω]^ω, ⊆*), [Hrušák et al., Theorem 4.1](https://www.matmor.unam.mx/~michael/reprints_files/pseudocompactness_of_hyperspaces.pdf#page=5), using the method of [Balcar–Doucha–Hrušák, Theorem 2.1](https://arxiv.org/pdf/1211.3350#page=4). No assumption 𝔥 = 𝔠; no claim about general partial orders.
- `fa_iff_cofinal`, `fa_iff_cardinal`, `all_hyperspaces_iff_cofinal` and `all_hyperspaces_iff_cardinal` supply [Guzmán et al., Theorem 2.4(c)](https://arxiv.org/pdf/2004.08760v1#page=4) and [Corral–Rodrigues, Corollary 16(7)](https://arxiv.org/pdf/2309.03405v2#page=15). Universal pseudocompactness of the Vietoris hyperspaces is equivalent to 𝔥 = 𝔠 and a cofinal branch in **every** base tree. Equivalently require 𝔥 = 𝔠 and a branch of size 𝔠 in every such tree. Branches are inclusion-maximal chains, not just centered families.

### Distributivity and wide antichains

- [BaseTreeWidth](../InfinitaryCombinatorics/MAD/BaseTreeWidth.lean) uses `PsiForcingAxiom`, `PositiveDiagonal`, and `Invariants.Cofinality`. For ([ω]^ω, ⊆*), `splitting_rows` → `wide_rows` → `allocation` gives 𝔥 maximal antichains. Every infinite set is compatible with 𝔠 members of a single row. All pairs (condition, color) receive distinct compatible representatives, using one row per condition and 𝔠 colors. The proof uses the regularity theorem for 𝔥, not regularity of 𝔠. Compare the width step in [Balcar–Doucha–Hrušák, Theorem 2.1](https://arxiv.org/pdf/1211.3350#page=4). The rows themselves need not form a tree.
- `fa_height`: the continuum forcing axiom on this order implies 𝔥 = 𝔠. By dense-set coding, `bad_hyperspace_of_gap` yields [Hrušák et al., Theorem 4.2](https://www.matmor.unam.mx/~michael/reprints_files/pseudocompactness_of_hyperspaces.pdf#page=5): if 𝔥 < 𝔠 there is a MAD family of size 𝔠 with nonpseudocompact Vietoris hyperspace of nonempty closed sets of its Ψ space. This does not assert failure for every MAD family.

### Functions, spectrum and topology

- [VanDouwen](../InfinitaryCombinatorics/MAD/VanDouwen.lean) spends one reserve function per task to construct a continuum-sized eventually different family meeting every infinite partial function infinitely often, without cardinal hypotheses. [Graphs](../InfinitaryCombinatorics/MAD/Graphs.lean) gives the subtype-domain version and the characterization by maximality of the graphs together with all vertical columns.
- [Spectrum](../InfinitaryCombinatorics/MAD/Spectrum.lean) proves minimum 𝔞, maximum 𝔠 and closure under countable suprema. Refining each member a of a MAD family A by a MAD family of size κₐ realizes max(|A|, supₐ κₐ).
- In [Ψ(A)](../InfinitaryCombinatorics/MAD/Psi.lean), a set of natural numbers has compact closure exactly when it belongs to I(A). Tightness means a single compact set meets every term of any sequence of such sets with noncompact closures infinitely often. The [classical application](../Formalizations/Classics/Psi.lean) uses the open-family criterion for pseudocompactness.

### ω*, simultaneous limits and universal pseudocompactness

- [UltraPseudo](../InfinitaryCombinatorics/MAD/UltraPseudo.lean) → [OmegaStar](../InfinitaryCombinatorics/MAD/OmegaStar.lean) → [PsiUltra](../InfinitaryCombinatorics/MAD/PsiUltra.lean) (+ `VietorisTrace`) → [PsiForcingAxiom](../InfinitaryCombinatorics/MAD/PsiForcingAxiom.lean) (+ `Extension`).
- [Corral–Rodrigues, arXiv:2309.03405v2, Prop. 13, Cor. 14, Prop. 15, Cor. 16 (1)–(6)](https://arxiv.org/pdf/2309.03405v2#page=13). `Exp.pPseudo_iff` uses the **same fixed** free ultrafilter in both directions for all T₁ spaces, with sequences of nonempty opens, not arbitrary point sequences. `simultaneous_exp_iff` permits an arbitrary pool of ultrafilters. `rowTest_dense` → `rowTest_limit` → `simultaneous_of_lt_novak` handles all arrays with fewer than n(ω*) rows. For continuum many rows see `all_simultaneous_iff`, `all_p_psi_iff`, `all_p_exp_iff`: the witness may depend on the MAD family.
- [Guzmán–Hrušák–Rodrigues–Todorčević–Tomita, arXiv:2004.08760v1, Thm. 2.4 (a), (b), (d)](https://arxiv.org/pdf/2004.08760v1#page=4). `modFinFA_iff_lt_novak` uses the actual ultrafilter topology, an attained open-dense minimum, and filters on the almost-inclusion preorder meeting arbitrary dense sets. `continuum_FA_iff` and `all_hyperspaces_iff` give the continuum equivalences. For the converse, `binary_selectors` + `ModFinDense.maximal` → `path_readback` → `encode_dense` forces *each* ultrafilter supporting a limit of one block sequence to meet all coded requirements. Testing just MAD families of size continuum suffices (`large_hyperspaces_iff`). This direct route omits the base-tree assertion. These are universal equivalences, not an unconditional existence claim.

### Vietoris hyperspaces of nonempty closed sets

- [Vietoris](../InfinitaryCombinatorics/MAD/Vietoris.lean) → [PsiBlocks](../InfinitaryCombinatorics/MAD/PsiBlocks.lean) → [VietorisTrace](../InfinitaryCombinatorics/MAD/VietorisTrace.lean) → [VietorisDiagonal](../InfinitaryCombinatorics/MAD/VietorisDiagonal.lean). `Exp X` inherits mathlib's Vietoris topology on the powerset and contains **all nonempty closed sets**, not only compact sets. `Pseudocompact` means that every continuous real-valued function is bounded.
- `TBE.PsiSpace.hyperspace_iff` proves the disjoint finite-block test of [Rodrigues–Tomita, Proposition 2.1](https://arxiv.org/pdf/1806.01402#page=4) for any family of infinite sets. In this proof an ultrafilter first identifies the persistent part. After extracting disjoint remainders we restore the **closure** of the persistent part.
- `cluster_branches`, `cluster_branches_iff` and `blocks_tendsto_iff` characterize the possible points, the centered tests and convergence along a fixed free ultrafilter. `tendsto_of_captures` uses the **same** free ultrafilter for all selectors. See [Guzmán et al., preprint v1, Lemmas 2.2–2.3](https://arxiv.org/pdf/2004.08760v1#page=3). The proof of 2.2 uses upper tests containing each selected member **modulo finite**. Literal containment, as printed on p. 3, does not suffice: `exact_tests_insufficient` completes the rows of ω × ω to a MAD family and tests column n through row n. Every row is eventually hit, but deleting just its diagonal point from each row excludes every block. This rules out one proposed cluster point, not pseudocompactness.

## 参考文献 · References

- [Mildenberger, Raghavan & Steprāns](https://arxiv.org/abs/1204.1810) · 𝔰 ≤ 𝔞.
- [Shelah](https://arxiv.org/abs/0904.0816) · The stronger small-splitting-number problem.
- [Raghavan](https://arxiv.org/abs/0711.4400) · Van Douwen families.
- [Topology by Example](TopologyByExample.md) · Ψ topology and the MAD ideal.
