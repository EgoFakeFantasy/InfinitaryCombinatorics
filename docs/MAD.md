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

### 解析 AD 族

[Analytic](../InfinitaryCombinatorics/MAD/Analytic.lean) 中的 `adCodes` 以 z ∈ 2^ω 编码 {n | z(n) = 1}。`adCodes_analytic_iff_closed_projection` 把 Mathlib 的 `MeasureTheory.AnalyticSet` 与 2^ω × ω^ω 中闭集的投影双向对接，允许空族。对任意解析 AD 族，`analytic_nowhereMAD` 从**每个**正集 s 中取出无限 t ⊆ s，使 t 与族中每个成员只有有限交。因此 I(A) 是 Fréchet（`analytic_frechet`），无限 MAD 不可能是解析集，更不可能是 Borel 集（`not_mad_of_analytic`、`not_mad_of_borel`）。

证明使用选择公理。为给定 s 取包含 s 且与 I(A) 不交的超滤。对连续参数空间删去能由可数个超滤小集逐成员覆盖的开片（`Analytic.closed_core`）。若闭核非空，核上每个非空开片的支撑都属于超滤。在核的平方上，由 Baire 定理，具有无限交的参数对稠密（`Analytic.dense_infinite_inter`）。AD 性与连续性迫使整个核取常值，和支撑属于超滤矛盾。所得可数包络只保证在超滤对偶中小，并非在 I(A) 中小。`Analytic.escape` 对包络的补集与 s 使用可数伪交，再与 s 取交。这不是对无选择公理的树证明的形式化。

### 函数族的迹与局部逃逸

[Raghavan，§§1–2](https://arxiv.org/pdf/0711.4400#page=3) 的约定 3、定义 5–9、引理 5–7、定理 3 及推论 1–3。名称在 `MADTheory` 中。

- `EDTrace` 的 `edTrace` 在每个完整函数图上取无限交切片，以 `MaximalOn` 检验极大性。切片族可有限，不要求通常 MAD 的无限族前提。`mem_edTrace_iff_agreement` 与任意无限限制上的命中等价。`vanDouwen_of_trace_hits` 只要求迹中有命中全部无限部分函数的测试族。`StronglyMADED.partial` 用两个不同的旧函数填满定义域以外的部分，得到所有正部分函数的同一见证。
- `EDLocal` 的 `trivial_trace_iff_graph_nowhereMAD` 对任意 ED 族给出平凡迹与图族局部逃逸的等价。若活跃图无限，`splice_active_graphs` 在不同输入处拼接可数多张图，每张用无限次；若有限，直接删去它们。这里的理想只由函数图和有限集生成，不加垂直线。
- `EDAnalytic` 从 Baire 空间连续编码到 Cantor 空间，调用解析 AD 定理。`analytic_graph_escape` 对任意正的点对集合成立，不限于部分函数。解析 ED 族的迹平凡；Van Douwen 和强 MAD 函数族均不解析。普通极大 ED 不在排除范围内，参见 [Horowitz–Shelah](https://arxiv.org/abs/1605.07123)。

### 可复用步骤

1. [Bookkeeping](../InfinitaryCombinatorics/MAD/Bookkeeping.lean) 在 𝔠 的初始序数上枚举任务，保留两两关系和向上持久的结论。控制每一步的既有族大小无需 𝔠 正则。
2. [Escape](../InfinitaryCombinatorics/MAD/Escape.lean) 在无穷交迹少于 𝔞 时抽取正交子集。[Tight](../InfinitaryCombinatorics/MAD/Tight.lean) 在 𝔟 以下用一个共同上界同时对角化。
3. [块分裂](../InfinitaryCombinatorics/MAD/BlockSplitting.lean) 与 [正分裂](../InfinitaryCombinatorics/MAD/PositiveSplitting.lean) 给出长度 𝔰 的统一分裂序列。[新分支](../InfinitaryCombinatorics/MAD/SplitBranch.lean) 使用每个旧成员至多排除一条分支的事实。[正对角集](../InfinitaryCombinatorics/MAD/PositiveDiagonal.lean)、[指标上界](../InfinitaryCombinatorics/MAD/SplitCofinality.lean) 和 [早期迹计数](../InfinitaryCombinatorics/MAD/EarlyTraces.lean) 使 [node_escape](../InfinitaryCombinatorics/MAD/NodeEscape.lean) 得到新的正交成员和未用节点。最后一步用到 𝔰 ≤ 𝔞，未覆盖 𝔞 < 𝔰 < ℵω。

### 强 MAD 函数族的构造

- [EDStrong](../InfinitaryCombinatorics/MAD/EDStrong.lean) 对应 [Raghavan，定义 1–2、引理 14、定理 15](https://dilip-raghavan.github.io/Papers/svmadfund.pdf#page=9)。`ed_simultaneous_extension`：只要旧 ED 族大小小于 𝔟，对任意可数列避开旧族的函数，存在同一个与旧族最终不同的全函数，与每个测试函数在无穷多处相等。先把图编码为自然数集，以 `simultaneous_escape` 取正交见证，再用 `splice_active_graphs` 和备用图补全为全函数。
- `stronglyMADED_extension` 和 `stronglyMADED_of_b_eq_c`：𝔟 = 𝔠 时，任一大小小于 𝔠 的 ED 族（包括空族）都可扩成大小 𝔠 的强 MAD 函数族。`ed_schedule` 逐步保持由有限子族检验的条件，不要求 𝔠 正则。示例将**同一族**接到部分函数测试、含垂线的图 MAD 及非解析性。避开条件本身只计有限个旧函数图与有限误差，不加入垂线。不声称此处给出强 MAD 集族、very MAD 函数族或力迫模型。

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

### Analytic AD families

[Analytic](../InfinitaryCombinatorics/MAD/Analytic.lean) uses the Cantor code z ↦ {n | z(n) = 1}. The theorem `adCodes_analytic_iff_closed_projection` identifies Mathlib's `MeasureTheory.AnalyticSet` with projection of a closed subset of 2^ω × ω^ω, including the empty case. For **every** positive s, `analytic_nowhereMAD` gives an infinite t ⊆ s meeting each member of the analytic AD family only finitely. Thus I(A) is Fréchet (`analytic_frechet`); an infinite MAD family cannot be analytic or Borel (`not_mad_of_analytic`, `not_mad_of_borel`).

The proof uses choice. Given s, choose an ultrafilter containing s and disjoint from I(A). On a Polish parameter space remove all open pieces for which a countable list of ultrafilter-small envelopes covers each member by a single envelope (`Analytic.closed_core`). In any remaining closed core the support of every nonempty open piece belongs to the ultrafilter. Baire category on the square makes pairs with infinite overlap dense (`Analytic.dense_infinite_inter`). Almost disjointness and continuity force a constant value, contradicting large support on any nonempty core. The resulting countable envelopes are small in the **ultrafilter dual**, not necessarily in I(A). `Analytic.escape` takes a pseudointersection of their complements together with s and intersects it with s. This does not formalize the choiceless tree proof.

### Traces and local escape for families of functions

[Raghavan, §§1–2](https://arxiv.org/pdf/0711.4400#page=3), Convention 3, Definitions 5–9, Lemmas 5–7, Theorem 3 and Corollaries 1–3. Names below are in `MADTheory`.

- `EDTrace`: `edTrace` tests the infinite graph slices on each total graph via `MaximalOn`. A finite trace family is allowed. `mem_edTrace_iff_agreement` spells out the equivalent test on every infinite restriction. `vanDouwen_of_trace_hits` only needs a test family in the trace meeting all infinite partial functions. Two distinct fillers yield `StronglyMADED.partial`, one witness for every positive partial function in a sequence.
- `EDLocal`: `trivial_trace_iff_graph_nowhereMAD` gives both directions for every ED family. `splice_active_graphs` allocates distinct inputs to countably many active graphs, infinitely often for each graph. If there are only finitely many active graphs, remove them directly. Here the ideal contains finite sets and is generated by graphs alone, with no vertical lines.
- `EDAnalytic`: continuous coding from Baire to Cantor space feeds the analytic AD theorem. `analytic_graph_escape` handles arbitrary positive sets of pairs, not only partial functions. An analytic ED family has trivial trace. Van Douwen and strongly MAD families of functions cannot be analytic. Ordinary maximal ED families are **not** ruled out; see [Horowitz–Shelah](https://arxiv.org/abs/1605.07123).

### Reusable steps

[Bookkeeping](../InfinitaryCombinatorics/MAD/Bookkeeping.lean) schedules persistent requirements on the initial ordinal of 𝔠 and preserves pairwise constraints even for singular 𝔠. [Escape](../InfinitaryCombinatorics/MAD/Escape.lean) extracts an orthogonal subset from a positive set with fewer than 𝔞 infinite traces. Below 𝔟 one common bound supports simultaneous diagonalization.

For 𝔰 ≤ 𝔞, use a sequence of 𝔰 positive splitters. Each old member rules out at most one branch. Along a fresh branch, take a positive diagonal and bound the countably many indices below 𝔰. Counting earlier traces leaves fewer than 𝔰, hence fewer than 𝔞. [NodeEscape](../InfinitaryCombinatorics/MAD/NodeEscape.lean) produces an orthogonal member with a fresh label. The argument leaves 𝔞 < 𝔰 < ℵω untreated.

### Constructing strongly MAD families of functions

- [EDStrong](../InfinitaryCombinatorics/MAD/EDStrong.lean) covers [Raghavan, Definitions 1–2, Lemma 14 and Theorem 15](https://dilip-raghavan.github.io/Papers/svmadfund.pdf#page=9). For an ED family of size below 𝔟 and a sequence of functions avoiding it, `ed_simultaneous_extension` finds **one total function** eventually different from every old one but agreeing infinitely often with each test. It codes graphs by sets of naturals, uses `simultaneous_escape`, and thins the resulting orthogonal set by `splice_active_graphs` with a safe fallback.
- `stronglyMADED_extension` and `stronglyMADED_of_b_eq_c`: under 𝔟 = 𝔠 any ED seed smaller than 𝔠, even the empty seed, extends to a strongly MAD family of functions of size 𝔠. `ed_schedule` handles finite-character side conditions without a regularity hypothesis. Examples give partial-function tests, a MAD of graphs with columns, and nonanalyticity for the **same** family. Avoidance itself uses only finite unions of graphs and finite errors, not columns. No claim about strongly MAD sets, very MAD functions or forcing models here.

### Functions, spectrum and topology

- [VanDouwen](../InfinitaryCombinatorics/MAD/VanDouwen.lean) spends one reserve function per task to construct a continuum-sized eventually different family meeting every infinite partial function infinitely often, without cardinal hypotheses. [Graphs](../InfinitaryCombinatorics/MAD/Graphs.lean) gives the subtype-domain version and the characterization by maximality of the graphs together with all vertical columns.
- [Spectrum](../InfinitaryCombinatorics/MAD/Spectrum.lean) proves minimum 𝔞, maximum 𝔠 and closure under countable suprema. Refining each member a of a MAD family A by a MAD family of size κₐ realizes max(|A|, supₐ κₐ).
- In [Ψ(A)](../InfinitaryCombinatorics/MAD/Psi.lean), a set of natural numbers has compact closure exactly when it belongs to I(A). Tightness means a single compact set meets every term of any sequence of such sets with noncompact closures infinitely often. The [classical application](../Formalizations/Classics/Psi.lean) uses the open-family criterion for pseudocompactness.

## 参考文献 · References

- [A. R. D. Mathias, *Happy families*](https://doi.org/10.1016/0003-4843(77)90006-7), Annals of Mathematical Logic 12 (1977), 59–111. Definition 0.4 and Corollary 4.7.
- [A. Törnquist, *Definability and almost disjoint families*](https://arxiv.org/abs/1503.07577v2), §2.1, Theorem 2.1 and Lemma 2.2. The diagonal step is related; the formal proof uses ultrafilters instead of the ZF + DC tree argument.
- [Mildenberger, Raghavan & Steprāns](https://arxiv.org/abs/1204.1810) · 𝔰 ≤ 𝔞.
- [Shelah](https://arxiv.org/abs/0904.0816) · The stronger small-splitting-number problem.
- [Raghavan](https://arxiv.org/abs/0711.4400) · Van Douwen families.
- [Topology by Example](TopologyByExample.md) · Ψ topology and the MAD ideal.
