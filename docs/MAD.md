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

### Shelah–Steprāns：同时选取与力迫保持

- [Brendle–Guzmán–Hrušák–Raghavan](https://arxiv.org/pdf/2206.14936)，定义 7、命题 12、引理 17、命题 30(3) 的 SS → Random、Cohen 两项。这里不涵盖 Sacks 或 fin×fin-like 假设。
- `MAD/ShelahSteprans`：`SetIdeal.FinPositive` 要求对每个小集有一整块与之不交。`ShelahSteprans.select_nat` 的有限打包给出 `simultaneous`，即对任意可数多行，**同一**小集逐行包含无穷多块。经单点块与 `ss_iff_generated` 得到 `SS.tight`、`SS.mad`（还需无穷 AD）。
- `Forcing/RandomMad`：`Random.finite_cut` → `hitTests_positive` → `simultaneous_small`。对任意有限测度、非零布尔条件及可数多正集名字，找同一旧小集，在原条件下与各名字交无穷；不要求独立性。`mad_below_of_ss` 排除任何条件下的新正交无穷集，`ground_mad_of_ss` 同时给出 AD 与极大性。`Cohen.preserves_ss_mad` 复用 tight 保持。均不声明新模型中的最小基数。

### 从指定的 AD 族扩张到 Shelah–Steprāns MAD

`MAD/ShelahStepransExtension.lean`：[Brendle–Guzmán–Hrušák–Raghavan 命题 45](https://arxiv.org/pdf/2206.14936#page=15)。`ss_escape` 把有限集提升的正族无重复枚举；避开每个旧成员的块指标构成中心族，故 < 𝔭 个约束时可选无穷多个不同块，其整并与所有旧成员几乎不交。`ss_extension` 在 𝔭=𝔠 下扩张任意大小 < 𝔠 的无限 AD 族。每个正块族都有一个实际成员包含其中无穷多块且不超出其并，故同一 MAD 完全可分、大小为 𝔠。例子直接接入 Random 保持；不据此声称 raving。

### MAD 理想在 Katětov 序中的位置

- `MAD/FiniteSquare`：[Kwela，命题 2.5(b)、2.6 的 Fin² 项](https://mat.ug.edu.pl/~akwela/papers/Unboring_ideals.pdf#page=5)。Fin² 是只有有限多个无穷截面的集合组成的理想。对可数底集上的真理想 J，Fin² ≤K J、Fin² ≤KB J、Fin² ⊑ J 和 J 不是弱 P 理想等价。`CopyBelow I J` 用双射把 I 的小集拉回为 J 的小集，不要求反方向。[Brendle 等，引理 9、10](https://arxiv.org/pdf/2206.14936#page=4)：Fin² 是 SS，SS 沿 ≤K 向上传递。
- `MAD/Katetov`：[Guzmán，导言与引理 10、11](https://doi.org/10.1017/jsl.2023.25)，[Chodounský–Guzmán，命题 33 前](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=11)。`positive_diagonal` → `generated_weakP_local` 处理所有正集限制；`exists_equiv_almostMatching` 与有限迹给出双射上界。`mad_sandwich`：Fin ⊑ I(A) ⊑ Fin²，两处反向连普通 Katětov 约化都不成立。`small_mad_extension`：每个含有限集的真 tall 理想中，任意由小集组成的 AD 初始族都可扩张为小集组成的 MAD，故这些 MAD 理想在 tall 理想中共初。这里不主张 Katětov 极大性或顶元。

### 弱 tight 的 WT 判据

`MAD/WeakTightIdeal`、`WeakTightTest`、`WeakTightBorel` 形式化 [Brendle–Guzmán–Hrušák–Raghavan](https://arxiv.org/pdf/2206.14936#page=10) 定义 23(3)、25，命题 26、引理 27、推论 28。WT 的每列均为 Fin²-小，且只有有限多列无穷。实证其 Borel 编码和弱 P 性，故 WT 严格低于 Fin²。

对无穷 AD 族 𝒜，弱 tight 等价于 I(𝒜) ≰K WT。反向用全体行上的单射选取，允许原测试集相互重叠；有限迹时另取正交尾，故无需先假设极大性。失败时甚至可给出双射单向约化，不是理想同构。仅测试 Borel 理想的 Fin²-like 条件就足以推出 𝒜 弱 tight；并非对任意理想作此断言。

### 强 tight 与 raving

`MAD/StrongTightIdeal` 和 `MAD/Raving` 对照 [Brendle–Guzmán–Hrušák–Raghavan](https://arxiv.org/pdf/2206.14936#page=7) 定义 18、引理 20(1–2) 及 [Chodounský–Guzmán](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=18) 定义 53、71 和引理 72。强 tight 的各行可以是小集，但每个旧小集只准模有限包含有限多行；结论是每行命中**一点**。只有普通正集测试才通过遍历所有尾部得到逐行无穷交。raving 的最终命中版本允许有限多空行，在各行非空时等价于逐行包含一个有限块，不能把空行与含空块的行混为一谈。

对含所有有限集的真理想，raving 同时推出 Shelah–Steprāns 和强 tight，两者各推出 tight，进而弱 tight 并排除 WT 约化。raving 和 tight 沿 Katětov 向上传递，强 tight 在这里用 Katětov–Blass；强 tight 不是函数族的 strongly MAD。

### 强 tight 的有限重数刻画与 Katětov 传递

`MAD/StrongTightRows` 证明 [BGHR](https://arxiv.org/pdf/2206.14936#page=8) 引理 19。每行选择一个父 MAD 成员，只要求每个成员被用有限次，不能要求全局单射。证明将每行压成可数样本，再极大化按行号截断的编码；对任意 AD 族还可把未被无限迹覆盖的行单独处理，获得每个小集只有有限多行与之无穷交的细化。

`MAD/StrongTightKatetov` 证明引理 20(3)。任意 Katětov 映射可使某些行变成有限集，但在细化后只有有限多个这种例外：在每个例外行内部取无限纤维，用源理想的 tall 性检测，最后只补有限个点。证明只要求源理想容许且强 tight、目标由 AD 族生成，不把一般 Katětov 映射当成有限对一。

### 强 tight 的基数界与扩张

`MAD/StrongTightBounds` 和 `MAD/StrongTightExtension` 对应 [BGHR](https://arxiv.org/pdf/2206.14936#page=13) 命题 39、引理 46、命题 47。强 tight MAD 的大小至少为 𝔡：按有限多父成员之并定义末迹函数，逐行尾截同时消去有限误差和无穷迹例外。反向扩张先做有限重数的行细化；在 |A| < 𝔟 时，每个旧成员各自只有有限多例外行，其余各行的最后相交点可模有限同时上界化。取超过该界且随行号逃逸的选择，得到无穷正交集。

故 𝔟 = 𝔠 时每个大小 < 𝔠 的无穷 AD 种子均可扩成大小 𝔠 的强 tight、完全可分 MAD，每个强测试都有族中真实成员作见证，且该成员包含于各行之并。原文的 𝔭 上界和 𝔭 = 𝔠 由 𝔭 ≤ 𝔱 ≤ 𝔥 ≤ 𝔟 接入。不是对 raving 的存在性断言。

### 一次扩张同时满足两类测试

`MAD/SimultaneousExtension.lean` 的 `MADTheory.simultaneousSSStrong` 把
[Brendle–Guzmán–Hrušák–Raghavan 的命题 45 与 47](https://arxiv.org/pdf/2206.14936#page=15)
所用的两种扩张步骤编入**同一次递归**。假设 𝔭 = 𝔠，给定大小小于 𝔠 的无穷 AD 族，
得到包含它且大小为 𝔠 的完全可分 MAD 族 D。对最终的 I(D)，每个强紧性测试都由 D 的
某个成员逐行命中，每个正有限块族都有 D 的某个成员包含其中无穷多个整块；
两类见证各自包含在相应的并集内。这里的联合结论是对两个构造的应用，不是对原文的逐字引用。
例子把同一 D 代入 Cohen 和有限测度随机力迫的单次保持结论，不涉及两者的乘积或迭代。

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

### Shelah–Steprāns selection and forcing preservation

- [Brendle–Guzmán–Hrušák–Raghavan](https://arxiv.org/pdf/2206.14936), Definition 7, Proposition 12, Lemma 17 and the SS → Random and Cohen cases of Proposition 30(3). Not the Sacks case or the fin×fin-like hypothesis.
- `MAD/ShelahSteprans`: `SetIdeal.FinPositive` requires one **whole** block disjoint from any given small set. Finite packing in `ShelahSteprans.select_nat` gives `simultaneous`: one small set contains infinitely many blocks from each of countably many rows. Singletons and `ss_iff_generated` give `SS.tight` and `SS.mad` for infinite AD families.
- `Forcing/RandomMad`: `Random.finite_cut` → `hitTests_positive` → `simultaneous_small`. For any finite measure and countable list of positive names below a nonzero Boolean condition, one ground small set meets every name infinitely often **below that same condition**. No independence needed. `mad_below_of_ss` rules out a new infinite orthogonal set locally and `ground_mad_of_ss` supplies AD and maximality. `Cohen.preserves_ss_mad` uses the existing tight preservation. No minimality in the extension is asserted.

### Position of MAD ideals in the Katětov order

- `MAD/FiniteSquare`: [Kwela, Propositions 2.5(b) and 2.6, Fin² case](https://mat.ug.edu.pl/~akwela/papers/Unboring_ideals.pdf#page=5). Fin² allows finitely many infinite sections. On a countable carrier, for a proper ideal J the statements Fin² ≤K J, Fin² ≤KB J, Fin² ⊑ J and failure of weak P are equivalent. `CopyBelow I J` uses a bijection pulling small sets back, with no converse. [Brendle et al., Lemmas 9–10](https://arxiv.org/pdf/2206.14936#page=4): Fin² is SS and SS transfers upward along ≤K.
- `MAD/Katetov`: [Guzmán, introduction and Lemmas 10–11](https://doi.org/10.1017/jsl.2023.25), [Chodounský–Guzmán before Proposition 33](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=11). `positive_diagonal` → `generated_weakP_local` on every positive restriction; `exists_equiv_almostMatching` and finite traces give the bijective upper bound. For MAD, `mad_sandwich` gives Fin ⊑ I(A) ⊑ Fin² with neither reverse Katětov reduction. `small_mad_extension` extends any small-set AD seed inside any admissible tall ideal, hence coinitiality among tall ideals. No claim about Katětov maximality or a top element.

### The WT obstruction to weak tightness

`MAD/WeakTightIdeal`, `WeakTightTest` and `WeakTightBorel` cover [Brendle–Guzmán–Hrušák–Raghavan](https://arxiv.org/pdf/2206.14936#page=10), Definitions 23(3), 25, Proposition 26, Lemma 27 and Corollary 28. Every column is Fin²-small and only finitely many are infinite. A direct diagonal proves the weak P property; the Borel coding on ℕ is verified. WT lies strictly below Fin².

For an infinite AD family 𝒜, weak tightness is equivalent to I(𝒜) ≰K WT. A single injective selection over all rows allows overlapping tests. Orthogonal tails handle finite traces, so maximality need not be assumed. Failure even gives a bijective pullback reduction, not an isomorphism. Testing finite-square-likeness only against Borel ideals already suffices for this implication, which is not asserted for arbitrary ideals.

### Strong tightness and raving

`MAD/StrongTightIdeal` and `MAD/Raving` follow [Brendle–Guzmán–Hrušák–Raghavan](https://arxiv.org/pdf/2206.14936#page=7), Definition 18 and Lemma 20(1–2), and [Chodounský–Guzmán](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=18), Definitions 53, 71 and Lemma 72. Rows of a strong test may be small, but any old small set almost contains only finitely many rows. Its conclusion is **one point** in each row. Only the ordinary positive test is repeated on all tails to get infinite hits. Raving allows finitely many empty rows in the eventual version and is equivalent to covering a finite block in every row when all rows are nonempty. An empty row is not a row containing the empty block.

For proper ideals containing Fin, raving implies both Shelah–Steprāns and strong tightness, each implies tightness, hence weak tightness and no Katětov reduction to WT. Raving and tightness transfer up Katětov; the strong test here uses Katětov–Blass. This is distinct from strongly MAD families of functions.

### Finite multiplicity and strong tightness under Katětov maps

`MAD/StrongTightRows` proves [BGHR](https://arxiv.org/pdf/2206.14936#page=8), Lemma 19. A parent MAD member may serve finitely many rows; injectivity is not required. Maximize a row-truncated code on a countable sample to obtain this selector. Private tags handle uncovered rows even before maximality, yielding a refinement on which each small set has infinite trace only finitely often.

`MAD/StrongTightKatetov` proves Lemma 20(3). A Katětov map may collapse rows to finite sets. After thinning there are only finitely many collapses: take a fibre infinite within each such row and use tallness of the source ideal. Repair those rows by finitely many points. It suffices for the source ideal to be admissible and strongly tight and for the target ideal to be AD generated; no finite-to-one hypothesis on the reduction.

### Cardinal bounds and extensions for strong tightness

`MAD/StrongTightBounds` and `MAD/StrongTightExtension` treat [BGHR](https://arxiv.org/pdf/2206.14936#page=13), Proposition 39, Lemma 46 and Proposition 47. A strongly tight MAD has size at least 𝔡: use last traces for finite unions of parents and remove both finite errors and infinite-trace exceptions by late tests. For the extension step first thin the rows with finite multiplicity. Below 𝔟 each old member has finitely many exceptional rows and the remaining last intersection points are simultaneously bounded modulo finite. Choosing above that bound and the row index gives an infinite orthogonal selector.

Thus under 𝔟 = 𝔠 every infinite AD seed of size < 𝔠 extends to a continuum-sized strongly tight, completely separable MAD. Each strong test has an actual family member as witness inside the union of the rows. The stated 𝔭 threshold and 𝔭 = 𝔠 application follow via 𝔭 ≤ 𝔱 ≤ 𝔥 ≤ 𝔟. This is not an existence claim for raving families.

### Extending a prescribed family to a Shelah–Steprāns MAD

`MAD/ShelahStepransExtension.lean`: [Brendle–Guzmán–Hrušák–Raghavan, Proposition 45](https://arxiv.org/pdf/2206.14936#page=15). In `ss_escape` enumerate a positive family in the finite-set lift without repetitions. The sets of indices avoiding each old member are centered, so below 𝔭 one can select infinitely many distinct blocks whose entire union is orthogonal to every old member. Under 𝔭=𝔠, `ss_extension` extends any infinite AD family of size < 𝔠. For each positive family an actual member contains infinitely many input blocks and lies in their union, yielding complete separability and size 𝔠 for this same MAD. The examples feed it to Random preservation. No raving conclusion is asserted.

### One extension meeting both tests

`MADTheory.simultaneousSSStrong` in `MAD/SimultaneousExtension.lean` combines the steps for
[Brendle–Guzmán–Hrušák–Raghavan, Propositions 45 and 47](https://arxiv.org/pdf/2206.14936#page=15).
Assume 𝔭 = 𝔠. Every infinite AD family of size below 𝔠 extends to **one** completely separable MAD
family D of size 𝔠. For the final ideal I(D), each strong test has a member of D meeting every
row and each positive family of finite blocks has a member of D containing infinitely many whole
blocks. In both cases the witness stays inside the union of that test. This joint form is a
consequence of combining the constructions, not an attribution of its statement to the paper.
The consumer uses the same D for Cohen and finite-measure random preservation separately, not
for a product or an iteration.

### Functions, spectrum and topology

- [VanDouwen](../InfinitaryCombinatorics/MAD/VanDouwen.lean) spends one reserve function per task to construct a continuum-sized eventually different family meeting every infinite partial function infinitely often, without cardinal hypotheses. [Graphs](../InfinitaryCombinatorics/MAD/Graphs.lean) gives the subtype-domain version and the characterization by maximality of the graphs together with all vertical columns.
- [Spectrum](../InfinitaryCombinatorics/MAD/Spectrum.lean) proves minimum 𝔞, maximum 𝔠 and closure under countable suprema. Refining each member a of a MAD family A by a MAD family of size κₐ realizes max(|A|, supₐ κₐ).
- In [Ψ(A)](../InfinitaryCombinatorics/MAD/Psi.lean), a set of natural numbers has compact closure exactly when it belongs to I(A). Tightness means a single compact set meets every term of any sequence of such sets with noncompact closures infinitely often. The [classical application](../Formalizations/Classics/Psi.lean) uses the open-family criterion for pseudocompactness.

## 参考文献 · References

- [Mildenberger, Raghavan & Steprāns](https://arxiv.org/abs/1204.1810) · 𝔰 ≤ 𝔞.
- [Shelah](https://arxiv.org/abs/0904.0816) · The stronger small-splitting-number problem.
- [Raghavan](https://arxiv.org/abs/0711.4400) · Van Douwen families.
- [Topology by Example](TopologyByExample.md) · Ψ topology and the MAD ideal.
