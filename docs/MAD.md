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

### MAD 理想在 Katětov 序中的位置

- `MAD/FiniteSquare`：[Kwela，命题 2.5(b)、2.6 的 Fin² 项](https://mat.ug.edu.pl/~akwela/papers/Unboring_ideals.pdf#page=5)。Fin² 是只有有限多个无穷截面的集合组成的理想。对可数底集上的真理想 J，Fin² ≤K J、Fin² ≤KB J、Fin² ⊑ J 和 J 不是弱 P 理想等价。`CopyBelow I J` 用双射把 I 的小集拉回为 J 的小集，不要求反方向。[Brendle 等，引理 9、10](https://arxiv.org/pdf/2206.14936#page=4)：Fin² 是 SS，SS 沿 ≤K 向上传递。
- `MAD/Katetov`：[Guzmán，导言与引理 10、11](https://doi.org/10.1017/jsl.2023.25)，[Chodounský–Guzmán，命题 33 前](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=11)。`positive_diagonal` → `generated_weakP_local` 处理所有正集限制；`exists_equiv_almostMatching` 与有限迹给出双射上界。`mad_sandwich`：Fin ⊑ I(A) ⊑ Fin²，两处反向连普通 Katětov 约化都不成立。`small_mad_extension`：每个含有限集的真 tall 理想中，任意由小集组成的 AD 初始族都可扩张为小集组成的 MAD，故这些 MAD 理想在 tall 理想中共初。这里不主张 Katětov 极大性或顶元。

### 弱 tight 的 WT 判据

`MAD/WeakTightIdeal`、`WeakTightTest`、`WeakTightBorel` 形式化 [Brendle–Guzmán–Hrušák–Raghavan](https://arxiv.org/pdf/2206.14936#page=10) 定义 23(3)、25，命题 26、引理 27、推论 28。WT 的每列均为 Fin²-小，且只有有限多列无穷。实证其 Borel 编码和弱 P 性，故 WT 严格低于 Fin²。

对无穷 AD 族 𝒜，弱 tight 等价于 I(𝒜) ≰K WT。反向用全体行上的单射选取，允许原测试集相互重叠；有限迹时另取正交尾，故无需先假设极大性。失败时甚至可给出双射单向约化，不是理想同构。仅测试 Borel 理想的 Fin²-like 条件就足以推出 𝒜 弱 tight；并非对任意理想作此断言。

### 强 tight 与 raving

`MAD/StrongTightIdeal` 和 `MAD/Raving` 对照 [Brendle–Guzmán–Hrušák–Raghavan](https://arxiv.org/pdf/2206.14936#page=7) 定义 18、引理 20(1–2) 及 [Chodounský–Guzmán](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=18) 定义 53、71 和引理 72。强 tight 的各行可以是小集，但每个旧小集只准模有限包含有限多行；结论是每行命中**一点**。只有普通正集测试才通过遍历所有尾部得到逐行无穷交。raving 的最终命中版本允许有限多空行，在各行非空时等价于逐行包含一个有限块，不能把空行与含空块的行混为一谈。

对含所有有限集的真理想，raving 同时推出 Shelah–Steprāns 和强 tight，两者各推出 tight，进而弱 tight 并排除 WT 约化。raving 和 tight 沿 Katětov 向上传递，强 tight 在这里用 Katětov–Blass；强 tight 不是函数族的 strongly MAD。

### 可数逼近与 raving 扩张

`MAD/RavingPacking.lean` 提取 [Brendle–Guzmán–Hrušák–Raghavan 命题 34](https://arxiv.org/pdf/2206.14936#page=13) 和 [Chodounský–Guzmán 命题 74](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=18) 的可数对角步骤。对通用 γ 序列，选出的整块最终避开每个旧成员。整并若有限，则已在理想内，不能当作新的无穷成员。

`MAD/RavingExtension.lean`：CH 下，每个可数无穷 AD 种子都可扩张到同一大小为 𝔠 的 raving、完全可分 MAD。用单点行避开越来越长的初段，排除仅有有限响应的可能。本模块只作地宇宙递归，不把它当成 P-MAD 泛族定理、参数化钻石或 𝔭=𝔠 的结论。

### P-MAD 的泛族

`Forcing/PMad.lean`、`PMadNames.lean`、`PMadRaving.lean`：[Brendle–Guzmán–Hrušák–Raghavan 命题 34](https://arxiv.org/pdf/2206.14936#page=13) 和 [Chodounský–Guzmán 命题 74](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=18)。以可数无穷 AD 族按反包含排序，证明其可数闭性，在已有 Boolean 完成中定义泛并的成员真值。`ground_cover`、`small_eq` 分别给出实数名的地面读取与生成理想有限并模有限的公式。对任意子集名证明极大性，对任意有限块行表名证明 `gammaValue X ≤ packedValue X`，不是仅对地面行或顶元强迫有效。此处不用 CH，也没有在地面假定存在泛滤子。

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

### Countable approximations and raving extensions

`MAD/RavingPacking.lean` extracts the countable diagonal step of [Brendle–Guzmán–Hrušák–Raghavan, Proposition 34](https://arxiv.org/pdf/2206.14936#page=13) and [Chodounský–Guzmán, Proposition 74](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=18). The selected blocks of a universal γ-sequence eventually avoid each old member. A finite union of the selected blocks is already small, not a new infinite member.

`MAD/RavingExtension.lean`: under CH every countably infinite AD seed extends to a continuum-sized raving, completely separable MAD. Singleton rows escaping longer and longer initial segments rule out merely finite responses. This is a ground construction, not a proof here about the P-MAD generic family, parametrized diamonds, or 𝔭=𝔠.

### Generic family for P-MAD

`Forcing/PMad.lean`, `PMadNames.lean`, `PMadRaving.lean`: [Brendle–Guzmán–Hrušák–Raghavan, Proposition 34](https://arxiv.org/pdf/2206.14936#page=13) and [Chodounský–Guzmán, Proposition 74](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=18). Prove countable closure for countably infinite AD families ordered by reverse inclusion, and use variable membership in their generic union in the existing Boolean completion. `ground_cover` reads subset names locally and `small_eq` identifies the ideal as finite unions modulo finite errors. Maximality uses arbitrary subset names; `gammaValue X ≤ packedValue X` treats arbitrary Boolean tables of finite blocks on the part where the test holds, not just ground rows or tests forced by the top. No CH or generic filter in the ground universe is assumed.

### Functions, spectrum and topology

- [VanDouwen](../InfinitaryCombinatorics/MAD/VanDouwen.lean) spends one reserve function per task to construct a continuum-sized eventually different family meeting every infinite partial function infinitely often, without cardinal hypotheses. [Graphs](../InfinitaryCombinatorics/MAD/Graphs.lean) gives the subtype-domain version and the characterization by maximality of the graphs together with all vertical columns.
- [Spectrum](../InfinitaryCombinatorics/MAD/Spectrum.lean) proves minimum 𝔞, maximum 𝔠 and closure under countable suprema. Refining each member a of a MAD family A by a MAD family of size κₐ realizes max(|A|, supₐ κₐ).
- In [Ψ(A)](../InfinitaryCombinatorics/MAD/Psi.lean), a set of natural numbers has compact closure exactly when it belongs to I(A). Tightness means a single compact set meets every term of any sequence of such sets with noncompact closures infinitely often. The [classical application](../Formalizations/Classics/Psi.lean) uses the open-family criterion for pseudocompactness.

## 参考文献 · References

- [Mildenberger, Raghavan & Steprāns](https://arxiv.org/abs/1204.1810) · 𝔰 ≤ 𝔞.
- [Shelah](https://arxiv.org/abs/0904.0816) · The stronger small-splitting-number problem.
- [Raghavan](https://arxiv.org/abs/0711.4400) · Van Douwen families.
- [Topology by Example](TopologyByExample.md) · Ψ topology and the MAD ideal.
