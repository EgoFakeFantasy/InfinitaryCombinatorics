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

### 部分余有限轨道

[Guzmán §5](https://doi.org/10.1017/jsl.2023.25) 的定义 35、44 采用部分单射。这里以空词表示恒等，负字母只在像上有定义。以下均在 `MADTheory.Orbit` 中：

* `OrbitPoint` 将趋于无穷的序列按最终相等取商。`finite_inter` 把有限交等价为不存在共同的点，`on_image` 在非满射情形也成立。
* `OrbitWord` 定义约化词、部分图与作用，`path_iff` 和 `agreement_iff` 将点上的计算还原到自然数上的同一个词。
* `OrbitFamily` 中 `free_iff` 精确刻画任意两个不同约化词的有限重合。`Good` 另要求不同路径不能把种子相连，是比定义 44 更强的充分条件。`Good.family_ad` 给出所有**无限**像组成的几乎不交族；`orbit_orthogonal` 证明引理 45。`Covers.separable` 和 `Covers.maps` 给出引理 54 的完全可分性和作用于生成元的单射，后者可接入 Katětov 齐一性判据。

不假设逆像保持无限；这里尚不构造满足覆盖条件的轨道系统。

### 稀疏延拓

[Guzmán §5，定理 55](https://doi.org/10.1017/jsl.2023.25) 的后继步采用直接的 𝔟 论证。`OrbitScale` 中的 `MADTheory.Orbit.bounded`同时控制旧单射及其逆向，旧路径的两个端点彼此只相差有界次迭代。`thin_rows` 在每个给定无限行里选无穷多点，同时让每个比较等价类至多包含一个像点。新单射严格提升比较类。若新词形成非空约化周期，`Free.insert_fast` 证明两次返回必落在同一个像点，因而可以严格缩短周期，矛盾。

`Good.orthogonal_shift` 仅要求生成元数小于 𝔟；`Good.positive_shift` 与 `Good.positive_seed` 要求种子数也小于 𝔟。后者直接处理任意可数列正集，无需先验不交。`Good.orthogonal_rows` 给出逐行子集的并。这里使用强不变量，未声称一般 non(𝓜) 阈值的命题 46。

### 同一轨道族的连续统递归

`OrbitLimit` 中的 `MADTheory.Orbit.Good.past`把一个词的全部字母和两个种子放在同一阶段复核。由 `Good.advance`，正集里可以加入新单射，之后仍为正的各行再用同一个种子无限命中。已经变小的行在更大理想中依然小。整个递归不需要 𝔠 正则。

[定理 55](https://doi.org/10.1017/jsl.2023.25) 的构造部分：`tight_orbit_extension` 在 𝔟 = 𝔠 下，把任意大小小于 𝔠 的无限 AD 族扩成大小 𝔠 的 tight、完全可分 MAD 族。每个最终正集包含一个单射的像；该单射把每个最终生成元拉回小集，包括后加入的成员。它也给出单成员同时命中以及包含在各行并集内的保证。Katětov 极大性的最后一步要配合齐一性判据。

### Shelah–Steprāns：同时选取与力迫保持

- [Brendle–Guzmán–Hrušák–Raghavan](https://arxiv.org/pdf/2206.14936)，定义 7、命题 12、引理 17、命题 30(3) 的 SS → Random、Cohen 两项。这里不涵盖 Sacks 或 fin×fin-like 假设。
- `MAD/ShelahSteprans`：`SetIdeal.FinPositive` 要求对每个小集有一整块与之不交。`ShelahSteprans.select_nat` 的有限打包给出 `simultaneous`，即对任意可数多行，**同一**小集逐行包含无穷多块。经单点块与 `ss_iff_generated` 得到 `SS.tight`、`SS.mad`（还需无穷 AD）。
- `Forcing/RandomMad`：`Random.finite_cut` → `hitTests_positive` → `simultaneous_small`。对任意有限测度、非零布尔条件及可数多正集名字，找同一旧小集，在原条件下与各名字交无穷；不要求独立性。`mad_below_of_ss` 排除任何条件下的新正交无穷集，`ground_mad_of_ss` 同时给出 AD 与极大性。`Cohen.preserves_ss_mad` 复用 tight 保持。均不声明新模型中的最小基数。

### MAD 理想在 Katětov 序中的位置

- `MAD/FiniteSquare`：[Kwela，命题 2.5(b)、2.6 的 Fin² 项](https://mat.ug.edu.pl/~akwela/papers/Unboring_ideals.pdf#page=5)。Fin² 是只有有限多个无穷截面的集合组成的理想。对可数底集上的真理想 J，Fin² ≤K J、Fin² ≤KB J、Fin² ⊑ J 和 J 不是弱 P 理想等价。`CopyBelow I J` 用双射把 I 的小集拉回为 J 的小集，不要求反方向。[Brendle 等，引理 9、10](https://arxiv.org/pdf/2206.14936#page=4)：Fin² 是 SS，SS 沿 ≤K 向上传递。
- `MAD/Katetov`：[Guzmán，导言与引理 10、11](https://doi.org/10.1017/jsl.2023.25)，[Chodounský–Guzmán，命题 33 前](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=11)。`positive_diagonal` → `generated_weakP_local` 处理所有正集限制；`exists_equiv_almostMatching` 与有限迹给出双射上界。`mad_sandwich`：Fin ⊑ I(A) ⊑ Fin²，两处反向连普通 Katětov 约化都不成立。`small_mad_extension`：每个含有限集的真 tall 理想中，任意由小集组成的 AD 初始族都可扩张为小集组成的 MAD，故这些 MAD 理想在 tall 理想中共初。这里不主张 Katětov 极大性或顶元。

### 强 Katětov 映射与正集限制

- [Guzmán，定义 6、20，引理 10(6)、15、21、22(1–3)、26，定理 25](https://doi.org/10.1017/jsl.2023.25)。`MAD/StrongKatetov`：若 I(A) ≤K I(B)，则 |B| ≤ |A|，紧性和弱紧性从 A 传给 B。若 A 弱紧，`finite_positive_images` → `strong_repair` 只改一个 I(B) 小集就可令小集的正向像也小，无需替换 B。强约化不是全局有限对一。任何 Katětov 顶元的大小都等于 𝔞，不预设顶元存在。
- `MAD/KatetovRestriction`：`traceFamily_ideal` 把实际子类型上的无限迹生成理想与原理想限制对应起来。对偶滤子中的限制保留双向强约化。正集中至少有 𝔞 个无限迹；丢掉各纤维的可数多例外迹，得到 Mathias 的局部常值或单射定理，以及 `kb_trace`。若 A 弱紧，对任意指定的 I(B) 正集还可将原映射限制成一个正子集上的单射强约化，其与像上的两个限制理想同构（`WeaklyTight.equiv_trace`）。不是说两个族本身同构。

### Katětov 极大性与齐一性

[Guzmán §5，定义 29、命题 30](https://doi.org/10.1017/jsl.2023.25)：顶元在所有对象之上；极大元只要求其上方的对象都与它等价。齐一性指每个正限制与原理想 Katětov 等价，限制的底集是该正集本身。

`KatetovMaximal.uniform` 显式重标记正限制以便应用 ω 上的极大性。反向对弱 tight 族成立：`WeaklyTight.reverse_trace` 从给定约化及任一正集取子集，使原映射的像给出反向约化的正限制。配合齐一性，得到 `WeaklyTight.maximal_iff_uniform`。构造时可用 `uniform_of_generator_maps`，只需检查单射把生成元拉回小集。本模块不证明定理 55 的递归存在性。

### 𝔟 = 𝔠 下的 Katětov 极大扩张

[Guzmán，定理 55](https://doi.org/10.1017/jsl.2023.25)：`tight_katetov_generic` 对每个大小 < 𝔠 的无限 AD 族给出一个 tight 且 Katětov 极大的 MAD 扩张。这里的“泛存在”是任给小种子均可扩张，不指力迫泛性。极大只要求更高的 MAD 理想能反向约化，而不是在所有 MAD 理想之上。

在 `tight_katetov_extension` 中，`Orbit.tight_orbit_extension` 给出同一个族及全部生成元拉回；`uniform_of_generator_maps` 将其升级为每个正限制上的齐一性，再由 `Tight.maximal_iff_uniform` 得极大性。同一族大小 𝔠、完全可分；对可数列正集，可以挑一个成员留在并集内并与每一行无限相交。`Orbit.Covers.uniform` 独立给出引理 54。

### Tight 扩张的精确门槛

[tight 的泛存在，推论 3.4](https://doi.org/10.1017/jsl.2016.54) 与 [tight 且 Katětov 极大的泛存在，推论 58](https://doi.org/10.1017/jsl.2023.25) 分别为 `tight_generic_iff` 和 `tight_katetov_generic_iff`。二者都等价于 𝔟 = 𝔠。不把单个族的存在混同于所有小种子的可扩张性。

`tight_obstruction_rows` 直接给出大小恰为 𝔟 的无限 AD 族及一列行。每一行在任意 AD 扩张中仍为正集，但没有一个生成理想成员能与所有行无限相交。关键是让每个阻断集在当前活动行覆盖到下一活动行的函数上界；删掉有限个例外后，选择子的运行最大值将支配整个无界族。这个必要性证明不依赖 Cohen 保持定理。

### 正交行与 Cohen 不可毁灭性的泛存在

[Guzmán-González、Hrušák、Martínez-Ranero、Ramos-García，命题 3.1、定理 3.2](https://doi.org/10.1017/jsl.2016.54)。`orthogonal_rows_tfae` 对 κ ≤ 𝔠 给出六项等价。规定需命中的行无限；κ > 𝔠 时没有大小为 κ 的 AD 族，不作真空逆推。若 𝔟 ≤ κ ≤ 𝔠，`TightGrid.local_obstruction` 能在给定的可数列两两不交无限行上造出大小 κ 的 AD，每个正交集至少漏掉一整行。

`cohen_indestructible_generic_iff`：每个大小 < 𝔠 的无限 AD 均可扩为 Cohen 不可毁灭的 MAD，当且仅当 𝔟 = 𝔠。这里用一个 Cohen 实数的实际布尔完备化。`cohen_indestructible_iff_local` 核对任意条件和任意名字；`cohen_obstruction` 给出一个大小 𝔟 的种子和同一个无穷名字，强迫它与每个地模 AD 扩张中的每个成员交有限。证明在稠密初段序列的各组后继行上放置局部阻断族，直接读布尔值；不把这里的证明当作原文中关于 ℚ 上无处稠密理想的另一个等式。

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

### Strong Katětov maps and positive restrictions

- [Guzmán, Definitions 6 and 20, Lemmas 10(6), 15, 21, 22(1–3), 26 and Theorem 25](https://doi.org/10.1017/jsl.2023.25). `MAD/StrongKatetov`: on MAD ideals I(A) ≤K I(B) implies |B| ≤ |A| and transfers tightness and weak tightness to B. For A weakly tight, `finite_positive_images` → `strong_repair` changes the map on an I(B)-small set so that direct images of small sets are small, without replacing B. This is not a global finite-to-one condition. Any Katětov top has size 𝔞; no existence is assumed.
- `MAD/KatetovRestriction`: `traceFamily_ideal` identifies the generated ideal on the actual subtype with the restricted ideal. A dual-large restriction preserves both strong reductions. At least 𝔞 many traces on a positive set are infinite; discarding countably many exceptional traces on individual fibers gives Mathias's local constant-or-injective theorem and `kb_trace`. For weakly tight A, inside **every** positive domain the given map is a strong injection on a further positive subset. It identifies the restricted ideals there and on the image (`WeaklyTight.equiv_trace`), not necessarily the families themselves.

### Katětov maximality and uniformity

[Guzmán §5, Definition 29 and Proposition 30](https://doi.org/10.1017/jsl.2023.25): a top lies above every MAD ideal; a maximal element only requires every MAD ideal above it to reduce back. Uniformity means equivalence to each positive restriction on its actual carrier.

`KatetovMaximal.uniform` explicitly relabels a positive restriction to apply maximality on ω. Conversely, `WeaklyTight.reverse_trace` thins any prescribed positive set so the image under the given map supports a reverse reduction. Uniformity then gives `WeaklyTight.maximal_iff_uniform`. For constructions, `uniform_of_generator_maps` tests the pullbacks of generators under injections. This module does not assert the existence theorem in Theorem 55.

### Partial cofinitary orbits

[Guzmán §5](https://doi.org/10.1017/jsl.2023.25), Definitions 35 and 44: the empty word denotes the identity and a negative letter acts only on the range. In `MADTheory.Orbit`:

* `OrbitPoint` identifies sequences escaping finite sets modulo eventual equality. By `finite_inter`, finite intersection means no common point. The image formula `on_image` needs no surjectivity.
* `OrbitWord` treats reduced words, concrete partial graphs and their actions. Theorems `path_iff` and `agreement_iff` relate points to the very same words on ℕ.
* In `OrbitFamily`, `free_iff` characterizes finite agreement of distinct reduced words. The additional seed separation in `Good` is a stronger sufficient invariant than Definition 44. Theorem `Good.family_ad` handles all **infinite** images, and `orbit_orthogonal` gives Lemma 45. Theorems `Covers.separable` and `Covers.maps` supply complete separability and the generator-level injections of Lemma 54 for the Katětov uniformity test.

Preimages need not be infinite. This step does not yet construct a covering orbit system.

### Sparse extensions

For the successor steps of [Guzmán §5, Theorem 55](https://doi.org/10.1017/jsl.2023.25), we use bounding directly. In `OrbitScale`, `bounded` controls old injections and their inverses at once, so endpoints of old paths are comparable in both directions by finite iterates. Theorem `thin_rows` hits each prescribed infinite row infinitely often while separating range points into distinct comparison classes. A fast new injection moves strictly upwards. The proof of `Free.insert_fast` shortens every hypothetical nonempty reduced cycle by identifying two returns to the same range point.

Theorem `Good.orthogonal_shift` requires fewer than 𝔟 generators; `Good.positive_shift` and `Good.positive_seed` also bound the seed size by < 𝔟. The latter handles arbitrary countable lists of positive sets, without disjointness. Theorem `Good.orthogonal_rows` gives the rowwise union formulation. The invariant is stronger than niceness; this is not a claim at the general non(𝓜) threshold of Proposition 46.

### Continuum recursion for a single orbit family

In `OrbitLimit`, `Good.past` captures both seeds and every letter of a finite word at one stage. Theorem `Good.advance` first adds the injection for a positive set, then adds a common seed for the rows if all are still positive. Small sets remain small. No regularity of 𝔠 is needed.

Construction in [Theorem 55](https://doi.org/10.1017/jsl.2023.25): under 𝔟 = 𝔠, `tight_orbit_extension` extends any infinite AD seed of size < 𝔠 to a single tight, completely separable MAD family of size 𝔠. Every final positive set contains the range of an injection pulling **all final generators**, even those added later, back to small sets. One member hits all positive rows infinitely often while staying inside their union. The final Katětov maximality implication uses the uniformity criterion.

### Katětov-maximal extensions under 𝔟 = 𝔠

[Guzmán, Theorem 55](https://doi.org/10.1017/jsl.2023.25): `tight_katetov_generic` extends every infinite AD family of size < 𝔠 to a tight Katětov-maximal MAD family. Generic existence means extension of each small seed, not forcing genericity. Maximality means every MAD ideal above the result reduces back, not that the result lies above all MAD ideals.

In `tight_katetov_extension`, `Orbit.tight_orbit_extension` supplies the family with all generator pullbacks. The criterion `uniform_of_generator_maps` yields uniformity on the actual positive restrictions, then `Tight.maximal_iff_uniform` yields maximality. The same family has size 𝔠, is completely separable and supplies one member inside the union meeting every row of a countable positive list infinitely often. Theorem `Orbit.Covers.uniform` gives the separate orbit criterion of Lemma 54.

### Exact thresholds for generic tight extensions

[`tight_generic_iff`, Corollary 3.4](https://doi.org/10.1017/jsl.2016.54) and [`tight_katetov_generic_iff`, Corollary 58](https://doi.org/10.1017/jsl.2023.25) both characterize 𝔟 = 𝔠. These are statements about extending every small seed, not the existence of one example.

`tight_obstruction_rows` constructs an infinite AD seed of size exactly 𝔟 with fixed rows positive in every AD extension. No member of the resulting ideal can meet all rows infinitely. On each active row a blocker looks ahead to the function envelope on its next active row. After finitely many exceptional blockers have been removed, the running maximum of a selector would bound the original unbounded family. This direct necessity argument is independent of Cohen preservation.

### Orthogonal rows and generic Cohen indestructibility

[Guzmán-González, Hrušák, Martínez-Ranero and Ramos-García, Proposition 3.1 and Theorem 3.2](https://doi.org/10.1017/jsl.2016.54). The six-way equivalence `orthogonal_rows_tfae` assumes κ ≤ 𝔠 and uses infinite rows for hitting tests. For κ > 𝔠 there is no AD family of size κ on ℕ. If 𝔟 ≤ κ ≤ 𝔠, `TightGrid.local_obstruction` places a size-κ AD family on any given disjoint infinite rows so that each orthogonal set misses an entire row.

`cohen_indestructible_generic_iff` characterizes extension of every small infinite AD seed to a Cohen-indestructible MAD by 𝔟 = 𝔠. This is the actual Boolean completion for one Cohen real. `cohen_indestructible_iff_local` checks arbitrary conditions and names. `cohen_obstruction` supplies one size-𝔟 seed and one infinite name forced almost disjoint from every member of every ground-model AD extension. The direct proof puts local blockers on the successor rows of a tail-dense sequence of prefixes. It does not claim the paper’s separate computation for the nowhere dense ideal on ℚ.

### Functions, spectrum and topology

- [VanDouwen](../InfinitaryCombinatorics/MAD/VanDouwen.lean) spends one reserve function per task to construct a continuum-sized eventually different family meeting every infinite partial function infinitely often, without cardinal hypotheses. [Graphs](../InfinitaryCombinatorics/MAD/Graphs.lean) gives the subtype-domain version and the characterization by maximality of the graphs together with all vertical columns.
- [Spectrum](../InfinitaryCombinatorics/MAD/Spectrum.lean) proves minimum 𝔞, maximum 𝔠 and closure under countable suprema. Refining each member a of a MAD family A by a MAD family of size κₐ realizes max(|A|, supₐ κₐ).
- In [Ψ(A)](../InfinitaryCombinatorics/MAD/Psi.lean), a set of natural numbers has compact closure exactly when it belongs to I(A). Tightness means a single compact set meets every term of any sequence of such sets with noncompact closures infinitely often. The [classical application](../Formalizations/Classics/Psi.lean) uses the open-family criterion for pseudocompactness.

## 参考文献 · References

- [Mildenberger, Raghavan & Steprāns](https://arxiv.org/abs/1204.1810) · 𝔰 ≤ 𝔞.
- [Shelah](https://arxiv.org/abs/0904.0816) · The stronger small-splitting-number problem.
- [Raghavan](https://arxiv.org/abs/0711.4400) · Van Douwen families.
- [Topology by Example](TopologyByExample.md) · Ψ topology and the MAD ideal.
