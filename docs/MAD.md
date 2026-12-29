# MAD 族的构造与应用 · MAD constructions and applications

[中文](#中文) | [English](#english)

## 中文

[覆盖与星选择](InnerModel.md)把 Ψ 空间的两个普通星选择判据推广到任意大小共尾度不可数的 AD 族。纯 SSH 版本见 [PsiStarSSH](../InfinitaryCombinatorics/MAD/PsiStarSSH.lean)。

原生入口为 `import InfinitaryCombinatorics.MAD`。有限相交性见 [FI 接口](../InfinitaryCombinatorics/MAD/FinIntersection.lean)、[下界](../InfinitaryCombinatorics/MAD/FinIntersectionLower.lean)与[双射搬运](../InfinitaryCombinatorics/MAD/FamilyTransport.lean)。[R0 原论文证明与快照](../Papers/Formalizations/R0/README.md)另列。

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

### Mathias–Příkrý 力迫与旧 MAD

[Chodounský–Guzmán，第 2–3 页及命题 70 前](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=3)，[Brendle 等，命题 22 前](https://arxiv.org/pdf/2206.14936#page=9)，[Guzmán–Hrušák–Martínez-Celis，§1](https://www.matmor.unam.mx/~michael/preprints_files/GuzmanHrusakMartinez.pdf#page=1)。使用生成理想 I(B) 的对偶滤子，不是任意正集作储备的版本。命名空间 `Forcing.MadMathias`。

- `MadMathias`：有限茎和其上方的储备，均位于给定的 u 内。储备在 u 中余小；`normalize` 把给定储备收窄到茎上方。相同茎构成中心集，故 σ-中心，布尔完备化满足 ccc。`possible` 精确读出每个条件可能加入的点。
- `MadMathiasImage`：茎并名字在 u 内，恰在 u 正时无穷。对任意旧集 s，`finite_iff` 与 `meets_iff` 分别判定与 s 有限交、无穷交的真值为顶，判据是 u ∩ s 属于、不属于 I(B)。`destroys` 因而给出破坏旧 MAD 的具体名字。
- `MadMathiasReduction`：对任意旧函数 f，像与 s 有限交当且仅当去掉 s 的一个有限子集后，逆像在 u 上小。u = ℕ 时，额外要求有限集逆像小（或有限）分别得到 `katetov_iff` 和 `katetovBlass_iff`。无纤维条件且目标 A 是 MAD 时，`image_iff_local_reduction` 恰需在 u 的某个正子集上有约化。这里只刻画地模函数给出的直接像，不涵盖任意名字，也未由 ccc 推出保不支配性。

### Shelah–Steprāns：同时选取与力迫保持

- [Brendle–Guzmán–Hrušák–Raghavan](https://arxiv.org/pdf/2206.14936)，定义 7、命题 12、引理 17、命题 30(3) 的 SS → Random、Cohen 两项。这里不涵盖 Sacks 或 fin×fin-like 假设。
- `MAD/ShelahSteprans`：`SetIdeal.FinPositive` 要求对每个小集有一整块与之不交。`ShelahSteprans.select_nat` 的有限打包给出 `simultaneous`，即对任意可数多行，**同一**小集逐行包含无穷多块。经单点块与 `ss_iff_generated` 得到 `SS.tight`、`SS.mad`（还需无穷 AD）。
- `Forcing/RandomMad`：`Random.finite_cut` → `hitTests_positive` → `simultaneous_small`。对任意有限测度、非零布尔条件及可数多正集名字，找同一旧小集，在原条件下与各名字交无穷；不要求独立性。`mad_below_of_ss` 排除任何条件下的新正交无穷集，`ground_mad_of_ss` 同时给出 AD 与极大性。`Cohen.preserves_ss_mad` 复用 tight 保持。均不声明新模型中的最小基数。

### 从指定的 AD 族扩张到 Shelah–Steprāns MAD

`MAD/ShelahStepransExtension.lean`：[Brendle–Guzmán–Hrušák–Raghavan 命题 45](https://arxiv.org/pdf/2206.14936#page=15)。`ss_escape` 把有限集提升的正族无重复枚举；避开每个旧成员的块指标构成中心族，故 < 𝔭 个约束时可选无穷多个不同块，其整并与所有旧成员几乎不交。`ss_extension` 在 𝔭=𝔠 下扩张任意大小 < 𝔠 的无限 AD 族。每个正块族都有一个实际成员包含其中无穷多块且不超出其并，故同一 MAD 完全可分、大小为 𝔠。例子直接接入 Random 保持；不据此声称 raving。

### 行精化、共同下界与严格下降

- [KatetovSum](../InfinitaryCombinatorics/MAD/KatetovSum.lean) 实现 [Hrušák–García Ferreira §2，命题 2.2](https://matmor.unam.mx/~michael/reprints_files/ordering_MAD_families.pdf#page=4)。纤维和逐行精化外层 MAD，恒等映射见证向外层的约化。每个指定内层 MAD 则有实际的行单射见证强 Katětov 约化，同时给出 Katětov–Blass 约化。任意至多 𝔠 个 MAD 理想在这两种序下都有同一个大小为 𝔠 的 MAD 所给的共同下界。
- [KatetovDescent](../InfinitaryCombinatorics/MAD/KatetovDescent.lean) 证明命题 2.3 与推论 2.4。给每个候选映射保留一个不同的行，在该行上精化，使某个小集的原像在任何后续 AD 扩张中都为正。每个 MAD 都有严格更低的精化，且其下有长 𝔠⁺ 的严格下降链。正向可用有限对一映射，反向连一般映射也不行；不假设 CH 或 𝔠 正则。

### 指定共同上界的 ZFC 反链

- [KatetovCells](../InfinitaryCombinatorics/MAD/KatetovCells.lean) 和 [KatetovRefinement](../InfinitaryCombinatorics/MAD/KatetovRefinement.lean) 实现 [Hrušák–García Ferreira，命题 2.5](https://matmor.unam.mx/~michael/reprints_files/ordering_MAD_families.pdf#page=4)。每个给定 MAD 之下，都有 𝔠 个逐行精化它且两两 Katětov 不可比较的 MAD，每个也有大小 𝔠。
- 每步预留新行和受保护行，后继阶段不能重用。若受保护行已经被切分，则使用其中一个旧子行，而非把整个行误当成小集。若两行相同，则只在指定的一个颜色内切分它。结论不需 𝔰 ≤ 𝔟，也不保证弱 tight。

### Katětov 锥中的 MAD 族个数

[KatetovCones](../InfinitaryCombinatorics/MAD/KatetovCones.lean) 实现 [Hrušák–García Ferreira，命题 2.7](https://matmor.unam.mx/~michael/reprints_files/ordering_MAD_families.pdf#page=5)。固定 MAD 族 A，在 Katětov 序中与它等价的族和在其上方的族都恰有 2^|A| 个，在其下方的族恰有 2^𝔠 个。先将指定的一部分行切成两个无限行，其余行不动，直接由新族恢复选择，再用已有的逆向基数界和大小 𝔠 的精化。这里数的是实际 MAD 族，不是互不等价的度或彼此不同的理想。

### 双向 Katětov 不可比较性

- [KatetovIncomparable](../InfinitaryCombinatorics/MAD/KatetovIncomparable.lean) 给出 [Hrušák–García Ferreira，命题 2.8](https://matmor.unam.mx/~michael/reprints_files/ordering_MAD_families.pdf#page=6)：𝔟 = 𝔠 时每个 MAD 都有不可比较的 MAD。这里是对**全部映射**的 Katětov 序，而非只排除有限对一映射。若某个映射在逃逸集上为常值，也允许用旧理想中的有限集。
- 将反向要求加入标号分批递归：𝔰 ≤ 𝔟 时给定至多 𝔠 个 MAD 以及任意一个可数无穷 AD 种子，有共同避开两方向约化的弱 tight、完全可分、大小为 𝔠 的 MAD 扩张。反向使用互不交的整批无限子行，确保此后每个 AD 扩张中原像仍然正；另一方向用已有像集对角化。
- [KatetovAntichain](../InfinitaryCombinatorics/MAD/KatetovAntichain.lean) 迭代这个同时版本，得到 𝔠⁺ 个上述 MAD 构成的反链。这里没有给反链指定共同上界，不能与同一文献的无条件命题 2.5 混淆。

### 单行 Katětov 约化

[KatetovStar](../InfinitaryCombinatorics/MAD/KatetovStar.lean) 和 [KatetovStarAntichain](../InfinitaryCombinatorics/MAD/KatetovStarAntichain.lean) 对应 [Hrušák–García Ferreira 定义 5.2 与定理 5.3](https://matmor.unam.mx/~michael/reprints_files/ordering_MAD_families.pdf#page=14)。每个成员的原像须几乎包含在一个成员中，不能换成有限并。区分原文任意函数测试和单射版本，不使用前者的传递性。若源族漏掉一个自然数，常值函数对任意非空目标都通过原测试。有限修改即可见证原始测试不传递（star_omission_test）。给各行补上有限个遗漏点可保留基数和双向的恒等约化。用盖满 ω 的代表族可给出共同下界，并在任意 MAD 之下构造长 𝔠⁺ 的严格下降链和大小为 𝔠 的反链。若还要求链中各项与给定原族的比较也严格，恰须原族盖满 ω。

### Ψ 空间的连续像

[PsiOrder](../InfinitaryCombinatorics/MAD/PsiOrder.lean) 采用 [Hrušák–García Ferreira 定义 5.2](https://matmor.unam.mx/~michael/reprints_files/ordering_MAD_families.pdf#page=14)。每个连续满射 Ψ(A) → Ψ(B) 都给出从 B 的底集到 A 的底集的单射，见证单行约化和 I(A) ≤ₖ I(B)。存在固定每个自然数的连续满射，当且仅当 A 的每一行都几乎包含在 B 的某一行中。因而每个 MAD 在连续像关系下都有一个严格更低的族，也都有一条大小为 𝔠 的局部反链。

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

### Shelah–Steprāns 性与理想的开覆盖

`MAD/SSHurewicz` 形式化 [Brendle–Guzmán–Hrušák–Raghavan](https://arxiv.org/pdf/2206.14936#page=9) 定义 21 的两种有限选择与命题 22。由彼此不交的有限子族给出列选择；对每个理想小集，存在固定一列最终避开它。第 n 行只需取前 n+1 列。

`MAD/IdealCovers` 在 Cantor 空间的实际理想编码上处理任意环境开覆盖。`SetIdeal.selectCodes_iff` 把一次有限选择按指定行集的覆盖性质化为有限块选择。对真理想，这分别给出 Menger 与 Hurewicz 的充要条件；后者等价于每一点最终被每行覆盖。`SS.hurewiczCodes` 将结论用于无穷几乎不交族。覆盖论证参考 [Chodounský–Repovš–Zdomskyy](https://arxiv.org/pdf/1401.2283#page=3) 的紧性方法，采用理想而非对偶滤子的记法。此处不以组合定义代替力迫结论。

### Mathias 力迫的保无界性

`Forcing/MadMathiasReading`、`MadMathiasBlocks` 和 `MadMathiasPreservation` 在同一个 Mathias–Prikry 完备布尔代数中证明 [Chodounský–Repovš–Zdomskyy](https://arxiv.org/pdf/1401.2283#page=7) 引理 1.3、定理 1.4 的生成理想版本。对任意真生成理想，理想编码子空间为 Hurewicz，当且仅当此力迫几乎有界，当且仅当它保持每个地模无界族。无限指标集在地模函数之后选取；截断比较在指标集外填零。这里不是 ω^ω-有界性的断言。

正向按每个有限茎统一控制所有余集；反向由任一正块列构造一个布尔分割名字，同时最终支配每个旧小集的首个避让端点函数。`ss_preserves_and_destroys` 表明：无穷 AD 族满足 SS 时，同一 σ-中心力迫保留所有地模无界族，却破坏该 MAD 族的极大性。

### Canjar 判据与对偶滤子

`Forcing/MadMathiasCanjar` 用同一 Mathias 有限茎读取及首端点名字证明：真生成理想的 Menger 性当且仅当其对偶滤子的 Mathias 力迫不加支配实。若有限选择失败，一个名字以布尔值顶支配所有旧函数；若成功，每个名字都被某个固定旧函数以布尔值顶逃开。这比保持所有旧无界族的要求弱，不把 Menger 与 Hurewicz 混同。

`Forcing/MadMathiasFilter` 证明真自由滤子的余集条件与原力迫完全一致；利用逐位取反把环境开覆盖在理想编码与滤子自身编码之间双向搬运。因此 [Chodounský–Repovš–Zdomskyy](https://arxiv.org/pdf/1401.2283) 定理 1.1、1.4 的滤子原述不再要求给定 AD 生成族。

### Mathias 力迫中的旧分裂集

`Forcing/MadMathiasSplit` 在原完备布尔代数中处理任意子集名字，仅读取其无穷部分。对小于 𝔟 个名字有同一列旧区间，使每个名字在其无穷部分都与任意旧无穷子列的区间并无穷相交；取奇偶子列即得同一个旧分裂集。这用的是 Hurewicz 选择，不只是 Menger 选择。`shelah_steprans_mathias` 把 [Chodounský–Guzmán](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=18) 命题 70 的各项接在一起：同一 σ-中心力迫满足 ccc，不加未被旧集分裂的无穷集、不加支配实且几乎有界，保持所有旧无界族，但由泛实本身破坏原 MAD 的极大性。没有迭代假设或迭代结论。

### 可数逼近与 raving 扩张

`MAD/RavingPacking.lean` 提取 [Brendle–Guzmán–Hrušák–Raghavan 命题 34](https://arxiv.org/pdf/2206.14936#page=13) 和 [Chodounský–Guzmán 命题 74](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=18) 的可数对角步骤。对通用 γ 序列，选出的整块最终避开每个旧成员。整并若有限，则已在理想内，不能当作新的无穷成员。

`MAD/RavingExtension.lean`：CH 下，每个可数无穷 AD 种子都可扩张到同一大小为 𝔠 的 raving、完全可分 MAD。用单点行避开越来越长的初段，排除仅有有限响应的可能。本模块只作地宇宙递归，不把它当成 P-MAD 泛族定理、参数化钻石或 𝔭=𝔠 的结论。

### P-MAD 的泛族

`Forcing/PMad.lean`、`PMadNames.lean`、`PMadRaving.lean`：[Brendle–Guzmán–Hrušák–Raghavan 命题 34](https://arxiv.org/pdf/2206.14936#page=13) 和 [Chodounský–Guzmán 命题 74](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=18)。以可数无穷 AD 族按反包含排序，证明其可数闭性，在已有 Boolean 完成中定义泛并的成员真值。`ground_cover`、`small_eq` 分别给出实数名的地面读取与生成理想有限并模有限的公式。对任意子集名证明极大性，对任意有限块行表名证明 `gammaValue X ≤ packedValue X`，不是仅对地面行或顶元强迫有效。此处不用 CH，也没有在地面假定存在泛滤子。

### 基树与全称超空间判据

- [BaseTree](../InfinitaryCombinatorics/MAD/BaseTree.lean) 依赖 `BaseTreeWidth`。`IsBase` 在 ([ω]^ω, ⊆*) 上按 𝔥 的初始序数分层。每层是极大反链，沿树严格模有限递减；`IsBase.ancestor_order` 识别一个节点的**全部**严格前驱，次序型正好是它的层号。每个节点有 𝔠 个直接后继，全树稠密。
- `routing` → `split_requirement` → `exists_refining`：给定任意 𝔥 列稠密集，第 i 层的每个成员都模有限包含于第 i 个稠密集的某个成员。稠密集不必向下封闭。这里没有假定 𝔥 = 𝔠，得到 [Hrušák 等，定理 4.1](https://www.matmor.unam.mx/~michael/reprints_files/pseudocompactness_of_hyperspaces.pdf#page=5) 的 Balcar–Pelant–Simon 基树定理，参照 [Balcar–Doucha–Hrušák 定理 2.1](https://arxiv.org/pdf/1211.3350#page=4)；不含一般偏序类。
- `fa_iff_cofinal`、`fa_iff_cardinal`、`all_hyperspaces_iff_cofinal`、`all_hyperspaces_iff_cardinal` 接上 [Guzmán 等，定理 2.4(c)](https://arxiv.org/pdf/2004.08760v1#page=4) 和 [Corral–Rodrigues，推论 16(7)](https://arxiv.org/pdf/2309.03405v2#page=15)。每个 MAD 的 Ψ 超空间伪紧，当且仅当 𝔥 = 𝔠 且**每棵**基树有共尾分支；也当且仅当 𝔥 = 𝔠 且每棵基树有势为 𝔠 的分支。分支定义为包含极大的链，不只是一个有穷相交性质的族。

### 分配数与宽反链

- [BaseTreeWidth](../InfinitaryCombinatorics/MAD/BaseTreeWidth.lean) 复用 `PsiForcingAxiom`、`PositiveDiagonal` 与 `Invariants.Cofinality`。对 ([ω]^ω, ⊆*)，`splitting_rows` → `wide_rows` → `allocation`：𝔥 行极大反链，每个无限集都与同一行内 𝔠 个成员无限交。每个无限集的 𝔠 种颜色在该行各取一个成员，所有配对所取成员两两不同。只用 𝔥 的正则性，不假定 𝔠 正则。参看 [Balcar–Doucha–Hrušák 定理 2.1 的宽度步骤](https://arxiv.org/pdf/1211.3350#page=4)；这里不要求这些行本身构成树。
- `fa_height`：同时命中 𝔠 个稠密集的力迫公理蕴含 𝔥 = 𝔠。`bad_hyperspace_of_gap`：若 𝔥 < 𝔠，存在势为 𝔠 的 MAD 族，其 Ψ 空间的非空闭集 Vietoris 超空间不伪紧。由稠密集编码得到 [Hrušák 等，定理 4.2](https://www.matmor.unam.mx/~michael/reprints_files/pseudocompactness_of_hyperspaces.pdf#page=5) 的结论，非断言所有 MAD 族都给出反例。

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

### 单次 Miller 与 Cohen 不可毁灭性

[Brendle–Yatabe (2005)，定义 2.1.3、引理 2.2.3](https://www.matmor.unam.mx/~michael/preprints_files/brendle_yatabe.pdf#page=6)；
[Chodounský–Guzmán (2021)，命题 21](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=9) 的 Cohen 推论。
`Forcing.MadMiller` 在非空超完美树的 Boolean 完成中工作。有限串以最新项在左存储，序是子树包含。
`reading` 从原条件下的无穷名字选出分裂骨架，每个地址附加强条件和不小于深度的命中点。
`child_dense` 与 `Reading.sparse` 用真子树排除标记子骨架，允许命中早于下次分裂。
`destruction_transfer` 将非零部分上的 Miller 破坏转成单个 Cohen 实数在顶元的破坏，有限界可依赖成员及条件。
`of_cohen`、`preserves_tight` 给出 Cohen 不可毁或 tight 的 MAD 经受单次 Miller。
这里没有断言所有无界实力迫的等价判据、任意迭代保持或完整的单射读名定理。

### Miller 迹理想与 𝔡 界

[Brendle–Yatabe (2005)，定义 2.1.3(2)、引理 3.1.2、推论 3.1.3](https://www.matmor.unam.mx/~michael/preprints_files/brendle_yatabe.pdf#page=17)；
[Chodounský–Guzmán (2021)，定义 5、命题 21 和 32(2)](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=11)。
`Forcing.MadMiller.trace` 以无穷多个初段落入给定集的分支族为准，证明最终有界等价于可数个逐点有界盒覆盖。
`marked_of_positive` 一次删除全部有界锥，再从无界锥交替取标记与无穷分裂；结合读名得 Miller 破坏 ⇒ I ≤K tr(Kσ)。
`dominating_le_of_reduction` 对任意约化证明 MAD 族大小至少 𝔡，单独处理沿枝标签有界的情形。
因此 `of_lt_d` 在任意 Boolean 部分排除大小小于 𝔡 的 MAD 被单次 Miller 破坏。此界不要求 tight。

### Miller 破坏的三个判据

[Brendle–Yatabe (2005)，定理 2.4.6(i)、(v)、(vi)](https://www.matmor.unam.mx/~michael/preprints_files/brendle_yatabe.pdf#page=15)；
[Chodounský–Guzmán (2021)，命题 21](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=9)。
对 ℕ 上的可容许理想，`Forcing.MadMiller` 证明以下三者等价：
单次 Miller 在某个非零部分破坏理想；理想 ≤K tr(Kσ)；每个加入无界实数的非平凡完备 Boolean 代数均在顶元破坏它。
`digit_unbounded` 证明实际树偏序有这样的无界名。
反向 `from_unbounded` 还保留同一局部条件，收集该名所有初段的标签。
`trace_avoidance` 若失败，沿递降非零条件逐次决定一个坐标、一个超过固定界的晚坐标和一个高分初段，
得到违背地模最终界的地模路径。没有假设递降列有非零下界。
`mad_iff_trace` 在原生成理想上给出单次 Miller 不可毁的充要条件。范围是本库 `Type` 中的集合大小 Boolean 代数与名字，并非任意类力迫。

### Miller 迹的正子域与单射判据

[Brendle–Yatabe (2005)，定理 2.4.6(ii)–(v)](https://www.matmor.unam.mx/~michael/preprints_files/brendle_yatabe.pdf#page=15)。
`Forcing.MadMiller` 对任意迹正域 W 和真正以 W 为定义域的函数证明
`no_trace_iff_positive`、`no_trace_iff_positive_injective`、`no_trace_iff_injective`。
先沿分裂树构造逐次超过任意给定界的路径，由此证明读出长度递增的标记保持迹小性。
对 ℕ 上可容许理想的任意约化，`thin_injective` 先处理父地址再处理子地址，令每个新标签大于此前全部标签。
因此在这个特定目标理想下，≤K、≤KB 与存在单射约化三者等价；这不是任意目标理想的结论。
这里只证明迹的组合判据，Miller 力迫的反向构造不在本模块。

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

### Sacks 迹的正子域与单射判据

[Brendle–Yatabe (2005)，定理 2.4.5(ii)–(v)](https://www.matmor.unam.mx/~michael/preprints_files/brendle_yatabe.pdf#page=14)。
`Forcing.Sacks` 中的 `no_trace_iff_positive`、`no_trace_iff_positive_injective` 和
`no_trace_iff_injective` 分别保留任意正子域上的任意函数、单射，以及全域单射。
正子域 W 上的函数以 W 为实际定义域。`visits_perfect` 在无限次访问 W 的分支中取完美集，
`thin_trace` 在其上递归选择带标记的互不交子片，每次使标签大于所有先前标签。
这样，原迹小集的逆像仍为迹小集。对 ℕ 上可容许理想到 Sacks 迹的约化，
≤K、≤KB 与存在单射约化等价；这不是任意目标理想的结论。
这里只处理迹的组合判据，逆向力迫构造另列。

### 强 MAD 函数族的构造

- [EDStrong](../InfinitaryCombinatorics/MAD/EDStrong.lean) 对应 [Raghavan，定义 1–2、引理 14、定理 15](https://dilip-raghavan.github.io/Papers/svmadfund.pdf#page=9)。`ed_simultaneous_extension`：只要旧 ED 族大小小于 𝔟，对任意可数列避开旧族的函数，存在同一个与旧族最终不同的全函数，与每个测试函数在无穷多处相等。先把图编码为自然数集，以 `simultaneous_escape` 取正交见证，再用 `splice_active_graphs` 和备用图补全为全函数。
- `stronglyMADED_extension` 和 `stronglyMADED_of_b_eq_c`：𝔟 = 𝔠 时，任一大小小于 𝔠 的 ED 族（包括空族）都可扩成大小 𝔠 的强 MAD 函数族。`ed_schedule` 逐步保持由有限子族检验的条件，不要求 𝔠 正则。示例将**同一族**接到部分函数测试、含垂线的图 MAD 及非解析性。避开条件本身只计有限个旧函数图与有限误差，不加入垂线。不声称此处给出强 MAD 集族、very MAD 函数族或力迫模型。

### 强 MAD 函数族中的解析子族

- [EDPerfect](../InfinitaryCombinatorics/MAD/EDPerfect.lean) 证明 [Raghavan 推论 38](https://dilip-raghavan.github.io/Papers/svmadfund.pdf#page=19) 并给出更强的表述：强 MAD 函数族中的**任意**解析子族都是可数的，因此没有非空完美子集。此前排除的是整个族为解析集，不能直接应用于可能不极大的子族。
- 这里用任意 Polish 参数化的闭核和 Baire 范畴定理直接证明，不假设参数化单射，不把这个证明当作 Cohen 保持定理。对每个无限子族，`group_hits` 只要求任意晚的坐标上有某个成员与同一旧函数一致；成员可以随坐标变化。

### Borel 极大最终不同函数族

`MADTheory.exists_borel_maximalED` 证明 Baire 空间中存在大小为 𝔠 的 Borel 极大最终不同函数族，对应 [Horowitz–Shelah，定理 1](https://arxiv.org/abs/1605.07123)。这里要求击中每个**全**函数，而不是每个无限部分函数。

证明采用 [Schrittesser，§§2–3](https://arxiv.org/pdf/1703.01806#page=4) 的末端点构造。`EDCoherence` 给每个实数分配几乎不交的奇数地址。若末端点有限，`BorelMED.untangled` 沿递增相容链拼出同一分支；若末端点无限，它们与任何前缀编码至多一致一次。`BorelMED.modify` 只在后一种情形修改末端点。偶数地址仍可读回输入，故可用 Lusin–Souslin 定理证明像集为 Borel 集。不主张有效 Borel 等级或无选择公理的元理论结论。

### 从 Borel 族到同势闭族

`MADTheory.closed_lift_maximalED` 把任意 Borel 极大最终不同函数族提升为同势的闭极大最终不同函数族；`exists_closed_maximalED` 给出大小为 𝔠 的实例。这里的闭性是 Baire 空间的乘积拓扑闭性。

`ClosedWitness.of_borel` 先给 Borel 集建立闭关系，每个非空纤维恰含一个见证。可数并用首次成功的指标保证唯一。随后借用 [Schrittesser §4，Lemma 4.1](https://arxiv.org/pdf/1703.01806#page=6) 的奇偶编码思路：偶数位保留原函数以保证极大性，奇数位编码函数与见证的成对前缀。连续左逆证明编码像闭；不同函数的有限分歧前缀排除后续奇数位相等。此处不主张逐级计算有效 Borel 复杂度。

#### Shelah 的 P(𝔟,𝔰) 方法

- [Guzmán，定义 28 与定理 30](https://www.matmor.unam.mx/~oguzman/complsep.pdf#page=18)。
  [ShelahMeeting](../InfinitaryCombinatorics/MAD/ShelahMeeting.lean) 的
  `HasP` 使用序型为 𝔟 的集合和序型为 ω 的表；命中的行必须在目标上确界之前。
  `shelah_theorem30` 在 𝔞 < 𝔰 和 P(𝔟,𝔰) 下给出大小为 𝔠 的完全可分 MAD。
  `shelah_extension` 实际只用 𝔟 < 𝔰 和该表，可保留任意指定的可数无穷 AD 族；
  每个正集都**包含**一个完整成员，不仅仅是模有限包含。
- [ColumnTests](../InfinitaryCombinatorics/MAD/ColumnTests.lean)
  先对互不交列统一给出 𝔟 个测试；其所用列各有一个旧成员几乎落入该列，
  且与目标无限相交。[SplitterSeats](../InfinitaryCombinatorics/MAD/SplitterSeats.lean)
  逐测试保证排程距离的基数小于 𝔟，不要求同一行的所有测试共用一个短界。
  [MovingTests](../InfinitaryCombinatorics/MAD/MovingTests.lean) 区分首次偏离与原地结束；
  [PositiveAddress](../InfinitaryCombinatorics/MAD/PositiveAddress.lean)、
  [FreshAddress](../InfinitaryCombinatorics/MAD/FreshAddress.lean)
  从正对角集读出没有旧延伸的地址。
- [FirstExit](../InfinitaryCombinatorics/MAD/FirstExit.lean) 和
  [ScheduledEscape](../InfinitaryCombinatorics/MAD/ScheduledEscape.lean)
  证明若首次离开的坐标太多，某个先行测试就已经使目标正分裂。
  [ShelahTower](../InfinitaryCombinatorics/MAD/ShelahTower.lean)
  在极限步保留旧标签的所有先行测试。不假设 𝔰 或 𝔠 正则；
  𝔰 ≤ 𝔞 的一支调用库中原有的另一构造，未断言 ZFC 总能提供 P(𝔟,𝔰)。

#### 第一个奇异极限以下的完全可分扩张

- [Guzmán，引理 24、26、推论 27 与命题 29](https://www.matmor.unam.mx/~oguzman/complsep.pdf#page=16)。
  [OrdinalMasks](../InfinitaryCombinatorics/MAD/OrdinalMasks.lean)
  用 𝔟 个函数组成的无界族，在可数良序上用序型 ω 的表无限命中每个无限子集。
  [FiniteAlephMasks](../InfinitaryCombinatorics/MAD/FiniteAlephMasks.lean)
  把这一构造推广到不小于 𝔟 的所有有限下标阿列夫。
- [AlephPlanks](../InfinitaryCombinatorics/MAD/AlephPlanks.lean)
  将后继基数的初始序数按前驱基数等长分段。若没有一段含待测集的 𝔟 个点，
  则能在无限初样本和更靠后的一个点之间找到一整段。
  [ParallelRows](../InfinitaryCombinatorics/MAD/ParallelRows.lean)
  把初样本的会面表安排在这一段，用不同的槽位同时容纳段内局部表。
  [RealizeRows](../InfinitaryCombinatorics/MAD/RealizeRows.lean)
  化为每个下标仅一张表，保证命中严格早于待测集的上确界。
  这里只形式化命题 29 在 𝔟 < 𝔰 < ℵ_ω 所需的初始序数特例，不称任意序数版。
- [BelowFirstLimit](../InfinitaryCombinatorics/MAD/BelowFirstLimit.lean)：
  `extension_below_first_limit_successor` 在 𝔰 < ℵ_{ω+1} 时把任意可数无限 AD
  种子扩张为大小 𝔠 的完全可分 MAD。分裂指标的可数有界性排除 𝔰 = ℵ_ω。
  无需限制 𝔠；并未无条件处理 𝔰 = ℵ_{ω+1}。
### 𝔰 ≤ 𝔟 时的完全可分弱紧族

- [Mildenberger–Raghavan–Steprāns，定理 6](https://arxiv.org/pdf/1204.1810#page=3)。`MAD/ColumnSplitting` 的 `ColumnSplitting.bound` 与 `exists_minimum_columnSplitting` 合给 𝔰_{ω,ω} = 𝔰：两侧各无穷命中无穷多行，两批行无需相同。不同于逐行都要分裂的 `OmegaSplitting`。在 𝔰 < 𝔟 时用公共截尾函数；在 𝔟 ≤ 𝔰 时复用已有逐行分裂界。
- [Raghavan–Steprāns，§2 定理 5](https://arxiv.org/pdf/1010.1226#page=4)，合并表述见 [Guzmán，定理 13](https://doi.org/10.1017/jsl.2023.25)。`MAD/FreshRoute` → `TaggedEscape` → `WeakColumns` → `WeakBookkeeping` → `WeakTight`。在生成理想和行理想上各用一次二叉树。每批有可数多个标签：在单行有无穷交的子集沿行标签，逐行有限交的子集沿总标签。只需显式避开短标签及对角化丢掉的有限覆盖；全程保留任意可数无限 AD 种子，不假设 𝔠 正则。结论 `weakly_tight_separable_extension`：同一个大小 𝔠 的 MAD 族完全可分且弱紧。对每列正集都有一个族员包含在其并中并无穷命中无穷多项；常值序列给出逐点包含而非模有限包含。这不声称紧性或 𝔰 > 𝔟 的存在性。

### Katětov 顶元的排除

[Guzmán，推论 28](https://doi.org/10.1017/jsl.2023.25)：若 𝔰 ≤ 𝔟，MAD 理想没有 Katětov **顶元**。这不排除极大元。约化 I(A) ≤K I(B) 由函数 f 将 A-小集拉回 B-小集。`MADTheory.exists_not_katetov_below` 对每个 B 造出一个完全可分且弱 tight 的 A，所有 f 都失败。

- `KatetovDiagonal` 直接处理全函数。若旧小集尚不能击败 f，删去任意有限多个 B 成员后，余集的像必为旧理想正集。在一个无限正交子集上取截面，以 B 的极大性得到未删成员，其像仍正。因此有无穷多个这样的成员。列构造加进一个新成员，命中其中无穷多行各无穷次；原像有无穷多无穷迹，不能 B-小。
- `NoKatetovTop` 复用弱 tight 的标记递归。至多 𝔠 个指定目标与所有函数配对后仍可一同安排。这里不假设所有函数单射，也没有形式化定理 27 的一般偏序假设或 𝔟 < 𝔰 的情形。

### 函数族的树紧性

- [EDTree](../InfinitaryCombinatorics/MAD/EDTree.lean) 按 [Fischer–Switzer，定义 2.1–2.2 与命题 2.3](https://arxiv.org/pdf/2104.11291#page=5) 定义树紧的最终不同族：同一旧函数在每棵正的无叶树上，从任一节点都能严格延长并在新坐标上命中。证明它等价于 Raghavan 的强 MAD 函数族，特别地蕴含极大。这里并不把“树理想”当作对并封闭的理想。
- 等价的关系测试需要避开有限个函数图和有限多列。先在树上向下移动到指定长度，才能从“除有限多个点对外不被覆盖”推出新坐标命中。对图加列的普通集合族，推出理想意义的 tight，不主张该推论反向成立。
- [EDTreeMartin](../InfinitaryCombinatorics/MAD/EDTreeMartin.lean) 给出[定理 2.4](https://arxiv.org/pdf/2104.11291#page=6) 的原量词：在 MA(σ-中心) 或 CH 下，每个势小于连续统的最终不同族都能扩张为势为连续统的树紧族。实际证明只需 𝔟 = 𝔠，复用已有的强 MAD 扩张。这里仅用对偶 Mathias–Příkrý 偏序证明 MA(σ-中心) ⇒ 𝔭 = 𝔠，不用 Bell 逆向或新力迫模型。

### Cohen 力迫与强 MAD 函数族

- [CohenED](../InfinitaryCombinatorics/Forcing/CohenED.lean) 给出 [Raghavan 推论 37](https://dilip-raghavan.github.io/Papers/svmadfund.pdf#page=19) 在 [定义 26](https://dilip-raghavan.github.io/Papers/svmadfund.pdf#page=13) 意义下的布尔值版本。每个原条件下，任意可数列被迫避开每个旧有限图并的函数名，都有**同一个旧函数**被迫与之逐一无穷相等。另证没有与所有旧函数最终不同的新函数。
- 关键是每个名字在稠密基上只有可数种可能值表。这同时适用于可数偏序（包括 Fn(ω,2)）和任意坐标集的 Fn(I,ω)。不声称初等子模型保持性、所有 ccc 力迫或可数支撑迭代。

- [EDAgreement](../InfinitaryCombinatorics/Forcing/EDAgreement.lean) 计算无穷命中与最终不同的互补布尔值。[CohenEDTrees](../InfinitaryCombinatorics/Forcing/CohenEDTrees.lean) 将任意正树名投到地模可能树，并双向核对旧树上的正性和稠密对角化。没有把正树名限制成旧树。
- [BinaryCohenED](../InfinitaryCombinatorics/Forcing/BinaryCohenED.lean) 以模二满投影接到取值 0 或 1 的全部有限偏函数。因此 [Fischer–Switzer，定理 3.1](https://arxiv.org/pdf/2104.11291#page=7) 对任意 κ 的 Add(ω,κ) 在布尔值层成立，树的可数列共用同一个旧函数，条件不必加强。

### 添加实数对解析极大最终不同族的影响

- [EDCantor](../InfinitaryCombinatorics/MAD/EDCantor.lean) 在 Baire 空间的任意不可数解析集中构造 Cantor 空间的连续单射；对任意 Polish 参数化按**像**分裂，不预设参数化单射。[AnalyticED](../InfinitaryCombinatorics/Forcing/AnalyticED.lean) 给出 [Fischer–Switzer，定理 3.3 与 3.4(1)](https://arxiv.org/pdf/2104.11291#page=8) 的布尔值证明。
- 任意完备布尔代数中，若条件 p 迫使一个二进实数名异于所有旧实数，则对每个含不可数解析子集（尤其非空完美子集）的旧最终不同族，有一个函数名在**同一 p** 下与其每个旧成员最终不同。尤其每个解析极大最终不同族都失去极大性。这是原旧族，不是把它的定义在扩张中重新解释。对解析极大族也给出 Baire 实数名版本，并把闭的极大族接到 Sacks 分支。
- 若某个旧成员被迫与连续读取的函数无穷次相等，读取的单射性和最终不同性会将输入确定为同一个旧实数。没有假定可数递降列有非零下界，也不涉及大基数或定理 3.4(2)。

### 强 MAD 函数族的 Sacks 保持

- [SacksED](../InfinitaryCombinatorics/Forcing/SacksED.lean) 将 [Raghavan 定理 52](https://dilip-raghavan.github.io/Papers/svmadfund.pdf#page=24) 在 Sacks 力迫上的单步后果落实到定义 26：可数列正函数名有旧成员同时无穷命中；特别地，旧族保持极大。先读全部三重指标的真值，再将可数个相对稠密的命中要求融合成真正的完美条件。
- 旧成员可随条件的加强而变（先取旧成员的布尔上确界，后取各名字的下确界）。这里不声称在每个原条件下能预先选出同一位成员，亦未形式化初等子模型或迭代保持。

### 强 MAD 函数族的 Miller 保持

- [MadMillerED](../InfinitaryCombinatorics/Forcing/MadMillerED.lean) 在全部超完美树上证明 [Raghavan 定理 52](https://dilip-raghavan.github.io/Papers/svmadfund.pdf#page=24) 对 Miller 的定义 26 级单步后果。先用无穷子集名编码每个有限真值表，复用超完美树读名，使充分深的节点能决定任一指定真值；再沿每个分裂方向求相对稠密的真后继，第二次融合得到同时见证的超完美条件。
- 同一旧函数在一个加强条件下命中可数列正函数名，旧族因而仍极大。不同加强条件的函数可不同。这里不是对任意对角融合偏序、初等子模型或迭代的结论。

- [EDCells](../InfinitaryCombinatorics/Forcing/EDCells.lean) 和 [EDTreeFusion](../InfinitaryCombinatorics/Forcing/EDTreeFusion.lean) 给出共同判据，并证明单步 Sacks 和 Miller 力迫还保持**树紧性**。节点可能不在树中，故对每个节点用“不在树中或存在新的命中”作为测试，并对所有树和节点取下确界。这里证明 [Fischer–Switzer，第 4 节末](https://arxiv.org/pdf/2104.11291#page=11)及[定理 6.1](https://arxiv.org/pdf/2104.11291#page=13) 的单步后果，不是初等子模型意义的强保持。

### 函数的无穷相等与第一范畴覆盖数

- [EDCategory](../InfinitaryCombinatorics/MAD/EDCategory.lean) 证明 [Raghavan 定理 18、20](https://dilip-raghavan.github.io/Papers/svmadfund.pdf#page=11)：以真实 Cantor 空间的第一范畴理想为准，|ι| < cov(𝓜) 当且仅当任意 ι 族全函数有一个同时无穷命中的函数；换成无限定义域的部分函数，或每行恰有 2ⁿ 个候选值的宽障栅，结论不变。有限包挑选和移动窗口分块参见 [Bartoszyński §4](https://arxiv.org/pdf/math/9910015#page=14)。
- 关系系统里相应的是 `Relational.dominating ED`，不是极大 ED 族的最小势 `edNumber`。障栅如果只要求宽度上界，空行就足以破坏无穷命中结论。

### 极大 ED 族的统一破坏

- [EDDestruction](../InfinitaryCombinatorics/Forcing/EDDestruction.lean) 将 [Raghavan §5，第 14 页](https://dilip-raghavan.github.io/Papers/svmadfund.pdf#page=14) 的共同障碍写成布尔值等式。一个固定名字与所有旧函数最终不同，等价于它对任一固定可实现大小的**全部**旧极大 ED 族均如此。可只测最小大小 edNumber；证明是对整族逐坐标换位。每族各取不同的名字不包含在这个等价中。
- 非空指标的随机乘积、经典 Mathias 力迫、Hechler 以及标准最终不同力迫都给出顶元上的同一个名字，统一破坏所有旧极大 ED 族。经典 Mathias 用任意无穷储备，不等同于固定滤子上的 Mathias–Prikry。这里讨论函数图像，不是对 ω 上一般 MAD 族的否定。

### 饱和与代表元

- [Saturation](../InfinitaryCombinatorics/MAD/Saturation.lean) 对应 [Shelah，Sh:935 定义 0.3(4)](https://arxiv.org/pdf/0904.0816#page=2)。`ShelahSaturated` 要求每个正集模有限包含一个成员，等价于模有限包含连续统多个成员。证明在给定正集内抽出连续统多个两两几乎不交的正集：第 k 列只在前 k+1 个迹中各取一点。
- 库的 `CompletelySeparable` 要求真正包含。在每个成员上作任意有限修改保持原理想及模有限饱和，但给所有成员添加同一点会破坏真正包含。`ShelahSaturated.rectify` 同时挑选代表元使真正包含成立，还可原封保留指定的、大小严格小于连续统的子族，无需连续统正则。两种**存在命题**等价，未假设无条件存在。

### 奇异极限与同一族中的局部谱

- [SpectrumLimits](../InfinitaryCombinatorics/MAD/SpectrumLimits.lean) 在已有的 `spectrum_refine` 与 `spectrum_countable_sup` 之上证明 [Shelah–Spinas §0, pp. 1–2](https://arxiv.org/pdf/1402.5616#page=1) 记载的 Hechler 必要条件：若 κ 奇异且 sup(Sp ∩ κ) = κ，则 κ ∈ Sp。索引为 κ 的初始序数中的共尾集；不假设 cf κ 可数，也不要求 cf κ 自身在谱中。
- 对任意给定的 MAD 族 A 和每个 a ∈ A 上指定的谱值 k(a)，构造**同一个** MAD 族 M，使每个 a 都在 I(M) 的正侧，且 M 的真实限制在子类型 a 上是大小恰好 k(a) 的 MAD。不同旧块的交只有有限大，因此不会给该迹族增添成员。这里不主张谱的力迫实现定理，也不把可数共尾度的孤立谱点排除在外。

#### 既有细化在同一布尔条件下是否保持极大

- [MadRefinement](../InfinitaryCombinatorics/Forcing/MadRefinement.lean)
  是 [Extension](../InfinitaryCombinatorics/MAD/Extension.lean) 的
  `refinement_orthogonal` 的布尔值版本。给定条件 p、旧族 A 及载体 s，
  `PreservesOn p A s` 要求任一名字与 s 的无限交在 p 下由与 A 成员的无限交上确界覆盖。
  对全空间、顶条件，证明它等价于现有的 `InfiniteName` / `finiteOn` 形式。
- 当父族是 AD，子族成员分别包含在各自的父成员里时，细化保持极大性当且仅当
  旧父族保持极大性，且每个子族都在自己的父载体上保持极大性。这里的条件 p
  始终相同。有限局部极大族自动满足子条件；任意单射下的重新编号保持布尔值。
- 这是一个名字逐项的细化判据，不是
  [Shelah–Spinas 定理 4.1](https://shelah.logic.at/files/95614/1038.pdf#page=8)
  的谱实现强迫，不声称迭代保持或扩张中的基数保持。

### 正分枝树与 ⁺-Ramsey

- [PlusTree](../InfinitaryCombinatorics/MAD/PlusTree.lean) 对照
  [Guzmán 定义 1(4)、引理 11](https://arxiv.org/pdf/1810.08763#page=6)。
  `PlusRamsey` 要求任意 I(A)⁺ 分枝树有一条分支的**值域**仍为正；
  不假设分支递增，也不把它换成所有无限子集上的 Ramsey 齐同性。对子树的不同结点，
  取互不相同的旧成员，再取两两不交的无限直接后继集；对每个旧理想小集，
  充分深的每一行与它只有有限交。
- [PlusMiller](../InfinitaryCombinatorics/MAD/PlusMiller.lean) 对照该文命题 12 和
  推论 13。由单次 Miller 保持极大性，经既有的迹理想判据，在行树上反复选出
  新成员和保证无限交的子树。融合保留此前全部命中要求，所得值域与无穷多个不同
  旧成员无限交。于是 tight MAD 和大小小于 𝔡 的 MAD 均为 ⁺-Ramsey；
  𝔞 < 𝔡 时可取大小恰为 𝔞 的见证。没有在此断言逆命题或一般存在性。

#### Miller 树的分裂与同时避开

- [MillerChart](../InfinitaryCombinatorics/MAD/MillerChart.lean) 用所有有限地址标记
  树的分裂点，保存两次分裂之间的实际首个方向。子图由复合给出；根长严格增长的
  相容图列有同一条实分支。这里没有改变一般力迫框架。
- [MillerColor](../InfinitaryCombinatorics/MAD/MillerColor.lean) 对照
  [Guzmán 推论 18](https://arxiv.org/pdf/1810.08763#page=9) 的分裂点表述。
  保留某一色的子图存在，当且仅当不存在对所有分支最终控制该色命中的逐点界。
  直接在可数地址树上剪枝，而不调用开博弈决定性。界可以在局部方向编号和实际值间转换。
- [MillerSplitting](../InfinitaryCombinatorics/MAD/MillerSplitting.lean) 证明
  定义 19、命题 20 的图版本：两色可在不同子图实现，最小分裂族大小等于 𝔰。
  同一列也可分裂 AD 正集。
- [MillerAvoid](../InfinitaryCombinatorics/MAD/MillerAvoid.lean) 在引理 21–22
  与断言 24 所用处，改用可数个有限分枝扇形的最终界。在分裂值不小于地址长度时，
  同时避开少于 𝔡 个逐点界控制的测试：所有分支的值域都不属于这些测试生成的理想。
  这里不要求这些测试本身几乎不交。

#### Guzmán 的 ⁺-Ramsey MAD 定理

- [PlusCut](../InfinitaryCombinatorics/MAD/PlusCut.lean) 和
  [PlusTrace](../InfinitaryCombinatorics/MAD/PlusTrace.lean) 处理
  [原文定理 23、断言 24](https://arxiv.org/pdf/1810.08763#page=11) 中的首次分裂。
  逐层记入较短相容标签的批次和被舍弃的反边。每批可有可数多个标签；
  不能假定整行都沿一个标签。先对角化避开所有冲突侧，再对无限子集使用标签条件。
- [PlusRoute](../InfinitaryCombinatorics/MAD/PlusRoute.lean) 中每个旧标签
  至多读出一条二进制流。选择新流，融合成同一条分支。若值域被旧族模有限覆盖，
  所需的有限多笔费用在某个有限阶段已经全部计入，与下一次避开矛盾。
- [PlusExtension](../InfinitaryCombinatorics/MAD/PlusExtension.lean) 只枚举树。
  在分支值域里一次添加可数无限个成员（批内共用一个新标签）。
  正集上的全树也给出字面包含，因此大 𝔞 情形同时有完全可分性。
- [Formalizations/Classics/Guzman](../Formalizations/Classics/Guzman.lean) 调用现有的 𝔰 ≤ 𝔡。
  `plus_ramsey_mad` 在 ZFC 中给出 ⁺-Ramsey MAD；𝔞 < 𝔰 时由小 MAD 的
  Miller 保持性得到。`extend_countable` 另假设 𝔰 ≤ 𝔞，此时可保留任一可数无限
  AD 种子，同一家族具有完全可分性、大小为 𝔠，每棵正分枝树有一条值域包含 𝔠 个
  完整成员的分支。**不**断言 ZFC 无条件下的完全可分性或大小为 𝔠。
- [WeakBookkeeping](../InfinitaryCombinatorics/MAD/WeakBookkeeping.lean) 的
  `run_inside` 在每一步保持所指定的成员集合，旧 `run` 的接口不变。
  [推论 25](https://arxiv.org/pdf/1810.08763#page=14) 的 `in_tall_ideal`
  仍以 𝔰 ≤ 𝔞 为前提：对给定的高理想，从其中取可数种子并在添加成员前再细化，
  最终同一个完全可分 ⁺-Ramsey MAD 的每个成员都属于该理想。

#### 同一个 ⁺-Ramsey MAD 的三重分离

- [Laflamme](../InfinitaryCombinatorics/MAD/Laflamme.lean) 按
  [Guzmán 定义 26](https://arxiv.org/pdf/1810.08763#page=14) 在 Cantor 空间使用
  可数个闭集的并；每个扩张理想必须包含有限集且保持真性。
  在每个区间 [n, 2n] 上取点数有统一有限界，得到一个高的 Fσ 理想。
- [PlusObstruction](../InfinitaryCombinatorics/MAD/PlusObstruction.lean)
  运用二元 Ramsey 定理从任一无限字集取出至多有一条反复命中分支的无限子集，
  证明 Sacks 迹理想是高的。把它与 WT 理想搬至相同的 ℕ，再与上述 Fσ 理想交。
- [推论 27](../Formalizations/Classics/PlusObstruction.lean) 保持假设 𝔰 ≤ 𝔞。
  同一个完全可分、大小 𝔠 的 ⁺-Ramsey MAD 族不弱紧、不是 Laflamme，
  而且在 Sacks 中有全布尔值的破坏名字。任何加入新二进制序列的完全布尔代数
  （按库的全值名字定义）也破坏该族；不是在声称不加实数的强迫也有这种性质。

#### CH 下不具有 ⁺-Ramsey 性的两个分离例

- [Guzmán，命题 31、34](https://arxiv.org/pdf/1810.08763#page=16)。
  [BranchFans](../InfinitaryCombinatorics/MAD/BranchFans.lean) 沿用最新项在前的
  地址编码。每个后继集都容纳可数无穷多个旧成员，所以在 AD 扩张中仍是正集；
  每条路径的值域却包含在一个固定的分支成员里。分支全族有连续统多个成员，
  不把它算入 CH 递归时的可数阶段。只对初始片与所有分支作极大扩张时，
  已在 ZFC 得到一个大小为连续统的非 ⁺-Ramsey MAD。
- [FSigmaDiagonal](../InfinitaryCombinatorics/MAD/FSigmaDiagonal.lean) 直接在
  Cantor 空间上对闭片作有限子覆盖，编码所有 Fσ 理想，并同时决定可数个锥、
  避开可数个小集。由此得到的正集至多与一个分支有无限交，删掉那一支仍为正集。
  [LaflammeBranch](../InfinitaryCombinatorics/MAD/LaflammeBranch.lean) 用这个选择
  排除每一个可能包含生成理想的真 Fσ 理想，得到不是 ⁺-Ramsey 的 Laflamme MAD。
- [PairSeparators](../InfinitaryCombinatorics/MAD/PairSeparators.lean) 中的假设是
  用可数个集合分离每一有序对，只要求负责该对的集合在指定的一边几乎包含、
  另一边交有限。在记录“仅有限多行仍为正”的理想上作决定，每次至多留一个例外；
  可同时从无穷多条正行各取无穷多点，并与旧族所有成员交有限。
  [WeakTightBranch](../InfinitaryCombinatorics/MAD/WeakTightBranch.lean) 将它用于
  弱紧但不是 ⁺-Ramsey 的 MAD。这里只需要与每条分支正交，不把这条选择引理说成
  原文引理 33 的反链结论。两项存在定理都用 CH，不断言见证相同。

#### 含 Cantor 子族的 MAD 恰由添实破坏

- [Brendle–Yatabe，第 2 页](https://www.matmor.unam.mx/~michael/preprints_files/brendle_yatabe.pdf#page=2)
  给出二叉树分支的例子；这里再用其[定理 2.4.5](https://www.matmor.unam.mx/~michael/preprints_files/brendle_yatabe.pdf#page=14)
  及已核的 Sacks 接口。[MadBranchCodes](../InfinitaryCombinatorics/Forcing/MadBranchCodes.lean)
  只要从 Cantor 空间到旧 AD 的单射逐坐标的成员判定是开集，就能给每个柱标号：
  每个小集的逆像只被有限多条分支无穷次访问。对完整树的分支例还得到
  Katětov–Blass 约化；更换标号后只保留原迹理想的可数界。
- [MadBranchDestruction](../InfinitaryCombinatorics/Forcing/MadBranchDestruction.lean)
  对含不可数 Borel 子族的 MAD 及全分支例，在同一非零条件下把一个无限正交名字的
  存在性与一个不同于全部旧实数的二进名字的存在性等同。从破坏推出添实只用
  原族极大性。特别得到 ZFC 的连续统大小且非 ⁺-Ramsey 的 MAD，被单次 Sacks 破坏。
  [MadBranchExamples](../InfinitaryCombinatorics/Forcing/MadBranchExamples.lean)
  将此结论应用于 [Guzmán，命题 31、34](https://arxiv.org/pdf/1810.08763#page=16)
  的两个 CH 见证，不断言所有非 ⁺-Ramsey、Laflamme 或弱紧 MAD 都会这样。

#### 受界力迫下同一 MAD 的保持与 ⁺-Ramsey 分离

- [Guzmán，命题 36 及引理 35 的构造](https://arxiv.org/pdf/1810.08763#page=19)。
  [MadBounding](../InfinitaryCombinatorics/Forcing/MadBounding.lean) 从
  ω^ω-受界性推出同一加强条件下的有限块捕捉。要求每个旧成员包含与其无限相交的
  整条路径，不要求它是树。[MadBoundingFans](../InfinitaryCombinatorics/Forcing/MadBoundingFans.lean)
  处理有终端活节点的名字，以及能任意深地靠近旧成员的名字。
- [MadBoundingTree](../InfinitaryCombinatorics/Forcing/MadBoundingTree.lean)
  同时控制所有节点的后继界与每个旧成员的截断高度，构造地模中可能活跃的有限分支核。
  [MadBoundingCapture](../InfinitaryCombinatorics/Forcing/MadBoundingCapture.lean)
  从中得到一个新成员，它与可数阶段的族正交，仍满足路径不变量，且可与指定名字无限交。
  这是命题 36 所需的加强条件版本，不声称每一步都原样产生引理 35 的树。
- [MadBoundingFamily](../InfinitaryCombinatorics/Forcing/MadBoundingFamily.lean)
  用 proper 性为名字找局部读法，不把完备代数的大小当作原偏序的大小。
  CH 下对任意非空、至多连续统多项的清单，每项为大小至多连续统的非空 proper、
  ω^ω-受界偏序，同一个不具有 ⁺-Ramsey 性的 MAD 在每项单独作用后仍极大。
  [MadBoundingCriterion](../InfinitaryCombinatorics/Forcing/MadBoundingCriterion.lean)
  再用 Guzmán 命题 12 与既有 Miller 迹判据推出逆向：任一非 ⁺-Ramsey MAD
  在某个完备布尔代数下仍极大，就能推出这个代数 ω^ω-受界。此方向不需要 CH
  或 proper 性。上述带前提的单项与清单形式因此都是等价。
  [MadBoundingPair](../InfinitaryCombinatorics/Forcing/MadBoundingPair.lean)
  对真实 Sacks 及随机实数偏序取得同一见证，不推断二者的乘积或迭代。

#### 固定自由超滤的内部伪交

- [Guzmán–Hrušák–Rodrigues–Todorčević–Tomita，§3](https://arxiv.org/pdf/2004.08760#page=6)。
  [UltraIntersection](../InfinitaryCombinatorics/MAD/UltraIntersection.lean)
  定义 𝔭(U) 时要求伪交也属于指定的 U。它是正则基数，ℵ₀ ≤ 𝔭(U) ≤ 𝔰，
  且 ℵ₀ < 𝔭(U) 正好是可数族的 P 点条件。
  [UltraChain](../InfinitaryCombinatorics/MAD/UltraChain.lean)
  给出长为 𝔭(U) 的模有限严格下降链，排除的是 U 内部伪交。
  𝔭(U) = 𝔠 当且仅当 𝔠 正则且 U 具有长为 𝔠 的下降链基。
- [PsiUltraExtension](../InfinitaryCombinatorics/MAD/PsiUltraExtension.lean)
  证明定理 3.1 和推论 3.2。给定 U，大小小于 𝔭(U) 的 MAD 的
  Vietoris 超空间是 U-伪紧致的；若 𝔭(U) = 𝔠，每个大小小于 𝔠
  的无穷 AD 族可以扩张到这样的 MAD。每步安排任意函数，不假设
  U 可选；若已有 U-大常值纤维或被旧成员捕获，就允许复用旧成员。
  所以不强求扩张的大小为 𝔠，也不声称 𝔭(U) = 𝔠 在 ZFC 中可得。

#### 驻集子族与 club 上的非有限交性

- [Corral–Rodrigues，定理 10](https://arxiv.org/pdf/2309.03405#page=11)。
  [StationarySelectors](../InfinitaryCombinatorics/MAD/StationarySelectors.lean)
  对同一个宽块列逐步选点。每个新成员在每一块至多取一点；
  可精确实现任意无穷迹，也可同时与可数个正集各有无穷交。
  [StationaryRequests](../InfinitaryCombinatorics/MAD/StationaryRequests.lean)
  复用 Ulam 矩阵的驻集分割，每个旧块测试沿用它自己的齐同性指标集。
- [StationaryTraces](../InfinitaryCombinatorics/MAD/StationaryTraces.lean)
  在 CH 下给出单射编号的同一个 MAD：每列正集有同一个族成员与每项
  都有无穷交；有一个驻集子族是 fin-intersecting，但每个 club 子族
  在同一个固定块列上都实现全部无穷迹，因而都不是 fin-intersecting。
  这不把“每个 club”加强为“每个不可数子族”。

#### 固定块列在 Cohen 扩张中的障碍

- [Corral–Rodrigues，定理 8](https://arxiv.org/pdf/2309.03405#page=9)。
  [MadCohenTraces](../InfinitaryCombinatorics/Forcing/MadCohenTraces.lean)
  对布尔名字直接计算保留迹的有限交条件。Cohen 名字的可能点集只有
  可数多种，因此对任意迫使指标集无穷的条件，有同一个旧集合在该条件下
  分裂指标集。用主构造给出的两条不交旧迹，得到所有新名字都无法
  通过的同一个块测试。CH 只用于选定旧族；对该族也独立核实旧成员
  仍几乎不交且极大。使用任意指标集上的有限部分函数、自然数取值。

### 函数、谱与拓扑

- [van Douwen 族](../InfinitaryCombinatorics/MAD/VanDouwen.lean) 在无额外基数假设下构造大小为 𝔠 的两两最终不同函数族。用未使用的函数作为储备，每步处理一个无穷定义域上的部分函数。[Graphs](../InfinitaryCombinatorics/MAD/Graphs.lean) 给出真正的子类型定义域表述，并证明加入竖列后函数图像构成 MAD 当且仅当原族满足 van Douwen 条件。
- [谱](../InfinitaryCombinatorics/MAD/Spectrum.lean) 的最小元为 𝔞，最大元为 𝔠。把 MAD 族 A 的各成员细分成谱中大小 κₐ 的 MAD 族，得到大小 max(|A|, supₐ κₐ)。由此谱对可数上确界封闭。
- [Ψ 空间](../InfinitaryCombinatorics/MAD/Psi.lean) 中自然数子集的闭包紧当且仅当它属于 I(A)。tight 等价于对每列闭包非紧的自然数子集，存在同一个紧集与每项有无穷交。[经典应用](../Formalizations/Classics/Psi.lean) 用非空开集列的聚点判据表述伪紧性。

### ω*、同一超滤与全称伪紧致性

- [UltraPseudo](../InfinitaryCombinatorics/MAD/UltraPseudo.lean) → [OmegaStar](../InfinitaryCombinatorics/MAD/OmegaStar.lean) → [PsiUltra](../InfinitaryCombinatorics/MAD/PsiUltra.lean)（另用 `VietorisTrace`）→ [PsiForcingAxiom](../InfinitaryCombinatorics/MAD/PsiForcingAxiom.lean)（另用 `Extension`）。
- `Exp.pPseudo_iff`：固定同一自由超滤 p，对任意 T₁ 空间在 X 与 Exp X 之间双向转移开集序列的 p-伪紧致性。并不要求每个点序列都有 p-极限。ω* 用 mathlib 超滤拓扑的子空间，`novakOmegaStar` 以开稠集空交定义并证明最小值达到。`modFinFA_iff_lt_novak` 的稠集不必向下闭，滤子是按模有限包含的原偏序滤子。
- `simultaneous_of_lt_novak` 对少于 n(ω*) 行的开集序列给出一个共同的 p。`continuum_FA_iff`、`all_simultaneous_iff`、`all_p_psi_iff`、`all_p_exp_iff`、`all_hyperspaces_iff` 分别把 FA𝔠、每个 MAD 的 (𝔠,ω*) 性质、某 p 下的两个版本、每个 MAD 的超空间伪紧致性同 𝔠 < n(ω*) 等价起来。p 可依赖于 MAD；不能把“每个”替换成“存在”。
- 反向的 `encode_dense` 把任意连续统多条稠密要求编码成一个大小为 𝔠 的 MAD 和一列不交有限块。支撑这列极限的每个 p 本身都满足全部要求，所以只测试大小恰为 𝔠 的 MAD 也足够（`large_hyperspaces_iff`）。这里不建立基树等价项，不推出无条件存在性。

### Franklin 紧空间与 Simon 反例

- [Franklin](../InfinitaryCombinatorics/MAD/Franklin.lean) 在实际的一点紧化 F(A) = Ψ(A) ∪ {∞} 上证明 [Hrušák §10.1，命题 14](https://www.matmor.unam.mx/~michael/preprints_files/rpgt-hrusak.pdf#page=28)：F(A) 是 Fréchet–Urysohn 空间当且仅当 A 是 nowhere MAD。对每个子集，两次序列闭包等于闭包。一次不足当且仅当 A 不是 nowhere MAD。若 A 极大，每个理想正的自然数集都见证这个差别。
- [Corral–Hrušák §2](https://www.matmor.unam.mx/~michael/preprints_files/FrechetAD.pdf#page=4) 中的 a.d.-子空间是 **ω ∪ {∞}**，仅在此子空间上，序列性本身就等价于 nowhere MAD。因而“少于 𝔥 个解析块覆盖”的定理给出两空间的正例。
- [Simon](../InfinitaryCombinatorics/MAD/Simon.lean) 证明 [Simon 1980，第 751–753 页](https://dml.cz/handle/10338.dmlcz/106040) 的定理与末尾附注（另见 Hrušák 定理 46）。给任一 MAD 与任一理想正集，找到更小的正集，使它上面的无限迹能分成两个 nowhere MAD 族。先在原族用某个坐标染色，取迹后保留该颜色，不要求此坐标仍在限制集内。结论保留真实子类型，再经双射搬回 ω；**不**宣称原 MAD 本身一定可分割。
- [FranklinSquare](../InfinitaryCombinatorics/MAD/FranklinSquare.lean) 对任意并成 MAD 的两族证明其紧化乘积不满足 Fréchet–Urysohn（Hrušák 命题 15）。对角自然点的闭包包含 (∞,∞)，但没有对角序列收敛到它。将 Simon 反例的两紧化取拓扑和，得到一个紧 Hausdorff Fréchet–Urysohn 空间，其平方不是 Fréchet–Urysohn。无 CH 假设。

### 正规 Ψ 空间、双侧分离与 Q 集

- [PsiNormal](../InfinitaryCombinatorics/MAD/PsiNormal.lean) 证明 [Hernández-Hernández–Hrušák 命题 2.1](https://www.matmor.unam.mx/~michael/reprints_files/Q-sets_and_normality.pdf#page=3)：Ψ(A) 正规等价于每个子族可由双侧模有限的分划集分离，且任意两不交闭集可用开闭集分离。这里要求选中侧几乎包含，不能只要求无穷交。无限 AD 情形给出 Jones 界 2^|A| = 𝔠（[Hrušák §3.2](https://www.matmor.unam.mx/~michael/preprints_files/rpgt-hrusak.pdf#page=7)）。从任意正集中的可数无穷条迹分离出一个正子集，可证正规性蕴含 nowhere MAD；特别地，MAD 的 Ψ 空间不正规。
- [PsiQSet](../InfinitaryCombinatorics/MAD/PsiQSet.lean) 证明同文命题 2.2、定理 1.1(a) ↔ (b)。对每个不可数 κ，存在大小 κ 的 AD 族使其 Ψ 空间正规，等价于 Cantor 空间中存在大小 κ 的 Q 集。Q 集按不可数、**自身子空间中每个子集都是 Gδ** 定义。任意正规族可取其 Bool 特征函数编码；反向构造使用每个实数的全部有限前缀。只对这类前缀族给出逐族等价，不把任意编码为 Q 集的族都判为正规，也未调用 Moore 空间猜想的一致性结果。

### Stone–Čech 余部的连通性

[PsiRemainder](../InfinitaryCombinatorics/MAD/PsiRemainder.lean) 证明 [Hrušák–García Ferreira 引理 5.4](https://matmor.unam.mx/~michael/reprints_files/ordering_MAD_families.pdf#page=14)，采用 Stone–Čech 单位映射的像在紧化中的实际补集。紧化中的闭开集与余部相交，当且仅当其在自然数上的迹为正。余部的每个相对闭开集都来自一个双侧分割集，对应的包含关系恰为模生成理想包含。余部连通，当且仅当每个双侧分割集都有一侧属于生成理想，等价地，族的两侧中至少一侧有限。这不把连通性当作单点余部。

### Luzin 族与不可分离障碍

- [Luzin](../InfinitaryCombinatorics/MAD/Luzin.lean) 依据 [Hrušák §3.1，定理 2、定义 2](https://www.matmor.unam.mx/~michael/preprints_files/rpgt-hrusak.pdf#page=6)，从任意可数无穷 AD 种子开始作 ω₁ 递归。新加入的族按原序满足 Luzin* 的**交集基数**条件，故也满足 Luzin 的**交集有界**条件；任意两个不可数子族都不能分离。这是 ZFC 构造，不用 CH。
- [PsiLuzin](../InfinitaryCombinatorics/MAD/PsiLuzin.lean) 证明含有任何不可分离子族的 Ψ 空间都不正规，给出大小 ℵ₁ 的实例。每个正规 AD 族都是 anti-Luzin；有限前缀族即使不假设 Q 集，也能用一个二进位把每个不可数子族分出两个可分离的不可数子族。不主张 anti-Luzin 蕴含正规性。

### 密度零族对 Fσ 理想的延拓

[Brendle–Guzmán–Hrušák–Raghavan，推论 52](https://arxiv.org/pdf/2206.14936#page=17)。
`SetIdeal.SparsePackets.zero` 从尾部间距控制前缀比，`diagonal` 允许逐步取任意大有限包。
`SetIdeal.FSigma.sparse_image` 同时决定全部剩余类的逆像，并模有限避开给定可数族的逆像。
`not_densityZero` 排除 Katětov 约化；`density_extension` 在密度零理想内对给定映射延拓原有可数 AD 族。若单点纤维为正，则小集见证可以有限。不要求 CH 或单射。

### Mrówka 的单点余部定理

[FiniteGrouping](../InfinitaryCombinatorics/MAD/FiniteGrouping.lean) 证明以有限纤维分块取并保持 MAD。[BranchMatching](../InfinitaryCombinatorics/MAD/BranchMatching.lean) 对所有成对的不可数分支命中集同时匹配。由此 [Mrowka](../InfinitaryCombinatorics/MAD/Mrowka.lean) 在 ZFC 中构造势为 𝔠 且真实 Stone–Čech 余部恰为单点的 MAD 族（[Hrušák，定义 9、定理 16](https://www.matmor.unam.mx/~michael/preprints_files/rpgt-hrusak.pdf#page=16)）。这里一次处理两侧迹：余部点的任意邻域均命中不可数多条分支，两点的不交闭邻域将迫使同一行的极限同时落于两侧。既不以连通替代单点，也不预设 CH。

### 快乐族：纯决定、遗传泛性与超滤伪交判据

[Mathias 原文 §2](https://people.math.wisc.edu/~awmille1/old/m873-09/bib/mathias-happy.pdf#page=14) 的 2.0、2.3、2.5、2.9 在 Ramsey 超滤下叙述。这里取现有 Mathias 偏序中储备为正集的子序。在任意 happy 正族下，保留完整茎即可决定任一布尔值；在任意本层完备布尔代数及同一条件下，泛名字的任意无限子名字仍泛。证明通过逐个有限前缀处理可能的新实数，并核对所有稠密集和向下封闭稠密集的两种定义等价。只有在超滤情形才用伪交给出泛性的充要条件。对 MAD 生成理想的应用保留同一偏序和同一族，不使用超滤假设。

### MAD 正储备：真性与每个条件下的连续统反链

把[有限前缀捕捉](https://people.math.wisc.edu/~awmille1/old/m873-09/bib/mathias-happy.pdf#page=14)加强到同一正储备上所有最大元落在其中的茎。每个稠密集只需可数见证，经对角化得到项目原有 ProperOnClub 意义的真性。若理想由任意无限 AD 族生成，在每个条件下都能取到与原茎相同且两两不相容的连续统个条件。例子把这条结论与同族对偶滤子序的 ccc 逐项对比，不涉及迭代或建模。 对同一 Shelah–Steprāns AD 族，两种力迫都破坏极大性；正集一侧会加未分裂实数和支配实数，对偶一侧由 Chodounský–Guzmán 命题 70 两者均不加。Forcing.HappyMathias.rapid_subsets 还给出任意布尔条件上无限子名字的相应结论。

### Ramsey 超滤的五个等价刻画与纯决定

[Mathias《Happy families》定理 9.31](https://people.math.wisc.edu/~awmille1/old/m873-09/bib/mathias-happy.pdf#page=52) 的五项对同一自由超滤等价：happy、二色对齐同性、正储备完备布尔代数上所有泛名字的无限子名字仍泛、所有解析族完全 Ramsey、与每个高的解析自由真理想有共同成员。另证纯决定等价。2.10 的布尔版只要求任一非零条件有一个遗传泛名字，从每纤维的最后命中直接得选择性。2.12 用齐同集生成的理想。解析族的有限并模有限下闭包仍为解析，允许空族、非 AD 族和不真理想。本库在经典基础下核布尔名字，不把它称为弱选择公理下的类模型形式化。

### 解析 P-理想扩张障碍

[NoPEnvelope](../InfinitaryCombinatorics/MAD/NoPEnvelope.lean) 证明 [BGHR，定义 23、引理 24(2)](https://arxiv.org/pdf/2206.14936#page=10)：不存在真的解析 P-理想扩张等价于不能 Katětov–Blass 约化到任何这种理想，也等价于不能作普通 Katětov 约化。对映射的推前保留整个纤维都落在伪并中的值。解析性由 Cantor 码上的连续原像传递。并给出 fin×fin-like 的扩张判据及其推出 not-P 的证明。这里 not-P 不只是说原理想不是 P-理想。

### 随机力迫、Sacks 力迫与解析 P-理想

[MadExhaustion](../InfinitaryCombinatorics/Forcing/MadExhaustion.lean)、[RandomNoP](../InfinitaryCombinatorics/Forcing/RandomNoP.lean)、[SacksNoP](../InfinitaryCombinatorics/Forcing/SacksNoP.lean) 证明 [BGHR 命题 30(3–4)](https://arxiv.org/pdf/2206.14936#page=11) 的随机与 Sacks 情形。有限测度代数中的破坏名字给出下半连续次测度，并使其耗尽理想成为真的解析 P-理想扩张。Sacks 迹的单射标号把破坏见证送入固定无原子 Cantor 概率代数。证明并不假设可数访问迹理想本身为 Borel，也没有迭代保持结论。

### 用零测集迹理想刻画 Random 不可毁性

[Brendle–Yatabe 定理 2.4.9](https://www.matmor.unam.mx/~michael/preprints_files/brendle_yatabe.pdf#page=16)。`Forcing.Random.iff_rows` 与 `iff_finite_rows` 使用二叉树上的零测集迹理想，刻画加入一个随机实数后（采用库中边缘概率不必相同的无原子乘积测度 `Invariants.Cichon.law`）的不可毁性。两式都遍历每个正定义域，一式检验所有到 ℕ 的映射，另一式仅检验有限对一映射。有限前缀逼近的误差可求和，故一个零测例外集就控制全部旧的无限命中检验，不假设事件独立。

### 同一个 MAD 对随机与 Miller 的不同行为

[Brendle–Yatabe，定理 3.6.1 与引理 3.6.2](https://www.matmor.unam.mx/~michael/preprints_files/brendle_yatabe.pdf#page=25)。
[主定理](../InfinitaryCombinatorics/MAD/RandomVersusMiller.lean)：在 add(𝓝) = 𝔠 下，同一大小为 𝔠 的 MAD 在单次随机力迫下保留极大性，单次 Miller 力迫有非零布尔部分使它不再极大。

- [独立副本](../InfinitaryCombinatorics/MAD/RandomArray.lean) 保留原测度的每个硬币参数。[共同开集](../InfinitaryCombinatorics/MAD/RandomPools.lean) 通过正测度支撑上的 Baire 定理，把小于 add(𝓝) 个要求各自的一项收入同一个小开集。
- [坐标二分](../InfinitaryCombinatorics/MAD/MillerEscape.lean) 和[有界像](../InfinitaryCombinatorics/MAD/MillerBoundedImage.lean) 适用于任意下半连续次测度的穷尽理想以及任意标号，保留正性且像在 Miller 迹中。[删去开集](../InfinitaryCombinatorics/MAD/RandomEscape.lean) 后，在支撑上得到与每个旧成员交有限的正集。
- [事件要求](../InfinitaryCombinatorics/MAD/RandomRequirements.lean) 直接枚举该概率空间的可测事件序列；[递归](../InfinitaryCombinatorics/MAD/RandomMillerRecursion.lean) 保持同一 Miller 标号。使用库中既定的随机布尔完备化，不换成公平乘积，也不涉及迭代保持。

### 高 P 理想内的强紧族和随机力迫反例

[Brendle–Guzmán–Hrušák–Raghavan， 引理 49 与命题 50](https://arxiv.org/pdf/2206.14936#page=16)。
`MADTheory.strong_extension_inside` 在 𝔟 = 𝔠 下保留给定高 P 理想中大小小于 𝔠 的无限 AD 族，在同一理想中扩张为强紧且完全可分的 MAD 族。先用强检验的稀疏化引理再取 P 上界，不能逐行任意稀疏化。
`Forcing.Random.Harmonic.name` 从库中已有概率律的公平行读取二进前缀。在第 n 个倍增区间中选中 k 的概率不超过 2/(k+1)，故对每个原有调和可和集分别应用第一 Borel–Cantelli 引理。`MADTheory.strong_random_ch` 给出原命题的 CH 特例，包含顶真值破坏与真 Fσ 理想包络，不含迭代结论。

### Mathias–Prikry 力迫与最终相异实数

[Chodounský–Guzmán–Hrušák 定理 19–20](https://arxiv.org/pdf/1501.02400#page=8)。对每个恰当自由滤子，不添加最终相异实数等价于有限集提升的 [⁺-选择性](../InfinitaryCombinatorics/MAD/FinSelective.lean)，也等价于提升的 [⁺-Ramsey 性](../InfinitaryCombinatorics/MAD/FinRamsey.lean)。要求所选块构成的族本身为正，并非只要其并为正。每个名字可用[一个地模实数](../InfinitaryCombinatorics/Forcing/MadMathiasGuess.lean) 在顶真值上无限次猜中；[失败时](../InfinitaryCombinatorics/Forcing/MadMathiasED.lean) 得到顶真值破坏名。定理 20 的[布尔名形式](../InfinitaryCombinatorics/Forcing/MadMathiasEDTrees.lean) 也导出原滤子的 ⁺-Ramsey 性，没有假造一对传递模型。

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
- [TBE-OP-1723](https://topologybyexample.com/problems/tbe-op-1723.html) 问不加额外假设时，是否存在无限 MAD 族，使其 Ψ 空间的非空闭集 Vietoris 超空间伪紧。上述 𝔞𝔭 = 𝔠 定理不是该 ZFC 问题的解答。
- 这里不再要求 𝔰 = 𝔠，也不声称得到有限相交性。递归对每个 (块列, 候选上邻域) 和旧有限子族统一处理理想正的余集，所以可在递归后按新成员的加入次序贪心选择迹。每列的超滤可不同。若上邻域失效，每个已接受的有限测试对应的余集均为正；该阶段选出的新成员因此必须被接受，却在上邻域外有无穷多点，矛盾。

### AnalyticSquare

[LaflammeGame](../InfinitaryCombinatorics/MAD/LaflammeGame.lean) → [LaflammeSelection](../InfinitaryCombinatorics/MAD/LaflammeSelection.lean) → [LaflammeAD](../InfinitaryCombinatorics/MAD/LaflammeAD.lean) → [LaflammeBlocks](../InfinitaryCombinatorics/MAD/LaflammeBlocks.lean) → [LaflammeFusion](../InfinitaryCombinatorics/MAD/LaflammeFusion.lean) → [AnalyticSquare](../InfinitaryCombinatorics/MAD/AnalyticSquare.lean)

固定任意含有限集的真理想。I 有胜策当且仅当不是弱 P 理想，也等价于 Fin² ≤ₖ J；II 有胜策当且仅当不是 Shelah–Steprāns 理想。后者亦等价于理想与对偶滤子可用 Fσ 集分开，以及对偶的 ω-对角化判据。允许完整历史，Markov 性为推论。对正集编码为解析集的理想，直接作有限块融合，得到 SS 当且仅当 Fin² ≤ₖ J，包括每个 Borel 理想；SS 的无限 AD 族所生成的理想不可能是余解析集。注意 Laflamme 原定理 2.16 的否定号：弱 P 性对应 **I 无胜策**。

### PMadInCH

[NowhereSS](../InfinitaryCombinatorics/MAD/NowhereSS.lean) → [PMadIn](../InfinitaryCombinatorics/Forcing/PMadIn.lean) → [PMadInNames](../InfinitaryCombinatorics/Forcing/PMadInNames.lean) → [PMadInAvoidance](../InfinitaryCombinatorics/Forcing/PMadInAvoidance.lean) → [PMadInCH](../InfinitaryCombinatorics/Forcing/PMadInCH.lean)

[Brendle、Guzmán、Hrušák 与 Raghavan，第 4.2 节定义 31、引理 32 与推论 33](https://arxiv.org/pdf/2206.14936#page=12)。将局部化检验还原为正集内的有限块。在同一候选映射失败的正迹上用 Laflamme 的可数伪交定理抽取正交逃逸集；只需要所有正迹均为弱 P。对高理想 J，限制已有 P-MAD 为 J 内的可数无限族，若 J 真且含有限集，有限初始族也可延伸。生成理想的布尔值保留任意有限误差，排除所有函数名，不只排除旧函数。另在 CH 下保留给定种子、同时避开至多连续统多个指定目标。没有迭代或相容强度结论。

### ConvEscape

[Conv](../InfinitaryCombinatorics/MAD/Conv.lean) → [ConvRows](../InfinitaryCombinatorics/MAD/ConvRows.lean) → [ConvEscape](../InfinitaryCombinatorics/MAD/ConvEscape.lean)

[BGHR 定义 41、引理 42、推论 43](https://arxiv.org/pdf/2206.14936#page=14)。在有理单位区间上用收敛到实数的序列的值域生成 conv。少于连续统多个小集总有同一个几乎正交的正集：避开其聚点，先选一列收敛到新区间内点的点，再把有理序列排入收缩区间。任意候选映射下，这个正集的像可扩充原 AD 族并破坏该映射的约化性。用此法从任意大小严格小于连续统的无限 AD 种子得到 conv-MAD，无连续统正则性假设，不推出 Sacks 不可毁性。

### BlockSSWidth

[BlockSS](../InfinitaryCombinatorics/MAD/BlockSS.lean) → [BlockSSCategory](../InfinitaryCombinatorics/MAD/BlockSSCategory.lean) → [BlockSSWidth](../InfinitaryCombinatorics/MAD/BlockSSWidth.lean)

定义单列与可数列的相继非空有限块 SS 判据。可数版须由同一小集见证。若无限 AD 族大小小于 cov(𝓜)，用一次范畴选取把正有限集族变成正块列，故两种判据均等价于 SS。另证 MAD 反例的宽度必趋向无穷。

### NearDensityZero

[BlockDensity](../InfinitaryCombinatorics/MAD/BlockDensity.lean) → [BlockDensityThinning](../InfinitaryCombinatorics/MAD/BlockDensityThinning.lean) → [BlockSampler](../InfinitaryCombinatorics/MAD/BlockSampler.lean) → [NearDensityZero](../InfinitaryCombinatorics/MAD/NearDensityZero.lean)

由区块密度提取渐近密度零的有限对一归约。对每个截断值 d，至多 d 个 AD 成员可在无穷多行同时具有相应密度。对角细化后删除至多可数多个例外，**剩余族**生成的理想 Katětov–Blass 低于密度零理想。不主张原族也有此性质。

### DensityMAD

[ResidualLayout](../InfinitaryCombinatorics/MAD/ResidualLayout.lean) → [ResidualPackets](../InfinitaryCombinatorics/MAD/ResidualPackets.lean) → [ResidualSampler](../InfinitaryCombinatorics/MAD/ResidualSampler.lean) → [DensityMAD](../InfinitaryCombinatorics/MAD/DensityMAD.lean)

在 CH 下，按长度为 1, 2, 3, … 的相继区间保留未触及的行和增长的剩余宽度。逐个击败向密度零理想的 Katětov 映射，得到同时不满足单列块 SS 判据的 MAD。由近似归约知此例的可数例外不能全数省掉。

### DyadicCH

[DyadicDensity](../InfinitaryCombinatorics/MAD/DyadicDensity.lean) → [DyadicTransversal](../InfinitaryCombinatorics/MAD/DyadicTransversal.lean) → [DyadicSelection](../InfinitaryCombinatorics/MAD/DyadicSelection.lean) → [DyadicPacking](../InfinitaryCombinatorics/MAD/DyadicPacking.lean) → [DyadicCH](../InfinitaryCombinatorics/MAD/DyadicCH.lean)

在 CH 下，把渐近密度零理想中的任意可数无限 AD 族扩为同一个满足可数列相继块 SS 判据、紧、非 Canjar 且非 SS 的 MAD。由二进区间与所有初段的密度比较、重块的稀疏横截集、近满块选择的整数补偿与单次打包证明。只作定理 66(2)，不将此视为泛扩张中的结论。

### P⁺、正集收敛与 conv 的 Katětov 比较

[PositiveExhaustion](../InfinitaryCombinatorics/MAD/PositiveExhaustion.lean) 证明每个 Fσ 理想都有正伪交。对给定的下半连续次测度 φ，`Exh(φ)` 具有 P⁺ 性质，当且仅当它是 Fσ，也等价于存在 ε > 0 使每个正集 S 都满足 φ(S) > ε。这里的 P⁺ 要求递减正集列有正伪交，P-理想则要求小集列有小的模有限上界。

[CantorDecisions](../InfinitaryCombinatorics/MAD/CantorDecisions.lean) 把 Cantor 空间中正集上的通常收敛等价地写为同时决定可数多个集合。[CantorCompact](../InfinitaryCombinatorics/MAD/CantorCompact.lean) 将结论推广到第二可数紧空间。[ConvCoding](../InfinitaryCombinatorics/MAD/ConvCoding.lean) 把任意 Cantor 序列编码成互异有理点，使标签子列的收敛推出原子列的收敛。

对 ω 上包含所有有限集的真理想 J，[ConvFinBW](../InfinitaryCombinatorics/MAD/ConvFinBW.lean) 证明 `CantorFinBW J ↔ conv ≰ₖ J`。失败时有双射见证。遗传版本逐个检验 J 的所有正限制。[ConvPIdeal](../InfinitaryCombinatorics/MAD/ConvPIdeal.lean) 处理反方向，证明对 ω 上的 P-理想 J，有 `J ≰ₖ conv ↔ J 高`。[ConvComparisons](../InfinitaryCombinatorics/MAD/ConvComparisons.lean) 因而得到所有高的可和真理想与 conv 不可比，且 conv 严格低于密度零理想的每个正限制。

### ConvTrace

[ConvLabels](../InfinitaryCombinatorics/MAD/ConvLabels.lean) → [ConvTrace](../InfinitaryCombinatorics/MAD/ConvTrace.lean)

[BGHR §4.3 定义 41 后的比较](https://arxiv.org/pdf/2206.14936#page=14)。把收敛有理数列生成的理想 `conv` 单射归约到 Sacks 的无穷次命中迹；任给反向候选映射，取有互异极限的有理数列，先逐行再逐行号取子列，使二进制标签只有可数条无限命中分支，而其原像不在 `conv` 中。由此同一个单次 Sacks 保持的 MAD 是 conv-MAD。这里不声称反向蕴含或强迫迭代。

### PartitionMADDiagonal

[TransversalBlocker](../InfinitaryCombinatorics/MAD/TransversalBlocker.lean) → [DirectedPartition](../InfinitaryCombinatorics/MAD/DirectedPartition.lean) → [PartitionMAD](../InfinitaryCombinatorics/Forcing/PartitionMAD.lean) → [PartitionMADIdeal](../InfinitaryCombinatorics/Forcing/PartitionMADIdeal.lean) → [PartitionMADPromise](../InfinitaryCombinatorics/Forcing/PartitionMADPromise.lean) → [PartitionMADAtom](../InfinitaryCombinatorics/Forcing/PartitionMADAtom.lean) → [PartitionMADDiagonal](../InfinitaryCombinatorics/Forcing/PartitionMADDiagonal.lean)

给出带两类承诺的可数闭分割偏序。在含可数无限 AD 种子的锥上，泛并为 MAD。用可变布尔理想表而非固定旧理想：任一包含该族的 Canjar 理想名没有可数不交正集列；每个正集可局部加强到其正原子。复用相对 Mathias 阶段，同一原子上的超滤被第二步泛集对角化，并排除 Hurewicz 扩张。这是偏序上的局部布尔值结论，而非地模无条件存在性。

### PartitionMADCohen

[PartitionMADWeak](../InfinitaryCombinatorics/Forcing/PartitionMADWeak.lean) → [PartitionMADCohen](../InfinitaryCombinatorics/Forcing/PartitionMADCohen.lean)

延续同一个分割泛 MAD，精确读出带有限余项的生成理想，证明每一正限制上都非弱紧。通过不交正行树和 Cohen 名字转移，在原偏序与单个 Cohen 实数的乘积中得到毁灭。结论限于这一特定构造。

### MadMathiasSummable

[SummableRows](../InfinitaryCombinatorics/MAD/SummableRows.lean) → [MadMathiasRows](../InfinitaryCombinatorics/Forcing/MadMathiasRows.lean) → [MadMathiasSummable](../InfinitaryCombinatorics/Forcing/MadMathiasSummable.lean)

对真正且高的两个可求和理想构造相继不交有限纤维，在相应限制上给出 Rudin–Blass 归约。由行标记投影得到 Mathias 布尔完备化双向完全嵌入。对固定旧理想，分别转移非零条件及顶元上的毁灭。不主张两种力迫同构。

### DiamondFamilies

[DiamondPrediction](../InfinitaryCombinatorics/MAD/DiamondPrediction.lean) → [DiamondWindow](../InfinitaryCombinatorics/MAD/DiamondWindow.lean) → [DiamondCoding](../InfinitaryCombinatorics/MAD/DiamondCoding.lean) → [DiamondSequence](../InfinitaryCombinatorics/MAD/DiamondSequence.lean) → [DiamondFamilies](../InfinitaryCombinatorics/MAD/DiamondFamilies.lean)

从二元初段上的 Borel 参数化菱形原理出发，把可数无限 AD 族扩成大小 ℵ₁ 的 MAD。♦(𝔟) 给几乎强可分且 SS 的扩张，♦(𝔡) 给 raving 且 SS 的扩张。驻集成功的预测不读取当前猜测。不假设 CH，不构造满足相应菱形原理的模型。

### CohenSquare

[SparseOn](../InfinitaryCombinatorics/MAD/SparseOn.lean) → [CohenSquare](../InfinitaryCombinatorics/Forcing/CohenSquare.lean)

用可数行族定义 Borel 弱 P 障碍，给出 fin×fin-like 理想以及它的 Borel 限制版的 Cohen 保持。只须命中某一行在该族中的每个细化，不要求同时命中所有行。适用于任意地模指标集上的 Cohen 乘积；不涉及迭代。

### CohenTraceTest

[MadMillerCohen](../InfinitaryCombinatorics/Forcing/MadMillerCohen.lean) → [CohenTrace](../InfinitaryCombinatorics/Forcing/CohenTrace.lean) → [CohenLabels](../InfinitaryCombinatorics/Forcing/CohenLabels.lean) → [CohenTraceTest](../InfinitaryCombinatorics/Forcing/CohenTraceTest.lean)

单个 Cohen 实数的不可毁灭性等价于每个非贫迹的局部拉回判据、相应单射版与全树的 Katětov 障碍，也等价于任意指标 Cohen 乘积的保持。迹按每条分支无穷多次访问的集合定义。已有 Miller 到 Cohen 的转移保留原声明，将证明分解为可直接重用的避开锥引理。

### SacksMadExtension

[SacksCantorGuard](../InfinitaryCombinatorics/Forcing/SacksCantorGuard.lean) → [SacksPerfectAvoidance](../InfinitaryCombinatorics/Forcing/SacksPerfectAvoidance.lean) → [SacksTraceEscape](../InfinitaryCombinatorics/Forcing/SacksTraceEscape.lean) → [SacksMadExtension](../InfinitaryCombinatorics/Forcing/SacksMadExtension.lean)

在 cov(𝓜) = 𝔠 下，将大小小于 𝔠 的任意无限 AD 族扩为单次 Sacks 不可毁灭的 MAD。逐个二叉树标记处理，若无旧成员有正拉回，则利用 Cantor 空间中少于 cov(𝓜) 个例外集同时避开全部旧成员。不要求 𝔞 = 𝔠，也不声称输出规模或迭代保持。

### PsiStarThresholds

[PsiStars](../InfinitaryCombinatorics/MAD/PsiStars.lean) → [PsiStrongStars](../InfinitaryCombinatorics/MAD/PsiStrongStars.lean) → [PsiStarRows](../InfinitaryCombinatorics/MAD/PsiStarRows.lean) → [PsiFiniteRows](../InfinitaryCombinatorics/MAD/PsiFiniteRows.lean) → [PsiRowNumbers](../InfinitaryCombinatorics/MAD/PsiRowNumbers.lean) → [PsiStarObstructions](../InfinitaryCombinatorics/MAD/PsiStarObstructions.lean) → [PsiStarThresholds](../InfinitaryCombinatorics/MAD/PsiStarThresholds.lean)

对实际 Ψ 空间的一般开覆盖，分别给出选点和选有限开集族的 star-Menger、star-Hurewicz 判据。强版本的阈值为 𝔡、𝔟；若 cof([A]^ℵ₀) ≤ |A|，通常版本有相应阈值。计算有限行表的逐点共尾数与无穷命中数，复用已有 PCF 覆盖引理。不要求极大性，不对其余奇异基数作无条件推广。

### MadMathiasTail

[TailBlocks](../InfinitaryCombinatorics/MAD/TailBlocks.lean) → [DisjointBlockNames](../InfinitaryCombinatorics/Forcing/DisjointBlockNames.lean) → [MadMathiasTail](../InfinitaryCombinatorics/Forcing/MadMathiasTail.lean)

复现 BGHR 定义 55、命题 56。先用 𝔡 = ℵ₁ 构造 ω₁ 长的尾分块分裂族。保持部分不需要这个基数假设：任给这样的族，与含 Fin 的真 Hurewicz 理想，使用其对偶滤子 Mathias–Prikry 序。对任意布尔条件所迫的无限两两不交有限集族，构造一个地模截点，所有更晚指标在整个原条件上同时无限次整块包含和整块避开。对 Shelah–Steprāns MAD，保持这一分裂性和破坏其自身极大性发生在同一偏序上。无迭代或模型存在性断言。

### MadDominating

[IdealEscape](../InfinitaryCombinatorics/Forcing/IdealEscape.lean) → [DominatingGraph](../InfinitaryCombinatorics/Forcing/DominatingGraph.lean) → [FiniteSquareEscape](../InfinitaryCombinatorics/Forcing/FiniteSquareEscape.lean) → [MadDominating](../InfinitaryCombinatorics/Forcing/MadDominating.lean)

在同一布尔条件下，毁掉 Fin² 与添加支配实数等价。经 Katětov 约化，Hechler 力迫与任意无限储备的经典 Mathias 力迫都给出与每个指定地模无限 AD 族正交的无限集。对偶滤子版本在所有非零条件下保住 Fin² 当且仅当理想的 Cantor 编码具有 Menger 性质；否则每个地模 MAD 都在顶条件下被毁。不把任意 MAD 的可毁性反推为支配实数，也不另建 Laver 力迫。

### MadLaverEscape

[MadLaverTrace](../InfinitaryCombinatorics/Forcing/MadLaverTrace.lean) → [MadLaverReading](../InfinitaryCombinatorics/Forcing/MadLaverReading.lean) → [MadLaverEscape](../InfinitaryCombinatorics/Forcing/MadLaverEscape.lean)

Chodounský–Guzmán 定义 5、定理 6(3)：在同一布尔条件下，毁掉 Laver 理想的迹、毁掉 Fin² 与添加支配实数三者等价。用每个节点上的有限初段定义猜测生成元，证明可数覆盖与单个测试等价，给出行约化，并逐节点读取支配名。全程只需有限决定，不把递降非零布尔值的可数交假设为非零；不增建一般力迫或迭代。

### SquareNotTight

[AnalyticRows](../InfinitaryCombinatorics/MAD/AnalyticRows.lean) → [TightGrid](../InfinitaryCombinatorics/MAD/TightGrid.lean) → [SquareNotTight](../InfinitaryCombinatorics/MAD/SquareNotTight.lean)

在 CH 下，从任意自由超滤给出的行支撑限制出发，构造同一个对所有解析理想满足 fin×fin-like 判据、弱紧却不紧的 MAD 族。保存每一行的正性；生成理想的每个成员都完全遗漏某一行。不声称所得族具有定义性。

### MadMathiasCohen

[AnalyticCodingTree](../InfinitaryCombinatorics/MAD/AnalyticCodingTree.lean) → [AnalyticPositiveTrees](../InfinitaryCombinatorics/MAD/AnalyticPositiveTrees.lean) → [AnalyticCofinality](../InfinitaryCombinatorics/MAD/AnalyticCofinality.lean) → [MadMathiasAnalytic](../InfinitaryCombinatorics/Forcing/MadMathiasAnalytic.lean) → [MadMathiasCohen](../InfinitaryCombinatorics/Forcing/MadMathiasCohen.lean)

对编码为解析集的真自由滤子，Mathias–Prikry 不添最终不同实数当且仅当可数生成；此时给出实际布尔完备化与 Cohen 完备化的序同构。另证不可数生成的相应理想有 cov(𝓜) 共尾数下界。不可数生成时同一个名字可同时破坏所有旧 MED 族。

### PsiAlmostNormal

[PsiCells](../InfinitaryCombinatorics/MAD/PsiCells.lean) → [PsiSeparator](../InfinitaryCombinatorics/MAD/PsiSeparator.lean) → [PsiCompatible](../InfinitaryCombinatorics/MAD/PsiCompatible.lean) → [PsiCellUnion](../InfinitaryCombinatorics/MAD/PsiCellUnion.lean) → [PsiCellRepair](../InfinitaryCombinatorics/MAD/PsiCellRepair.lean) → [PsiCellFamily](../InfinitaryCombinatorics/MAD/PsiCellFamily.lean) → [PsiAlmostNormal](../InfinitaryCombinatorics/MAD/PsiAlmostNormal.lean)

在 CH 下，把任意可数无限 AD 族扩为 Ψ 空间几乎正规但不正规的 MAD。沿相容分割子的有限单元递归，先修补既有单元，再取包含新测试集的分割子。在实际拓扑中用不交开集分离正则闭集与不交闭集。复用原正规性判据，不修改 Q 集文件。

### PsiBinaryQuotient

[SacksWindow](../InfinitaryCombinatorics/MAD/SacksWindow.lean) → [PsiZeroDimensional](../InfinitaryCombinatorics/MAD/PsiZeroDimensional.lean) → [PsiGrouping](../InfinitaryCombinatorics/MAD/PsiGrouping.lean) → [RowMatching](../InfinitaryCombinatorics/MAD/RowMatching.lean) → [PsiHeavyWindows](../InfinitaryCombinatorics/MAD/PsiHeavyWindows.lean) → [PsiBinaryQuotient](../InfinitaryCombinatorics/MAD/PsiBinaryQuotient.lean)

局部化 Sacks 迹，从紧化中的非空预完美子集得到 Sacks 毁灭。故 Sacks 保持蕴含 βΨ 及实际余部有闭开基。对任意 MAD 进一步构造固定自然数、纤维至多两个的闭连续满射，保持生成理想，目标紧化及余部有闭开基；在宽分割子条件下（包括 𝔞 = 𝔠）余部只有一点。

### MillerTraceEscape

[MillerTraceSamples](../InfinitaryCombinatorics/Forcing/MillerTraceSamples.lean) → [MillerCutoffs](../InfinitaryCombinatorics/Forcing/MillerCutoffs.lean) → [MillerChildBounds](../InfinitaryCombinatorics/Forcing/MillerChildBounds.lean) → [MillerTraceUnbounded](../InfinitaryCombinatorics/Forcing/MillerTraceUnbounded.lean) → [MillerTraceEscape](../InfinitaryCombinatorics/Forcing/MillerTraceEscape.lean)

Chodounský–Guzmán 定理 6(2)、命题 12 与推论 13（Hrušák–Zapletal）：对任意完备布尔代数及同一布尔值，破坏有界集理想 Kσ 的无限次访问迹，当且仅当添加不受任何地模函数最终支配的实。每个锥同时登记“若有则取一个命中延伸”和“若有则取后继界”；对地模有限分支树上每个节点的全部后继，即使落在树外，所取有限样本的并仍属迹理想。以一次加强取得后继界，再由第二类检验把所有可能命中限制在原树。反向复用已有读名与避迹引理。附有界代数保持性及自然数基上的 Katětov 约化应用。不同于对具体 Miller 代数能破坏哪些理想的分类；不另建力迫或迭代。

### SacksNewReal

[TallIdealEscape](../InfinitaryCombinatorics/Forcing/TallIdealEscape.lean) → [SacksNewReal](../InfinitaryCombinatorics/Forcing/SacksNewReal.lean)

Chodounský–Guzmán 定理 6(1)、命题 20：在同一布尔条件下，破坏 Sacks 迹当且仅当添新二进实。任意非空可数基上含全部有限集的真高理想被破坏都需要新实：若成员位是旧实，旧无限集合会含旧无限小子集。高性不能删去。用无穷次访问而非闭包证明 Sacks 迹高，再以单射重编码复用现有读名。对生成理想可 Katětov 约化到 Sacks 迹的原 MAD 给出同一条件下的精确判据。区别于具体 Sacks 代数能破坏哪些理想的分类；不涉及迭代。

### SacksTraceUniform

[VisitTrace](../InfinitaryCombinatorics/MAD/VisitTrace.lean) → [TraceReductions](../InfinitaryCombinatorics/MAD/TraceReductions.lean) → [SacksTraceUniform](../InfinitaryCombinatorics/MAD/SacksTraceUniform.lean)

Chodounský–Guzmán 引理 16、命题 18（Meza-Alcántara）及命题 19 的 Sacks 部分：利用每个输入前缀能证实的最长目标前缀，沿连续映射把无限次访问迹拉回；映射的值只需在指定目标中无限次访问。有限输入字母表下，紧致性保证输出长度一致逃逸，因而给出有限对一约化。将连续单射嵌入 Sacks 正域真实的不可数 Borel 上极限，得到对任意正限制同时适用的 Katětov–Blass 齐一性，不经额外自然数理想。没有把有限对一断言延伸到 Baire 空间。

### MdIteration

[MdTrials](../InfinitaryCombinatorics/MAD/MdTrials.lean) → [MdBookkeeping](../InfinitaryCombinatorics/MAD/MdBookkeeping.lean) → [MdGround](../InfinitaryCombinatorics/MAD/MdGround.lean) → [MdIteration](../InfinitaryCombinatorics/Forcing/MdIteration.lean)

补齐原 Presentation.small_a 所需的地模族。𝔭 = 𝔠 下把任意小于连续统的无限 AD 种子扩为大小 𝔠 的 strong Md MAD；给每个区间余块加左端点标签，使一个响应化为一族可编排的有限块。CH 下先选定同一个扩张，再对完整有限支撑 ED 迭代的每个表示证明保强测试及极大性。原 ed_coordinate_values 的所有取值和 𝔞 = ℵ₁ 在同一个完备代数同时成立，特别取长度 ℵ₂ 不需另加基数算术假设。沿用 Brendle–Cardona–Mejía 定义 3.13、引理 3.14 与定理 3.16，地模构造改造 BGHR 命题 45 的有限块法，而非把它说成原文命题或引理 3.15。此处仍是全迭代的布尔值，不是对象语言相对一致性。

## English

[Covering and star selection](InnerModel.md) treats AD families whose sizes have uncountable cofinality. The [native SSH argument](../InfinitaryCombinatorics/MAD/PsiStarSSH.lean) is independent of the object-language import.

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

### Shelah–Steprāns selection and forcing preservation

- [Brendle–Guzmán–Hrušák–Raghavan](https://arxiv.org/pdf/2206.14936), Definition 7, Proposition 12, Lemma 17 and the SS → Random and Cohen cases of Proposition 30(3). Not the Sacks case or the fin×fin-like hypothesis.
- `MAD/ShelahSteprans`: `SetIdeal.FinPositive` requires one **whole** block disjoint from any given small set. Finite packing in `ShelahSteprans.select_nat` gives `simultaneous`: one small set contains infinitely many blocks from each of countably many rows. Singletons and `ss_iff_generated` give `SS.tight` and `SS.mad` for infinite AD families.
- `Forcing/RandomMad`: `Random.finite_cut` → `hitTests_positive` → `simultaneous_small`. For any finite measure and countable list of positive names below a nonzero Boolean condition, one ground small set meets every name infinitely often **below that same condition**. No independence needed. `mad_below_of_ss` rules out a new infinite orthogonal set locally and `ground_mad_of_ss` supplies AD and maximality. `Cohen.preserves_ss_mad` uses the existing tight preservation. No minimality in the extension is asserted.

### Row refinements, common lower bounds and strict descent

- [KatetovSum](../InfinitaryCombinatorics/MAD/KatetovSum.lean) implements [Hrušák–García Ferreira §2, Proposition 2.2](https://matmor.unam.mx/~michael/reprints_files/ordering_MAD_families.pdf#page=4). A fibre sum refines its outer MAD by literal inclusion, giving an identity reduction. Each specified inner MAD has an actual row injection witnessing both the strong Katětov and the Katětov–Blass reduction. Any list of at most 𝔠 MAD ideals therefore has a common lower bound in both orders, from one MAD of size 𝔠.
- [KatetovDescent](../InfinitaryCombinatorics/MAD/KatetovDescent.lean) proves Proposition 2.3 and Corollary 2.4. Each candidate map gets a distinct row whose refinement forces the pullback of a small set to remain positive in every further AD extension. Every MAD admits a strictly lower refinement and a strictly decreasing chain of length 𝔠⁺ below it. Forward maps can be finite-to-one; reverse maps fail even without that restriction. No CH or regularity of 𝔠 is needed.

### A ZFC antichain below a prescribed upper bound

- [KatetovCells](../InfinitaryCombinatorics/MAD/KatetovCells.lean) and [KatetovRefinement](../InfinitaryCombinatorics/MAD/KatetovRefinement.lean) implement [Hrušák–García Ferreira, Proposition 2.5](https://matmor.unam.mx/~michael/reprints_files/ordering_MAD_families.pdf#page=4). Every MAD has 𝔠 pairwise Katětov incomparable refinements below it, each of size 𝔠.
- Each step reserves the new row and a protected row against future reuse. If the protector has already been split, use an old subrow rather than claiming the whole row is small. If both rows coincide, only the target colour splits that row. There is no 𝔰 ≤ 𝔟 assumption or weak-tightness conclusion.

### Cardinalities of Katětov cones of MAD families

[KatetovCones](../InfinitaryCombinatorics/MAD/KatetovCones.lean) proves [Hrušák–García Ferreira, Proposition 2.7](https://matmor.unam.mx/~michael/reprints_files/ordering_MAD_families.pdf#page=5). For a MAD A the equivalence class and upper cone each have size 2^|A|; the lower cone has size 2^𝔠. Split selected rows into two infinite pieces and recover the selection from the new family, then use the existing reverse size inequality and a continuum-sized refinement. These are counts of actual MAD families, not of distinct ideals or inequivalent degrees.

### Two-way Katětov incomparability

- [KatetovIncomparable](../InfinitaryCombinatorics/MAD/KatetovIncomparable.lean) realizes [Hrušák–García Ferreira, Proposition 2.8](https://matmor.unam.mx/~michael/reprints_files/ordering_MAD_families.pdf#page=6): under 𝔟 = 𝔠 every MAD has an incomparable MAD for **all maps**, not only finite-to-one ones. A finite ideal member also handles maps constant on the escape set.
- Interleave the reverse requirement with labelled batches: under 𝔰 ≤ 𝔟, any countably infinite AD seed extends to a weakly tight, completely separable MAD of size 𝔠 incomparable with each of at most 𝔠 prescribed MADs. In the reverse direction an entire disjoint batch ensures a positive preimage in every subsequent AD extension. The other direction reuses the image diagonal.
- [KatetovAntichain](../InfinitaryCombinatorics/MAD/KatetovAntichain.lean) iterates this simultaneous version to an antichain of size 𝔠⁺. It does not give a prescribed common upper bound, unlike the different, unconditional Proposition 2.5 in the same paper.

### Single-row Katětov witnesses

[KatetovStar](../InfinitaryCombinatorics/MAD/KatetovStar.lean) and [KatetovStarAntichain](../InfinitaryCombinatorics/MAD/KatetovStarAntichain.lean) implement [Hrušák–García Ferreira, Definition 5.2 and Theorem 5.3](https://matmor.unam.mx/~michael/reprints_files/ordering_MAD_families.pdf#page=14). The preimage of a member must be almost contained in one member. We distinguish the literal test on arbitrary maps from its injective version, and do not use transitivity of the former. An omitted natural in the source allows a constant map into every nonempty target. `star_omission_test` exhibits a failure of transitivity for the literal test under this convention. Completing the union by finitely editing the rows preserves cardinality and both identity comparisons. With these covering representatives we obtain a shared lower bound, a strict chain of length 𝔠⁺, and an antichain of size 𝔠 below any MAD. The chain can also begin strictly below the original family exactly when that family covers ω.

### Continuous images of Ψ-spaces

[PsiOrder](../InfinitaryCombinatorics/MAD/PsiOrder.lean), following [Hrušák–García Ferreira, Definition 5.2](https://matmor.unam.mx/~michael/reprints_files/ordering_MAD_families.pdf#page=14), relates three types of comparison. Each continuous surjection Ψ(A) → Ψ(B) gives an injective single-row witness B's carrier → A's carrier, hence a Katětov reduction I(A) ≤ₖ I(B). A continuous surjection fixing every natural exists exactly when each row of A is almost contained in a row of B. Thus every MAD has a strict predecessor and a local antichain of size 𝔠 for the continuous-image relation.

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

### Shelah–Steprāns families and open covers of ideals

`MAD/SSHurewicz` proves Definition 21's selection criteria and Proposition 22 of [Brendle–Guzmán–Hrušák–Raghavan](https://arxiv.org/pdf/2206.14936#page=9). Disjoint finite supports give columns: for each ideal member one fixed column eventually misses it. Only the first n+1 columns are needed in row n.

`MAD/IdealCovers` uses arbitrary ambient open covers of the actual Cantor subspace of ideal codes. `SetIdeal.selectCodes_iff` tests one finite selection along prescribed sets of rows. For proper ideals this gives Menger and Hurewicz equivalences; the latter also has the eventual pointwise formulation. `SS.hurewiczCodes` applies it to infinite AD families. The compactness argument adapts [Chodounský–Repovš–Zdomskyy](https://arxiv.org/pdf/1401.2283#page=3) in the ideal rather than dual filter convention. These statements do not identify a selection predicate with a forcing conclusion by definition.

### Mathias–Příkrý forcing for MAD ideals

[Chodounský–Guzmán, pp. 2–3 and before Proposition 70](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=3), [Brendle et al., before Proposition 22](https://arxiv.org/pdf/2206.14936#page=9), [Guzmán–Hrušák–Martínez-Celis, §1](https://www.matmor.unam.mx/~michael/preprints_files/GuzmanHrusakMartinez.pdf#page=1). All declarations below use `Forcing.MadMathias` and the dual filter, not arbitrary positive reservoirs.

- `MadMathias`: the finite stem and reservoir live on u. The reservoir is co-small there. `normalize` places it above the stem. Equal stems are centered, so the poset is σ-centered with ccc completion. `possible` identifies possible points below every cone.
- `MadMathiasImage`: the union of the stems is supported on u and is infinite exactly for positive u. `finite_iff` and `meets_iff` give the two truth values against each ground set s according as u ∩ s is small or positive. `destroys` supplies a concrete name destroying the given ground MAD family.
- `MadMathiasReduction`: an image under a ground f has finite intersection with s exactly when the preimage of s minus a finite exception is small on u. On ℕ, requiring preimages of finite sets to be small or finite gives `katetov_iff` or `katetovBlass_iff`. Without a fibre bound, for a MAD target A, `image_iff_local_reduction` uses precisely a reduction on a positive part of u. These last tests concern ground direct images of this name, not all names. No bounding property follows here merely from ccc.

### Preservation of unbounded families by Mathias forcing

`Forcing/MadMathiasReading`, `MadMathiasBlocks` and `MadMathiasPreservation` prove the generated-ideal form of [Chodounský–Repovš–Zdomskyy](https://arxiv.org/pdf/1401.2283#page=7), Lemma 1.3 and Theorem 1.4. For every proper generated ideal, Hurewicz of its Cantor codes is equivalent both to almost bounding of the Mathias–Prikry poset of its dual and to preservation of every ground unbounded family. The infinite index set comes after the ground bound and comparison is by zero extension on its complement. This does not assert ω^ω-bounding.

One implication reads each finite stem uniformly over all reservoirs. Conversely each sequence of positive block families gives one Boolean partition name dominating the first avoidance endpoints for every old small set. `ss_preserves_and_destroys` specializes to infinite SS AD families: the same σ-centered forcing preserves old unbounded families but destroys this MAD family.

### Canjar's criterion and the dual filters

`Forcing/MadMathiasCanjar` uses the same finite-stem reading and first-endpoint names. For any proper generated ideal the Menger property is equivalent to adding no dominating real by the Mathias forcing of its dual. If selection fails, one name dominates every old function at Boolean top. If it holds, for each name some fixed old function escapes at top. This does not equate Menger with preservation of all unbounded families.

`Forcing/MadMathiasFilter` identifies the admissible reservoirs for every proper free filter and transfers ambient open covers in both directions by bitwise complement. The original filter-subspace versions of [Chodounský–Repovš–Zdomskyy](https://arxiv.org/pdf/1401.2283), Theorems 1.1 and 1.4, thus need no AD generating-family hypothesis.

### Ground splitting in Mathias forcing

`Forcing/MadMathiasSplit` reads the infinite part of arbitrary subset names in the same Boolean completion. A single ground interval sequence works for fewer than 𝔟 names: whenever a name is infinite it meets every old infinite subunion infinitely often. Even and odd intervals give one simultaneous ground splitter. The argument uses Hurewicz, not just Menger, selections. `shelah_steprans_mathias` assembles [Chodounský–Guzmán](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=18), Proposition 70: the same σ-centered forcing is ccc, adds no unsplit or dominating real, is almost bounding and preserves all old unbounded families, yet its own generic union destroys the old MAD. No iteration claim.

### Countable approximations and raving extensions

`MAD/RavingPacking.lean` extracts the countable diagonal step of [Brendle–Guzmán–Hrušák–Raghavan, Proposition 34](https://arxiv.org/pdf/2206.14936#page=13) and [Chodounský–Guzmán, Proposition 74](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=18). The selected blocks of a universal γ-sequence eventually avoid each old member. A finite union of the selected blocks is already small, not a new infinite member.

`MAD/RavingExtension.lean`: under CH every countably infinite AD seed extends to a continuum-sized raving, completely separable MAD. Singleton rows escaping longer and longer initial segments rule out merely finite responses. This is a ground construction, not a proof here about the P-MAD generic family, parametrized diamonds, or 𝔭=𝔠.

### Generic family for P-MAD

`Forcing/PMad.lean`, `PMadNames.lean`, `PMadRaving.lean`: [Brendle–Guzmán–Hrušák–Raghavan, Proposition 34](https://arxiv.org/pdf/2206.14936#page=13) and [Chodounský–Guzmán, Proposition 74](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=18). Prove countable closure for countably infinite AD families ordered by reverse inclusion, and use variable membership in their generic union in the existing Boolean completion. `ground_cover` reads subset names locally and `small_eq` identifies the ideal as finite unions modulo finite errors. Maximality uses arbitrary subset names; `gammaValue X ≤ packedValue X` treats arbitrary Boolean tables of finite blocks on the part where the test holds, not just ground rows or tests forced by the top. No CH or generic filter in the ground universe is assumed.

### Base trees and the universal hyperspace criterion

- [BaseTree](../InfinitaryCombinatorics/MAD/BaseTree.lean) builds on `BaseTreeWidth`. `IsBase` is indexed by the initial ordinal of 𝔥. Each level is a maximal antichain, the order is strict reverse mod-finite containment, each node has 𝔠 immediate successors and the union is dense. `IsBase.ancestor_order` identifies **all** strict predecessors with the initial segment below the node's level.
- `routing` → `split_requirement` → `exists_refining` builds such a tree refining 𝔥 prescribed dense sets: each node at level i refines a condition of the i-th set. These sets need not be downward closed. This is the Balcar–Pelant–Simon theorem for ([ω]^ω, ⊆*), [Hrušák et al., Theorem 4.1](https://www.matmor.unam.mx/~michael/reprints_files/pseudocompactness_of_hyperspaces.pdf#page=5), using the method of [Balcar–Doucha–Hrušák, Theorem 2.1](https://arxiv.org/pdf/1211.3350#page=4). No assumption 𝔥 = 𝔠; no claim about general partial orders.
- `fa_iff_cofinal`, `fa_iff_cardinal`, `all_hyperspaces_iff_cofinal` and `all_hyperspaces_iff_cardinal` supply [Guzmán et al., Theorem 2.4(c)](https://arxiv.org/pdf/2004.08760v1#page=4) and [Corral–Rodrigues, Corollary 16(7)](https://arxiv.org/pdf/2309.03405v2#page=15). Universal pseudocompactness of the Vietoris hyperspaces is equivalent to 𝔥 = 𝔠 and a cofinal branch in **every** base tree. Equivalently require 𝔥 = 𝔠 and a branch of size 𝔠 in every such tree. Branches are inclusion-maximal chains, not just centered families.

### Distributivity and wide antichains

- [BaseTreeWidth](../InfinitaryCombinatorics/MAD/BaseTreeWidth.lean) uses `PsiForcingAxiom`, `PositiveDiagonal`, and `Invariants.Cofinality`. For ([ω]^ω, ⊆*), `splitting_rows` → `wide_rows` → `allocation` gives 𝔥 maximal antichains. Every infinite set is compatible with 𝔠 members of a single row. All pairs (condition, color) receive distinct compatible representatives, using one row per condition and 𝔠 colors. The proof uses the regularity theorem for 𝔥, not regularity of 𝔠. Compare the width step in [Balcar–Doucha–Hrušák, Theorem 2.1](https://arxiv.org/pdf/1211.3350#page=4). The rows themselves need not form a tree.
- `fa_height`: the continuum forcing axiom on this order implies 𝔥 = 𝔠. By dense-set coding, `bad_hyperspace_of_gap` yields [Hrušák et al., Theorem 4.2](https://www.matmor.unam.mx/~michael/reprints_files/pseudocompactness_of_hyperspaces.pdf#page=5): if 𝔥 < 𝔠 there is a MAD family of size 𝔠 with nonpseudocompact Vietoris hyperspace of nonempty closed sets of its Ψ space. This does not assert failure for every MAD family.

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

### One Miller real and Cohen indestructibility

[Brendle–Yatabe (2005), Def. 2.1.3 and Lemma 2.2.3](https://www.matmor.unam.mx/~michael/preprints_files/brendle_yatabe.pdf#page=6);
the Cohen consequence of [Chodounský–Guzmán (2021), Prop. 21](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=9).
`Forcing.MadMiller` uses the Boolean completion of nonempty rational perfect trees ordered by inclusion.
Lists store the newest entry first. From a locally infinite name, `reading` extracts a splitting skeleton,
with stronger conditions deciding points at least as large as their depths.
`child_dense` and `Reading.sparse` rule out a marked subskeleton by an actual subtree; a hit may precede the next split.
`destruction_transfer` converts destruction below a nonzero Miller value into destruction at the top for one Cohen real;
cutoffs need not be uniform in either the member or the condition. Thus `of_cohen` and `preserves_tight` preserve
Cohen-indestructible and tight MAD families under one Miller forcing.
This is not an equivalence for arbitrary unbounded-real forcings, an iteration result or full injective name reading.

### Miller trace and the 𝔡 bound

[Brendle–Yatabe (2005), Def. 2.1.3(2), Lemma 3.1.2 and Cor. 3.1.3](https://www.matmor.unam.mx/~michael/preprints_files/brendle_yatabe.pdf#page=17);
[Chodounský–Guzmán (2021), Def. 5, Props. 21 and 32(2)](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=11).
`Forcing.MadMiller.trace` uses branches hitting infinitely many initial segments. Eventual boundedness is proved
equivalent to a countable cover by pointwise bounded boxes. `marked_of_positive` discards all bounded cones
at once, then alternates marks and infinite splitting in the remaining cones. Reading names gives Miller destruction
⇒ I ≤K tr(Kσ). `dominating_le_of_reduction` works for any reduction, treating bounded ranges of labels separately.
Consequently `of_lt_d` rules out destruction of MAD families smaller than 𝔡 on any nonzero Boolean part
of one Miller forcing; no tightness assumption is needed.

### Three tests for Miller destruction

[Brendle–Yatabe (2005), Theorem 2.4.6(i), (v), (vi)](https://www.matmor.unam.mx/~michael/preprints_files/brendle_yatabe.pdf#page=15);
[Chodounský–Guzmán (2021), Proposition 21](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=9).
For an admissible ideal on ℕ, `Forcing.MadMiller` identifies three conditions: destruction on a nonzero Miller part,
Katětov reducibility to tr(Kσ), and destruction at the top of every nontrivial complete Boolean algebra adding
an unbounded real. `digit_unbounded` supplies that name in the actual tree order.
Conversely `from_unbounded` retains the same local condition, reporting the labels of all prefixes of the name.
Failure of `trace_avoidance` would decide, along decreasing nonzero conditions, successive digits, late overshoots
and high-scoring prefixes, producing a ground path violating its ground eventual bound. No nonzero lower bound of
this chain is assumed. `mad_iff_trace` gives the biconditional for the original generated ideal. The interface uses
set-sized Boolean algebras and names in the project's `Type`, not class forcing.

### Positive domains and injective tests for the Miller trace

[Brendle–Yatabe (2005), Theorem 2.4.6(ii)–(v)](https://www.matmor.unam.mx/~michael/preprints_files/brendle_yatabe.pdf#page=15).
`Forcing.MadMiller` states the universal tests as `no_trace_iff_positive`,
`no_trace_iff_positive_injective` and `no_trace_iff_injective`. The restricted maps really have
domain W, for every trace-positive W. A path beating any prescribed bound at successive splitting
levels gives the converse to the marked-tree criterion. Reading marks with a growing length
lower bound then preserves trace-smallness. For admissible ideals on ℕ, `thin_injective` treats
each parent before its children and makes each label larger than all preceding ones.
Thus ≤K, ≤KB and the existence of an injective reduction coincide for this particular target.
This is a combinatorial trace result; the reverse forcing construction is separate.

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

### Positive domains and injective tests for the Sacks trace

[Brendle–Yatabe (2005), Theorem 2.4.5(ii)–(v)](https://www.matmor.unam.mx/~michael/preprints_files/brendle_yatabe.pdf#page=14).
In `Forcing.Sacks`, `no_trace_iff_positive`, `no_trace_iff_positive_injective` and
`no_trace_iff_injective` keep the universal tests over arbitrary maps on positive domains,
injections on positive domains and global injections. A map on W has domain W, not the whole tree.
`visits_perfect` finds a perfect set in the limsup of the cylinders, not just in their closure.
`thin_trace` marks a binary scheme of disjoint subcells, with each new label strictly above all
previous labels. Preimages of trace-small sets remain trace-small. For admissible ideals on ℕ
reducing to this particular trace, ≤K, ≤KB and the existence of an injective reduction coincide.
The reverse forcing construction is separate.

### Constructing strongly MAD families of functions

- [EDStrong](../InfinitaryCombinatorics/MAD/EDStrong.lean) covers [Raghavan, Definitions 1–2, Lemma 14 and Theorem 15](https://dilip-raghavan.github.io/Papers/svmadfund.pdf#page=9). For an ED family of size below 𝔟 and a sequence of functions avoiding it, `ed_simultaneous_extension` finds **one total function** eventually different from every old one but agreeing infinitely often with each test. It codes graphs by sets of naturals, uses `simultaneous_escape`, and thins the resulting orthogonal set by `splice_active_graphs` with a safe fallback.
- `stronglyMADED_extension` and `stronglyMADED_of_b_eq_c`: under 𝔟 = 𝔠 any ED seed smaller than 𝔠, even the empty seed, extends to a strongly MAD family of functions of size 𝔠. `ed_schedule` handles finite-character side conditions without a regularity hypothesis. Examples give partial-function tests, a MAD of graphs with columns, and nonanalyticity for the **same** family. Avoidance itself uses only finite unions of graphs and finite errors, not columns. No claim about strongly MAD sets, very MAD functions or forcing models here.

### Analytic subfamilies of a strongly MAD family of functions

- [EDPerfect](../InfinitaryCombinatorics/MAD/EDPerfect.lean) proves [Raghavan, Corollary 38](https://dilip-raghavan.github.io/Papers/svmadfund.pdf#page=19) in the stronger form that **every analytic subfamily** is countable. In particular there is no nonempty perfect subset. Nonanalyticity of the whole family alone would not settle this for subfamilies that need not be maximal.
- A direct Baire category proof on the closed core of an arbitrary Polish parametrization needs neither injectivity nor a forcing hypothesis. In `group_hits` the member agreeing with the single old function at an arbitrarily late coordinate can vary with that coordinate. This is not a proof of Cohen indestructibility.

### A Borel maximal eventually different family

`MADTheory.exists_borel_maximalED` gives a Borel maximal eventually different family of size 𝔠 in Baire space, the existence conclusion of [Horowitz–Shelah, Theorem 1](https://arxiv.org/abs/1605.07123). Maximality tests **total** functions, not every infinite partial function.

The proof follows [Schrittesser, §§2–3](https://arxiv.org/pdf/1703.01806#page=4). `EDCoherence` assigns almost disjoint sets of odd addresses. With finitely many terminal addresses, `BorelMED.untangled` assembles one branch along an increasing chain of compatible codes. Infinitely many terminal addresses have at most one agreement with any prefix code. Only in the latter case does `BorelMED.modify` change those addresses. Even coordinates still recover the input; Lusin–Souslin gives Borelness of the actual range. No effective Borel rank or choice-free metatheoretic statement is claimed.

### From a Borel MED family to a closed family of the same size

`MADTheory.closed_lift_maximalED` takes any Borel maximal eventually different family to a closed one of the same cardinality. `exists_closed_maximalED` specializes this to size 𝔠. Closed means closed in Baire space with its product topology.

`ClosedWitness.of_borel` represents a Borel set by a closed relation with exactly one witness in every nonempty fibre. Countable unions use the least successful index. Following the parity coding idea in [Schrittesser §4, Lemma 4.1](https://arxiv.org/pdf/1703.01806#page=6), even coordinates preserve maximality and odd ones encode both prefixes. A continuous left inverse proves closedness of the image; any differing digit rules out all sufficiently late odd agreements. This direct topological proof does not assert the source's effective rank reductions.

#### Shelah's P(𝔟,𝔰) method

- [Guzmán, Definition 28 and Theorem 30](https://www.matmor.unam.mx/~oguzman/complsep.pdf#page=18).
  [ShelahMeeting](../InfinitaryCombinatorics/MAD/ShelahMeeting.lean)
  states `HasP` with genuine ordinal types 𝔟 and ω and requires a hit strictly
  below the supremum. `shelah_theorem30` gives a completely separable MAD of
  size 𝔠 under 𝔞 < 𝔰 and P(𝔟,𝔰). The extension proof only needs 𝔟 < 𝔰
  and those tables. It retains any prescribed countably infinite AD family;
  every positive set **contains** an entire member.
- [ColumnTests](../InfinitaryCombinatorics/MAD/ColumnTests.lean)
  supplies 𝔟 tests for disjoint columns. The relevant old members are
  almost contained in their columns and meet the target infinitely.
  [SplitterSeats](../InfinitaryCombinatorics/MAD/SplitterSeats.lean)
  puts each test at individual distance of cardinality < 𝔟, without a
  common short bound for all tests on one row.
  [MovingTests](../InfinitaryCombinatorics/MAD/MovingTests.lean)
  handles both divergence and a tag ending at a prefix.
  [PositiveAddress](../InfinitaryCombinatorics/MAD/PositiveAddress.lean)
  and [FreshAddress](../InfinitaryCombinatorics/MAD/FreshAddress.lean)
  read a fresh address directly from a positive diagonal.
- [FirstExit](../InfinitaryCombinatorics/MAD/FirstExit.lean) and
  [ScheduledEscape](../InfinitaryCombinatorics/MAD/ScheduledEscape.lean)
  turn too many distinct exit levels into a premature positive split.
  [ShelahTower](../InfinitaryCombinatorics/MAD/ShelahTower.lean)
  preserves all earlier tests of old tags at limit stages. No regularity
  of 𝔰 or 𝔠 is assumed. The complementary 𝔰 ≤ 𝔞 case uses the separate
  construction already in the library. No unconditional P(𝔟,𝔰) is claimed.

#### Completely separable extensions below the first singular limit

- [Guzmán, Lemmas 24, 26, Corollary 27 and Proposition 29](https://www.matmor.unam.mx/~oguzman/complsep.pdf#page=16).
  [OrdinalMasks](../InfinitaryCombinatorics/MAD/OrdinalMasks.lean)
  uses an unbounded family of 𝔟 functions to hit every infinite subset
  of a countable well-order by a table of order type ω.
  [FiniteAlephMasks](../InfinitaryCombinatorics/MAD/FiniteAlephMasks.lean)
  lifts those tables to every finite-index aleph at least 𝔟.
- [AlephPlanks](../InfinitaryCombinatorics/MAD/AlephPlanks.lean)
  decomposes a successor initial order into consecutive intervals of
  predecessor length. If no interval contains 𝔟 points of a given test
  set, one spare interval lies between an infinite initial sample and a
  later point. [ParallelRows](../InfinitaryCombinatorics/MAD/ParallelRows.lean)
  uses that interval to store the tables needed for the sample; local
  tables for the other case run in separate lanes.
  [RealizeRows](../InfinitaryCombinatorics/MAD/RealizeRows.lean)
  turns this into one table per index with a strictly early witness.
  This proves the initial-cardinal instance of Proposition 29 needed
  for 𝔟 < 𝔰 < ℵ_ω, not its arbitrary-ordinal formulation.
- [BelowFirstLimit](../InfinitaryCombinatorics/MAD/BelowFirstLimit.lean):
  `extension_below_first_limit_successor` extends every countably
  infinite AD seed to a completely separable MAD of size 𝔠 under
  𝔰 < ℵ_{ω+1}. The endpoint 𝔰 = ℵ_ω is impossible by the countable
  boundedness lemma for splitting. No bound on 𝔠 is needed; nothing
  here addresses 𝔰 = ℵ_{ω+1} without additional hypotheses.
### Completely separable weakly tight families when 𝔰 ≤ 𝔟

- [Mildenberger–Raghavan–Steprāns, Theorem 6](https://arxiv.org/pdf/1204.1810#page=3). In `MAD/ColumnSplitting`, `ColumnSplitting.bound` and `exists_minimum_columnSplitting` give 𝔰_{ω,ω} = 𝔰. Each side has infinite intersection with infinitely many rows; the two sets of rows need not coincide. This differs from `OmegaSplitting`, which splits every row. Use a common cutoff if 𝔰 < 𝔟 and the existing simultaneous splitting bound if 𝔟 ≤ 𝔰.
- [Raghavan–Steprāns, §2, Theorem 5](https://arxiv.org/pdf/1010.1226#page=4); combined statement in [Guzmán, Theorem 13](https://doi.org/10.1017/jsl.2023.25). `MAD/FreshRoute` → `TaggedEscape` → `WeakColumns` → `WeakBookkeeping` → `WeakTight`. Use the binary tree for the generated ideal and again for the row ideal. A batch has countably many labels: infinite traces on individual rows inherit a row label; sets finite on every row follow a master label. Explicitly avoid short labels and finite covers lost on the diagonal. The recursion works at singular continuum as well. `weakly_tight_separable_extension` retains any countably infinite AD seed in one completely separable weakly tight MAD family of size 𝔠. Every positive sequence has one member inside its union meeting infinitely many terms infinitely; constant sequences enforce literal containment. No tightness or existence above 𝔟 is inferred.

### No greatest MAD ideal under 𝔰 ≤ 𝔟

[Guzmán, Corollary 28](https://doi.org/10.1017/jsl.2023.25): if 𝔰 ≤ 𝔟, the Katětov order on MAD ideals has no **top**. This does not rule out maximal elements. A map witnessing I(A) ≤K I(B) pulls A-small sets back to B-small sets. For any given B, `MADTheory.exists_not_katetov_below` constructs a completely separable weakly tight A defeating every such map.

- `KatetovDiagonal` deals directly with total maps. If the old small sets do not yet refute f, the image after deleting any finite union of B-members must be positive. Choose a section over an infinite orthogonal subset of this image and apply maximality of B. This gives an unremoved B-member with positive image, hence infinitely many such rows. The column argument adds one generator hitting infinitely many of those rows infinitely often. Its preimage has infinitely many infinite traces and cannot be B-small.
- `NoKatetovTop` uses weak tightness bookkeeping: a list of at most 𝔠 target families paired with all maps still fits the schedule. No injectivity restriction on the maps, no general forcing hypothesis of Theorem 27 and no conclusion for 𝔟 < 𝔰.

### Tree tightness for families of functions

- [EDTree](../InfinitaryCombinatorics/MAD/EDTree.lean) uses [Fischer–Switzer, Definitions 2.1–2.2 and Proposition 2.3](https://arxiv.org/pdf/2104.11291#page=5): one old function densely diagonalizes all the positive pruned trees, matching at a **new** coordinate above every node. It proves equivalence with Raghavan's strong MAD property for functions, in particular maximality. No closure under unions is assumed for the “tree ideal”.
- The equivalent test by countably many relations excludes finite unions of graphs **and columns**. Descend in each tree before using the finite exceptional set of pairs; a large supply of values at just one coordinate would not suffice. The associated graph-plus-columns family is tight in the ordinary set-ideal sense; no converse to that last implication is claimed.
- [EDTreeMartin](../InfinitaryCombinatorics/MAD/EDTreeMartin.lean) gives the full conclusion of [Theorem 2.4](https://arxiv.org/pdf/2104.11291#page=6) under MA(σ-centered) or CH. Every ED seed of size less than the continuum extends to a tree-tight ED family of size continuum. The proof only needs 𝔟 = 𝔠 via the existing strong MAD extension. The directed-set Martin principle implies 𝔭 = 𝔠 using the dual Mathias–Příkrý order; we use neither Bell's converse nor a generic-extension construction.

### Cohen preservation for strongly MAD families of functions

- [CohenED](../InfinitaryCombinatorics/Forcing/CohenED.lean) proves the Boolean form of [Raghavan, Corollary 37](https://dilip-raghavan.github.io/Papers/svmadfund.pdf#page=19) in the sense of [Definition 26](https://dilip-raghavan.github.io/Papers/svmadfund.pdf#page=13). Below the original nonzero condition, a sequence of names forced to escape each old finite union of graphs admits **one ground function** forced to agree infinitely often with each name. No function name can be forced eventually different from every old member either.
- The proof uses countably many distinct tables of possible values per name on a dense basis. It works for countable preorders (including Fn(ω,2)) and Fn(I,ω) with arbitrary index set I. No elementary-submodel preservation, general ccc, or countable support iteration theorem is asserted.

- [EDAgreement](../InfinitaryCombinatorics/Forcing/EDAgreement.lean) computes the complementary Boolean values for infinite agreement and eventual difference. [CohenEDTrees](../InfinitaryCombinatorics/Forcing/CohenEDTrees.lean) reflects arbitrary positive tree names to ground possibility trees and verifies both positivity and dense diagonalization in both directions on check names. No name is required to be an old tree.
- [BinaryCohenED](../InfinitaryCombinatorics/Forcing/BinaryCohenED.lean) transfers countability of the tables along the surjective reduction modulo two. This yields [Fischer–Switzer, Theorem 3.1](https://arxiv.org/pdf/2104.11291#page=7) in Boolean values for literal Add(ω,κ), all finite partial functions from κ × ω to {0,1}. The same old function densely diagonalizes every tree in the sequence without strengthening the original condition.

### Adding a real destroys old analytic maximal ED families

- [EDCantor](../InfinitaryCombinatorics/MAD/EDCantor.lean) embeds Cantor space continuously and injectively into any uncountable analytic subset of Baire space. Its binary splitting separates **images** of the original Polish parametrization, which need not be injective. [AnalyticED](../InfinitaryCombinatorics/Forcing/AnalyticED.lean) proves the Boolean form of [Fischer–Switzer, Theorems 3.3 and 3.4(1)](https://arxiv.org/pdf/2104.11291#page=8).
- For any complete Boolean algebra and any condition p forcing a binary name to differ from all old reals, every old ED family containing an uncountable analytic subset or a nonempty perfect subset admits one name forced by **that same p** to be eventually different from all its old members. Thus every analytic maximal ED family loses maximality. This tests the old family, not its reinterpretation in the extension. There is also a Baire-name version for analytic maximal families and a concrete Sacks-branch test on a closed maximal family.
- Infinite agreement with one old member determines a unique old input to the continuous injection. The proof never takes a countable descent to have a nonzero lower bound and makes no large-cardinal claim from Theorem 3.4(2).

### Sacks preservation for strongly MAD families of functions

- [SacksED](../InfinitaryCombinatorics/Forcing/SacksED.lean) proves the single-step consequence of [Raghavan, Theorem 52](https://dilip-raghavan.github.io/Papers/svmadfund.pdf#page=24) for Sacks forcing in the sense of Definition 26, including preservation of maximality. Read all the Boolean digits together, then fuse the countably many relative dense hitting tests to an actual perfect condition.
- The witness may vary on incompatible refinements. The join over old members is outside the meet over names. We do not assert a fixed witness for the original condition, elementary-submodel preservation, or an iteration theorem.

### Miller preservation for strongly MAD families of functions

- [MadMillerED](../InfinitaryCombinatorics/Forcing/MadMillerED.lean) proves the single Miller step at Definition 26 level from [Raghavan, Theorem 52](https://dilip-raghavan.github.io/Papers/svmadfund.pdf#page=24). Code finite truth tables as an infinite subset name and use the superperfect reading to decide any fixed bit at all sufficiently deep cells. A second fusion meets countably many dense tests, separately above every direction of each split.
- The same old function hits all countably many positive names on a strengthening; maximality follows. Different strengthenings may use different functions. No general diagonal-fusion, elementary-submodel, or iteration result is asserted.

- [EDCells](../InfinitaryCombinatorics/Forcing/EDCells.lean) and [EDTreeFusion](../InfinitaryCombinatorics/Forcing/EDTreeFusion.lean) provide a common criterion and prove that single Sacks and Miller steps also preserve **tree tightness**. Since a node may be absent, use “absent or a new match” before taking the meet over all trees and nodes. These are single-step consequences of [Fischer–Switzer, end of Section 4](https://arxiv.org/pdf/2104.11291#page=11) and [Theorem 6.1](https://arxiv.org/pdf/2104.11291#page=13), not strong preservation in the elementary-submodel sense.

### Infinite agreement and category

- [EDCategory](../InfinitaryCombinatorics/MAD/EDCategory.lean) proves [Raghavan, Theorems 18 and 20](https://dilip-raghavan.github.io/Papers/svmadfund.pdf#page=11) for the actual meagre ideal on Cantor space. An arbitrary ι-indexed family can be met infinitely often by a single function exactly when |ι| < cov(𝓜), equivalently for total functions, partial functions with infinite domains, or wide slaloms of width **exactly** 2ⁿ. For finite packets and interval selection see [Bartoszyński, §4](https://arxiv.org/pdf/math/9910015#page=14).
- This identifies `Relational.dominating ED`, not the least size `edNumber` of a maximal ED family. A mere upper bound on widths would allow empty rows.

### Uniform destruction of maximal ED families

- [EDDestruction](../InfinitaryCombinatorics/Forcing/EDDestruction.lean) gives a Boolean version of the common obstruction in [Raghavan §5, p. 14](https://dilip-raghavan.github.io/Papers/svmadfund.pdf#page=14). For a fixed name, eventual difference from all old functions is equivalent to missing **every** old maximal ED family of any one realized size. It suffices to test the minimum size edNumber by applying coordinatewise transpositions to a whole family. The equivalence does not allow a different name for each family.
- Nonempty random products, classical Mathias, Hechler and standard eventually different forcing each have a single top-condition witness destroying all old maximal ED families. Classical Mathias allows arbitrary infinite reservoirs, unlike Mathias–Prikry over a fixed filter. These conclusions concern graphs of functions, not arbitrary MAD families on the naturals.

### Saturation and representatives

- [Saturation](../InfinitaryCombinatorics/MAD/Saturation.lean) formalizes [Shelah, Sh:935, Definition 0.3(4)](https://arxiv.org/pdf/0904.0816#page=2). For `ShelahSaturated`, each positive set almost contains a member, equivalently continuum many. Inside any positive set of a MAD ideal we produce a continuum-sized antichain of positive sets modulo finite: column k takes one fresh point from each of the first k+1 traces.
- Here `CompletelySeparable` means literal containment. Arbitrary finite changes to each member preserve the ideal and saturation; adding a common point defeats literal containment. Conversely, `ShelahSaturated.rectify` simultaneously chooses representatives giving literal containment while fixing any prescribed subfamily smaller than the continuum, without assuming regularity. Thus the two **existence statements** are equivalent; no unconditional existence is claimed.

### Singular limits and simultaneous local spectra

- [SpectrumLimits](../InfinitaryCombinatorics/MAD/SpectrumLimits.lean) adds Hechler’s singular-limit condition, as stated by [Shelah and Spinas, §0](https://arxiv.org/pdf/1402.5616#page=1), to `spectrum_refine` and `spectrum_countable_sup`: a singular κ with sup(Sp ∩ κ) = κ belongs to Sp. The index set is a cofinal subset of the initial ordinal. Its size need not itself be realized.
- Given a MAD family A and a prescribed spectrum value k(a) on each row, a single MAD family M makes every such a positive for I(M), with a MAD trace of exactly k(a) on the subtype a. Rows from other blocks add no infinite traces. This is not a forcing realization theorem, and it does not exclude isolated spectrum points of countable cofinality.

#### Preservation of an old refinement below one condition

- [MadRefinement](../InfinitaryCombinatorics/Forcing/MadRefinement.lean)
  is the Boolean analogue of `refinement_orthogonal` in
  [Extension](../InfinitaryCombinatorics/MAD/Extension.lean).
  For condition p, family A and carrier s, `PreservesOn p A s` compares
  each name’s infinite hits on s below p with the join of its infinite hits
  on members of A. At the top and on the whole space this is equivalent to
  the existing `InfiniteName` / `finiteOn` criterion.
- For an AD skeleton and old subfamilies supported on its members,
  preservation of the refinement is equivalent to preservation of the
  skeleton and each fibre on its own carrier, all below the same p.
  Finite local maximal families pass automatically. Arbitrary injections
  transport the tests without changing their Boolean values.
- This name-by-name criterion does not assert iteration preservation or
  cardinal preservation and is not the exact forcing construction in
  [Shelah–Spinas, Theorem 4.1](https://shelah.logic.at/files/95614/1038.pdf#page=8).

### Positive branching and the ⁺-Ramsey property

- [PlusTree](../InfinitaryCombinatorics/MAD/PlusTree.lean) follows
  [Guzmán, Definition 1(4) and Lemma 11](https://arxiv.org/pdf/1810.08763#page=6).
  On every I(A)⁺-branching tree, `PlusRamsey` asks for a branch with positive
  **range**. This is neither homogeneity on all infinite subsets nor a test
  restricted to increasing branches. Refine to disjoint infinite immediate
  successor sets inside different old members. For each old small set, all
  sufficiently deep rows meet it only finitely.
- [PlusMiller](../InfinitaryCombinatorics/MAD/PlusMiller.lean) proves Proposition
  12 and Corollary 13 of the same paper. Use the existing Miller trace test
  for one-step indestructibility. Each thinning makes a new member frequent,
  preserving every earlier promise. The limit branch hits infinitely many
  distinct old members infinitely often. In particular every tight MAD and
  every MAD of size below 𝔡 is ⁺-Ramsey, with a witness of size 𝔞 when
  𝔞 < 𝔡. These results alone assert neither a converse nor general existence.

#### Splitting and simultaneous avoidance on Miller trees

- [MillerChart](../InfinitaryCombinatorics/MAD/MillerChart.lean) indexes
  splitting nodes by finite addresses, recording the actual first direction
  between successive splits. Refinements compose. A sequence of nested charts
  with strictly growing stems has a single real through them all.
- [MillerColor](../InfinitaryCombinatorics/MAD/MillerColor.lean) gives the
  split-coordinate form of [Guzmán, Corollary 18](https://arxiv.org/pdf/1810.08763#page=9).
  A monochromatic subchart exists exactly when hits of that colour cannot be
  eventually bounded node by node on all branches. Pruning the countable tree
  replaces the game argument; convert local indices to actual values and back.
- [MillerSplitting](../InfinitaryCombinatorics/MAD/MillerSplitting.lean)
  gives the chart version of Definition 19 and Proposition 20. The two colours
  may be realized on separate subcharts. The minimum family size is 𝔰, and
  one sequence also splits positive sets for AD ideals.
- [MillerAvoid](../InfinitaryCombinatorics/MAD/MillerAvoid.lean) replaces
  the threshold step of Lemmas 21–22 and Claim 24 by eventual bounds on
  countably many finitely branching fans. On a chart with split values at
  least the address length, thin once so that **every** branch has range
  outside the ideal generated by any given family of fewer than 𝔡
  node-bounded tests. Those tests need not be almost disjoint.

#### Guzmán’s ⁺-Ramsey MAD theorem

- [PlusCut](../InfinitaryCombinatorics/MAD/PlusCut.lean) and
  [PlusTrace](../InfinitaryCombinatorics/MAD/PlusTrace.lean) implement
  the first-split bookkeeping in [Theorem 23 and Claim 24](https://arxiv.org/pdf/1810.08763#page=11).
  Charge batches with shorter compatible keys and the discarded sides.
  A batch can have countably many keys; its whole row need not follow
  any one of them. Diagonalize past all mismatches before using a key on
  a remaining infinite subset.
- [PlusRoute](../InfinitaryCombinatorics/MAD/PlusRoute.lean): each old
  label reads at most one stream of binary choices. Fuse along a new stream.
  Any finite ideal cover of the resulting range would be accounted for by
  one finite stage, contradicting avoidance at its next refinement.
- [PlusExtension](../InfinitaryCombinatorics/MAD/PlusExtension.lean) schedules
  trees alone. Add a countably infinite batch inside one branch range,
  sharing a fresh key within that batch. Full trees on positive sets recover
  literal containment, hence complete separability in the large-𝔞 case.
- [Formalizations/Classics/Guzman](../Formalizations/Classics/Guzman.lean) applies the existing
  𝔰 ≤ 𝔡 theorem. In ZFC, `plus_ramsey_mad` gives a ⁺-Ramsey MAD family;
  when 𝔞 < 𝔰 use Miller preservation of a small witness. Under 𝔰 ≤ 𝔞,
  `extend_countable` retains any countably infinite AD seed in a completely
  separable ⁺-Ramsey MAD family of size 𝔠. Every positive-branching tree has
  a branch whose range contains 𝔠 whole members. Neither complete separability
  nor size 𝔠 is asserted unconditionally.
- [WeakBookkeeping](../InfinitaryCombinatorics/MAD/WeakBookkeeping.lean)
  now has `run_inside`, preserving a prescribed pool at every stage; the
  `run` interface is unchanged. For [Corollary 25](https://arxiv.org/pdf/1810.08763#page=14),
  `in_tall_ideal` still assumes 𝔰 ≤ 𝔞. Choose the seed inside the given
  tall ideal and refine before insertion to keep every member of the same
  completely separable ⁺-Ramsey MAD family in the ideal.

#### Three separations witnessed by one ⁺-Ramsey family

- [Laflamme](../InfinitaryCombinatorics/MAD/Laflamme.lean) uses a countable
  union of actual Cantor closed sets in [Guzmán’s Definition 26](https://arxiv.org/pdf/1810.08763#page=14).
  An extending ideal must contain Fin and be proper. Uniform finite bounds
  on occupancy of [n, 2n] give one tall Fσ ideal.
- [PlusObstruction](../InfinitaryCombinatorics/MAD/PlusObstruction.lean)
  applies Ramsey for pairs to thin any infinite set of binary words to one
  with at most one recurrent branch. This proves tallness of the Sacks
  trace. Transport it and WT onto the same integers and intersect them
  with the Fσ ideal.
- [Corollary 27](../Formalizations/Classics/PlusObstruction.lean) assumes 𝔰 ≤ 𝔞.
  One completely separable ⁺-Ramsey MAD family of size 𝔠 is neither weakly
  tight nor Laflamme and admits a full Boolean destruction name for Sacks.
  The same family is destroyed by every complete Boolean algebra carrying
  a forced-new binary sequence, not by assertion for no-new-reals forcings.

#### Two counterexamples to ⁺-Ramsey under CH

- [Guzmán, Propositions 31 and 34](https://arxiv.org/pdf/1810.08763#page=16).
  [BranchFans](../InfinitaryCombinatorics/MAD/BranchFans.lean) codes each
  successor fan by countably many disjoint old members. This keeps it
  positive through every AD extension, but each path range lies on an
  old branch. The entire continuum-sized branch family is kept out of
  the countable stage and tested for orthogonality throughout. Maximal
  extension of the seed together with all branches already gives a
  continuum-sized MAD which is not ⁺-Ramsey in ZFC.
- [FSigmaDiagonal](../InfinitaryCombinatorics/MAD/FSigmaDiagonal.lean)
  uses compact closed slices of the actual Cantor space. Finite blockers
  code all Fσ ideals. Decide the countably many cones and avoid
  countably many prescribed small sets while staying positive. At most
  one ray can have infinite trace, and that ray can be removed.
  [LaflammeBranch](../InfinitaryCombinatorics/MAD/LaflammeBranch.lean)
  uses this to exclude every proper Fσ superideal, yielding a Laflamme
  MAD which is not ⁺-Ramsey.
- [PairSeparators](../InfinitaryCombinatorics/MAD/PairSeparators.lean)
  asks only that each ordered pair be separated by one test on a
  countable list. Make decisions in the ideal of sets leaving only
  finitely many positive rows, removing at most one exceptional member.
  This hits infinitely many rows infinitely often by one orthogonal set.
  [WeakTightBranch](../InfinitaryCombinatorics/MAD/WeakTightBranch.lean)
  uses the selection to obtain a weakly tight MAD which is not ⁺-Ramsey.
  Orthogonality to branches suffices; the selection lemma is not stated
  as the antichain conclusion of Lemma 33. Both existence results use CH;
  the witnesses need not coincide.

#### MAD families with a Cantor subfamily detect the addition of a real

- Start with [Brendle–Yatabe's example, p. 2](https://www.matmor.unam.mx/~michael/preprints_files/brendle_yatabe.pdf#page=2)
  and the existing Sacks API for [Theorem 2.4.5](https://www.matmor.unam.mx/~michael/preprints_files/brendle_yatabe.pdf#page=14).
  [MadBranchCodes](../InfinitaryCombinatorics/Forcing/MadBranchCodes.lean)
  needs only an injection from Cantor space into the AD family whose
  coordinate membership tests are open. Its cylinder labels give **finite**
  visiting sets for the preimages of all small sets. For the full branch
  example a Katětov–Blass map also follows, retaining only the countable
  trace bound when changing labels.
- [MadBranchDestruction](../InfinitaryCombinatorics/Forcing/MadBranchDestruction.lean)
  equates an infinite orthogonal name with a new binary real below the
  same positive condition for a MAD containing an uncountable Borel
  subfamily or all old branches. Destruction implies a new real for
  *any* MAD. Apply this to the ZFC continuum-sized non-⁺-Ramsey example,
  in particular for Sacks forcing. [MadBranchExamples](../InfinitaryCombinatorics/Forcing/MadBranchExamples.lean)
  gives the two CH instances from [Guzmán, Propositions 31 and 34](https://arxiv.org/pdf/1810.08763#page=16).
  No general implication from failure of ⁺-Ramsey, the Laflamme property
  or weak tightness alone is asserted.

#### Bounding forcings and failure of ⁺-Ramsey

- [Guzmán, Proposition 36 and the construction of Lemma 35](https://arxiv.org/pdf/1810.08763#page=19).
  [MadBounding](../InfinitaryCombinatorics/Forcing/MadBounding.lean)
  captures countably many hits by finite blocks below a common strengthening.
  Every old member must contain each ray it meets infinitely; it need not
  be a tree. [MadBoundingFans](../InfinitaryCombinatorics/Forcing/MadBoundingFans.lean)
  handles a terminal live node or recurrence arbitrarily far along an old member.
- [MadBoundingTree](../InfinitaryCombinatorics/Forcing/MadBoundingTree.lean)
  bounds children for all addresses and cutoffs for all old members,
  producing a finitely branching ground core of possible live addresses.
  [MadBoundingCapture](../InfinitaryCombinatorics/Forcing/MadBoundingCapture.lean)
  gives one new orthogonal member satisfying the ray invariant and
  meeting the specified name infinitely on a positive condition. This
  supplies Proposition 36 without asserting the exact tree output of Lemma 35.
- [MadBoundingFamily](../InfinitaryCombinatorics/Forcing/MadBoundingFamily.lean)
  uses properness to count local readings, not all names in the completion.
  Under CH, one MAD which is not ⁺-Ramsey survives every individual test
  on any nonempty list of at most continuum many nonempty proper
  ω^ω-bounding orders of size at most continuum.
  [MadBoundingCriterion](../InfinitaryCombinatorics/Forcing/MadBoundingCriterion.lean)
  adds the converse via Guzmán's Proposition 12 and the existing Miller
  trace test. Survival of any non-⁺-Ramsey MAD entails bounding without
  CH or properness. Under the given hypotheses both the single-order
  and the simultaneous versions are therefore equivalences.
  [MadBoundingPair](../InfinitaryCombinatorics/Forcing/MadBoundingPair.lean)
  applies this to Sacks and random forcing with the same witness,
  not to their product or iteration.

#### Internal pseudointersections in one free ultrafilter

- [Guzmán–Hrušák–Rodrigues–Todorčević–Tomita, §3](https://arxiv.org/pdf/2004.08760#page=6).
  [UltraIntersection](../InfinitaryCombinatorics/MAD/UltraIntersection.lean)
  requires the pseudointersection itself to belong to U. The minimum is
  regular, ℵ₀ ≤ 𝔭(U) ≤ 𝔰, and ℵ₀ < 𝔭(U) is the countable P-point test.
  [UltraChain](../InfinitaryCombinatorics/MAD/UltraChain.lean)
  builds a strictly decreasing chain modulo finite of length 𝔭(U) with
  no internal pseudointersection. Equality 𝔭(U) = 𝔠 is equivalent to
  regularity of 𝔠 together with a decreasing base of length 𝔠.
- [PsiUltraExtension](../InfinitaryCombinatorics/MAD/PsiUltraExtension.lean)
  proves Theorem 3.1 and Corollary 3.2. The Vietoris hyperspace of a MAD
  of size below 𝔭(U) is U-pseudocompact. If 𝔭(U) = 𝔠, every infinite AD
  family of size below 𝔠 extends to such a MAD, for that very U. Schedule
  all functions, not just selectors; a large constant fibre or an old
  hit allows repetition. Neither selectivity nor size 𝔠 of the output
  is asserted, and the hypothesis on U is not a ZFC existence claim.

#### A stationary fin-intersecting subfamily, but none on a club

- [Corral–Rodrigues, Theorem 10](https://arxiv.org/pdf/2309.03405#page=11).
  [StationarySelectors](../InfinitaryCombinatorics/MAD/StationarySelectors.lean)
  chooses at most one point per block of a fixed wide sequence. A stage
  can realize any exact infinite trace or simultaneously meet all
  countably many positive requests infinitely often.
  [StationaryRequests](../InfinitaryCombinatorics/MAD/StationaryRequests.lean)
  uses an Ulam stationary partition and the original homogeneous mark
  of each previous block test.
- [StationaryTraces](../InfinitaryCombinatorics/MAD/StationaryTraces.lean)
  constructs a single injectively indexed MAD under CH. One actual
  member meets each set of a prescribed positive sequence infinitely
  often. A stationary subfamily is fin-intersecting. Every club subfamily
  realizes all infinite traces on the same fixed sequence, and so fails
  fin-intersection. This is not a statement about all uncountable
  subfamilies.

#### A fixed block obstruction under Cohen forcing

- [Corral–Rodrigues, Theorem 8](https://arxiv.org/pdf/2309.03405#page=9).
  [MadCohenTraces](../InfinitaryCombinatorics/Forcing/MadCohenTraces.lean)
  evaluates the finite intersections of the retained traces on Boolean
  names. Countably many possible-point sets give a ground splitter on
  the whole condition forcing the index set infinite. Two disjoint old
  traces then refute every new thinning for the same block sequence.
  The ground AD and maximality clauses are included separately. CH is
  used to obtain the witness, not the preservation test. The Cohen
  presentation uses finite partial functions into the natural numbers
  on an arbitrary set of coordinates.

### Functions, spectrum and topology

- [VanDouwen](../InfinitaryCombinatorics/MAD/VanDouwen.lean) spends one reserve function per task to construct a continuum-sized eventually different family meeting every infinite partial function infinitely often, without cardinal hypotheses. [Graphs](../InfinitaryCombinatorics/MAD/Graphs.lean) gives the subtype-domain version and the characterization by maximality of the graphs together with all vertical columns.
- [Spectrum](../InfinitaryCombinatorics/MAD/Spectrum.lean) proves minimum 𝔞, maximum 𝔠 and closure under countable suprema. Refining each member a of a MAD family A by a MAD family of size κₐ realizes max(|A|, supₐ κₐ).
- In [Ψ(A)](../InfinitaryCombinatorics/MAD/Psi.lean), a set of natural numbers has compact closure exactly when it belongs to I(A). Tightness means a single compact set meets every term of any sequence of such sets with noncompact closures infinitely often. The [classical application](../Formalizations/Classics/Psi.lean) uses the open-family criterion for pseudocompactness.

### ω*, simultaneous limits and universal pseudocompactness

- [UltraPseudo](../InfinitaryCombinatorics/MAD/UltraPseudo.lean) → [OmegaStar](../InfinitaryCombinatorics/MAD/OmegaStar.lean) → [PsiUltra](../InfinitaryCombinatorics/MAD/PsiUltra.lean) (+ `VietorisTrace`) → [PsiForcingAxiom](../InfinitaryCombinatorics/MAD/PsiForcingAxiom.lean) (+ `Extension`).
- [Corral–Rodrigues, arXiv:2309.03405v2, Prop. 13, Cor. 14, Prop. 15, Cor. 16 (1)–(6)](https://arxiv.org/pdf/2309.03405v2#page=13). `Exp.pPseudo_iff` uses the **same fixed** free ultrafilter in both directions for all T₁ spaces, with sequences of nonempty opens, not arbitrary point sequences. `simultaneous_exp_iff` permits an arbitrary pool of ultrafilters. `rowTest_dense` → `rowTest_limit` → `simultaneous_of_lt_novak` handles all arrays with fewer than n(ω*) rows. For continuum many rows see `all_simultaneous_iff`, `all_p_psi_iff`, `all_p_exp_iff`: the witness may depend on the MAD family.
- [Guzmán–Hrušák–Rodrigues–Todorčević–Tomita, arXiv:2004.08760v1, Thm. 2.4 (a), (b), (d)](https://arxiv.org/pdf/2004.08760v1#page=4). `modFinFA_iff_lt_novak` uses the actual ultrafilter topology, an attained open-dense minimum, and filters on the almost-inclusion preorder meeting arbitrary dense sets. `continuum_FA_iff` and `all_hyperspaces_iff` give the continuum equivalences. For the converse, `binary_selectors` + `ModFinDense.maximal` → `path_readback` → `encode_dense` forces *each* ultrafilter supporting a limit of one block sequence to meet all coded requirements. Testing just MAD families of size continuum suffices (`large_hyperspaces_iff`). This direct route omits the base-tree assertion. These are universal equivalences, not an unconditional existence claim.

### Franklin compacta and Simon's counterexample

- [Franklin](../InfinitaryCombinatorics/MAD/Franklin.lean) proves [Hrušák §10.1, Proposition 14](https://www.matmor.unam.mx/~michael/preprints_files/rpgt-hrusak.pdf#page=28) on the actual one-point compactification F(A) of Ψ(A). F(A) is Fréchet–Urysohn iff A is nowhere MAD. Two applications of sequential closure give closure on every subset; one fails somewhere iff A is not nowhere MAD. For MAD families every ideal-positive natural trace witnesses the failure.
- The a.d.-space of [Corral–Hrušák §2](https://www.matmor.unam.mx/~michael/preprints_files/FrechetAD.pdf#page=4) is **ω ∪ {∞}**. On this subspace even sequentiality is equivalent to nowhere MAD. Both spaces are Fréchet–Urysohn for AD families covered by fewer than 𝔥 analytic blocks.
- [Simon](../InfinitaryCombinatorics/MAD/Simon.lean) proves [Simon (1980), pp. 751–753](https://dml.cz/handle/10338.dmlcz/106040), theorem and closing remark (also Hrušák, Theorem 46). Below every positive set of a MAD ideal, some positive restriction can be partitioned into two nowhere MAD families. The bit colors original members; that coordinate need not survive restriction. Prove the result on the true trace carrier before transporting it to ω. Not every whole MAD family is asserted partitionable.
- [FranklinSquare](../InfinitaryCombinatorics/MAD/FranklinSquare.lean) proves the obstruction for the product whenever the union is MAD (Hrušák, Proposition 15). The closure of the natural diagonal contains (∞,∞) but no sequence from that diagonal converges to it. The topological sum of Simon's two compacta gives a compact Hausdorff Fréchet–Urysohn space whose square is not Fréchet–Urysohn. No CH is used.

### Normal family spaces, partitioners and Q-sets

- [PsiNormal](../InfinitaryCombinatorics/MAD/PsiNormal.lean) proves [Hernández-Hernández and Hrušák, Proposition 2.1](https://www.matmor.unam.mx/~michael/reprints_files/Q-sets_and_normality.pdf#page=3): Ψ(A) is normal exactly when every subfamily has a partitioner, and disjoint closed sets then have a clopen separator. The selected side must be almost contained, not merely hit infinitely often. Infinite AD families satisfy the Jones identity 2^|A| = 𝔠 under normality ([Hrušák §3.2](https://www.matmor.unam.mx/~michael/preprints_files/rpgt-hrusak.pdf#page=7)). Isolating countably many infinite traces in an arbitrary positive set yields normal ⇒ nowhere MAD, in particular non-normality for MAD spaces.
- [PsiQSet](../InfinitaryCombinatorics/MAD/PsiQSet.lean) proves Proposition 2.2 and Theorem 1.1(a) ↔ (b) of the first reference. At each uncountable κ, a normal family space from κ rows exists iff a Cantor Q-set of size κ exists. A Q-set is uncountable and **every subset in its subspace topology** is Gδ. Use Bool characteristic functions in one direction and finite-prefix families in the other. The fixed-family equivalence is for the prefix coding only. The Moore-space consistency questions are not treated.

### Connected Stone–Čech remainders

[PsiRemainder](../InfinitaryCombinatorics/MAD/PsiRemainder.lean) proves [Hrušák–García Ferreira, Lemma 5.4](https://matmor.unam.mx/~michael/reprints_files/ordering_MAD_families.pdf#page=14) for the actual complement of the Stone–Čech unit image. A lifted clopen meets the remainder exactly when its natural trace is positive. The remainder is connected exactly when every partitioner has a small side, equivalently when the corresponding side on the family is finite. More generally, every relative clopen of the remainder lifts to an ambient clopen, and the inclusion relation between relative clopens is precisely containment of their partitioners modulo the ideal. Connectedness alone is not used to infer a one-point remainder.

### Luzin families and the obstruction to separation

- [Luzin](../InfinitaryCombinatorics/MAD/Luzin.lean) gives the ω₁ recursion in [Hrušák §3.1, Theorem 2 and Definition 2](https://www.matmor.unam.mx/~michael/preprints_files/rpgt-hrusak.pdf#page=6), starting from any countably infinite AD seed. The new rows satisfy the stronger Luzin* **cardinality** test and hence the Luzin **bounded intersection** test. No two uncountable subfamilies can be separated. The proof is in ZFC, without CH.
- [PsiLuzin](../InfinitaryCombinatorics/MAD/PsiLuzin.lean) shows that even containing an inseparable subfamily precludes normality and gives an example of size ℵ₁. Normal AD families are anti-Luzin. Prefix families are anti-Luzin without assuming a Q-set: one bit splits any uncountable set of branches into two uncountable pieces with a separator. No converse to normal ⇒ anti-Luzin is asserted.

### Density-zero extensions against Fσ ideals

[Brendle–Guzmán–Hrušák–Raghavan, Corollary 52](https://arxiv.org/pdf/2206.14936#page=17).
`SetIdeal.SparsePackets.zero` bounds the prefix ratios by eventual spacings, and `diagonal` allows an arbitrary finite packet at each stage.
`SetIdeal.FSigma.sparse_image` decides every residue class on inverse images. The same countable diagonal avoids all earlier inverse images.
`not_densityZero` excludes the Katětov reduction; `density_extension` extends the given countable AD family in the density-zero ideal against the given test. If a fibre is positive, the small-set witness may be finite. No CH or injectivity is assumed.

### Mrówka's one-point remainder theorem

[FiniteGrouping](../InfinitaryCombinatorics/MAD/FiniteGrouping.lean) preserves MAD under any partition into finite blocks. [BranchMatching](../InfinitaryCombinatorics/MAD/BranchMatching.lean) matches all pairs of uncountable Borel branch hit sets at once. [Mrowka](../InfinitaryCombinatorics/MAD/Mrowka.lean) constructs a MAD family of size 𝔠 with singleton Stone–Čech remainder in ZFC ([Hrušák, Definition 9 and Theorem 16](https://www.matmor.unam.mx/~michael/preprints_files/rpgt-hrusak.pdf#page=16)). This version of the proof treats the two traces simultaneously. Every neighbourhood of a remainder point hits uncountably many branches. Two neighbourhoods with disjoint closures would trap the limit of a matched row in both closures. No CH and no inference from connectedness alone.

### Happy families and Mathias names

[Mathias, Happy families, §2, Propositions 2.3 and 2.9, Corollary 2.5 and Theorem 2.0](https://people.math.wisc.edu/~awmille1/old/m873-09/bib/mathias-happy.pdf#page=14). Restrict the existing Mathias order to positive reservoirs. For a happy coideal prove exact capture, decision of every Boolean value with the same stem, and hereditary genericity. In **any** complete Boolean algebra of the indicated universe and below the same condition, an infinite subname of a dense-set generic name satisfies all ground dense sets. A finite-pattern argument avoids reducing names to old subsets. For a Ramsey ultrafilter also prove the converse criterion by almost inclusion in every ground member. The MAD instance uses the coideal conclusions, not the ultrafilter criterion. This is Boolean-name semantics in the present foundations, not a construction of transitive models under weak choice.

### Properness and width for MAD reservoirs

Use the front construction for the positive-reservoir order, not the dual filter. Compare [Mathias, §2](https://people.math.wisc.edu/~awmille1/old/m873-09/bib/mathias-happy.pdf#page=14) for capture. A single positive pool gives fronts for all stems whose maximum is in the pool. A countable set of witnesses suffices for each dense requirement. Taking a happy diagonal yields properness in the repository's ProperOnClub sense. Below **every** condition for an infinite AD family, build continuum many pairwise incompatible conditions with the same stem via positive splitting and diagonalization. The example checks the contrast with the original σ-centered dual-filter order on the very same family. No iteration or generic model separation is asserted. Compare Forcing.HappyMathias.contrast with Chodounský–Guzmán, Proposition 70: both orders destroy the same Shelah–Steprāns MAD family. Only the positive-reservoir side adds an unsplit real and a dominating real. See rapid_subsets for each infinite subname on the same Boolean piece.

### Ramsey ultrafilter tests

[Mathias, *Happy families*, Definition 2.11, Theorems 2.10 and 2.12](https://people.math.wisc.edu/~awmille1/old/m873-09/bib/mathias-happy.pdf#page=17) and [Theorem 9.31(i–v)](https://people.math.wisc.edu/~awmille1/old/m873-09/bib/mathias-happy.pdf#page=52). For the **same free ultrafilter**, prove equivalence of happiness, pair Ramsey, heredity of all Mathias-generic names, complete Ramseyness of all analytic sets and meeting every tall analytic proper free ideal. Also characterize pure decision. Use actual completion-valued subset names; the converse already works on an arbitrary nonzero piece with one hereditary generic, via the last hit of each fiber. The ideal generated by any analytic family, including the empty family, is analytic; apply that to the homogeneous sets. This is the Boolean-name formulation in the repository's classical foundations, not a weak-choice proof about transitive classes.

### Analytic P-ideal extensions

[Brendle–Guzmán–Hrušák–Raghavan, Definition 23, Lemma 24(2) and the remarks following it](https://arxiv.org/pdf/2206.14936#page=10). For an admissible ideal J, having no proper analytic P-ideal extension is equivalent to having no Katětov–Blass reduction to such an ideal. Also prove the version for arbitrary Katětov maps: in a pushforward retain each value whose *entire* fibre is contained in the pseudo-union. Transport analyticity by a continuous map of the actual codes. The same argument gives the extension criterion for fin×fin-like and proves the implication to not-P without any determinacy or representation assumption.

### Random forcing, Sacks forcing and analytic P-ideals

[Brendle–Guzmán–Hrušák–Raghavan, Proposition 30(3–4), random and Sacks parts](https://arxiv.org/pdf/2206.14936#page=11). A destructive name below p in any finite measure algebra gives a lower semicontinuous submeasure by taking the measure of the union of its events restricted to p. Its exhaustive ideal is proper and contains the ground ideal. This rules out destruction for not-P, even for the Borel-only square obstruction. The existing injective Sacks reduction produces a destructive name for the fixed atomless Cantor probability; infinite visits to each small set occur only on countably many paths. Thus random preservation implies Sacks preservation here, without assuming the Sacks trace ideal Borel. Single-step statements, no proper iteration or determinacy theorem.

### Random indestructibility via the null trace

[Brendle–Yatabe, Theorem 2.4.9](https://www.matmor.unam.mx/~michael/preprints_files/brendle_yatabe.pdf#page=16). `Forcing.Random.iff_rows` and `iff_finite_rows` characterize indestructibility by a single random real (the atomless product `Invariants.Cichon.law`, with varying marginals), using the trace of the null ideal on the binary tree. Quantify over every positive domain. In one form all maps to ℕ are tested, in the other only finite-to-one maps. The proof builds finite prefix approximations with summable errors. One null exceptional set works simultaneously for all old tests of recurrence; no independence is needed.

### One family preserved by random forcing but destroyed by Miller forcing

[Brendle–Yatabe, Theorem 3.6.1 and Lemma 3.6.2](https://www.matmor.unam.mx/~michael/preprints_files/brendle_yatabe.pdf#page=25).
[The separation](../InfinitaryCombinatorics/MAD/RandomVersusMiller.lean) under add(𝓝) = 𝔠 is for one MAD of size 𝔠. It survives one random real, whereas a nonzero Miller condition destroys its maximality.

- [Independent copies](../InfinitaryCombinatorics/MAD/RandomArray.lean) preserve every original coin parameter. A [Baire argument](../InfinitaryCombinatorics/MAD/RandomPools.lean) on a support of positive measure puts one event from each of fewer than add(𝓝) summable sequences of open sets inside a common small open set.
- The [coordinate dichotomy](../InfinitaryCombinatorics/MAD/MillerEscape.lean) and [bounded image lemma](../InfinitaryCombinatorics/MAD/MillerBoundedImage.lean) apply to all lower semicontinuous exhaustive ideals and arbitrary node labels. [Removing the open set](../InfinitaryCombinatorics/MAD/RandomEscape.lean) leaves positive support on which intersections with the old members are genuinely finite.
- [Measurable event requirements](../InfinitaryCombinatorics/MAD/RandomRequirements.lean) give ordinary maximality as well as random preservation. The [recursion](../InfinitaryCombinatorics/MAD/RandomMillerRecursion.lean) uses one fixed Miller labeling. The proof works directly with the library’s random algebra, not a substituted fair product or a forcing iteration.

### Strong tightness inside tall P-ideals

[Brendle–Guzmán–Hrušák–Raghavan, Lemma 49 and Proposition 50](https://arxiv.org/pdf/2206.14936#page=16).
`MADTheory.strong_extension_inside` uses 𝔟 = 𝔠 and preserves any given infinite AD seed of size below 𝔠 inside a tall P-ideal. It yields strong tightness and complete separability of the same family. Thin the test rows first; arbitrary individual thinnings need not be strong tests.
`Forcing.Random.Harmonic.name` uses the fair row of the library law. For k in the nth dyadic interval its membership probability is at most 2/(k+1). First Borel–Cantelli then applies to each old harmonically summable set. `MADTheory.strong_random_ch` exhibits the CH instance, including destruction with Boolean value top and a proper Fσ envelope. No iteration conclusion.

### Mathias–Prikry forcing and eventually different reals

[Chodounský–Guzmán–Hrušák, Theorems 19–20](https://arxiv.org/pdf/1501.02400#page=8). For every proper free filter, adding no eventually different real is equivalent to [⁺-selectivity](../InfinitaryCombinatorics/MAD/FinSelective.lean) and to the [⁺-Ramsey property](../InfinitaryCombinatorics/MAD/FinRamsey.lean) of the finite-block lift. The family of selected blocks itself must be positive, not merely its union. A [single old real](../InfinitaryCombinatorics/Forcing/MadMathiasGuess.lean) guesses each given name infinitely often at full Boolean value; failure yields a [top-valued destruction name](../InfinitaryCombinatorics/Forcing/MadMathiasED.lean). The [Boolean-name form of Theorem 20](../InfinitaryCombinatorics/Forcing/MadMathiasEDTrees.lean) also recovers the ⁺-Ramsey conclusion for the original filter, without constructing a pair of transitive models.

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

### Prove the Shelah–Steprāns test for all Borel ideals via Laflamme’s game

[LaflammeGame](../InfinitaryCombinatorics/MAD/LaflammeGame.lean) → [LaflammeSelection](../InfinitaryCombinatorics/MAD/LaflammeSelection.lean) → [LaflammeAD](../InfinitaryCombinatorics/MAD/LaflammeAD.lean) → [LaflammeBlocks](../InfinitaryCombinatorics/MAD/LaflammeBlocks.lean) → [LaflammeFusion](../InfinitaryCombinatorics/MAD/LaflammeFusion.lean) → [AnalyticSquare](../InfinitaryCombinatorics/MAD/AnalyticSquare.lean)

[Laflamme, Theorem 2.16](https://arxiv.org/pdf/math/9501209#page=6); [Brendle–Guzmán–Hrušák–Raghavan, Propositions 11–12 and Corollary 13](https://arxiv.org/pdf/2206.14936#page=5). I wins iff the ideal is **not** weak P iff Fin² ≤ₖ J. II wins iff J is not SS iff the ideal admits an Fσ separator from its dual iff the dual is ω-diagonalizable by universal sets. Strategies have full information; a Markov strategy for II is a conclusion, not an assumption. The signs in Proposition 11(1) are fixed by the payoff and Laflamme’s original theorem: the increasing branch for every tree of dual sets (b), as well as the positive pseudointersection (c), characterize *no* winning strategy for I. Both directions are proved explicitly. For an infinite AD family the game is undetermined iff the family is SS, forcing maximality.

[BGHR, Theorem 14](https://arxiv.org/pdf/2206.14936#page=6) for **every** proper Borel ideal containing finite sets. Only analyticity of the positive codes is needed. Consequently every infinite SS AD family generates a non-coanalytic ideal. Specialize [A. W. Miller’s Hechler/Laver dichotomy, Theorem 8](https://arxiv.org/pdf/1204.5198#page=4) directly to finite blocks. At round n, fuse strategies for all subblocks of the current finite union and the first n+1 plans. Countably many demands provide one small set for all prefixes. Forbidding a single coordinate then uses continuity in the Baire parameter to cover an actual positive set. No imported determinacy assumption.

### Avoid nowhere Shelah–Steprāns targets by MADs inside a fixed tall ideal

[NowhereSS](../InfinitaryCombinatorics/MAD/NowhereSS.lean) → [PMadIn](../InfinitaryCombinatorics/Forcing/PMadIn.lean) → [PMadInNames](../InfinitaryCombinatorics/Forcing/PMadInNames.lean) → [PMadInAvoidance](../InfinitaryCombinatorics/Forcing/PMadInAvoidance.lean) → [PMadInCH](../InfinitaryCombinatorics/Forcing/PMadInCH.lean)

[Brendle–Guzmán–Hrušák–Raghavan, §4.2, Definition 31, Lemma 32 and Corollary 33](https://arxiv.org/pdf/2206.14936#page=12). Identify the localized test with tests using just the finite blocks inside that trace. A positive trace where the very same map fails supplies the escaping set via Laflamme’s countable pseudointersection lemma; in fact weak P on every positive trace suffices. For J tall use the suborder of P-MAD consisting of countably infinite families contained in J. If J is proper and contains Fin, even the empty seed extends to such a condition. The generic MAD union has variable Boolean membership. Every partition name for a map from ω to ω is blocked on a positive subdomain; the ideal value allows finite errors. Independently, under CH, diagonalize inside J over up to continuum many prescribed targets and retain an old countable AD seed. The map in I(A) ≤ₖ I has domain the base of I. No iteration or outer consistency computation.

### Extend every small infinite AD seed to a conv-MAD family in ZFC

[Conv](../InfinitaryCombinatorics/MAD/Conv.lean) → [ConvRows](../InfinitaryCombinatorics/MAD/ConvRows.lean) → [ConvEscape](../InfinitaryCombinatorics/MAD/ConvEscape.lean)

[Brendle–Guzmán–Hrušák–Raghavan, Definition 41, Lemma 42 and Corollary 43](https://arxiv.org/pdf/2206.14936#page=14). Use the ideal generated by the ranges of rational sequences in [0,1] converging to real limits. Every collection of fewer than continuum many small sets has a simultaneous positive escape: choose an interior point and infinitely many new points converging to it, all outside the prescribed finite sets of accumulation points. Place rational rows in shrinking intervals. This countable construction replaces disjoint perfect sets; there is no regularity assumption on the continuum. For **each** proposed Katětov map, the image of such an escape is infinite, almost disjoint from the existing family, and has positive preimage. Conversely an infinite orthogonal set yields a reduction via an injection, so blocking all maps also gives maximality. Nothing here concludes Sacks indestructibility.

### Compare successive-block Shelah–Steprāns tests below cov(ℳ)

[BlockSS](../InfinitaryCombinatorics/MAD/BlockSS.lean) → [BlockSSCategory](../InfinitaryCombinatorics/MAD/BlockSSCategory.lean) → [BlockSSWidth](../InfinitaryCombinatorics/MAD/BlockSSWidth.lean)

[Brendle–Guzmán–Hrušák–Raghavan, Definition 60, Lemmas 61 and 67](https://arxiv.org/pdf/2206.14936#page=20). Use genuinely successive finite nonempty rows, with one small set for all tests in the countable version. Thin any positive finite family to a positive block sequence using one Cantor real and fewer than cov(ℳ) meagre exceptions, one per mod-finite basis set. Thus the two tests and SS agree for infinite families below this bound. By a separate MAD argument, every infinite bounded-width subarray admits infinitely many rows captured by one small set, so counterexamples escape each finite width. No Cohen-model assertion or general equivalence is claimed.

### Construct a finite-to-one reduction from thinned block density to asymptotic density

[BlockDensity](../InfinitaryCombinatorics/MAD/BlockDensity.lean) → [BlockDensityThinning](../InfinitaryCombinatorics/MAD/BlockDensityThinning.lean) → [BlockSampler](../InfinitaryCombinatorics/MAD/BlockSampler.lean) → [NearDensityZero](../InfinitaryCombinatorics/MAD/NearDensityZero.lean)

[Brendle–Guzmán–Hrušák–Raghavan, Definition 68, Proposition 69 and Lemma 70](https://arxiv.org/pdf/2206.14936#page=22). Identify integer cutoffs with the precise limit of block densities. At cutoff d, at most d old AD members can remain simultaneously heavy along infinitely many indices. Thin to a maximal such finite set and diagonalize over d; only countably many exceptions remain. A separate explicit finite-to-one sampler repeats or skips rows until each new row fits a linear budget. Its prefix estimates give a Katětov–Blass reduction to the ordinary density-zero ideal. In the combined theorem the generated ideal of **the remaining family after removing countably many exceptions**, not necessarily that of the whole family, is KB-below density zero. No CH construction or forcing extension is asserted.

### Construct a density-obstructing MAD failing the single block test under CH

[ResidualLayout](../InfinitaryCombinatorics/MAD/ResidualLayout.lean) → [ResidualPackets](../InfinitaryCombinatorics/MAD/ResidualPackets.lean) → [ResidualSampler](../InfinitaryCombinatorics/MAD/ResidualSampler.lean) → [DensityMAD](../InfinitaryCombinatorics/MAD/DensityMAD.lean)

[Brendle–Guzmán–Hrušák–Raghavan, Lemmas 71–72 and Theorem 73](https://arxiv.org/pdf/2206.14936#page=23). On the successive intervals of lengths 1,2,3,… keep untouched rows and growing residual widths for every old small set. Prove both the orthogonal-subset and reduction-breaking extension lemmas. Use a two-colouring of the old residual rows and actual prefix densities to defeat a given map. Diagonalizing under CH gives one MAD whose ideal is **not** Katětov-below density zero and which fails even the single block Shelah–Steprāns test. Applied to that same family the preceding near-reduction has a nonempty countable set of exceptions. Neither a ZFC existence claim nor a minimality statement about the exception set is made.

### Separate countable block selection from Canjar and Shelah–Steprāns under CH

[DyadicDensity](../InfinitaryCombinatorics/MAD/DyadicDensity.lean) → [DyadicTransversal](../InfinitaryCombinatorics/MAD/DyadicTransversal.lean) → [DyadicSelection](../InfinitaryCombinatorics/MAD/DyadicSelection.lean) → [DyadicPacking](../InfinitaryCombinatorics/MAD/DyadicPacking.lean) → [DyadicCH](../InfinitaryCombinatorics/MAD/DyadicCH.lean)

[Brendle–Guzmán–Hrušák–Raghavan, §5, Lemmas 63, 65 and the selection step of Lemma 64, Theorem 66(2)](https://arxiv.org/pdf/2206.14936#page=20). Work with the ordinary ideal of asymptotic density zero. At dyadic row n, remove one common pseudounion of old members where possible. A sparse transversal hits all heavy blocks. For finite Canjar selections take one more point than the largest missing complement, including at row zero. Either a permanent blocker is available or a single orthogonal density-zero set contains infinitely many entries of **each** sequence. Under CH this extends any prescribed countably infinite AD seed in that ideal to a tight MAD satisfying the countable block test but neither Canjar nor Shelah–Steprāns. This is the ground construction, not the forcing statement of part (1).

### Positive pseudointersections, positive convergence and the Katětov degree of conv

[PositiveExhaustion](../InfinitaryCombinatorics/MAD/PositiveExhaustion.lean) proves P⁺ for every Fσ ideal. For a lower semicontinuous submeasure φ, the following are equivalent for `Exh(φ)` — P⁺, being Fσ, and the existence of ε > 0 with φ(S) > ε for every positive S. P⁺ concerns positive pseudointersections of decreasing positive sets. The P-ideal property concerns pseudounions of small sets.

[CantorDecisions](../InfinitaryCombinatorics/MAD/CantorDecisions.lean) characterizes ordinary convergence on positive sets in Cantor space by simultaneous decisions of countably many sets. [CantorCompact](../InfinitaryCombinatorics/MAD/CantorCompact.lean) extends positive convergence to second-countable compact spaces. [ConvCoding](../InfinitaryCombinatorics/MAD/ConvCoding.lean) assigns distinct rational labels to any Cantor sequence so that every convergent subsequence of labels recovers a convergent subsequence at the same indices.

For a proper ideal J on ω containing Fin, [ConvFinBW](../InfinitaryCombinatorics/MAD/ConvFinBW.lean) proves `CantorFinBW J ↔ conv ≰ₖ J`. Failure gives a bijective witness. The hereditary test runs over every positive restriction of J. In the opposite direction, [ConvPIdeal](../InfinitaryCombinatorics/MAD/ConvPIdeal.lean) proves that a P-ideal J of this kind is tall exactly when `J ≰ₖ conv`. [ConvComparisons](../InfinitaryCombinatorics/MAD/ConvComparisons.lean) shows that conv is incomparable with every proper tall summable ideal and lies strictly below every positive restriction of density zero.

### Separate the convergent-sequence ideal from the Sacks trace in the Katětov order

[ConvLabels](../InfinitaryCombinatorics/MAD/ConvLabels.lean) → [ConvTrace](../InfinitaryCombinatorics/MAD/ConvTrace.lean)

[Brendle–Guzmán–Hrušák–Raghavan, §4.3 following Definition 41](https://arxiv.org/pdf/2206.14936#page=14). Embed Cantor space continuously into a proper closed subinterval. Assign rational labels whose values along every branch tend to its image. Only the finite exceptional limits and the countably many rational values can occur on a branch visiting a small set infinitely often. The existing Sacks injectivization turns this into an injective, hence Katětov–Blass, reduction. Conversely, for **every** proposed reverse map, thin rational rows at distinct limits. Thin the rows once more so their labels near the row limits approximate a common branch. Infinite visitors are confined to those countably many limits, whereas the preimage is conv-positive. This gives strictness and the same-family consequence for one Sacks forcing. No converse, generic-MAD construction or iteration is claimed.

### Construct the partition-generic MAD obstruction to Hurewicz extensions

[TransversalBlocker](../InfinitaryCombinatorics/MAD/TransversalBlocker.lean) → [DirectedPartition](../InfinitaryCombinatorics/MAD/DirectedPartition.lean) → [PartitionMAD](../InfinitaryCombinatorics/Forcing/PartitionMAD.lean) → [PartitionMADIdeal](../InfinitaryCombinatorics/Forcing/PartitionMADIdeal.lean) → [PartitionMADPromise](../InfinitaryCombinatorics/Forcing/PartitionMADPromise.lean) → [PartitionMADAtom](../InfinitaryCombinatorics/Forcing/PartitionMADAtom.lean) → [PartitionMADDiagonal](../InfinitaryCombinatorics/Forcing/PartitionMADDiagonal.lean)

[Brendle–Guzmán–Hrušák–Raghavan §6, Definitions 75–76, Lemmas 77–79, Proposition 80, Theorem 81](https://arxiv.org/pdf/2206.14936#page=25). Formalize the countably closed order with both kinds of promises. The generic union is AD and maximal against all subset names. Infinitude, required for a MAD in this library, holds on any cone containing a prescribed countably infinite AD seed; the larger order also admits finite covers. Use an arbitrary Boolean ideal table, not a fixed old ideal. Every Canjar ideal name extending this family admits no countable disjoint sequence of positives. Below every positive X one can strengthen to a condition with a positive atom Y ⊆ X. Its dual trace U(b)=J(Y∖b) is a free ultrafilter; reuse RelativeMathias.Stage and show the same trace of the second generic real diagonalizes this U. Hurewicz is excluded directly via positive disjoint rows. These are local Boolean conclusions; no unconditional ground-universe existence, consistency strength, or general forcing implementation is claimed. Cohen destruction is separate.

### Destroy the same partition-generic MAD by one Cohen real

[PartitionMADWeak](../InfinitaryCombinatorics/Forcing/PartitionMADWeak.lean) → [PartitionMADCohen](../InfinitaryCombinatorics/Forcing/PartitionMADCohen.lean)

[Brendle–Guzmán–Hrušák–Raghavan, Proposition 82](https://arxiv.org/pdf/2206.14936#page=28). Identify the generated Boolean ideal exactly, with finite remainders, and prove that its weak tightness fails below every positive restriction. Build one tree of disjoint bad positive rows by fusion. Reuse the existing Cohen name transfer to obtain, below every condition with an infinite seed, destruction in the product of the original order with a single Cohen forcing. The Boolean existential permits different witnesses on different first-coordinate pieces. Not an assertion that every generic MAD or every MAD failing weak tightness is Cohen-destructible.

### Project summable Mathias orders and transfer MAD destruction between their Boolean completions

[SummableRows](../InfinitaryCombinatorics/MAD/SummableRows.lean) → [MadMathiasRows](../InfinitaryCombinatorics/Forcing/MadMathiasRows.lean) → [MadMathiasSummable](../InfinitaryCombinatorics/Forcing/MadMathiasSummable.lean)

[Chodounský–Guzmán–Hrušák, Lemma 7 and Theorem 8](https://arxiv.org/pdf/1501.02400#page=6). Build successive nonempty disjoint finite fibres with a summable error budget, leaving a positive complement. This gives exact Rudin–Blass reduction to the restriction. Project the dual-filter Mathias orders by reading row labels; prove density, monotonicity, lifting and the exact image of the Boolean generic set. Two proper tall summable ideals give complete embeddings in both directions. For every fixed ground ideal (in particular that of the same old MAD), transfer destruction at nonzero conditions and at the top separately. No identification of the two forcing notions up to isomorphism (Question 9) and no iteration result.

### Build Shelah–Steprāns and raving MAD families from parametrized diamonds

[DiamondPrediction](../InfinitaryCombinatorics/MAD/DiamondPrediction.lean) → [DiamondWindow](../InfinitaryCombinatorics/MAD/DiamondWindow.lean) → [DiamondCoding](../InfinitaryCombinatorics/MAD/DiamondCoding.lean) → [DiamondSequence](../InfinitaryCombinatorics/MAD/DiamondSequence.lean) → [DiamondFamilies](../InfinitaryCombinatorics/MAD/DiamondFamilies.lean)

[Brendle–Guzmán–Hrušák–Raghavan, §4.4 and Theorem 44](https://arxiv.org/pdf/2206.14936#page=14). Start from the Borel principles on literal binary initial segments of ω₁ with stationary success sets. Transfer countably many bits per past stage by a club argument; the predictor cannot read the current guess. A single Borel window construction gives an extension of any countable infinite AD family to a MAD of cardinality ℵ₁. Under ♦(𝔟) it is almost strongly separable and Shelah–Steprāns. Under ♦(𝔡) it is raving and Shelah–Steprāns. No CH assumption, model of either principle or forcing consistency theorem is added. Under ♦(𝔟) and failure of CH, consumer checks show that the very same non-completely-separable witness survives random, Miller and Sacks forcing separately.

### Prove Cohen preservation of fin×fin-like ideals by a local dense-hit test

[SparseOn](../InfinitaryCombinatorics/MAD/SparseOn.lean) → [CohenSquare](../InfinitaryCombinatorics/Forcing/CohenSquare.lean)

[Brendle–Guzmán–Hrušák–Raghavan, Proposition 30(3), Cohen part](https://arxiv.org/pdf/2206.14936#page=11). For each nonempty countable collection of infinite rows, the sets that miss a refinement of every row modulo finite intersections form a Borel weak P-ideal. Its obstruction produces a single old small set and one row such that every refinement **in the collection** still hits the set infinitely. This is a local conclusion, not a simultaneous hit of every row. For an arbitrary product of Cohen forcings, use the countable possible-point family of each name and strengthen below the given condition. No nonzero Boolean condition can force an infinite set orthogonal to the ground family. Already the Borel-only test suffices. No general trace-ideal forcing or iterated preservation is asserted.

### Characterize Cohen indestructibility by the meagre trace on binary strings

[MadMillerCohen](../InfinitaryCombinatorics/Forcing/MadMillerCohen.lean) → [CohenTrace](../InfinitaryCombinatorics/Forcing/CohenTrace.lean) → [CohenLabels](../InfinitaryCombinatorics/Forcing/CohenLabels.lean) → [CohenTraceTest](../InfinitaryCombinatorics/Forcing/CohenTraceTest.lean)

[Hrušák and Kurilić, as stated in Brendle–Yatabe, Theorem 2.4.8(i–v)](https://www.matmor.unam.mx/~michael/preprints_files/brendle_yatabe.pdf#page=15). Use the actual meagre trace of the infinite-visit Gδ. Prove the unrestricted and injective tests on **each trace-positive subdomain**, the full-tree injection test, and nonreducibility in the Katětov order. A failed countable dense-hit test yields a growing injective labelling and a top-valued destruction name. Conversely pass to a good cone, then strengthen the original Boolean condition. The Cohen test is equivalent to preservation by every ground-set-indexed Cohen product. The old Miller transfer theorem keeps its statement: the local proof is factored through a reusable avoidance lemma. No iteration or claim about other forcings.

### Extend small AD families to Sacks-indestructible MADs under cov(𝓜) = 𝔠

[SacksCantorGuard](../InfinitaryCombinatorics/Forcing/SacksCantorGuard.lean) → [SacksPerfectAvoidance](../InfinitaryCombinatorics/Forcing/SacksPerfectAvoidance.lean) → [SacksTraceEscape](../InfinitaryCombinatorics/Forcing/SacksTraceEscape.lean) → [SacksMadExtension](../InfinitaryCombinatorics/Forcing/SacksMadExtension.lean)

[Brendle–Yatabe, Theorem 3.4.1](https://www.matmor.unam.mx/~michael/preprints_files/brendle_yatabe.pdf#page=19). Under cov(𝓜) = 𝔠, extend any infinite AD family of size below 𝔠, without assuming 𝔞 = 𝔠. Given a binary-tree injection, reuse a member with a positive pullback if available. Otherwise use uniform tail avoidance on a Cantor cube for fewer than cov(𝓜) old members. The result is orthogonal to every old member simultaneously and has positive pullback. Handling all labels yields maximality and preservation under every Boolean condition for a single Sacks forcing. No assertion on the size of the extension or on iterated forcing.

### Prove the star-Menger and star-Hurewicz tests for Isbell–Mrówka spaces

[PsiStars](../InfinitaryCombinatorics/MAD/PsiStars.lean) → [PsiStrongStars](../InfinitaryCombinatorics/MAD/PsiStrongStars.lean) → [PsiStarRows](../InfinitaryCombinatorics/MAD/PsiStarRows.lean) → [PsiFiniteRows](../InfinitaryCombinatorics/MAD/PsiFiniteRows.lean) → [PsiRowNumbers](../InfinitaryCombinatorics/MAD/PsiRowNumbers.lean) → [PsiStarObstructions](../InfinitaryCombinatorics/MAD/PsiStarObstructions.lean) → [PsiStarThresholds](../InfinitaryCombinatorics/MAD/PsiStarThresholds.lean)

[Tsaban, §§1–2](https://arxiv.org/pdf/1405.7208#page=2), including Bonanzinga–Matveev's strong tests. Quantify over arbitrary open covers of the actual Ψ-space. Point selections characterize |A| < 𝔡 and |A| < 𝔟. Ordinary finite subfamilies give exact finite-row tests. For infinite X, pointwise cofinality of Fin(X)^ω is max(𝔡, cof([X]^ℵ₀)), and catching every table on infinitely many coordinates has minimum max(𝔟, cof([X]^ℵ₀)). Reuse the PCF covering API. When cof([A]^ℵ₀) ≤ |A|, the two ordinary thresholds agree with the corresponding strong ones. Include the continuum obstruction, finite-index alephs, the 𝔟 = 𝔠 corollary, and the ℵ₁ = 𝔟 < 𝔡 separation example. No assumption of maximality and no unconditional size characterization for the remaining singular cases.

### Preserve tail block-splitting under Hurewicz Mathias forcing

[TailBlocks](../InfinitaryCombinatorics/MAD/TailBlocks.lean) → [DisjointBlockNames](../InfinitaryCombinatorics/Forcing/DisjointBlockNames.lean) → [MadMathiasTail](../InfinitaryCombinatorics/Forcing/MadMathiasTail.lean)

[Brendle–Guzmán–Hrušák–Raghavan, Definition 55 and Proposition 56](https://arxiv.org/pdf/2206.14936#page=18). Construct an ω₁-indexed tail block-splitting family when 𝔡 = ℵ₁. Without this cardinal hypothesis, every given tail block-splitting family survives the Mathias–Prikry order for any proper ideal containing Fin whose Cantor codes are Hurewicz. Names range over arbitrary families of finite subsets, not just interval partitions. Below any Boolean value forcing infinite pairwise disjointness, a single ground ordinal works on the whole cone for every later splitter, with both full containment and avoidance infinitely often. Specialize to the same order that destroys its own Shelah–Steprāns MAD. No general iteration theorem or consistency claim.

### Characterize destruction of Fin² by domination and apply it to ground MADs

[IdealEscape](../InfinitaryCombinatorics/Forcing/IdealEscape.lean) → [DominatingGraph](../InfinitaryCombinatorics/Forcing/DominatingGraph.lean) → [FiniteSquareEscape](../InfinitaryCombinatorics/Forcing/FiniteSquareEscape.lean) → [MadDominating](../InfinitaryCombinatorics/Forcing/MadDominating.lean)

[Chodounský–Guzmán, Theorem 6(3) (Fin² step), Lemma 8(2), Proposition 33](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=8); [Brendle–Yatabe, p. 288](https://www.matmor.unam.mx/~michael/preprints_files/brendle_yatabe.pdf#page=18); the domination step in [Brendle–Guzmán–Hrušák–Raghavan, Proposition 30](https://arxiv.org/pdf/2206.14936#page=11). At any fixed Boolean value, destruction of the Fubini square is equivalent to adding a dominating real there. Recover the existing destruction predicate on ℕ and descend along Katětov maps. A dominating name gives a destruction name for each ground infinite AD family. Apply the existing Hechler and unrestricted Mathias names. For a proper dual-filter Mathias order, no nonzero condition destroys Fin² iff the ideal codes are Menger; in the other case every ground MAD is destroyed at the top. This does not construct Laver forcing or assert that every MAD destruction adds a dominating real.

### Prove the local Laver trace, Fin² and dominating-real equivalences

[MadLaverTrace](../InfinitaryCombinatorics/Forcing/MadLaverTrace.lean) → [MadLaverReading](../InfinitaryCombinatorics/Forcing/MadLaverReading.lean) → [MadLaverEscape](../InfinitaryCombinatorics/Forcing/MadLaverEscape.lean)

[Chodounský–Guzmán, Definition 5 and Theorem 6(3)](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=4). Use the actual infinite-visit trace of the σ-ideal generated by the sets guessed infinitely often by one finite initial segment at each prefix. Prove the countable-generator form, admissibility and a direct Katětov map for Fin². Address a dominating name by all nodes. A counterexample would give a ground path realizing all required finite decisions outside a Laver-null generator; the countably many refined Boolean conditions are not assumed to have a positive infimum. Prove both equivalences below the same Boolean condition. No new general forcing or iteration and no claim that arbitrary trace destruction always adds a quasi-generic real.

### Construct a fin×fin-like MAD which is not tight under CH

[AnalyticRows](../InfinitaryCombinatorics/MAD/AnalyticRows.lean) → [TightGrid](../InfinitaryCombinatorics/MAD/TightGrid.lean) → [SquareNotTight](../InfinitaryCombinatorics/MAD/SquareNotTight.lean)

[Brendle–Guzmán–Hrušák–Raghavan, comment after Lemma 24 and Proposition 51](https://arxiv.org/pdf/2206.14936#page=17). The same MAD under CH is fin×fin-like against **all analytic ideals**, weakly tight, and not tight. Keep a grid of positive rows and any prescribed free ultrafilter on row indices. Even the entire row projection of each generated ideal member lies in the dual ideal, so it misses some row altogether. The prescribed support restriction survives the recursion: in an admissible analytic weak P-ideal take a countable escape, then use the two alternating phases on a Ramsey set. The anti-tightness witness and the analytic enumeration use the same family. The construction does not assert definability of the output. A consumer excludes SS and analytic P-ideal envelopes together.

### Identify the Boolean Cohen completion of analytic Mathias filters adding no ED real

[AnalyticCodingTree](../InfinitaryCombinatorics/MAD/AnalyticCodingTree.lean) → [AnalyticPositiveTrees](../InfinitaryCombinatorics/MAD/AnalyticPositiveTrees.lean) → [AnalyticCofinality](../InfinitaryCombinatorics/MAD/AnalyticCofinality.lean) → [MadMathiasAnalytic](../InfinitaryCombinatorics/Forcing/MadMathiasAnalytic.lean) → [MadMathiasCohen](../InfinitaryCombinatorics/Forcing/MadMathiasCohen.lean)

[CGH, Proposition 21 and Corollaries 22–23](https://arxiv.org/pdf/1501.02400#page=9). Use the closed core of a Baire parametrization to obtain the original positive-tree criterion for analytic ideals. The Cantor codes in the filter statement are positive codes; they are related to ideal codes by the continuous flip. For any proper free filter with analytic codes, adding no eventually different real is equivalent to countable generation; in this case we construct an order isomorphism of the actual Boolean completion with that of finite partial maps ℕ ⇀ ℕ. This proves more than countable density. A separate ground-universe selection argument yields cov(ℳ) ≤ cof(J) for analytic admissible ideals not countably generated. Includes the published Borel specializations, without forcing iterations or an appeal to determinacy. On the non-countably generated side the very same Boolean algebra also has one partition name eventually different from all old functions, simultaneously destroying all old MED families.

### Extend countable AD families to almost-normal non-normal MAD families under CH

[PsiCells](../InfinitaryCombinatorics/MAD/PsiCells.lean) → [PsiSeparator](../InfinitaryCombinatorics/MAD/PsiSeparator.lean) → [PsiCompatible](../InfinitaryCombinatorics/MAD/PsiCompatible.lean) → [PsiCellUnion](../InfinitaryCombinatorics/MAD/PsiCellUnion.lean) → [PsiCellRepair](../InfinitaryCombinatorics/MAD/PsiCellRepair.lean) → [PsiCellFamily](../InfinitaryCombinatorics/MAD/PsiCellFamily.lean) → [PsiAlmostNormal](../InfinitaryCombinatorics/MAD/PsiAlmostNormal.lean)

[Corral Rojas–Rodrigues–Ronchim, Theorem E, §7](https://arxiv.org/pdf/2611.11025#page=19); [Proposition 2.5](https://arxiv.org/pdf/2611.11025#page=5). Use the repaired argument of Lemmas 7.3–7.8 and Proposition 7.9. Maintain finite cells of countably many compatible partitioners. Repair all old cells before adjoining a separator that **contains** the new test. Under CH this extends each countably infinite AD seed to a MAD. Use the actual Ψ topology: separate each regular closed set from an arbitrary disjoint closed set by disjoint open sets. Non-normality is proved for this same MAD via the previous normality criterion. No edit to the dependency’s normality or Q-set modules, and no claim about the opposite consistency direction.

### Localize the Sacks trace and construct binary quotients of arbitrary MAD spaces

[SacksWindow](../InfinitaryCombinatorics/MAD/SacksWindow.lean) → [PsiZeroDimensional](../InfinitaryCombinatorics/MAD/PsiZeroDimensional.lean) → [PsiGrouping](../InfinitaryCombinatorics/MAD/PsiGrouping.lean) → [RowMatching](../InfinitaryCombinatorics/MAD/RowMatching.lean) → [PsiHeavyWindows](../InfinitaryCombinatorics/MAD/PsiHeavyWindows.lean) → [PsiBinaryQuotient](../InfinitaryCombinatorics/MAD/PsiBinaryQuotient.lean)

[Hrušák–García Ferreira, JSL 68 (2003), pp. 1349–50, Corollary 5.6](https://matmor.unam.mx/~michael/reprints_files/ordering_MAD_families.pdf#page=15). Direct topological proof. Split open sets meeting a nonempty preperfect subset of the compactification; choose labels from the dense natural points. Branches visiting a small set infinitely often inject into that set's countable compact hull. This gives a Katětov reduction to the Sacks trace, hence destruction by any top-valued fresh binary name. Thus Sacks preservation rules out such subsets; both βΨ and its actual remainder have clopen bases. Lemma 5.4 now detects a singleton remainder. No equivalence with Sacks preservation, no claim about iterations, no change to the normality or remainder files.

The same tree lemma, restricted to a prescribed open set, also proves Lemma 5.7, Corollaries 5.8 and 5.11(2) and Theorem 5.10. Start with **any** MAD family A, not just the particular example of #287. Pair rows across every two tests with continuum many old traces. The natural map is a closed continuous surjection, fixing ℕ and having fibres of size at most two. Both families generate the very same ideal. A preperfect subset of the new compactification would yield two disjoint neighbourhood closures; in each window the localized reduction and the cardinal lower bound for a Sacks-destructible restriction give continuum many old rows. One pair now puts a single new row in both closures. Thus both spaces have clopen bases. Under the original wide-partitioner condition (in particular 𝔞 = 𝔠), the same quotient has a singleton remainder. We use the existing finite grouping, actual remainder, and Mrówka predicate of #287, and the existing transport of a MAD on a positive set back to ℕ. No changes to the preceding modules.

### Characterize destruction of the Miller trace by local unbounded names

[MillerTraceSamples](../InfinitaryCombinatorics/Forcing/MillerTraceSamples.lean) → [MillerCutoffs](../InfinitaryCombinatorics/Forcing/MillerCutoffs.lean) → [MillerChildBounds](../InfinitaryCombinatorics/Forcing/MillerChildBounds.lean) → [MillerTraceUnbounded](../InfinitaryCombinatorics/Forcing/MillerTraceUnbounded.lean) → [MillerTraceEscape](../InfinitaryCombinatorics/Forcing/MillerTraceEscape.lean)

[Chodounský–Guzmán, Theorem 6(2), Proposition 12 and Corollary 13 (Hrušák–Zapletal)](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=7). For every complete Boolean algebra and every fixed Boolean value, destruction of the infinite-visit Kσ trace is equivalent to adding a real escaping all ground eventual bounds there. Read the same two tests at every cone: one occupied extension if any; a child cutoff if one exists. Finite samples at every child of a finitely branching ground tree are trace-small even when the children are outside the tree. They force a cutoff after one refinement; the second test then confines every remaining occupied node to the ground tree. Conversely reuse the existing word and trace-avoidance lemmas. Includes bounding preservation and the original destruction interface on ℕ for Katětov reductions. This is not the previous classification of arbitrary ideals by their destruction in a specific Miller algebra; no new forcing construction or iteration.

### Characterize destruction of the Sacks trace by a fresh real on the same condition

[TallIdealEscape](../InfinitaryCombinatorics/Forcing/TallIdealEscape.lean) → [SacksNewReal](../InfinitaryCombinatorics/Forcing/SacksNewReal.lean)

[Chodounský–Guzmán, Theorem 6(1), Proposition 20](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=8). Prove below the same Boolean condition that destroying the Sacks trace is equivalent to adding a new binary real. Destruction of any admissible tall ideal on a nonempty countable carrier requires a fresh real: if the membership bits were old, the old infinite set they code would contain an infinite old small subset. Tallness matters here. Use infinite visits, not closure, to show that the Sacks trace is tall. Injective recoding reuses the old report names. Deduce the exact local test for any ground MAD whose ideal is Katětov below that trace. This is distinct from the classification of which ideals the concrete Sacks algebra destroys and asserts no iteration result.

### Lift continuous Katětov maps to traces and prove Sacks KB uniformity

[VisitTrace](../InfinitaryCombinatorics/MAD/VisitTrace.lean) → [TraceReductions](../InfinitaryCombinatorics/MAD/TraceReductions.lean) → [SacksTraceUniform](../InfinitaryCombinatorics/MAD/SacksTraceUniform.lean)

[Chodounský–Guzmán, Lemma 16, Proposition 18 (Meza-Alcántara), Sacks part of Proposition 19](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=8). A prefix-readable map transfers infinite visits through a target set visited infinitely often along every output path. Pick the longest certified output length at each finite input, not the raw input length. For finite input alphabets compactness makes those lengths escape uniformly, giving finite-to-one reductions. Apply to a continuous injection into the actual uncountable Borel limsup of a Sacks-positive domain. The result is a direct uniform map witnessing the KB reduction of every positive localization to the Sacks trace; no auxiliary admissible target ideal is required. No finite-to-one assertion on Baire space.

### Supply strong Md families for full finite-support iterations and the joint small MAD value

[MdTrials](../InfinitaryCombinatorics/MAD/MdTrials.lean) → [MdBookkeeping](../InfinitaryCombinatorics/MAD/MdBookkeeping.lean) → [MdGround](../InfinitaryCombinatorics/MAD/MdGround.lean) → [MdIteration](../InfinitaryCombinatorics/Forcing/MdIteration.lean)

[Brendle–Cardona–Mejía, Def. 3.13, Lemma 3.14, Thm. 3.16](https://arxiv.org/pdf/1809.05004#page=16); [Brendle–Guzmán–Hrušák–Raghavan, Prop. 45](https://arxiv.org/pdf/2206.14936#page=15) for the finite-block method. We supply the old `Presentation.small_a` hypothesis by a direct variant, not by invoking the forcing of Lemma 3.15. Under 𝔭 = 𝔠 extend any prescribed infinite AD seed of size < 𝔠 to a strong Md MAD of size 𝔠. Schedule families of finite sets rather than the potentially much larger collection of response functions: tagging a remainder interval at its left endpoint gives a positive block family, accepted arbitrarily far by all but < 𝔠 members. Under CH, choose one such extension before quantifying over full finite-support ED presentations. Every such presentation preserves its strong tests and maximality. On the very same completion as all `ed_coordinate_values`, this gives 𝔞 = ℵ₁ for every regular uncountable κ with κ^ℵ₀ = κ, including κ = ℵ₂ under CH alone. Statements are Boolean values for the full iteration, not a syntactic relative-consistency proof.

## 参考文献 · References

- [A. R. D. Mathias, *Happy families*](https://doi.org/10.1016/0003-4843(77)90006-7), Annals of Mathematical Logic 12 (1977), 59–111. Definition 0.4 and Corollary 4.7.
- [A. Törnquist, *Definability and almost disjoint families*](https://arxiv.org/abs/1503.07577v2), §2.1, Theorem 2.1 and Lemma 2.2. The diagonal step is related; the formal proof uses ultrafilters instead of the ZF + DC tree argument.
- [Mildenberger, Raghavan & Steprāns](https://arxiv.org/abs/1204.1810) · 𝔰 ≤ 𝔞.
- [Shelah](https://arxiv.org/abs/0904.0816) · The stronger small-splitting-number problem.
- [Raghavan](https://arxiv.org/abs/0711.4400) · Van Douwen families.
- [Topology by Example](TopologyByExample.md) · Ψ topology and the MAD ideal.
