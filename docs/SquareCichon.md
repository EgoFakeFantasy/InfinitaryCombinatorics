# 平方、尺度与 Cichoń 图

以下链接都指向公共库。主库用 Lean 的集合、序数和基数作浅嵌入。涉及 L 的内部推导另见 [Jensen 子项目](../Jensen/README.md)。

## L 中的平方

[SquareConstructible](../Jensen/SquareConstructible.lean) 中的 `square_derives` 和 `square_in_L_derives` 分别证明 ZF + V=L ⊢ ∀κ 无限基数，□κ 以及 ZF ⊢ (∀κ 无限基数，□κ)ᴸ。[SquareStatement](../Jensen/SquareStatement.lean) 中的 `statement_iff` 展开任意结构内的全称量词。序型上界由 [SquareRank](../Jensen/SquareRank.lean) 与上游的规范秩等价，弱平方由单元素族给出。将 L 的序列用于外部 κ⁺ 时须核对两个序数参数。

### 从闭句到主库

在仓库根目录导入 `InfinitaryCombinatorics.Constructible`，打开 `InfinitaryCombinatorics.Constructible.Universe`。

1. [`statement_in_L_iff`](../InfinitaryCombinatorics/Constructible/InnerStatement.lean) 保留两条原生序数 α、θ。用图属于 L 的单射定义 α 在 L 内是无限基数，以及 θ 是其 L 后继。[序列的图](../InfinitaryCombinatorics/Constructible/InnerGraph.lean)以全部非零极限点为定义域。
2. 给定 `hk : ℵ₀ ≤ κ`，`square_at_cardinal hk` 返回 θ ≤ κ⁺ 和 θ 上的可构造序列。给定 `ht : SuccessorInL κ.ord (Order.succ κ).ord`，`jensenSquare_of_successor hk ht` 可直接用于下一节的宽度转换。
3. [`drop_of_not_square`](../InfinitaryCombinatorics/Constructible/Transfer.lean) 在外界平方失败时给出 κ < θ < κ⁺ 的见证及外部双射。若该双射在 L 中，θ 就会在 L 内单射到 κ，违反 Hartogs 性质。树性质和坏尺度两种应用见 [CheckConstructible](../CheckConstructible.lean)。

[SquareInheritance](../Jensen/SquareInheritance.lean) 在 ZF 内证明后继比较。`constructible_graph` 使用 [SquareGraph](../Jensen/SquareGraph.lean) 的同图转移。源和目标的幂集可以不同，序列图的有序对却完全相同。[Inheritance](../InfinitaryCombinatorics/Constructible/Inheritance.lean) 中的 `agreement_iff_native` 与 `outcomeStatement_iff` 各自对应一条完整闭句。

## 平方的宽度

[Square](../InfinitaryCombinatorics/Principles/Square.lean) 中的 SquareSystem 要求每个非零极限点的候选族非空，每个候选是序型至多 κ 的 club，在每个真聚点的限制属于该层的候选族。SquareAtMost κ μ 使用宽度 ≤ μ，SquareLT κ μ 使用宽度 < μ。jensenSquare_iff 给出 □κ 与宽度至多 1 的等价。对无限 κ，JensenSquare.weak 将宽度放宽到 κ。序型界还排除了贯穿。旧的 SquareOn 不要求序型界。

- [SquareTree](../InfinitaryCombinatorics/Principles/SquareTree.lean) 证明弱平方等价于单选一列 club 且每层至多 κ 种初段。先只数聚点迹，再对非聚点截断作良基归纳。
- [Walks](../InfinitaryCombinatorics/Principles/Walks.lean) 沿 club 选取不小于目标的最小点，记录它在 club 中的位置。起点固定时有限字决定终点。记录途中的截断就足以恢复一整层的限制。
- [SpecialTree](../InfinitaryCombinatorics/Principles/SpecialTree.lean) 的 WeakSquare.special_aronszajn 用截断记录控制宽度，用有限字特殊化，得到 κ⁺-Aronszajn 树和链条件的否定。TreeProperty.not_weakSquare 是直接逆否。可核对 [Hayut–Unger 对弱平方和特殊树的讨论](https://www.math.toronto.edu/sunger/stp_with_square.pdf#page=2)。
- [SquareReflection](../InfinitaryCombinatorics/Principles/SquareReflection.lean) 用序型常值的驻集阻止反射。[MAD/Square](../InfinitaryCombinatorics/MAD/Square.lean) 在共尾度 ω 的驻集上选取梯列并扩张成 MAD。成员为 κ⁺ 的子集。普通驻集反射排除 □κ。
- [CountableSquare](../InfinitaryCombinatorics/Principles/CountableSquare.lean) 在 κ = ℵ₀ 时直接由梯列建立平方，无需可构造性。

## 好坏点与量词

[ScalePoints](../InfinitaryCombinatorics/PCF/ScalePoints.lean) 中，尺度长度 X、坐标 I、各坐标的初始序数以及共尾集在同一 universe。设坐标基数族为 a。好点 δ 要在 δ 以下找到共尾集 S 和单个 i，使 x < y 属于 S 时在所有 j ≥ i 上都有 fₓ(j) < fᵧ(j)。BadAt 另要求 cf(δ) > card(I)。好尺度要求存在 club，在该 club 内所有满足共尾度要求的点均好。bad_iff_stationary 把它的否定化为驻集多个坏点。

| 条件 | 结论和入口 |
|---|---|
| 两列最终严格交错，且 card(I) 小于长度共尾度 | sandwich 与 Good.transfer 从共尾多区间取相同尾界 |
| 同一乘积及同一长度，初段小、无最大元且长度共尾度不等于 ℵ₀ | [agree_club、exclusion](../InfinitaryCombinatorics/PCF/ScaleTransfer.lean) 在一个 club 上逐点等价，排除一个好且另一个坏 |
| 正则因子最终高于每个 μ < κ，正则 θ 满足 card(I) < θ < min(κ, cf X) | [good_stationary](../InfinitaryCombinatorics/PCF/GoodDensity.lean) 在共尾度 θ 处有驻集多个好点 |
| 同样的因子条件，κ 无限，长度 κ⁺，弱平方 | [good_of_weakSquare](../InfinitaryCombinatorics/PCF/SquareScale.lean) 得到 club 上好点，坏尺度排除弱平方 |
| 同样的因子条件，κ 无限，初段大小 ≤ κ < cf X，AP | [good_of_approachability](../InfinitaryCombinatorics/PCF/Reflection.lean) 对每个短初段选一个尺度界，再取这些界的对角闭包 |
| θ 正则，card(I) < θ < cf X，所有 aᵢ ≤ κ ≤ card(X)，OrderedTransfer X I κ θ | [stationary_bad_of_transfer](../InfinitaryCombinatorics/PCF/Reflection.lean) 给出共尾度 θ 的驻集多个坏点 |

OrderedTransfer 是这里使用的 Chang 型反射条件。对任意指定的 κ 元子集、任意 I 族一元运算和一个附加一元运算，存在序型 θ 的闭子代数，与指定子集的交小于 θ。将坐标求值编码到指定子集，附加运算取 club 中的严格后继点。若子代数上确界是好点，则夹逼给出一条共尾子列，某一坐标的值已足以把它单射到小交集，矛盾。

普通驻集反射 Reflects 只量化 X 上的驻集。关于它与 AP 相容的模型见 [Lambie-Hanson, Bounded stationary reflection II](https://arxiv.org/pdf/1505.03395#page=2)，关于 AP 与尺度的关系见 [Good and Bad Points in Scales](https://www.math.cmu.edu/~clambieh/scales.pdf)。这里未形式化相关强迫模型。

## 从因子构造尺度

[DiagonalScale](../InfinitaryCombinatorics/PCF/DiagonalScale.lean) 固定线序 I 和正则基数族 aᵢ。每个 aᵢ 严格小于 κ，对每个 μ < κ，所有充分靠后的 aᵢ 都严格大于 μ。假设 |I| < κ。无需指定可数指标或要求因子单调。

1. Factors.directed 把大小至多 κ 的一族截面嵌入由各个 aᵢ 索引的块。坐标 j 上先对所有大小小于 aⱼ 的块分别取严格上界，再对这些上界取严格上界。正则性与最终增长保证每个块最终被覆盖。
2. Factors.scale_of_small_product 在乘积大小至多 κ⁺ 时沿 κ⁺ 递归，每一步同时严格支配已构造的截面和当前枚举目标。Factors.product_bound 给出乘积大小至多 2^κ，因而局部 GCH 足够。
3. [VeryGood](../InfinitaryCombinatorics/PCF/VeryGood.lean) 的 TailScale.follow 适用于小初段、无最大元的良序。在同一乘积上构造逐项最终严格支配输入尺度的新尺度。若第 y 行的大小小于 aⱼ，坐标 j 就支配这行上的全部先前值。
4. Follows.veryGoodAt 取 Cδ 的聚点作为 δ 下的 club。每个真截断都小于 κ，相干性将其识别为较低行。由 cf(δ) > |I|，共尾多截断共用同一尾界，因而整个聚点 club 上严格递增。TailScale.veryGood_of_square 只要求给定尺度和平方。它构造新尺度，不声称输入尺度有同样的 club 见证。

由此，当 2^κ = κ⁺ 时，Factors.veryGood_of_gch_square 从 □κ 构造 very good scale。Factors.bad_of_gch_transfer 从 OrderedTransfer 在指定正则共尾度 |I| < θ ≤ κ 上构造驻集多个坏点和一条坏尺度。两者均显式保留各自的组合假设。后者不适用于仅有普通驻集反射的情形。

## Cichoń 图

统一入口为 [Invariants.Cichon.diagram](../InfinitaryCombinatorics/Invariants/Cichon.lean)。箭头表示 ≤，每行按传递性读取。

- ℵ₁ → add(𝒩) → cov(𝒩) → non(ℳ) → cof(ℳ) → cof(𝒩) → 𝔠
- add(𝒩) → add(ℳ) → 𝔟 → 𝔡 → cof(ℳ)
- add(ℳ) → cov(ℳ) → non(𝒩) → cof(𝒩)
- 𝔟 → non(ℳ)，cov(ℳ) → 𝔡

另有 add(ℳ) = min(𝔟, cov(ℳ)) 和 cof(ℳ) = max(𝔡, non(ℳ))。参见 [Mejía 讲义图 3](https://kgrc.univie.ac.at/fileadmin/user_upload/f_mathematik/Events_News/Vortraege_Events/2023-24/20240122_Mejia_minicourse-1.pdf#page=5)。

[Category](../InfinitaryCombinatorics/Invariants/Category.lean) 以 IsMeagre 定义 ℳ，通过有限二进制模式刻画第一纲集的基。[Null](../InfinitaryCombinatorics/Invariants/Null.lean) 以 ℕ → Bool 上的独立乘积概率定义 𝒩，第 (n,k) 个比特取真的概率为 2^(-n-1)。每个单点零测。[Localization](../InfinitaryCombinatorics/Invariants/Localization.lean) 从零测覆盖导出有限捕捉集。[PatternPacking](../InfinitaryCombinatorics/Invariants/PatternPacking.lean) 先控制区间端点，再对同长度模式表作第二次捕捉，给出 add(𝒩) ≤ add(ℳ) 和 cof(ℳ) ≤ cof(𝒩)。图中不涉及强迫分离或与实直线理想的显式同构。
