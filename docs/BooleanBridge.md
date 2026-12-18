# Boolean values and Project sentences / 布尔值与对象句子

Import `InfinitaryCombinatorics.Forcing.Boolean` for Project semantics.
The shallow umbrella remains independent of YesMetaZFC. Both entries build by default.
对象语言桥接由独立入口导入。浅层总入口不引入 YesMetaZFC。可运行示例见
[CheckBoolean.lean](../CheckBoolean.lean)。

## Scope / 范围

The ground parameters are an external `B : Type u` with
`[CompleteBooleanAlgebra B]` and external small index types in `Type u`.
The hierarchy of all hereditarily small names lives one universe higher.
Only the hierarchy needs this increase. Values, supports, `GoodAt` and
its cardinal arithmetic stay in the original universe.

在宿主层上构造 V^(B)。不能把模型内完备性当成对任意外部子族的完备性。
`Forcing/CountableSupport/MillerDerivations.lean` 中的可数基模型、
`enum : Nat → M.Domain` 和泛型滤子协议是独立的证明路线。
内部基数与宿主基数之间没有默认等号。

## Acceptance criteria / 逐项验收

1. Interpret membership, extensional equality, substitution, arbitrary joins
   and meets for the actual YesMetaZFC syntax. Verify the logical rules
   of the kernel or transport its existing soundness theorem by a proved
   truth lemma. Include the expansion of the subset atom.
2. Check each constructor of `ZF.Axiom` at top, including separation for
   every unary schema and **collection** for every binary schema with
   all parameters. Also check the choice-set sentence of `ZFC.Axiom`.
   Replacement alone does not discharge collection.
3. For every `T : Project.Theory` and `φ : Project.Sentence`, let
   `Tφ := fun ψ => ψ = φ ∨ T ψ`. From top values for all T-axioms and
   a nonzero value b for φ, prove `Project.Consistent Tφ`, definitionally
   `¬ Logic.FirstOrder.Derives (Project.fo_theory Tφ) [] .falsum`.
   Soundness below b suffices. For an interval interpretation verify that
   restriction preserves the required operations before changing algebras.
   This is a metatheorem in the host with its universe and choice principles.
4. Compare a shallow estimate on the **same B** with the value of an explicit
   Project formula under its assignment. A formula with parameters gives
   no closed consistency claim by itself. A family indexed in the host
   does not enumerate all internally small families without a separate proof.

以上是验收要求。首个应用取外部指标族，核对“每个候选都被某个响应命中”的公式值。
`ChainCondition.good_ground` 只处理地模型响应的划分名字。
`Random.bounding` 的有限截断估计与 `Random.values` 的划分名字取值也有各自的量词范围。
统一工具链、文件分层与 Filter 记号单独验收，不计入元数学证明。

## Minimal imports / 最小导入

Arrows show the direction from prerequisites to their users. The branches
join at their existing public imports. Declaration names stay unchanged.

```text
PCF.IdealProduct → Filters.Extension ┬→ Filters.Basic ───────────┐
                                    └→ PCF.StationaryIdeal ────┴→ Filters.Duality
Filters.Basic → Filters.Classes ┬→ Filters.Constructions ─┐
                                ├→ Filters.Points ────────┼→ Filters.Operations
                                └→ MAD.Ideal ─────────────┘
Forcing.Refinement ─┬→ Forcing.Projection
                    └→ Forcing.Boolean.Mixing
```

* `Filters.Basic` gives the dual filter, `∀ᶠ` and `∃ᶠ` without stationary
  theory. `Filters.Duality` also exports completeness and normality.
* `Filters.Constructions` gives orthogonality and sums. The comparison
  with MAD orthogonality lives at the public `Filters.Operations` entry.
* `Forcing.Refinement` takes only Mathlib. The maximum principle uses this
  lemma without importing projection to subalgebras or relational systems.

按需选择最小入口。只用理想和滤子的互译时，导入 `Filters.Basic`。
使用 `SetIdeal.eventually_dual` 读最终成立，用 `SetIdeal.frequently_dual`
读正集。集合交给谓词型理想时写作 `J.Small (· ∈ s)`。
布尔覆盖的互斥细化独立于子代数投影。旧入口继续导出相同的声明。

## Reading order / 阅读顺序

All paths below are relative to [Forcing/Boolean](../InfinitaryCombinatorics/Forcing/Boolean).
Arrows go from prerequisites to consumers.

```text
Names ─┬─ Formula ─ Substitution ─┬─ Mixing ─ Point ─ Quotient ─ Truth ─ Soundness ─┐
       │    │                    │                                                 │
       └─ Ground ─ Cover ────────┴─ Preservation ───────────────────────────────────┴─ Application
```

* Start with `Name.eqv`, `Name.mem` and `value`. `subst_le` handles agreement below
  a condition. `Ground` supplies distinct ground labels. `Cover` evaluates
  the two-parameter coverage formula without invoking any forcing theorem.
* `Mixing` uses `Forcing.refine_cover` on the range of a predicate in B.
  The maximum principle supplies a single witness for each existential.
  A point need only respect finite Boolean operations. `Point.truth`
  then transports satisfaction along the quotient, including the subset atom.
* `sound` applies `FirstOrderSemantics.sound_l` in every point quotient
  above the condition. `consistent_insert` uses the upstream
  `Theory.insert φ T` (with equality as its first disjunct).
* `Point.random_not_satisfies_cover` combines both paths. Under a nonzero
  finite measure, a strongly unbounded family at ℵ₁ and a strictly smaller
  family of partition names for ground responses, every point quotient
  falsifies coverage for the displayed parameters.

按图从左向右读。下支把响应命中的候选编码成带权集，先算出覆盖公式的布尔值，
再用 `Random.ccc`、`ChainCondition.good_ground` 和 `Good.noCover` 排除覆盖。
上支利用混合引理取得存在量词的见证，并在商结构中复用原推导核的可靠性。
两支在 `Application` 汇合。这里的量词遍历整个名字层级，候选集和响应族由赋值指定。
`consistent_insert` 已处理任意给定理论的逐公理赋顶前提。以下模块将它实例化到 ZFC。

## ZFC and the two name presentations / ZFC 与两种名字表示

```text
Mathlib CompleteBooleanAlgebra B + YesMetaZFC.Model.Boolean.Maximum
    → Graph → Transfer → ZFC ← Soundness
                           ↑
                 YesMetaZFC.Model.Boolean.ZFC
```

1. `algebra B` implements the upstream order and Boolean operations on B.
   `tree_eq` compares the two well-founded recursions on every node.
   `represented` uses upstream `root_sum` to obtain a graph for each tree
   up to equality of value ⊤.
2. `graph_value` compares every formula, including open formulas.
   The two representations need not have the same indexing types.
   Substitution along `represented` proves both quantified cases.
3. `zfc_top` transfers upstream `project_zfc`, including its original
   separation, collection and choice proofs. `zfc_sound` handles any
   Project derivation from ZFC. `Point.models_zfc` applies to the very
   same quotient used in the random forcing example in `CheckBoolean.lean`.
4. `zfc_consistent_insert` has parameters `{B : Type u}`,
   `[CompleteBooleanAlgebra B]`, `{s : Project.Sentence}` and
   `sentence B s ≠ ⊥`. Its conclusion is
   `Project.Consistent (YesMetaZFC.SetTheory.Theory.insert s ZFC)`.
   The positive condition suffices by `consistent_below`.

上游小图和本库递归树使用同一个 B。每棵树都有布尔等值为顶的图表示，
故可在全称和存在量词下换表示。由此直接复用上游的逐公理证明。
一致性结论在 Lean 宿主中取得，使用的公理为 `propext`、`Classical.choice`
与 `Quot.sound`。它不提供对象 ZFC 内部的自证一致性推导。

## Restriction to a positive condition / 限制到正条件

`Boolean.Reweight` transports formulas along any surjective complete lattice
homomorphism between external complete Boolean algebras in the same universe.
Lift each weight of a name and recurse on its children to obtain surjectivity
on names. This justifies both unbounded quantifiers, including the quantifier
in the expansion of the subset atom.

`Boolean.Below` 实现相对代数。用 `open scoped InfinitaryCombinatorics.Forcing.Boolean.Below`
启用 `Set.Iic b` 的布尔代数实例。映射 `x ↦ b ⊓ x` 保持任意上确界和下确界，
其中空下确界变成 b。由 `Below.top_iff`，句子在相对代数中赋顶恰当且仅当原值大于等于 b。
取 b 为目标闭句的非零值，`Below.realize` 同时给出非平凡性和加入该闭句后逐公理赋顶。
`zfc_consistent_insert` 的语法一致性证明可直接使用原代数上的可靠性。

## Eventual domination / 最终支配

`Boolean.Eventually` codes the pair (n,a) by a ground tag. Slot 0
lists all tails of the pair space. Slot 1 is the graph of v. Slot 2
contains (n,a) exactly when w(n) < a.
The formula asks whether some tail misses the intersection. The lemmas
`exists_family` and `forall_family` reduce its unrestricted quantifiers
by substitution. Thus `Eventually.formula_value` computes precisely
`leStar v w`, even before imposing the partition laws.

```text
Cover + Truth + BaireNames → Boolean.Eventually
RandomBounding + ZFC + Boolean.Eventually → Boolean.RandomBound
```

`random_ground_bound` 接受每个坐标分别给出划分的名字 v。它先用
`Random.bounding` 和 `OmegaBounding.global_bound` 取得同一个地模型函数 g，
再对每个点商证明 ZFC 和上述公式。公式的第 0、1、2 个槽位依次给出所有尾部、
v 的图和 g 上方的严格区域。结论没有把点商内的自然数或基数认作宿主对象。

## Splitting and reaping / 分裂与收割

`random_split_gap` (in the namespace `Forcing.Boolean`, file
`RandomGap.lean`) derives Project consistency of ZFC plus 𝔰 < 𝔯. The
sentence exhibits a splitting family S such that every family of infinite
subsets of omega admitting an internal injection into S has a common
splitter. The proof uses the two bounds from `Random.Product.separation`
on one external algebra. It needs no identification of external cardinals
with internal ordinals.

`Reading` → `Naturals` → `Subsets` 证明商模型中的 ω 与无限子集的读值。
`SmallFamilies` 利用最大值原理为每个索引选择原像名称，对混合索引也得到覆盖。
`Splitting` 将两个界应用于任意内部族。`RandomGap` 用随机乘积把闭句赋顶，
再由宿主中的布尔可靠性导出 `Consistent (Theory.insert splitGap ZFC)`。

## Internal minima / 模型内部的最小基数

```text
Reading → Naturals → Graphs → Baire → Domination → BaireValues
Reading → SmallFamilies → Splitting → Reaping
Ordinals + Graphs → Enumeration
Enumeration + Reaping + BaireValues → Minima → Cardinals
Cardinals → Products, Noncollapse, RealCover
Noncollapse → StemModels
RealCover → SingleStep
RealCover + Noncollapse → LongValues
```

For a Boolean estimate at κ the four theorems `Point.bound_at`,
`Point.dom_at`, `Point.split_at` and `Point.reaping_at` compute an
internal minimum at the checked initial ordinal of κ. An upper family
has an internal injection into this ordinal. Every family injecting into
any smaller internal ordinal fails the defining property. These two
facts also prove initiality. `Point.all_smaller` handles mixed ordinals.
`Point.function_eq` handles arbitrary functions in the quotient.

四条最小值定理在同一布尔代数上消费原来的上下界。上界用内部枚举和最小原像，
下界用内部单射的小族覆盖，并通过布尔量词遍历所有较小序数。
`Point.first_uncountable` 和 `Point.first_of_no_enum` 辨认内部 ℵ₁。
连续统的上界可由名字总数或局部覆盖得到，下界来自收割数或不塌缩定理。

| Entry / 入口 | Internal conclusion / 内部结论 | Host inputs / 宿主前提 |
| --- | --- | --- |
| `random_exact` | 𝔰 = ℵ₁ < 𝔯 = 𝔠, 𝔟, 𝔡 < 𝔠 | Random product on 2^𝔠 coordinates / 随机乘积 |
| `cohen_exact` | 𝔟 = 𝔰 = ℵ₁ < 𝔡 = 𝔯 = 𝔠 | Cohen product on 2^ℵ₁ coordinates / Cohen 乘积 |
| `hechler_exact` | ℵ₁ < 𝔟 = 𝔡 = 𝔯 = 𝔠 | Finite support, length (𝔠)⁺ / 有限支撑 |
| `ed_exact.1` | ℵ₁ < 𝔡 = 𝔯 = 𝔠 | Same length / 同一长度 |
| `ed_exact.2` | 𝔟 = ℵ₁ < 𝔡 = 𝔯 = 𝔠 | Ground 𝔟 = ℵ₁ / 地模型假设 |
| `single_step_consistent` | 𝔟 = 𝔡 = 𝔰 = 𝔯 = 𝔠 = ℵ₁ | Ground CH / 地模型 CH |
| `long_consistent` | ℵ₁ < 𝔟 = 𝔡 = 𝔠 | LongLimit, proper small stages, ground CH, regular length above ℵ₁ of full cofinality, nontrivial algebra, Laver or localization steps |

Each consistency theorem uses Project `Consistent (Theory.insert s ZFC)`
in the host. The random closed sentence quantifies the two minima. The
stronger semantic theorem `Point.random_read` specifies them separately
as the checked ground bounding and dominating numbers. No CH assumption
is used for the random product.

`single_step` 在地模型 CH 下分别证明 Miller、Mathias、Laver、Sacks、
Random、Cohen、Hechler、ED 和满足增长条件的 Localization 的闭句赋顶。
`long_laver` 与 `long_localizer` 使用给定长极限与逐步嵌入。它们还需要地模型
CH、各阶段 proper 且大小至多为地模型连续统、正则长度大于 ℵ₁ 且共尾性等于长度。
这两个定理本身不构造极限。各行的一致性指宿主中关于对象理论的语法一致性。

## Ultrafilter bases and MAD families / 超滤子基与 MAD 族

`Point.ultra_at` reads bases directed by inclusion that decide every
internal subset of ω. `Point.ad_at` reads the least size of an **infinite**
maximal almost disjoint family. A local enumeration is extended off its
Boolean region using an equally indexed subfamily of the upper witness.
This permits the original lower bound on globally AD names to be used.
The final argument distributes over the possible preimages of a mixed
index. It never chooses a ground index at an ultrafilter.

`Ultra` 把按包含关系向下有向且决定每个内部子集的自由超滤子基搬到对象层。
`Enumeration → LocalEnumeration` 处理双射和局部枚举。
`AlmostDisjoint → MADLower → MAD` 证明无限极大几乎不交族的最小基数。
局部枚举在条件外用上界见证的子族补齐，再调用原有的全局下界估计。
最后对混合下标的所有可能原像分配，避免把任意上确界当作有限析取。

| Closed sentence / 闭句 | Joint values / 同一模型内的取值 | Model and ground assumptions / 模型与地模型条件 |
|---|---|---|
| `largeFamilies` | ℵ₁ < 𝔟 = 𝔡 = 𝔯 = 𝔲 = 𝔞 = 𝔠 | Hechler, no CH required / 无需 CH |
| `smallFamilies` | ℵ₁ = 𝔟 = 𝔰 = 𝔞 < 𝔡 = 𝔯 = 𝔲 = 𝔠 | ED and Cohen separately / 两个构造分别使用 CH |
| `randomFamilies` | ℵ₁ = 𝔰 < 𝔟 = 𝔡 = 𝔯 = 𝔲 = 𝔞 = 𝔠 | Random, ground 𝔟 = 𝔠 > ℵ₁ / 地模型连续统多个坐标 |
| `chFamilies` | ℵ₁ = 𝔟 = 𝔡 = 𝔰 = 𝔯 = 𝔲 = 𝔞 = 𝔠 | Small proper single steps over CH / CH 下小 proper 力迫的单步扩张 |

`FamilyModels` and `FamilySteps` export the Boolean top proofs and the
corresponding syntactic consistency results. The two products in
`random_exact` and `random_families` have different index sizes.
这两个定理的随机乘积取不同数量的坐标，不能把它们的联合取值混在同一个模型中。

## Eventual difference and slaloms / 最终不同与定位

`FullCode` requires a total repair on arbitrary names and equality on
the validity region. `RelationCode.minimum` transfers dominating values.
Its complemented converse transfers bounding values. The object formulas
use all internal functions, and slaloms are relations on ω whose fibers
inject into the corresponding widths. `Point.finite_cover` uses finite
distributivity to read even a mixed finite fiber.

`Point.difference_at`、`Point.caught_at`、`Point.avoided_at` 分别读取
三种关系的两个最小基数。后两者对任意宿主宽度函数的标准名成立。闭句在
模型内指定后继宽度 h(n) = n + 1。每对依次给出相应关系的无界数和支配数。

| Consistency / 一致性 | Eventual difference / 最终不同 | Localization / 定位 | Anti-localization / 反定位 |
|---|---|---|---|
| `cohen_difference` | ℵ₁, 𝔠 | ℵ₁, 𝔠 | ℵ₁, 𝔠 |
| `random_difference` | 𝔠, ℵ₁ | ℵ₁, 𝔠 | 𝔠, ℵ₁ |
| `iterated_difference` | 𝔠, 𝔠 | — | 𝔠, 𝔠 |
| `proper_difference_consistent` | ℵ₁, ℵ₁ | ℵ₁, ℵ₁ | ℵ₁, ℵ₁ |

The first three sentences include ℵ₁ < 𝔠. The third uses the finite
support ED presentation. The last uses ground CH and a small proper step.
前三行均在闭句里断言 ℵ₁ < 𝔠。第三行使用有限支撑 ED 迭代，未给出定位取值。
最后一行基于地模型 CH 下的小 proper 单步扩张。

## Independent families and simultaneous splitting / 独立族与同时分裂

`Cells → CellLower → Independent` handles finite mixtures of arbitrary
internal subfamilies. The lower bound uses the computed reaping number
to split all cells simultaneously. The upper bound uses the existing
maximal independent names. `InfiniteRows → OmegaSplit → OmegaModels`
reads an entire sequence of infinite sets before choosing a single splitter.

独立数的搬运使用同一布尔代数上的收割数下界与极大独立族上界。
这里的 𝔰ω 要求对每个内部序列找到同一个实数分裂它的所有项。

| Theorem / 定理 | Joint values / 联合取值 | Assumptions / 前提 |
|---|---|---|
| `ed_coordinates.1` | ℵ₁ = 𝔟 = 𝔰 = 𝔰ω < 𝔡 = 𝔯 = 𝔲 = 𝔦 = 𝔠 | ED coordinates, no ground CH / 无需 CH |
| `ed_coordinates.2` | The earlier `edGap` sentence / 原闭句 | No assumption on ground 𝔟 / 无地模型 𝔟 假设 |
| `large_indep_consistent` | ℵ₁ < 𝔯 = 𝔲 = 𝔦 = 𝔠 | Hechler |
| `omega_gap_consistent` | ℵ₁ = 𝔰 = 𝔰ω < 𝔯 = 𝔲 = 𝔦 = 𝔠 | Cohen, also random via `product_omega` / 两种乘积 |
| `omega_ch_consistent` | ℵ₁ = 𝔞 = 𝔰 = 𝔰ω = 𝔯 = 𝔲 = 𝔦 = 𝔠 | Small proper step over CH / 地模型 CH |
| `long_slalom_consistent` | ℵ₁ < 𝔟 = 𝔡 = 𝔟(Loc h) = 𝔡(Loc h) = 𝔠 | Same long-limit hypotheses as `long_localizer` / 同长极限前提 |

The coordinate sentence also asserts both ED and both anti-localization
minima are 𝔠 at successor width. The long localization sentence quantifies
a growing width whose checked name is supplied by the given steps.
坐标闭句同时给出最终不同和后继宽度反定位的四个最小基数。长定位闭句中的宽度
来自给定迭代步骤，证明在模型内趋于无穷。


## Joint sentences / 联合闭句

`Words → PredictionTable → PredictorCode → PredictionRead → Prediction` reads
an internal predictor as one infinite domain and a table on finite words.
`PredictionModels` combines the resulting two minima with the other
computations in the **same** product. Each row below also includes all three
tail pairs from its row of the earlier table, with width n + 1.

预测器的读值同时处理无限定义域和有限序列上的预测表。下表每行都在同一个乘积
中证明，并在同一个闭句里包含上表相应的三对取值，宽度为 n + 1。两行均无需地模型 CH。

| Entry / 入口 | Common values / 共同取值 | Additional values / 其他取值 |
|---|---|---|
| `cohen_prediction` | ℵ₁ = 𝔰 = 𝔰ω = evasion < 𝔯 = 𝔲 = 𝔦 = prediction = 𝔠 | 𝔟 = ℵ₁, 𝔡 = 𝔠 |
| `random_prediction` | ℵ₁ = 𝔰 = 𝔰ω = evasion < 𝔯 = 𝔲 = 𝔦 = prediction = 𝔠 | 𝔟, 𝔡 < 𝔠 |

`mixed_consistent` uses equal numbers of random and Cohen coordinates.
It gives ℵ₁ = 𝔟 < 𝔡 = 𝔠 and all three tail pairs (ℵ₁, 𝔠).
`mixed_loc_top` allows |J| ≤ |I| for the Cohen and random coordinates,
respectively, with |I| > ℵ₁ and |I|^ℵ₀ = |I|. For any growing ground
width, its name witnesses the two localization minima (ℵ₁, 𝔠).

等势混合乘积同时得到 ℵ₁ = 𝔟 < 𝔡 = 𝔠 和三对 (ℵ₁, 𝔠)。
若 Cohen 坐标数不超过随机坐标数 κ，κ > ℵ₁ 且 κ^ℵ₀ = κ，
`mixed_loc_consistent` 给出存在增长宽度使定位两数分别为 ℵ₁ 和 𝔠 的一致性。
连续统下界只用随机坐标。

## Single steps and long systems / 单步与长迭代系统

| Entry / 入口 | Internal values / 内部取值 | Host inputs / 宿主前提 |
|---|---|---|
| `single_miller_consistent` | 𝔟 = ℵ₁ | Ground 𝔟 = ℵ₁ / 地模型 𝔟 = ℵ₁ |
| `single_ed_consistent` | ℵ₁ = 𝔟 < 𝔡 = 𝔠 | Ground ℵ₁ = 𝔟 < 𝔡 = 𝔠 / 地模型中同式成立 |
| `miller_long` | ℵ₁ < 𝔡 = 𝔠 | Long limit with Miller successors / 长极限和 Miller 后继分解 |
| `mathias_long` | ℵ₁ < 𝔟 = 𝔡 = 𝔰 = 𝔠 | Long limit with Mathias successors / 长极限和 Mathias 后继分解 |
| `ed_two_consistent` | ℵ₁ = 𝔟 = 𝔰 = 𝔰ω = 𝔞 < 𝔡 = 𝔯 = 𝔲 = 𝔦 = 𝔠 = ℵ₂ | Ground CH / 地模型 CH |
| `laver_two_consistent` | 𝔟 = 𝔡 = 𝔠 = ℵ₂ | Ground CH, Laver projections / 地模型 CH 和 Laver 投影系统 |
| `localizer_two_consistent` | 𝔟 = 𝔡 = 𝔟(Loc h) = 𝔡(Loc h) = 𝔠 = ℵ₂ | Ground CH, localization projections, growing width / 地模型 CH、定位投影系统和增长宽度 |

The long systems use the size, properness, CH, regularity and cofinality
assumptions of `long_consistent`. The last two rows take the compatible
projections, support bounds, stage sizes and successor maps of
`AlephTwoValues`, with proper Laver stages or ccc localization stages.
`Point.next_card` tests every internal ordinal below the proposed successor.

长极限的大小、proper 性、CH、正则性与共尾性假设同 `long_consistent`。
末两行还依赖 `AlephTwoValues` 中相容投影、支撑界、阶段大小与后继映射，
Laver 的各阶段要求 proper，定位的各阶段要求 ccc。后继基数的验证覆盖任意内部小序数。

## Preserved comparisons and joint theories / 保持的比较与联合理论

`Comparisons → RandomComparisons → JointTheories` reuses the same checked
ordinal readers for strict inequalities and equalities. At each link of
ℵ₁ ≤ 𝔟 ≤ 𝔡 ≤ 𝔠 the host selects one of two closed sentences. Strictness
uses ordinal membership, equality uses one witness for both values.
`groundBD` adds the first two selected sentences to ZFC and `groundBDC`
also adds the third. These theories describe the actual ground pattern.
They do not range over hypothetical assignments of these cardinals.

对 ℵ₁ ≤ 𝔟 ≤ 𝔡 ≤ 𝔠 中的每一对，按地模型实际情况选定等号或严格小于的闭句。
严格小于用序数的成员关系，等号用同一个见证。`groundBD` 在 ZFC 上添加前两句，
`groundBDC` 再添加第三句。下表各行的所有句子都在同一个布尔代数上赋顶。

| Entry / 入口 | Theory or joint values / 理论或联合取值 | Hypotheses / 前提 |
|---|---|---|
| `random_bd_top` | `groundBD` | Any nonzero finite measure / 任意非零有限测度 |
| `random_bdc_top` | `groundBDC` | Also require at most 𝔠 conditions / 另需条件集大小至多为地模型连续统 |
| `random_bdc_consistent` | Consistent `groundBDC` | Standard random forcing, no CH / 标准随机力迫，无需 CH |
| `random_prediction_preserved` | `groundBD` + `randomPredict`, 𝔡 < prediction = 𝔠 | Large random product / 大随机乘积 |
| `hechler_joint` | ℵ₁ < 𝔟 = 𝔡 = 𝔯 = 𝔲 = 𝔦 = 𝔞 = 𝔠 | Finite support, no CH / 有限支撑，无需 CH |
| `cohen_prediction_mad` | `cohenPredict` + `smallFamilies`, including 𝔞 = ℵ₁ | Cohen product over CH / 地模型 CH |
| `proper_step_theory`, `step_consistent` | `chFamilies` + `omegaCH` + `chDiff` | Nonempty small proper forcing over CH / CH 下非空小 proper 力迫 |

The size bound for the standard random forcing comes from
`Random.size`. The product application uses `groundBD` alone because
the argument raises the continuum above the old dominating number.
标准随机力迫的大小界来自 `Random.size`。大乘积把连续统提高到旧支配数之上，
因此联合结论仅沿用前两项比较。

## Concrete countable-support models / 具体可数支撑模型

[ConcreteIterations](../InfinitaryCombinatorics/Forcing/Boolean/ConcreteIterations.lean)
reads two internal iterations in the same sentence language as `LongSuccessors`.
Both start with a countable CH ground obtained from YesMetaZFC and evaluate the
last row at its second uncountable cardinal. Each row of the table describes
one model, including the two successor cardinals and its entire power set of ω.

两个构造分别从 YesMetaZFC 给出的可数 CH 地模型出发，取内部 ℵ₂ 长迭代的泛型扩张。
每行都在同一终模型里计算两个后继基数和完整幂集上的各项最小值。

| Model / 模型 | ℵ₁ | ℵ₂ | Consistency / 一致性 |
| --- | --- | --- | --- |
| Miller | 𝔟, 𝔰, 𝔯, 𝔞, 𝔰ω, 𝔲 | 𝔡, 𝔠 | `miller_concrete` |
| Mathias | | 𝔟, 𝔰, 𝔯, 𝔞, 𝔰ω, 𝔲, 𝔡, 𝔠 | `mathias_concrete` |

The first projection gives consistency of the full row over ZFC. The second
gives the original `millerValues` or `mathiasValues` sentence. Follow
`IterationRead` for internal cutoffs, `IterationMinima` and `IterationMAD`
for least sizes, and `IterationBases` for simultaneous splitting and ultrafilter
bases. The model proofs use the local Lake package in
[CountableSupport](../Forcing/CountableSupport/README.md).
The external Boolean-algebra theorems still take their own limit data.

第一投影给出整行取值与 ZFC 的语法一致性，第二投影给出原有闭句的一致性。
桥接在模型内部转换严格尾段与含端点的尾段，比较两套最小值定义，再用常值序列
和超滤子基得到 𝔰ω、𝔲。这里使用内部迭代提供模型，外部布尔代数的极限定理仍保留各自的前提。

### Construction in the proof kernel / 推导核中的构造

[IterationForcing](../InfinitaryCombinatorics/Forcing/Boolean/IterationForcing.lean)
exports `derives_buildMiller` and `derives_buildMathias`. Each theorem has type
`Derives ZFC …`. Given internal CH data, the sentence supplies the full
history through ℵ₂, the terminal forcing, properness at every stage and the
forcing assertion for the corresponding full row above. The common reader
uses `formula_image_l` under a membership isomorphism to handle the universe
of the completeness theorem.

两个对象定理都在 CH 前提下给出迭代历史、终阶段偏序、每一阶段的 proper 性，
并断言终阶段每个非零条件都强迫表中对应的整行取值。证明用隶属同构搬运公式和赋值，
从而在完备性所用的小模型中直接复用同一套读值证明。

## Localization · 局部化

[ConcreteLocalization](../InfinitaryCombinatorics/Forcing/Boolean/ConcreteLocalization.lean)
proves `derives_buildLocalization` under internal CH and `localization_concrete`
for both `localizerTwo` and `longSlalom`. One finite-support iteration has
𝔟 = 𝔡 = 𝔟ᴸᵒᶜ = 𝔡ᴸᵒᶜ = 𝔠 = ℵ₂ for the identity width. Slot zero is empty.
The argument uses the intermediate model's entire forcing at each successor.

对象构造定理给出 ℵ₂ 长有限支撑迭代和所有阶段的 ccc。终模型取恒等宽度，
首槽为空。下界使用任意小族的共同初段和槽上界函数，支配族上界则对
ω × ω 上全部内部 slalom 关系计数。两条一致性结论均无需调用者提供外部极限。

## Laver

[ConcreteLaver](../InfinitaryCombinatorics/Forcing/Boolean/ConcreteLaver.lean)
reads [the internal iteration](../Forcing/CountableSupport/LaverValues.lean)
in the two existing sentences `laverTwo` and `longBD`. The ZFC proof
`derives_buildLaver` constructs the countable-support history under CH,
proves properness at every stage and forces 𝔟 = 𝔡 = 𝔠 = ℵ₂. The model
`laver_model` supplies both consistency statements in `laver_concrete`.

在对象 ZFC 中，`derives_buildLaver` 从 CH 构造长度为 ω₂ 的可数支撑迭代，
证明每阶 proper，且终端偏序的每个非零条件均强迫 𝔟 = 𝔡 = 𝔠 = ℵ₂。
`laver_model` 使用库中已有的 CH 地模型和泛型扩张构造，同时满足两个旧闭句。
`laver_concrete` 的两项一致性结论均无外部迭代参数。

## Sacks and Silver / Sacks 与 Silver

[ConcretePerfect](../InfinitaryCombinatorics/Forcing/Boolean/ConcretePerfect.lean)
provides two ZFC derivations, `derives_buildSacks` and `derives_buildSilver`.
Under CH each constructs a countable-support history through ω₂, proves
properness at every row and forces `perfectTwo` at the last row.
The models `sacks_model` and `silver_model` also satisfy the existing
strict comparison `strictDC_m` from [Comparisons](../InfinitaryCombinatorics/Forcing/Boolean/Comparisons.lean).
The two consistency results require no external iteration as input.

两个推导分别在 CH 下构造 Sacks 与 Silver 可数支撑迭代。每一行都是 proper，
终行同时强迫 𝔟＝𝔡＝𝔰＝ℵ₁＜𝔠＝ℵ₂。两种构造各自给出一个满足这组取值及
既有比较公式 𝔡＜𝔠 的模型。由此得到 `sacks_concrete` 与 `silver_concrete`。

## Large families in three iterations / 三个迭代模型中的大基数不变量

[IndependentExtension](../InfinitaryCombinatorics/Forcing/Boolean/IndependentExtension.lean)
extends every independent family to a maximal one by internal finite
character. [IndependentMinima](../InfinitaryCombinatorics/Forcing/Boolean/IndependentMinima.lean)
counts disjoint pairs of finite parts. A single real splits all associated
cells when the family is smaller than 𝔯.
[ContinuumFamilies](../InfinitaryCombinatorics/Forcing/Boolean/ContinuumFamilies.lean)
proves the following sentences in ZFC.

| Derivation / 推导 | Consequence / 推论 |
| --- | --- |
| `derives_independentBounds` | 𝔯 ≤ 𝔦 ≤ 𝔠, with extension and splitting witnesses / 具有扩张及分裂见证 |
| `derives_highReaping` | 𝔯 = 𝔠 → 𝔲 = 𝔦 = 𝔠 |
| `derives_highBound` | 𝔟 = 𝔠 → 𝔯 = 𝔲 = 𝔦 = 𝔞 = 𝔠 |

[ConcreteFamilies](../InfinitaryCombinatorics/Forcing/Boolean/ConcreteFamilies.lean)
constructs the following histories over CH in ZFC. Each final row forces
𝔟 = 𝔡 = 𝔯 = 𝔲 = 𝔦 = 𝔞 = 𝔠 = ℵ₂. The common theory includes the
earlier sentences `largeFamilies` and `largeIndep`.

| Iteration / 迭代 | Support / 支撑 | Derivation / 推导 | Consistency / 一致性 |
| --- | --- | --- | --- |
| Hechler | finite / 有限 | `derives_buildHechler` | `hechler_concrete` |
| Laver | countable / 可数 | `derives_buildLaverFamilies` | `laver_families_concrete` |
| Localization | finite / 有限 | `derives_buildLocalizationFamilies` | `localization_families_concrete` |

独立族的极大扩张使用内部有限特征。若族的大小小于 𝔯，所有有限布尔组合仍然
可以同时被一个实数分裂。上表的三个迭代在 CH 下从各自的具体偏序构造，
终模型同时实现六项不变量和连续统等于 ℵ₂。局部化模型还在同一组见证上给出
宽度 h(n) = n 的两个局部化不变量都等于 ℵ₂。

### Two finite support iterations / 两个有限支撑迭代

Over a CH ground, `derives_buildED` and `derives_buildAntiLocalization`
give ZFC derivations constructing the respective ω₂ history, the ccc at
every stage, and forcing `stemTwo`. Its witnesses to
𝔡 = 𝔯 = 𝔲 = 𝔦 = 𝔠 = ℵ₂ share the same ω, first and second uncountable
cardinals and power set. The lower bounds on 𝔡 and 𝔯 come from a common
prefix for each small family and the next generic. The two remaining
bounds follow from the free ultrafilter and independent family theorems.
`ed_concrete` and `antiLocalization_concrete` each construct a model of
`stemTheory`, including the original `edValues` and `largeIndep` sentences.

在 CH 地模型上，`derives_buildED` 和 `derives_buildAntiLocalization` 在
ZFC 中分别给出 ω₂ 长迭代、各阶段的 ccc 和强制 `stemTwo` 的推导。
𝔡 = 𝔯 = 𝔲 = 𝔦 = 𝔠 = ℵ₂ 共用同一组 ω、两个后继基数和幂集见证。
𝔡、𝔯 的下界来自每个小族的共同前缀及下一步泛型，𝔲、𝔦 的下界由自由
超滤子与独立族定理给出。`ed_model` 和 `antiLocalization_model`
分别构造满足 `stemTheory` 的模型，并在同一扩张中恢复原闭句
`edValues` 和 `largeIndep`。

### The two eventual difference minima / 最终不同的两个最小值

`differenceTwo` adds both `DiffBound` and `DiffDom` at ℵ₂ to the same
witnesses as `stemTwo`. In both histories a generic avoids all old
functions. A coloring of it with infinite fibers agrees infinitely
often with every old function. Each application uses one prefix for
the whole family. `derives_buildEDDifference` and
`derives_buildAntiDifference` give the two object proofs. The corresponding
consistency proofs retain `smallAvoided`, `stemTwo`, `edValues` and
`largeIndep` in the very same extension.

`differenceTwo` 在 `stemTwo` 的同一组见证上给出 `DiffBound`、`DiffDom`
都等于 ℵ₂。两个迭代中，泛型函数与所有旧函数最终不同，经无限纤维着色后
得到的函数与每个旧函数无穷多次相等。每次都在一个前缀中读出整个小族。
`derives_buildEDDifference` 和 `derives_buildAntiDifference` 给出两条
对象推导，对应的一致性结论在同一扩张中保留 `smallAvoided`、`stemTwo`、
`edValues` 与 `largeIndep`。

### Anti-localization across widths / 不同宽度下的反局部化

`derives_antiClassification` is a ZFC proof for every function h from
ω to ω. When h is positive infinitely often, internal Galois–Tukey maps
identify both anti-localization minima with the corresponding eventual
difference minima. The support need not be cofinite. With finite support
every real eventually avoids every slalom. The dominating minimum is one
and no unbounded family exists. This convention follows the original
least-size predicates, which require a witnessing family.

`derives_buildEDWidths` and `derives_buildAntiWidths` force `antiTwo` over
a CH ground by the two ω₂ iterations. The universal quantifier ranges over
**all widths in the final model** with infinite support, including the identity
and successor. Both minima are ℵ₂. `ed_widths_concrete` and
`anti_widths_concrete` retain all of `differenceTheory` in that model.

`derives_antiClassification` 在 ZFC 中处理每个从 ω 到 ω 的函数 h。若正宽度
槽有无限多个，模型内部的双向 Galois–Tukey 映射给出两个反局部化最小值
与最终不同的相应最小值逐一相等。即使支撑无限稀疏也适用。若支撑有限，
每个实数最终都避开每条狭道，支配数为 1，且没有无界族。这里沿用原定义，
每个最小值都要求存在见证族。

`derives_buildEDWidths` 和 `derives_buildAntiWidths` 在 CH 地模型上用两种
ω₂ 长迭代强制 `antiTwo`。量词覆盖**最终模型中所有支撑无限的宽度**，
包括恒等函数和后继函数，两个最小值都为 ℵ₂。`ed_widths_concrete` 和
`anti_widths_concrete` 在同一模型里保留 `differenceTheory` 中的全部结论。

### Cofinality restrictions and three low rows / 共尾性限制和三个小基数取值模型

`derives_cofinalityLaws` uses the existing predicates for 𝔟, 𝔡 and 𝔰.
It derives existence, ℵ₀ < 𝔭 ≤ 𝔥 ≤ min{𝔟, cf(𝔰)}, max{𝔟, 𝔰} ≤ cf(𝔡),
regularity of 𝔥 and 𝔟, and regularity of 𝔠 when 𝔰 = 𝔠.
Here 𝔭 uses strong finite intersection and absence of an infinite
pseudointersection. The intersection witnessing 𝔥 need only fail to be dense.
The internal unbounded-family proof supplies an empty intersection.

The CH-ground countable-support iterations of length ω₂ from
`derives_buildMillerDense`, `derives_buildSacksDense` and
`derives_buildSilverDense` force 𝔭 = 𝔥 = ℵ₁ along with their previous joint
values. The same structures witness `millerDenseTheory` and
`perfectDenseTheory`, including the original terminal sentences.
No tower-number comparison is needed.

`derives_cofinalityLaws` 复用 𝔟、𝔡、𝔰 的原谓词，给出存在性、
ℵ₀ < 𝔭 ≤ 𝔥 ≤ min{𝔟, cf(𝔰)}、max{𝔟, 𝔰} ≤ cf(𝔡)、𝔥 与 𝔟 正则，
以及 𝔰 = 𝔠 时 𝔠 正则。𝔭 用具有强有限交性质且无无限伪交的族定义。
𝔥 的见证只要求交不稠密，利用无界族构造出的见证还满足交为空。

从 CH 地模型出发，在原来的 ω₂ 长可数支撑 Miller、Sacks 和 Silver
迭代中，三个 `derives_build*Dense` 定理把 𝔭 = 𝔥 = ℵ₁ 加入原联合取值。
`millerDenseTheory` 和 `perfectDenseTheory` 保留原终端闭句，沿用同一结构。
这些证明没有调用塔数比较。

### Localization for all divergent widths / 所有趋于无穷的宽度

`derives_localLaws` proves in ZFC that both localization minima on ω exist
for every h tending to infinity. They are independent of the width and
satisfy ℵ₀ < 𝔟(Locₕ) ≤ 𝔟 and 𝔡 ≤ 𝔡(Locₕ) ≤ 𝔠. For one Tukey reduction
only the source width has to diverge. One slalom slot can be empty on the
initial block. The transfer of eventual capture uses a cutoff after that block.

`derives_buildLocalizationWidths` uses the original ω₂-stage finite-support
localization iteration over CH. Its final sentence quantifies over all
divergent widths of the extension. Both minima are ℵ₂ simultaneously with
𝔟 = 𝔡 = 𝔯 = 𝔲 = 𝔦 = 𝔞 = 𝔠 = ℵ₂. `localization_widths_concrete`
keeps the previous sentences in one consistent theory.

`derives_localLaws` 在 ZFC 内证明对每个趋于无穷的 h，两个局部化极小值都存在，
不依赖宽度，且 ℵ₀ < 𝔟(Locₕ) ≤ 𝔟、𝔡 ≤ 𝔡(Locₕ) ≤ 𝔠。
单向 Tukey 归约只要求源宽度趋于无穷。首块允许空槽，捕获关系从后续块开始传递。

`derives_buildLocalizationWidths` 复用 CH 上的 ω₂ 长有限支撑局部化迭代。
终端闭句遍历扩张中所有趋于无穷的宽度，两个极小值同时等于 ℵ₂，
并与 𝔟 = 𝔡 = 𝔯 = 𝔲 = 𝔦 = 𝔞 = 𝔠 = ℵ₂ 在同一个模型中成立。
`localization_widths_concrete` 还保留先前的取值闭句。

### Localization at finite liminf / 宽度下极限有限时的局部化

For a width h that does not diverge, `derives_finiteLaws` finds the first
m that h does not eventually exceed. Then 𝔟(Locₕ) = m+1. If m > 0,
𝔡(Locₕ) = 𝔠. If m = 0, no slalom catches even one real eventually, so
no dominating minimum exists. These are ZFC calculations.
`derives_buildLocalizationAll` places this case and the divergent case
in one sentence quantified over every width in the extension, and
`localization_all_concrete` adds it to the earlier joint theory.

对于不趋于无穷的宽度 h，`derives_finiteLaws` 取 h 不能最终超过的最小自然数 m。
在 ZFC 内有 𝔟(Locₕ) = m+1。若 m > 0，则 𝔡(Locₕ) = 𝔠。若 m = 0，
没有滑道能最终捕获任何实数，支配极小值不存在。
`derives_buildLocalizationAll` 将有限下极限与趋于无穷两类情况合入同一闭句，
遍历扩张中的全部宽度。`localization_all_concrete` 保留原联合取值并加入该闭句。

### Weak bounding in the two finite support models / 两个有限支撑模型的弱有界性

Over CH, the full ω₂-stage eventually different iteration and the full
ω₂-stage anti-localization iteration each realize
**𝔭 = 𝔥 = 𝔟 = ℵ₁ < 𝔡 = 𝔯 = 𝔲 = 𝔦 = 𝔠 = ℵ₂**.
Both eventual-difference minima and both anti-localization minima for
every width with infinite support remain ℵ₂ in these same structures.
`derives_buildEDSeparated` and `derives_buildAntiSeparated` are the
construction sentences. The corresponding `*_separated_concrete`
theorems give consistency of `separatedTheory`, including `antiTheory`.

两个模型共享单步 σ-Fréchet-linked 覆盖和有限支撑迭代的无界性保持。
𝔟 的上界来自地模型的全部函数。下界对终扩张中任意可数族成立，
再由 𝔭 ≤ 𝔥 ≤ 𝔟 得到另两个小值。最终语句同时包含原有的大值和全部
无限支撑宽度的反局部化计算。

### Splitting and simultaneous splitting / 分裂与同时分裂

`ConcreteBlockSplitting` derives `buildEDSplit` and `buildAntiSplit`.
Both constructions witness `Consistent stemSplitTheory` with
𝔭 = 𝔥 = 𝔟 = 𝔰 = 𝔰ω = ℵ₁ < 𝔡 = 𝔯 = 𝔲 = 𝔦 = 𝔠 = ℵ₂.
The same extension realizes the earlier eventual-difference and
anti-localization minima. One old family splits every new countable
sequence of infinite sets, with the splitter allowed to depend on the sequence.

`ConcreteBlockSplitting` 把 𝔰 与 𝔰ω 的精确取值接入 ED 和反局部化的
有限支撑迭代。在同一个扩张中保留原有的最终不同与反局部化取值。
对扩张中每一列无限集，都有同一个地模型成员同时分裂整列，分裂者可以随列改变。

### Tight MAD and independent families / 紧 MAD 族与独立族

`ConcreteTight` gives two constructions of models of `stemTightTheory`
and derives `buildEDTight` and `buildAntiTight`. In each model,
𝔭 = 𝔥 = 𝔟 = 𝔰 = 𝔰ω = 𝔞 = ℵ₁ < 𝔡 = 𝔯 = 𝔲 = 𝔦 = 𝔠 = ℵ₂.
The witness for 𝔞 is tight and a single member meets all rows in
each countable sequence of positive sets. The theory also contains
the earlier sentence `smallTightMad`.

`ConcreteTight` 的两个模型都保留地模型中构造的紧 MAD 族。
扩张中任意可数列正集都能由单个成员同时无限次命中。
两个构造都给出上述取值和原有的 `smallTightMad`，特别是 𝔞 < 𝔦。

### Category minima in the two stem models / 两个词干模型的第一纲不变量

`ConcreteCategory` adds cov(ℳ) = non(ℳ) = ℵ₂ for the meager ideal on Baire
space to `stemTightTheory`. The two `derives_build…Category` theorems
concern the respective finite-support iterations over CH. The two
`…_category_model` theorems give models of the extended theory, with
`…_category_concrete` giving syntactic consistency.

`ConcreteCategory` 在原有联合取值及紧 MAD 族之外，证明了贝尔空间上
cov(ℳ) = non(ℳ) = ℵ₂。两个构造定理分别处理 CH 地模型上的有限支撑迭代，
模型和语法一致性定理使用同一扩张中的联合结论。

### All four category characteristics / 第一纲理想的四个特征

`ConcreteFour` and `stemFourTheory` retain the previous joint model and
add the two inclusion minima. Both iterations give
add(ℳ) = 𝔟 = ℵ₁ < cov(ℳ) = non(ℳ) = cof(ℳ) = 𝔡 = 𝔠 = ℵ₂.
The ZFC comparisons are in `BaireCategory.derives_laws`.

`ConcreteFour` 沿用同一迭代及泛型，计算包含序的两个最小基数。
两个迭代模型都满足上述等式与严格分离。无附加假设的指标比较见
`BaireCategory.derives_laws`。

### Hechler and the category identities / Hechler 模型与第一纲恒等式

`ConcreteHechlerCategory` combines the earlier Hechler extension with
`BaireCategory.derives_identities` and the coloured-stem projection.
The four category characteristics are all ℵ₂ in the same model as
𝔟 = 𝔡 = 𝔞 = 𝔯 = 𝔲 = 𝔦 = 𝔠 = ℵ₂.

`ConcreteHechlerCategory` 利用词干到 Cohen 力迫的投影与第一纲理想的
恒等式，在上述 Hechler 扩张中同时得到四个第一纲不变量均为 ℵ₂。

### Localization and category / 局部化与第一纲理想

`derives_localAdd` proves in ZFC that every internal width h has a
localization bounding number at most add(ℳ) and at most the domination
number for eventual difference. `derives_buildLocalCategory` applies
this argument to the ω₂-stage finite-support localization iteration
over CH. `localization_category_concrete` retains `allLocalTheory`
and adds the following simultaneous values.

* add(ℳ) = cov(ℳ) = non(ℳ) = cof(ℳ) = 𝔠 = ℵ₂.
* Both eventual difference numbers are ℵ₂, as are both
  anti-localization numbers for every width with infinite positive support.

`derives_localAdd` 在 ZFC 中证明任意内部宽度的局部化无界数存在，
并且不超过第一纲理想的加性和最终不同关系的支配数。
`derives_buildLocalCategory` 处理 CH 下长度为 ω₂ 的有限支撑局部化迭代。
`localization_category_concrete` 保留原有局部化谱系，在同一模型中得到
第一纲理想的四个指标、最终不同关系的两个指标，以及所有正支撑无限的
宽度对应的两个反局部化指标均为 ℵ₂。

### The domain of localization domination / 局部化支配数的存在条件

`derives_localCof` proves that a localization dominating family for h
exists exactly when h is eventually positive. Whenever the minimum
exists it is at least cof(ℳ) and at least the bounding number for
eventual difference. The witness for the cofinality bound comes from
two internal products. All widths and families range over the model.

`derives_localCof` 证明 h 的局部化支配族存在当且仅当 h 最终为正。
此时局部化支配数至少为第一纲理想的共尾性，也至少为最终不同关系的
无界数。共尾性的见证来自两次模型内部的乘积构造。

### Eventual difference / 最终不同关系

`derives_categoryEd` proves in the object theory ZFC that
𝔟(≠*) = non(ℳ) and 𝔡(≠*) = cov(ℳ) on Baire space. Both minima
exist and the corresponding predicates are equivalent at each
candidate cardinal. The two anti-localization numbers take these
same respective values for every width with infinite positive support.

`derives_categoryEd` 在对象理论 ZFC 中证明上述两个等式及对应最小值
的存在性。对每个候选基数，原有的最小值谓词逐个等价。
所有正支撑无限的宽度也给出相同的两个反局部化指标。

### Category and slaloms across iterations / 迭代模型中的纲与局部化

`derives_categorySplitting` proves 𝔰 ≤ 𝔰ω ≤ non(ℳ) and cov(ℳ) ≤ 𝔯 in object ZFC,
including the existence of all minima. The zero-fiber map witnesses the first
comparison with category. The countable union of its exceptional sets gives
one splitter for every row of an internal sequence.

Each entry uses the original iteration of length ω₂ over CH. Its forcing
sentence retains the old terminal sentence as a conjunct. Its consistency
proof extends the theory in the **same** structure. The table lists additional
values. Here 1 and 2 stand for ℵ₁ and ℵ₂, respectively.

| Forcing / 力迫 | Additional values / 新增取值 | Consistency / 一致性 |
| --- | --- | --- |
| Miller | add(ℳ) = cov(ℳ) = d(≠*) = d(aLc) = b(Loc) = 1, cof(ℳ) = d(Loc) = 2 | `miller_category_concrete` |
| Sacks, Silver | add(ℳ) = cov(ℳ) = d(≠*) = d(aLc) = b(Loc) = 1 | `sacks_lower_concrete`, `silver_lower_concrete` |
| Laver, Mathias | non(ℳ) = cof(ℳ) = b(≠*) = b(aLc) = d(Loc) = 2 | `laver_upper_concrete`, `mathias_upper_concrete` |
| ED, anti-localization | b(Loc) = 1, d(Loc) = 2 | `ed_mixed_concrete`, `anti_mixed_concrete` |
| Hechler | b(≠*) = d(≠*) = b(aLc) = d(aLc) = d(Loc) = 2 | `hechler_widths_concrete` |

The quantifiers include new widths. For b(Loc) use any divergent width,
for d(Loc) any eventually positive width, and for aLc any width with infinite
positive support. The latter two conditions differ, as witnessed by alternating
zero and one. See `CategoryTransfer` for the hypotheses of each implication.

对象 ZFC 证明 𝔰 ≤ 𝔰ω ≤ non(ℳ) 和 cov(ℳ) ≤ 𝔯，并证明各最小值存在。每行沿用 CH 地模型上
长度为 ω₂ 的迭代，表中 1、2 分别表示 ℵ₁、ℵ₂。新旧取值由同一个扩张同时实现。
b(Loc) 量化所有趋向无穷的宽度，d(Loc) 量化所有最终为正的宽度，aLc 量化正支撑无限
的所有宽度，均包括扩张中新出现的函数。零与一交替的宽度区分了后两项条件。

### Miller and category / Miller 与第一纲集理想

`BaireCategory.derives_millerNonmeager` preserves every nonmeager family in a Miller
iteration at all internal lengths, without CH. Over CH, the checked old Baire space
then witnesses non(ℳ) = ℵ₁. Combining with the reaping and domination calculations gives

**add(ℳ) = cov(ℳ) = non(ℳ) = ℵ₁ < cof(ℳ) = 𝔠 = ℵ₂.**

Both eventual difference numbers and both anti-localization numbers for every
width with infinite positive support are ℵ₁. `derives_buildMillerFour` is the
object forcing assertion. `miller_four_concrete` retains the earlier Miller theory.

`BaireCategory.derives_millerNonmeager` 证明任意内部长度的 Miller 迭代保持每个非第一纲族，
不需要 CH。在 CH 地模型上，旧 Baire 空间给出 non(ℳ) = ℵ₁，再结合再分数与支配数得出上式。
最终不同关系的两个基数及任意无限正支撑宽度的两个反局部化基数也同时等于 ℵ₁。
`derives_buildMillerFour` 是对象力迫语句，`miller_four_concrete` 在原有 Miller 理论上给出一致性。

### Sacks and Silver / Sacks 与 Silver

`derives_buildSacksFour` and `derives_buildSilverFour` give ZFC forcing
sentences for countable-support iterations of length ω₂ over CH. Both
constructions realize `perfectFourTheory` in a single final structure.
`sacks_four_concrete` and `silver_four_concrete` prove consistency.

* ℵ₁ = 𝔭 = 𝔥 = 𝔟 = 𝔡 = 𝔰 = 𝔰ω < 𝔠 = ℵ₂.
* add(ℳ) = cov(ℳ) = non(ℳ) = cof(ℳ) = ℵ₁.
* Both difference numbers and both anti-localization numbers are ℵ₁
  for every width with infinite positive support in the latter case.
* Both localization numbers are ℵ₁ for every divergent width.

`Narrow.old_slaloms` produces the small pointwise cover for one old
width. `Iteration.trace_all` transfers it along the internal Tukey maps
for every divergent width in the extension. `Iteration.perfect_four` then
uses 𝔡 ≤ cof(ℳ) ≤ d(Loc), 𝔟 ≤ non(ℳ) ≤ cof(ℳ), and 𝔰 ≤ 𝔰ω ≤ non(ℳ).

两种迭代都从 CH 出发，长度为 ω₂。每个终模型同时满足上面所有等式。
先对一个地模型宽度产生逐点局部化族，再转到扩张中任意发散宽度。反局部化的量词
覆盖所有正支撑无限的宽度。每种迭代都有独立的对象 ZFC 力迫语句与一致性证明。

### Laver model / Laver 模型

The object theorem `derives_buildLaverFour` uses the length ω₂
countable-support iteration of Laver forcing over CH. Its final structure
satisfies `laverFourTheory` by `laver_four_model`, giving `laver_four_concrete`.

| ℵ₁ | ℵ₂ |
| --- | --- |
| add(ℳ), cov(ℳ), d(≠*), d(aLc), b(Loc) | non(ℳ), cof(ℳ), b(≠*), b(aLc), d(Loc), 𝔟, 𝔡, 𝔯, 𝔲, 𝔦, 𝔞, 𝔠 |

The two anti-localization conclusions quantify over all infinite positive
supports, b(Loc) over all divergent widths, and d(Loc) over all eventually
positive widths. `Narrow.derives_separated` uses the Laver property to
produce an old function disagreeing everywhere with each new real. This
gives a small meager cover. An eventual-difference dominating family of
size ℵ₁ then witnesses the upper bound for b(Loc) through the common
matcher construction. The original dominating and continuum calculations
supply the other side.

从 CH 出发，长度 ω₂ 的可数支撑 Laver 迭代同时实现表中的取值。由 Laver 性质得到
地模型实数给出的第一纲集覆盖。共同匹配函数的构造继而给出 b(Loc) 上界。反局部化量化
所有正支撑无限的宽度，b(Loc) 量化所有发散宽度，d(Loc) 量化所有最终为正的宽度。

### Mathias model / Mathias 模型

`derives_buildMathiasFour` combines the Mathias MAD and splitting
calculation with the small meager cover obtained from the Laver
property. Over CH, the countable-support iteration of length ω₂
uses unrestricted infinite reservoirs in each intermediate model.
`mathias_four_model` and `mathias_four_concrete` give one structure and
syntactic consistency for `mathiasFourTheory`.

| ℵ₁ | ℵ₂ |
| --- | --- |
| add(ℳ), cov(ℳ), d(≠*), d(aLc), b(Loc) | non(ℳ), cof(ℳ), b(≠*), b(aLc), d(Loc), 𝔟, 𝔡, 𝔰, 𝔰ω, 𝔯, 𝔲, 𝔦, 𝔞, 𝔠 |

Widths range over infinite positive support for aLc, divergent
functions for b(Loc), and eventually positive functions for d(Loc).

从 CH 出发作长度 ω₂ 的可数支撑 Mathias 迭代。每步在该中间模型内使用所有无限尾集。
原有的分裂数和 MAD 计算与 Laver 性质给出的第一纲集小覆盖在同一终模型中成立。
反局部化量化所有正支撑无限的宽度，局部化的无界数与支配数分别量化所有发散宽度
与所有最终为正的宽度。

### The small pseudointersection number / 小伪交数

`BaireCategory.Pseudo.derives_laws` gives the ZFC bounds
𝔭 ≤ add(ℳ) and 𝔭 ≤ cov(ℳ) by pseudointersections of families of
finite words. The countable-support models above both have cov(ℳ) = ℵ₁.
Consequently `derives_buildLaverP` and `derives_buildMathiasP` also
force 𝔭 = ℵ₁. The consistency endpoints `laver_p_concrete` and
`mathias_p_concrete` retain the entire preceding theories.

通过有限词编号组成的集族构造伪交，在对象 ZFC 中证明两条不等式。Laver 和
Mathias 模型均有 cov(ℳ) = ℵ₁，因而在保留前述联合取值的同时得到 𝔭 = ℵ₁。

### Splitting below bounding in the Laver model / Laver 模型中的分裂数严格小于无界数

`Laver.derives_splitting_iteration` in CountableSupport gives the
all-stage preservation theorem. `derives_buildLaverSplit` applies it at
ω₂ over CH and computes the minima for the same generic as the earlier
bounding, category and localization calculations. The object theory in
`laver_split_concrete` contains all of `laverPTheory` and `smallSplit`.
In particular 𝔭 = 𝔥 = 𝔰 = 𝔰ω = ℵ₁ < 𝔟 = 𝔡 = 𝔯 = 𝔲 = 𝔦 = 𝔞 = 𝔠 = ℵ₂.

逐阶段保持定理无需 CH。取 CH 地模型上的 ω₂ 长可数支撑 Laver 迭代，
同一扩张中旧幂集给出小 ω-分裂族。结合 𝔥 ≤ cf(𝔰) 与此前的支配数、
纲和局部化计算，得到上述联合取值及相应对象理论的一致性。

### Distributivity above the pseudointersection number / 分配数严格大于伪交数

`derives_buildMathiasDense` forces the explicit sentence `phGap` along
with the earlier values in the very same countable support iteration.
`mathias_dense_concrete` gives consistency of `mathiasDenseTheory`.
In particular 𝔭 = ℵ₁ < 𝔥 = 𝔰 = 𝔟 = 𝔡 = 𝔠 = ℵ₂.
For the distributivity calculation see the single-factor part of
[Shelah and Spinas](https://arxiv.org/abs/math/9606227). Their result
on the square is a separate question.

在 CH 地模型上的同一条 ω₂ 长 Mathias 迭代中，`phGap` 显式断言
𝔭 = ℵ₁ < 𝔥 = 𝔠 = ℵ₂。关键是同时反射新稠密集族和寻找无限子集的关系，
并证明在每个无限条件下仍稠密。这里计算的是 ℘(ω)/fin 本身的分配数，
平方偏序的计算另属一个问题。

### Splitting below groupwise density / 分裂数严格小于群稠密数

`ConcreteGroupwise` supplies `derives_buildMillerGroupwise` and
`derives_buildLaverGroupwise`. In each corresponding model the
sentence `gGap` includes 𝔭 = 𝔥 = 𝔰 = 𝔰ω = ℵ₁ < 𝔤 = 𝔠 = ℵ₂, together
with a diagonal for every sequence of ℵ₁ families answering interval
requests. The Miller model keeps 𝔟 = 𝔯 = 𝔲 = ℵ₁ and the Laver model
has 𝔟 = 𝔯 = 𝔲 = ℵ₂. The proof uses the same groupwise diagonal for
both orders. See the [tree argument](../Forcing/CountableSupport/README.md#record-values-and-groupwise-density--纪录值与群稠密数).

两种迭代里都得到 𝔥 = 𝔰 = ℵ₁ < 𝔤 = 𝔠 = ℵ₂。两份一致性结论各自保留
此前模型中的范畴理想和基数不变量取值，特别是 Miller 的小 𝔟、𝔯、𝔲 与
Laver 的大 𝔟、𝔯、𝔲。

### Equalities from the bounds on 𝔤 / 用上下界计算群稠密数

`GroupwiseValues` applies 𝔥 ≤ 𝔤 ≤ 𝔡 to the previous extensions.
The full Mathias iteration gives 𝔭 = ℵ₁ < 𝔥 = 𝔤 = 𝔠 = ℵ₂.
Sacks and Silver each give 𝔥 = 𝔤 = 𝔡 = ℵ₁ < 𝔠 = ℵ₂.
The three forcing statements and their concrete models use their
respective existing histories.

沿用三条已有的长迭代。Mathias 模型中由大 𝔥 推出 𝔤 = ℵ₂。
Sacks 和 Silver 模型中由小 𝔡 推出 𝔤 = ℵ₁，连续统仍为 ℵ₂。

### Silver and reaping / Silver 与不可分裂数

`derives_buildSilverReaping` and `silver_reaping_concrete` retain
`perfectGroupwiseTheory` and add `silverGap` in the same extension.
Over CH the ω₂-stage countable-support Silver iteration gives
𝔡 = ℵ₁ < 𝔯 = 𝔲 = 𝔦 = 𝔠 = ℵ₂. The splitting real uses prefix parity,
so a condition fixing the raw generic on an infinite set causes no obstruction.

CH 下的 ω₂ 步可数支撑 Silver 迭代在同一终模型中保留前述取值，并得到
𝔡 = ℵ₁ < 𝔯 = 𝔲 = 𝔦 = 𝔠 = ℵ₂。分裂实数取自前缀的奇偶性，
允许条件在某个无限集上直接固定原泛型实数的全部位。

### P-points in the Sacks model / Sacks 模型中的 P 点

`derives_buildSacksReaping` and `sacks_reaping_concrete` add `smallPoint`
to the common calculations. The P-point base constructed under CH still
decides every new real and has pseudointersections for new countable
subfamilies. This gives 𝔯 = 𝔲 = ℵ₁ < 𝔠 = ℵ₂ in the Sacks model.

CH 下构造的旧 P 点基在扩张中仍决定所有新实数，也为新的可数子族提供伪交。
由此在同一个 Sacks 终模型中得到 𝔯 = 𝔲 = ℵ₁ < 𝔠 = ℵ₂。

### Tight MAD families in the two perfect-tree models / 两种完美树模型中的 tight MAD 族

`ConcretePerfectTight` adds the sentence `smallTight` to each previous theory, using the same countable support iteration of length ω₂ over CH. The upper bound uses the checked tight family. The lower bound quantifies over every MAD family in the extension.

`ConcretePerfectTight` 在原来两套理论上分别加入 `smallTight`。每套理论的所有取值都在同一个 CH 地模型上的 ω₂ 长可数支撑迭代扩张中成立。上界来自保留下来的 tight 族，下界对扩张中所有 MAD 族成立。

| Iteration / 迭代 | Joint values / 联合取值 | ZFC construction / 对象构造 | Consistency / 一致性 |
| --- | --- | --- | --- |
| Sacks | 𝔞 = 𝔯 = 𝔲 = ℵ₁ < 𝔠 = ℵ₂ | `derives_buildSacksTight` | `sacks_tight_concrete` |
| Silver | 𝔞 = ℵ₁ < 𝔯 = 𝔲 = 𝔦 = 𝔠 = ℵ₂ | `derives_buildSilverTight` | `silver_tight_concrete` |

### Classical Cichoń diagram in object ZFC / 对象 ZFC 中的经典 Cichoń 图

`derives_cichonDiagram : Derives ZFC cichonDiagram` exhibits both ideal spectra,
𝔟, 𝔡 and 𝔠 at the same internal ω. The null ideal uses fair-coin measure on
𝒫(ω), the meager ideal uses Baire space. Write A, V, U, L for add, cov, non,
cof respectively, with a subscript for the ideal.

* ℵ₁ ≤ A𝒩 ≤ Aℳ = min(𝔟,Vℳ), Lℳ = max(𝔡,Uℳ) ≤ L𝒩 ≤ 𝔠.
* A𝒩 ≤ V𝒩 ≤ Uℳ, Vℳ ≤ U𝒩 ≤ L𝒩, A𝒩 ≤ U𝒩 and V𝒩 ≤ L𝒩.
* 𝔟 ≤ Uℳ, Vℳ ≤ 𝔡 and 𝔟 ≤ 𝔡.

`derives_nullLocalization` identifies add(𝒩) and cof(𝒩) with the localization
bounding and dominating numbers at **every** width tending to infinity.
`Iteration.null_reductions` constructs both morphisms, composing the uniform
schedule in `CantorReduction` with the existing change of width. See the
[internal proofs](../Forcing/CountableSupport/README.md) and Cardona–Mejía,
[Localization and anti-localization cardinals](https://arxiv.org/abs/2305.03248), §4.

`derives_cichonDiagram` 在同一个内部 ω 上同时给出两个理想的四个不变量、
𝔟、𝔡、𝔠、上列不等式和最小值、最大值两个等式。零测集取 𝒫(ω) 上的公平硬币测度，
第一纲集取 Baire 空间。A、V、U、L 依次代表可加数、覆盖数、一致数与共尾数。
`derives_nullLocalization` 对每个趋于无穷的宽度识别 add(𝒩) 和 cof(𝒩)。
`Iteration.null_reductions` 用已有的变宽度归约与 `CantorReduction` 的统一宽度复合，
两个方向的映射都属于当前模型。

### Constant Cichoń spectra / 十个不变量取共同值的模型

`Iteration.constant_diagram` takes one growing width at which both localization
numbers are m. It proves simultaneous value m for all ten characteristics,
without requiring CH. The forcing applications use length ω₂ over CH and
keep the preceding theory in the same final structure.

| Iteration / 迭代 | Support / 支撑 | Ten values / 十个取值 | 𝔠 | Forcing theorem / 力迫定理 | Consistency / 一致性 |
| --- | --- | --- | --- | --- | --- |
| Sacks | countable / 可数 | ℵ₁ | ℵ₂ | `derives_buildSacksDiagram` | `sacks_diagram_concrete` |
| Silver | countable / 可数 | ℵ₁ | ℵ₂ | `derives_buildSilverDiagram` | `silver_diagram_concrete` |
| Localization | finite / 有限 | ℵ₂ | ℵ₂ | `derives_buildLocalizationDiagram` | `localization_diagram_concrete` |

十个不变量包括 𝔟、𝔡 和两个理想各自的 add、cov、non、cof。
`Iteration.constant_diagram` 在任一趋于无穷的宽度下由两个局部化数相等推出十者同值。
表内三个模型在 CH 地模型上迭代到 ω₂，同时保留此前的取值。
前两行的 𝔯 仍然不同，Sacks 中为 ℵ₁，Silver 中为 ℵ₂。

### Null covers and splitting / 零测覆盖与分裂

`derives_idealSplitting` proves both bounds in object ZFC, with all minima in the same structure.

* 𝔰 ≤ 𝔰ω ≤ min(non(𝒩), non(ℳ))
* max(cov(𝒩), cov(ℳ)) ≤ 𝔯

The two ω₂-length countable-support iterations over CH have a cover of size ℵ₁ by closed null sets. Each extension retains its previous groupwise, splitting and MAD results. These are simultaneous values.

两个在 CH 地模型上长度为 ω₂ 的可数支撑迭代，都有大小为 ℵ₁ 的闭零测覆盖，并保留原有的群稠密性、分裂及 MAD 结论。下表每行的数值在同一个终模型中成立。

| Theory / 理论 | add(𝒩), cov(𝒩), add(ℳ), cov(ℳ) | non(𝒩) | non(ℳ), cof(ℳ), cof(𝒩), 𝔟, 𝔡, 𝔠 |
| --- | --- | --- | --- |
| `mathiasDiagramTheory` | ℵ₁ | ℵ₂ | ℵ₂ |
| `laverNullTheory` | ℵ₁ | — | ℵ₂ |

`highUniformity` uses 𝔰ω = ℵ₂ in the Mathias model. The dash means that `dominatingNine` quantifies over the value of non(𝒩) without specifying it. Corresponding consistency proofs are `mathias_diagram_concrete` and `laver_null_concrete`.

Mathias 行的 `highUniformity` 使用 𝔰ω = ℵ₂。横线表示 `dominatingNine` 只量化 non(𝒩) 的值。两行的一致性证明分别为 `mathias_diagram_concrete` 与 `laver_null_concrete`。

### Mixed finite support diagrams / 有限支撑迭代的混合取值

Over CH, iterate the indicated poset for ω₂ steps with finite support.
Each row below describes one extension with 𝔠 = ℵ₂. The order in each
ideal column is add, cov, non, cof. The digits 1 and 2 denote ℵ₁ and ℵ₂.

| Iteration / 迭代 | 𝒩 | ℳ | 𝔟, 𝔡 | Construction / 对象推导 | Consistency / 一致性 |
| --- | --- | --- | --- | --- | --- |
| Hechler | 1, 1, 2, 2 | 2, 2, 2, 2 | 2, 2 | `derives_buildHechlerDiagram` | `hechler_diagram_concrete` |
| Eventually different | 1, 1, 2, 2 | 1, 2, 2, 2 | 1, 2 | `derives_buildEDDiagram` | `ed_diagram_concrete` |
| Anti-localization | 1, 1, 2, 2 | 1, 2, 2, 2 | 1, 2 | `derives_buildAntiDiagram` | `anti_diagram_concrete` |

`Iteration.stem_chart` combines the null cover by ground codes with
cov(ℳ) ≤ non(𝒩) and 𝔡 ≤ cof(𝒩). In each model every growing width has
localization bounding number ℵ₁. The joint theories retain the earlier
width and family results, including the small tight MAD in the last two rows.

表中各行均在满足 CH 的地模型上作 ω₂ 步有限支撑迭代，𝔠 = ℵ₂。
两个理想的数值依次是 add、cov、non、cof，数字 1 和 2 代表 ℵ₁ 和 ℵ₂。
`Iteration.stem_chart` 把地模型编码的零测覆盖同 cov(ℳ) ≤ non(𝒩)
及 𝔡 ≤ cof(𝒩) 合用。每行的任意趋于无穷的宽度都有局部化无界数 ℵ₁。
联合理论保留原有的宽度与族结论，包括后两行大小为 ℵ₁ 的 tight MAD。

### Miller and Laver diagrams / Miller 与 Laver 的十项取值

Both histories use the countable support iteration of length ω₂
over CH. Each row of the table asserts simultaneous values in one
extension. Here 1 and 2 denote ℵ₁ and ℵ₂. 两种历史均从 CH 出发，
作长度 ω₂ 的可数支撑迭代。每行的取值在同一扩张中同时成立。
1 和 2 分别表示 ℵ₁ 和 ℵ₂。

| Theory | add 𝒩 | cov 𝒩 | non 𝒩 | cof 𝒩 | add ℳ | cov ℳ | non ℳ | cof ℳ | 𝔟 | 𝔡 | 𝔠 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `millerDiagramTheory` | 1 | 1 | 1 | 2 | 1 | 1 | 1 | 2 | 1 | 2 | 2 |
| `laverDiagramTheory` | 1 | 1 | 1 | 2 | 1 | 1 | 2 | 2 | 2 | 2 | 2 |

`RandomIteration.keepsPositive` treats every ground set of positive
outer measure. Its Miller and Laver proofs work for arbitrary
internal lengths without CH. Now CH gives the old Cantor space
size ℵ₁, and properness preserves the first Hartogs number. This
computes non(𝒩) for both rows. For Miller use add(𝒩) ≤ cov(𝒩) ≤ 𝔯
and the old localization and category results. Laver retains the
compact null cover from the Laver property. See `TreeNullValues`
and `ConcreteTreeDiagrams`. The object ZFC constructions are
`derives_buildMillerDiagram` and `derives_buildLaverDiagram`.
The model and consistency endpoints use the same long ground
construction as the earlier groupwise results.

`RandomIteration.keepsPositive` 对任意旧正外测度集量化。
两条保持证明允许任意内部长度，无需 CH。取值时用 CH 给出旧 Cantor
空间的大小，用 proper 性保持第一 Hartogs 数，得到两行的 non(𝒩)。
Miller 通过 add(𝒩) ≤ cov(𝒩) ≤ 𝔯 和已有局部化、范畴结果得到余项。
Laver 保留由 Laver 性质得到的紧零测覆盖。对象 ZFC 的构造入口是
`derives_buildMillerDiagram` 和 `derives_buildLaverDiagram`。
两条一致性证明分别为 `miller_diagram_concrete` 和
`laver_diagram_concrete`，沿用各自已有的群稠密数模型构造。

### Cohen matrix / Cohen 矩阵

`CohenChart` and `ConcreteCohenDiagram` apply the category characterization
by eventual difference to a single coordinate sequence.
`derives_cohenConsequences` needs the matching witness at the continuum and
works without CH. Under CH the same continuum calculation is
specialized to ω₂ in `Matrix.terminal`.
`derives_buildCohenDiagram` produces the row and forces both the earlier
`cohenValues` sentence and the enlarged `cohenDiagram`.
`cohen_diagram_model` realizes them together and
`cohen_diagram_concrete` proves consistency of `cohenDiagramTheory`.

| ℵ₁ | ℵ₂ = 𝔠 |
| --- | --- |
| add(𝒩), cov(𝒩), add(ℳ), non(ℳ), 𝔟 | non(𝒩), cof(𝒩), cov(ℳ), cof(ℳ), 𝔡 |
| 𝔭, 𝔥, 𝔰, 𝔰ω | 𝔯, 𝔲, 𝔦 |

Both eventual difference and anti-localization at every width with
infinite positive support have bounding number ℵ₁ and dominating number ℵ₂.
For localization the bounding statement holds at all divergent widths.
Its dominating number exists exactly at eventually positive widths and
then equals ℵ₂.

`CohenChart` 与 `ConcreteCohenDiagram` 用同一坐标序列和最终不同关系的纲刻画，
推出表中的联合取值。`derives_cohenConsequences` 只要求连续统长度的匹配见证。
具体模型从 CH 地模型取长 ω₂ 的 Cohen 矩阵，`derives_buildCohenDiagram`
证明终行同时强迫原闭句 `cohenValues` 和扩充闭句 `cohenDiagram`，
`cohen_diagram_model` 用同一个扩张实现两句，`cohen_diagram_concrete`
给出语法一致性。最终不同和正支撑无限的反局部化两侧分别为 ℵ₁、ℵ₂。
局部化在趋于无穷的宽度上无界数为 ℵ₁，支配数恰在宽度最终为正时存在且为 ℵ₂。
