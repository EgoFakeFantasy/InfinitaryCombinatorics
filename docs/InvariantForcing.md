# Cardinal invariants and preservation · 基数不变量与保持

[Native theorem guide / 主库导航](Invariants.md) · [Cichoń](SquareCichon.md) · [Filters / 滤子](Filters.md) · [MAD](MAD.md)

## Proof inventory · 证明索引

The base library uses Mathlib cardinals and predicates in one universe. These theorems are Lean mathematics. Object-theory proofs and statements about specific extensions are listed separately below.
主库在同一层使用 Mathlib 基数与关系谓词。下表是浅嵌入数学结论。对象理论与特定扩张的结论另列。

| Source · 源码 | Checked interface · 定理及范围 |
| --- | --- |
| [Classical](../InfinitaryCombinatorics/Invariants/Classical.lean), [MAD](../InfinitaryCombinatorics/Invariants/MAD.lean) | `minimumSize_attained` requires a witness. ℵ₁ ≤ 𝔟 ≤ 𝔡 ≤ 𝔠 and 𝔟 ≤ 𝔞 ≤ 𝔠. 极小值取到需要存在性，𝔞 限无限族。 |
| [Tower](../InfinitaryCombinatorics/Invariants/Tower.lean), [Groupwise](../InfinitaryCombinatorics/Invariants/Groupwise.lean) | `pseudo_bounds`, `tower_bounds`, `groupwise_bounds`, `distributivity_le_bounding`, `distributivity_le_splitting` give ℵ₁ ≤ 𝔭 ≤ 𝔱 ≤ 𝔥 ≤ min(𝔟,𝔰,𝔤) and 𝔤 ≤ 𝔡. No use of 𝔭 = 𝔱. 仅使用单向比较。 |
| [Cofinality](../InfinitaryCombinatorics/Invariants/Cofinality.lean), [Generalized](../InfinitaryCombinatorics/Invariants/Generalized.lean) | 𝔟, 𝔱, 𝔥 regular. 𝔟 ≤ cf(𝔡). For infinite regular κ, κ < 𝔟κ ≤ cf(𝔡κ), 𝔟κ regular, 𝔟κ ≤ 𝔯κ and 𝔰κ ≤ 𝔡κ. 广义版本使用初始序数上的共尾子集。 |
| [Independence](../InfinitaryCombinatorics/Invariants/Independence.lean), [UltrafilterNumber](../InfinitaryCombinatorics/Filters/UltrafilterNumber.lean) | `cells_unreaped`, `UltrafilterBase.unreaped` yield 𝔯 ≤ 𝔦 ≤ 𝔠 and 𝔯 ≤ 𝔲 ≤ 𝔠. 前者取有限布尔组合，后者取自由超滤基。 |
| [SplitSystem](../InfinitaryCombinatorics/Invariants/SplitSystem.lean), [Splitting](../InfinitaryCombinatorics/Invariants/Splitting.lean) | `bounding_splitReal` = 𝔯, `dominating_splitReal` = 𝔰. Challenges are infinite subsets. 𝔰 ≤ 𝔰ω ≤ 𝔠，同时分裂的挑战是整列无限集。 |
| [IdealSystems](../InfinitaryCombinatorics/Invariants/IdealSystems.lean), [Ideal](../InfinitaryCombinatorics/Invariants/Ideal.lean) | Membership gives non/cov, inclusion gives add/cof. `completeBelow_iff_add` characterizes completeness. 非平凡性与单点小性见各定理的 `Admissible` 要求。 |
| [Cichon.diagram](../InfinitaryCombinatorics/Invariants/Cichon.lean) | All generating inequalities and the two category identities, via category patterns, the specified Bernoulli law, localization and packing. 原生二进制空间上已证全部生成边及两条等式。没有将零测理想自动替换为实直线版本。 |
| [Slaloms](../InfinitaryCombinatorics/Invariants/Slaloms.lean), [Permutations](../InfinitaryCombinatorics/Invariants/Permutations.lean) | `width_le`, `anti_duality`, `ed_equivalence`, `localization_le_null` (some width), `ed_bounds`, `permutation_bounds`. Both ED and permutation minima are in [𝔟,𝔠]. 极大最终不同族的极小大小与 ED 关系的支配数分开。 |
| [FI MAD](../Papers/Formalizations/FIMAD/DowCardinal.lean), [SeparationBounding](../Papers/Formalizations/FIMAD/SeparationBounding.lean) | 𝔡𝔭 ≤ 𝔞𝔭 ≤ 𝔟. `no_fi_mad_of_s_lt_dp` assumes 𝔰 < 𝔡𝔭. 论文应用层保留假设，主库不反向导入。 |

## Relational and Boolean interfaces · 关系系统与布尔值接口

`GT R S` takes challenges forward and responses backward. Pulling goodness back additionally requires a comparison of the Boolean values of the relevant names. A GT pair on ground objects by itself does not supply that comparison.
GT 把挑战向前送，应答向后送。沿 GT 拉回 goodness 时还要验证名称的布尔值相容性。

```text
Relational ── Strong ── SplitSystem ──────────────────────┐
                │                                        │
                └── Goodness ── Names ──┬── Splitting ◀──┘
                                        └── TailRelations ◀── Slaloms, Cofinality
```

* [Strong](../InfinitaryCombinatorics/Invariants/Strong.lean) counts **indices** captured by one response. `strong_iff_gt` identifies this with the small-set membership test. `Strong.bounds` proves b(R) ≤ θ and |I| ≤ d(R) for regular θ, θ ≤ |I| and a witnessed dominating minimum. 重复值按指标计数，因而 GT 映射无需单射。
* [Goodness](../InfinitaryCombinatorics/Forcing/Goodness.lean) interprets `v x` as the Boolean value of a ground challenge being answered by a name. `GoodAt.strong` uses θ ≤ cf(κ), even at singular κ. `Good.noCover` rules out every list of fewer than |I| names for regular κ and θ ≤ κ. `Good.compose` combines small witnesses at a two-stage interface. It requires a supplied intermediate witness. 该引理只合成见证，迭代中的名称分解另需证明。
* [Names](../InfinitaryCombinatorics/Forcing/Names.lean) uses partitions of unity for each coordinate. `DenseBasis.good_rows` applies when the nonzero dense basis has size < θ. Each clause is a conjunction of one-coordinate tests. A single possible value at each coordinate suffices for a ground response. 不要求这些可能值由同一条件同时决定。此处处理逐坐标检验的可数析取。
* [TailRelations](../InfinitaryCombinatorics/Forcing/TailRelations.lean) specializes to ≤*, ED, localization and eventual avoidance. `preserves_unbounded` requires density < 𝔟. 宽度逐坐标受限，不另假定宽度非零。
* [Splitting](../InfinitaryCombinatorics/Forcing/Splitting.lean) proves `omegaSplitting_iff_escapes` and `preserves_omegaSplitting`. A countable dense basis suffices. For every countable list of names forced infinite, one ground splitter works for the entire list. 同一个旧集合同时分裂所有名称。不从普通分裂族推出此结论。

[Cardona & Mejía, §4](https://arxiv.org/abs/1703.08634) motivates the indexed family bounds and the nonempty witness convention for goodness. 这里明确区分单个名称的见证与整个名称类的全称结论。

## Prediction and evasion · 预测与逃逸

[Predicts](../InfinitaryCombinatorics/Invariants/Prediction.lean) uses the convention in [Definitions 2.1–2.2](https://arxiv.org/pdf/1706.07987#page=4). A predictor has an infinite domain D ⊆ ℕ. Its answer at n uses only the prefix of length n. We require correctness at all but finitely many positions in D. The prediction number here is the dominating number, dual to the evasion number.
预测器只在无限集 D 上接受检验，第 n 次作答只看长度 n 的前缀。要求在 D 上除有限多个位置外全部正确。逃逸数与预测数分别是该系统的无界数与支配数。

* [Packing](../InfinitaryCombinatorics/Invariants/PredictionPacking.lean) reduces prediction to localization at **any** width by avoiding pairwise first differences. Composing with the established localization comparison gives a reduction to inclusion on the null ideal.
  有限个候选前缀的两两首次分歧位置只有有限多个。避开这些位置得到预测表，进而把预测归约到任意宽度的局部化，再复合到零测理想的包含关系。
* The binary code gives meagre prediction fibers. [The null code](../InfinitaryCombinatorics/Invariants/PredictionNull.lean) uses the fair row of the repository law. A correct answer determines (n+1)² bits from at most n² previous bits.
  二进制编码给出第一纲的预测原像。零测编码取现有概率律的公平行，每次成功预测都用至多 n² 个旧比特确定 (n+1)² 个比特。
* [Bounds](../InfinitaryCombinatorics/Invariants/PredictionBounds.lean) give add(𝒩) ≤ 𝔢 ≤ min(non(ℳ), non(𝒩)) and max(cov(ℳ), cov(𝒩)) ≤ 𝔳 ≤ cof(𝒩). Every countable family of reals has a common predictor and every countable family of predictors has a common evader.
  两组不等式同时给出可数实数族的共同预测器和逃逸可数多个预测器的单个实数。

[Predictor names](../InfinitaryCombinatorics/Forcing/PredictorNames.lean) have a Boolean subset name forced infinite and a partition of unity for every table entry. The comparison agrees with the native relation on check names. [The earliest matching row](../InfinitaryCombinatorics/Forcing/PredictorTable.lean) predicts a [countable family](../InfinitaryCombinatorics/Forcing/PredictorCountable.lean) in any complete Boolean algebra.
预测位置集本身也是名称，要求强制为无限集。每个表项都是单位分割。对基模型名称，比较结果与原生关系一致。取最早匹配前缀的行可以在任意完备布尔代数中同时预测可数族。

[Cohen.prediction_values](../InfinitaryCombinatorics/Forcing/CohenPrediction.lean) gives 𝔢 = ℵ₁ and 𝔳 = κ for κ ≥ ℵ₁ with κ^ℵ₀ = κ. Off countably many rows, decide an active position and the earlier digits while leaving the next digit free. One fresh row defeats any fewer than κ predictor names, including at singular κ. The upper bound on 𝔳 counts names for reals.
在 κ ≥ ℵ₁ 且 κ^ℵ₀ = κ 的 Cohen 乘积中，逃逸数为 ℵ₁，预测数为 κ。固定预测器后，在可数支撑外决定一个有效预测位置及其前缀，保留下一个数字的自由度。少于 κ 个预测器名称可由一行同时逃逸，预测数的上界由实数名称计数给出。

[Random.Product.prediction_values](../InfinitaryCombinatorics/Forcing/RandomPrediction.lean) gives the same two values under the same cardinal arithmetic. [Read the whole predictor](../InfinitaryCombinatorics/Forcing/RandomTable.lean) on countably many coordinates. At almost every reading the active domain is infinite and each table entry has at most one answer. A missing answer can be filled for the null-section bound. The [measurable prediction test](../InfinitaryCombinatorics/Forcing/RandomPredictionEvent.lean) then has null sections on fresh coordinates. Both models use [one cardinal calculation](../InfinitaryCombinatorics/Forcing/PredictorValues.lean).
在相同基数算术下，随机乘积也给出 𝔢 = ℵ₁、𝔳 = κ。对可数支撑上的预测器读取，几乎处处有效位置无限、每个表项至多一个答案。零测截面估计允许任意补全空缺。独立坐标的逃逸由 Fubini 定理得到。两个模型共用同一个基数计算。

[Random.Product.prediction_separation](../InfinitaryCombinatorics/Forcing/RandomPredictionValues.lean) takes κ = 2 to the power of the ground continuum. It gives 𝔡 < 𝔳 = 𝔠 in Boolean semantics while preserving both ground bounding characteristics. No ground CH is needed.
取 κ 为 2 的基模型连续统次幂，保留原有的 𝔟、𝔡，同时得到布尔值语义下的 𝔡 < 𝔳 = 𝔠。无须预设 CH。

## Master conditions · 主条件

[ProperOnClub](../InfinitaryCombinatorics/Forcing/Master.lean) uses a club of pairs (M,E) of countable sets of conditions and subsets of the forcing. It is cofinal under simultaneous inclusion and closed under increasing countable unions. For every p in M one q ≤ p must make D ∩ M predense below q for every dense D in E. Compare the dense-set criterion in [Switzer, p. 35](https://coreyswitzer.wordpress.com/wp-content/uploads/2021/12/complete-lecture-notes.pdf#page=35). This native formulation does not invoke an internal satisfaction relation for H(χ).
这里的 club 由可数的条件集 M 与可数的子集族 E 组成，按逐坐标包含共尾且对递增可数并封闭。每个 p ∈ M 都有一个加强 q，同时使 E 中每个稠密集 D 的 D ∩ M 在 q 下预稠密。这个原生版本只使用两类对象的迹，尚未连接对象模型中的 H(χ) 满足关系。

* For ccc, close each trace under the members of a predense antichain in each dense set. For countably closed orders apply the meeting criterion to a descending sequence. [Sacks forcing](../InfinitaryCombinatorics/Forcing/SacksMaster.lean) uses the same criterion with the two children of each condition. The fusion limit itself need not belong to M.
  ccc 的情形把各稠密集内一条预稠密反链的全部成员加入闭包。可数闭的情形通过递降列满足要求。Sacks 力迫还要对二叉分裂封闭，融合极限本身无需属于 M。
* [MasterReading](../InfinitaryCombinatorics/Forcing/MasterReading.lean) puts the deciding dense sets for countably many digits into a common trace. The resulting local countable cover rules out countable collapses and countable cofinal sequences into orders of uncountable cofinality. This applies to any ground alphabet.
  将可数多个坐标的判定稠密集纳入同一对迹，得到局部可数覆盖，从而排除把不可数集合坍缩到可数以及给不可数共尾性的序添加可数共尾列。字母表的大小不限。

## Stationarity and properness · 驻集保持与 proper 性

[properOnClub_iff_stationary](../InfinitaryCombinatorics/Forcing/StationaryMaster.lean) identifies the master-condition formulation with preservation for every ground set X. The reverse direction needs only X = P ⊕ Set P. Compare [Kellner and Shelah, item (6) on PDF page 14](https://dmg.tuwien.ac.at/kellner/publications/MR2155272.pdf#page=14). The native convention uses at most countable subsets, with the empty finite parameter included in closure tests.
主条件刻画等价于对任意基集 X 保持可数子集上的驻集。反向只需在条件和条件子集的不交并上检验。本库采用至多可数的约定，闭包检验包含空的有限参数。

1. [Countable clubs](../InfinitaryCombinatorics/Forcing/TraceClub.lean) are cofinal under inclusion and closed under increasing countable unions. Meeting all such clubs is equivalent to meeting the closure test for every function from finite subsets to countable sets.
   首先证明两种驻集定义等价。club 按包含共尾且对递增可数并封闭，另一刻画用有限子集到可数集的函数检验闭包。
2. [Monotone hulls](../InfinitaryCombinatorics/Forcing/TraceHull.lean) make all decisions on smaller finite inputs available at larger ones. [Forward preservation](../InfinitaryCombinatorics/Forcing/StationaryNames.lean) uses a single ground stationary member A and a single stronger condition, simultaneously for every finite subset of A and every output index. The corresponding Boolean join is top.
   正向证明按有限参数递归构造单调的迹，选定一个基模型驻集成员 A 后取并。一个主条件同时处理 A 的所有有限子集及全部输出坐标，相应的布尔上确界为顶。
3. A Boolean name selects conditions from all dense sets. For each p the traces without a master below p form a nonstationary set. A diagonal club combines their closure rules for all p in the trace.
   逆向证明用一个名称从每个稠密集选择条件。对每个 p，在 p 下找不到主条件的迹构成非驻集。利用对角 club 同时处理迹内全部 p。

These statements concern ground stationary sets and arbitrary partition names for closure functions. No claim that a ground club remains closed under new sequences is needed.
这里对基模型驻集和任意闭包函数分割名称量化，未假定旧 club 对新序列仍然封闭。

## Properness and projections · proper 性与投影

* [Descent](../InfinitaryCombinatorics/Forcing/ProperProjection.lean) works along every injective complete lattice homomorphism of the two Boolean completions. Push a partition name upward and reflect the value of the stationary closure test.
  两个布尔完备化之间有单射完备格同态时，proper 性可以向下传递。证明把分割名称送到上层，再反映驻集闭包检验的布尔值。
* [Countable reading](../InfinitaryCombinatorics/Forcing/RelativeCover.lean) suffices for the upward direction. For arbitrary indices and nonempty ground alphabets, each digit is covered by countably many names over the base. These readings compose by pairing indices. To preserve stationarity, put all candidate outputs in a single closure-function name over the base.
  向上传递使用相对可数读取。对任意指标集和非空基模型字母表，每位由可数多个下层名称覆盖。这些名称可依赖中间泛型。两次读取用配对函数复合，驻集保持则将所有候选输出放入同一个下层闭包函数名称。
* [SigmaLinkedOver](../InfinitaryCombinatorics/Forcing/RelativeLinked.lean) asks for a countable cover on each piece of which compatibility of projections implies compatibility upstairs. On each piece the projected conditions deciding distinct digits are incompatible. Their Boolean joins extend to a partition. In particular, for nonempty σ-linked Q, P × Q is proper exactly when P is proper in this formulation. The example combines Sacks and Hechler forcing.
  若上层偏序有可数覆盖，且在每块内投影相容蕴含原条件相容，则每块内判定不同值的条件投影互不相容。按值取布尔上确界后可补成分割。因此对任意非空 σ-linked 的 Q，P × Q 的 proper 性等价于 P 的 proper 性。例子取 Sacks 和 Hechler 的直积。

## Sacks forcing · Sacks 力迫

Conditions are nonempty perfect subsets of Cantor space ordered by inclusion. [Even digits](../InfinitaryCombinatorics/Forcing/SacksAntichain.lean) give an antichain of size 𝔠. [Clopen restriction](../InfinitaryCombinatorics/Forcing/SacksReal.lean) reads a branch distinct from every checked real.
条件取 Cantor 空间的非空完美子集，按包含排序。固定偶数位得到大小为 𝔠 的反链。通过开闭集限制读取新分支。

[Fusion](../InfinitaryCombinatorics/Forcing/SacksFusion.lean) allows arbitrary strengthening before splitting. Countable closed covers give Boolean joins by Cantor–Bendixson. [Finite reading](../InfinitaryCombinatorics/Forcing/SacksReading.lean) applies to ground alphabets of arbitrary size at each coordinate and all positive widths tending to infinity. It yields the Sacks and Laver properties and ω^ω-bounding.
融合允许先加强再分裂，利用 Cantor–Bendixson 定理将可数闭覆盖转为布尔上确界。逐坐标有限读取允许任意大小的基模型字母表，宽度处处为正且趋于无穷即可。由此得到 Sacks 性质、Laver 性质和有界性。

* [Countable covers](../InfinitaryCombinatorics/Forcing/SacksCover.lean) exclude new countable enumerations and cofinal sequences for uncountable size and uncountable cofinality respectively, without CH. 局部可数覆盖无须 CH，特别给出 ω₁ 保持。
* Under ground CH the [chain bound](../InfinitaryCombinatorics/Forcing/SacksPreservation.lean) handles the larger index sets as well. No uncountable cardinal or uncountable cofinality drops. 基模型满足 CH 时，结合链条件可排除所有不可数基数和不可数共尾性的下降。
* [Local codes](../InfinitaryCombinatorics/Forcing/SacksCodes.lean) use a sequence of finite tables of deciding conditions. A family of at most ground 𝔠 names covers every real with Boolean value one. Equality with the selected representative can depend on the stronger condition. [Under CH](../InfinitaryCombinatorics/Forcing/SacksValues.lean), checked reals and noncollapse supply the lower continuum bound, and bounding plus countable diagonalization give 𝔟 = 𝔡 = 𝔠 = ℵ₁.
  用逐位有限判定表编码，只需基模型连续统多个名称就能局部覆盖全部实数。所选代表可以依赖加强条件。CH 下由旧实数和不坍缩得到连续统下界，再用有界性和可数对角化计算布尔值语义中的 𝔟、𝔡。

## Extension and consistency index · 扩张与一致性索引

The [Suslin project](../Principles/Suslin/README.md) pins YesMetaZFC ba5910c9 under Lean 4.37.1. The main Mathlib library, FI MAD, Jensen and CountableSupport use the same pin. Links in this table point to the precise implementations. The upstream results are dependencies available at their own pin.
Suslin 子项目和主库使用不同工具链。下表按版本区分上游证书、已接入的推导和待计算的扩张不变量。

| Result or API · 结果或接口 | Assumptions and conclusion · 前提与结论 |
| --- | --- |
| [ZFC preservation](https://github.com/lanxinge/YesMetaZFC/blob/ba5910c9cce6777ccaae59380297be259013e136/YesMetaZFC/Model/Forcing/Extension/Choice.lean), [ccc](https://github.com/lanxinge/YesMetaZFC/blob/ba5910c9cce6777ccaae59380297be259013e136/YesMetaZFC/Model/Forcing/CCC/Bounds.lean) | `preserves_zfc_l` for internal generics. `ccc_set_cover_l`, `ccc_injection_bound_l`, `ccc_infinite_cardinal_l` for coverage and preservation. 使用内部名称、check 嵌入与泛型扩张。 |
| [Finite support](https://github.com/lanxinge/YesMetaZFC/blob/ba5910c9cce6777ccaae59380297be259013e136/YesMetaZFC/Model/Forcing/Iteration/FiniteSupport/RecursionCCC.lean) | `row_iteration_ccc_l` takes the finite support row rule, the ccc rule and the actual iteration. 推出各阶段 ccc，未据此推断 goodness。 |
| [Countable support](https://github.com/lanxinge/YesMetaZFC/blob/ba5910c9cce6777ccaae59380297be259013e136/YesMetaZFC/Model/Forcing/Iteration/Proper/Extension.lean) | `row_iteration_preserves_l` assumes the countable support rule, proper rule and iteration. Preserves ZFC, ω₁, covers new countable subsets of ground sets and reflects cofinality ω. 不由 proper 推出实数有界性。 |
| [Cohen](https://github.com/lanxinge/YesMetaZFC/blob/ba5910c9cce6777ccaae59380297be259013e136/YesMetaZFC/Model/Forcing/Applications/Cohen/Add.lean) | `cohen_extension_l` over a countable ZFC model. The extension preserves infinite cardinals and contains an injection from the old index set into new reals. 这里只能读取连续统下界。 |
| [Martin extension](../Principles/Suslin/Extension.lean), [independence](../Principles/Suslin/Independence.lean) | Countable ZF ground → L with GCH → preparation forcing for MA₁. The two models settle SH. 尚未在此接口计算基数不变量的值。 |
| [FI MAD](../Papers/Formalizations/FIMAD/ModelInterface.lean) | `positive_consistent_of_model` and `negative_consistent_of_model` consume a model with the relevant internal assertion. 两个条件定理都要求模型见证，不能登记为分离模型。 |

No exact invariant separation is inferred here from an isolated generic real, the diagram, or a relative consistency implication with an unconstructed model.
分离模型须在同一扩张中给出所需的基数保持、上下界和连续统计算。上述清单未把条件性接口计为已完成模型。

## From conditions to names · 从条件到名称

* [Chain conditions](../InfinitaryCombinatorics/Forcing/ChainCondition.lean) and [completion](../InfinitaryCombinatorics/Forcing/Completion.lean). Stronger conditions are smaller. σ-centered ⇒ σ-linked ⇒ Knaster ⇒ ccc. Regular lower sets form a complete Boolean algebra in the same universe. The dense cone map reflects compatibility even for a nonseparative preorder. 无须假设条件偏序可分离，布尔完备化可能识别等价条件。
* [Preservation](../InfinitaryCombinatorics/Forcing/Preservation.lean). At a regular chain threshold κ, `ChainCondition.noCollapse` rules out a surjection name from a smaller ground index onto any ground set of size μ ≥ κ. `notCofinal` excludes shorter cofinal names when the ground cofinality is ≥ κ. 对 μ > κ 使用一致的坐标上界，允许 μ 奇异。共尾性结论以原共尾数为参数。
* [Reading](../InfinitaryCombinatorics/Forcing/Reading.lean) and [Cohen names](../InfinitaryCombinatorics/Forcing/CohenNames.lean). A maximal antichain below a Boolean value gives countable reading under ccc. For [finite partial functions](../InfinitaryCombinatorics/Forcing/Cohen.lean) into ℕ the Δ-system argument proves Knaster. Every countable list of events has common countable support. `Supported.fresh` refines a compatible condition to force the event and a prescribed digit outside both supports. 可数支撑来自逐项读取的反链。新坐标还必须避开当前条件的有限定义域。

## Cohen values · Cohen 布尔值计算

[Ground checks](../InfinitaryCombinatorics/Forcing/GroundValues.lean) identify the tests on check names with `EventuallyLE` and `R0.Splits`. The Boolean value of a ground challenge against a new bound agrees with `rowsValue eventualTest`. [BoundingValue and DominatingValue](../InfinitaryCombinatorics/Forcing/BaireNames.lean) quantify over arbitrary total names. An upper witness lists at most κ names. For every smaller indexed family the lower bound supplies one counterexample name on the entire algebra.
基数取值使用任意全名称。上界为至多 κ 个名称组成的见证族，下界对每个较小指标族给出在顶元上生效的反例。分裂关系中挑战是无限集，分裂者为任意子集。

Let κ = |I| ≥ ℵ₁. The forcing consists of finite functions from I × ℕ to ℕ ordered by reverse inclusion. Its completion is ccc. All cardinal arithmetic hypotheses below concern ground cardinals.
下表使用同一个 Cohen 完备布尔代数。κ 可为奇异基数，幂运算条件在基模型中陈述。

| Value · 取值 | Lower bound · 下界 | Upper bound · 上界 | Additional hypothesis · 额外假设 |
| --- | --- | --- | --- |
| [𝔟 = ℵ₁](../InfinitaryCombinatorics/Forcing/CohenBounds.lean) | `small_bounded` diagonalizes countably many names | `few_bounded` on ℵ₁ rows | none · 无 |
| [𝔰 = ℵ₁](../InfinitaryCombinatorics/Forcing/CohenSplitting.lean) | [`small_unsplit`](../InfinitaryCombinatorics/Forcing/SplitNames.lean) recursively chooses infinite sides | `few_unsplit` on ℵ₁ rows | none · 无 |
| 𝔡 = κ | `fresh_row` escapes all members | enumerate all Baire names | κ^ℵ₀ = κ for the upper bound |
| 𝔯 = κ | one fresh row splits every member | enumerate all infinite subset names | κ^ℵ₀ = κ for the upper bound |
| 𝔠 = κ | `distinct` gives pairwise forced distinct Baire reals | [countable antichain codes](../InfinitaryCombinatorics/Forcing/Counting.lean) | κ^ℵ₀ = κ for the upper bound |

[`Cohen.separation`](../InfinitaryCombinatorics/Forcing/CohenSeparation.lean) takes I to be the ground power set of ω₁. Cantor's theorem gives ℵ₁ < κ and κ^ℵ₀ = κ follows by cardinal arithmetic. Thus the Boolean calculation gives 𝔟 = 𝔰 < 𝔡 = 𝔯 = 𝔠. The remaining step for relative consistency is a model interpretation.
具体实例取基模型的 κ = 2^ℵ₁，无须 CH。前两行给出了 𝔟 和 𝔰 的上、下界，后三行的下界使用强制互异或避开小族的可数支撑。该布尔值计算尚需接入模型解释，才能登记为 ZFC 相对一致性结果。

### More Cohen comparisons · Cohen 扩张中的其他关系

[`Tail`](../InfinitaryCombinatorics/Forcing/TailValue.lean) requires the coordinate relation at every sufficiently late point. `Fits.diagonal` takes finite sets of challenges of growing size to a single response name. [Cohen tail bounds](../InfinitaryCombinatorics/Forcing/CohenTail.lean) also require countable response alphabets and a fixed way to code a counterexample to each response by a natural digit. The challenges themselves need no countability assumption.
这里的坐标关系允许逐坐标改变字母表。下界证明同时决定有限多个挑战，再将所有可行响应的覆盖细分为互斥的布尔值。对偶方向用可数支撑外的编码坐标。

With the same κ ≥ ℵ₁ and κ^ℵ₀ = κ as above, each of the [following systems](../InfinitaryCombinatorics/Forcing/CohenLocalization.lean) has Boolean bounding value ℵ₁ and dominating value κ.
下列关系的两个值在同一个 Cohen 代数中计算，按上述假设分别为 ℵ₁ 与 κ。

| Relation · 关系 | Ground test · 基模型核对 | Width assumption · 宽度假设 |
| --- | --- | --- |
| Eventual difference · 最终不同 | `tail_ed`, `MADTheory.ED` | none · 无 |
| Localization · 最终捕获 | `tail_loc`, `Localization.Catches` | h(n) → ∞, initial zeros allowed · 允许初始零宽度 |
| Anti-localization · 最终避开 | `tail_anti`, `Localization.Avoid` | 0 < h(n) for all n · 每个坐标为正 |

These are values of relational systems. The size of a smallest maximal eventually different family is a separate invariant.
极大最终不同族的极小大小另由 `edNumber` 定义，本表没有计算该值。

## Tight MAD families in Cohen products · Cohen 乘积中的紧 MAD 族

[Ideal tests](../InfinitaryCombinatorics/Forcing/IdealNames.lean) take finite unions and finite errors into account. If a nonzero condition forces each of a countable list of names positive modulo the ground ideal, [one ground ideal member](../InfinitaryCombinatorics/Forcing/CohenTight.lean) meets all of them infinitely below that same condition, provided the original AD family is tight. Countable support leaves only countably many possible-point sets, even for arbitrarily many Cohen coordinates. This also preserves maximality without CH.
正性检验允许有限并和有限误差。对任意多个 Cohen 坐标，有限迹只产生可数多个可能点集。若同一个非零条件迫使一列名称都为正，基模型中的紧性便给出一个理想成员，在原条件下与所有名称有无穷交。极大性保持不需要 CH。

[ADNames and MADValue](../InfinitaryCombinatorics/Forcing/MadNames.lean) require infinite families, infinite members and pairwise finite intersections. For the lower bound, from the nth name delete the previous n members, then select one point at least n by a partition of unity. Each fixed member can only meet the union of finitely many selections. The argument handles new countably infinite families over any complete Boolean algebra.
下界对任意完备布尔代数上的新可数无穷族成立。第 n 步从第 n 个成员删除此前各成员，再用单位分割选取一个不小于 n 的点。每个固定成员只可能遇到有限多次选点。

[The separation](../InfinitaryCombinatorics/Forcing/CohenMad.lean) uses ground CH to obtain the small witness from [the native tight construction](../InfinitaryCombinatorics/MAD/Tight.lean). With κ > ℵ₁ and κ^ℵ₀ = κ this gives **𝔞 = ℵ₁ < 𝔡 = 𝔯 = 𝔲 = 𝔦 = 𝔠 = κ** in the same Boolean calculation. `Cohen.mad_separation` chooses κ = 2^ℵ₁ in the ground universe. The other Cohen values above retain their original hypotheses.
基模型满足 CH 时，复用原生构造取得大小为 ℵ₁ 的紧 MAD 族。与同一布尔代数的已有取值合用得到上面的严格分离。这里额外的 CH 用于取得小见证。

## Iteration and goodness · 迭代与保持

For a test `T` with countably many clauses and coordinates, `RowsGood T θ B` tests **all** partition names for the ground product. The alternatives at each coordinate need not be countable. 每个子句逐坐标检验，允许不可数的候选值。见证集的大小严格小于 θ。

* [Projection](../InfinitaryCombinatorics/Forcing/Projection.lean) projects to the least old upper bound, then disjointifies the cover by a well-order. 投影保留可能性，重叠的候选值需重新细分。
* [Successors](../InfinitaryCombinatorics/Forcing/Successor.lean) need a relative basis P of size below regular θ. Every nonzero element must contain a nonzero meet of an old element and some p ∈ P. 这里只要求相对稠密基小，整个代数可以很大。
* [Short limits](../InfinitaryCombinatorics/Forcing/GoodLimit.lean) use one approximation per stage of a short cofinal chain. [Long limits](../InfinitaryCombinatorics/Forcing/StageReading.lean) reduce joins using ccc and read each partition name at a single stage under countable directedness. 线序情形下，若可数有向性失败，反例给出可数共尾子链。
* [Iteration](../InfinitaryCombinatorics/Forcing/Iteration.lean) combines the steps for any well-ordered length, regular uncountable θ and nontrivial ccc stages. It uses a small initial basis, small relative successor bases, nested complete embeddings into each stage and dense union at every nonzero limit. 适用于满足上述条件的有限支撑系统。没有假设可数支撑极限具有同样的稠密性。
* [Cohen products](../InfinitaryCombinatorics/Forcing/CohenGood.lean) satisfy `RowsGood T ℵ₁` for arbitrary index sets by countable support and finite traces. 任意大小的 Cohen 乘积保持基模型的最终支配无界族，见 [Examples](../Examples.lean)。

## Relative goodness · 中间代数上的保持

For an intermediate complete embedding e from A to B, [relative goodness](../InfinitaryCombinatorics/Forcing/RelativeGood.lean) tests **all A-names** for challenges to a tail relation. Each B-response admits fewer than θ A-responses whose join of truth values bounds the comparison after applying e. No one response has to work everywhere. The property composes at regular θ and transfers goodness to ground challenges.
对最终关系，中间代数上的相对 goodness 检验所有 A 中的挑战名称。每个 B 响应都由少于 θ 个 A 响应控制，允许不同区域用不同响应。正则 θ 下可复合，并能从中间代数的 goodness 推回基模型见证。

* [Small relative bases](../InfinitaryCombinatorics/Forcing/RelativeBasis.lean) supply the property by projecting partition names below each extra condition. [Relative bounding](../InfinitaryCombinatorics/Forcing/RelativeBounding.lean) supplies it for eventual domination when B is ccc. A countable subjoin of local bounds has a common bound over A. The latter argument places no density bound on the quotient.
  相对小稠密基给出一般最终关系的保持。对最终支配关系，也可用相对有界性和 B 的 ccc，从局部上界中抽取可数多个，再在 A 内作对角化。后一条路线不限制商力迫的稠密度。
* [Dense limits](../InfinitaryCombinatorics/Forcing/RelativeLimit.lean) and [well-ordered systems](../InfinitaryCombinatorics/Forcing/RelativeIteration.lean) use regular uncountable θ, nontrivial ccc stages, nested images and commuting maps from the base. Successors take relative goodness for the relevant embedding. At limit stages the union of earlier images must be dense. The proof shares the stage-reading dichotomy with the original row theorem.
  良序系统以正则不可数 θ 为阈值，要求各阶段非平凡且 ccc，嵌入像嵌套，基代数映射交换，后继步满足相对 goodness，极限处前段并稠密。极限证明与原有逐行定理共用阶段读取引理。
* [Value transfer](../InfinitaryCombinatorics/Forcing/RelativeValues.lean) constructs Boolean Galois–Tukey maps in both directions under relative bounding and ccc of B. Both exact values 𝔟 and 𝔡 pass from A to B, even if A has already added unbounded reals. The Cohen example takes the extra bounding step as a hypothesis.
  相对有界且 B 满足 ccc 时，双向布尔值归约同时传递 𝔟 和 𝔡 的精确取值。A 本身可以已添加无界实数。Cohen 例子显式假定后续扩张相对有界。

## Complete suborders and products · 完备子序与乘积

[Order projections](../InfinitaryCombinatorics/Forcing/OrderProjection.lean) are monotone maps with dense range and the weakening form of the lifting property. They induce injective complete Boolean homomorphisms in the reverse direction. The left adjoint takes each cone to the cone of the projected condition. Embeddings compose even for nonseparative preorders without largest conditions.
[偏序投影](../InfinitaryCombinatorics/Forcing/OrderProjection.lean)满足单调性、值域稠密性，且像中的加强可通过进一步加强提升。诱导的布尔完备嵌入反向复合。左伴随把主锥送到投影条件的主锥，无须偏序可分离或存在最大条件。

* [Product projections](../InfinitaryCombinatorics/Forcing/ProductProjection.lean) give the rectangle formula and independence of the two coordinate algebras. A ccc factor times a Knaster factor is ccc. A small dense basis in the second factor suffices for relative goodness.
  乘积中的矩形公式给出两个坐标代数的独立性，ccc 因子与 Knaster 因子之积仍满足 ccc。第二因子有小稠密基时直接得到相对 goodness。
* For a ccc product, [read a response name](../InfinitaryCombinatorics/Forcing/ProductReading.lean) on countably many tests. It suffices that in the second factor every countable list of tests admits countably many representatives whose compatibility patterns refine all patterns on that list. [Cohen factors](../InfinitaryCombinatorics/Forcing/CohenRelative.lean) of **any size** satisfy this criterion. This proves ℵ₁-goodness for tail relations against all first-factor names, with arbitrary nonempty ccc first factor.
  对 ccc 乘积，每个响应名称只需可数多个测试条件。若对每组这样的测试，第二因子内有可数个代表使每个条件都能选到兼容测试集合更小或相同的代表，则可在第一因子上证明相对保持。任意大小的 Cohen 因子通过有限迹满足这一条件。第一因子可以是任意非空 ccc 偏序，结论覆盖所有第一因子名称。

## Bounding and slaloms · 有界性与窄捕获

[Bounding](../InfinitaryCombinatorics/Forcing/Bounding.lean) uses a local ground bound at all coordinates after strengthening a nonzero condition. `PreservesDom.bounding` recovers this from eventual domination by one ground family, deciding the finite prefix by further refinement. Conversely every ground dominating family remains dominating. `OmegaBounding.unbounded` allows the escaping member to depend on the condition.
有界性与保持基模型支配族等价。对无界族的保持只要求没有非零条件强制存在共同上界，见证可依条件而变。

[Slalom properties](../InfinitaryCombinatorics/Forcing/SlalomProperties.lean) use the existing ground slaloms. For each width h, `SacksAt B h` is equivalent to bounding plus `LaverAt B h`. The property without a width quantifies over positive widths tending to infinity. Compare [Fischer, Goldstern, Kellner and Shelah, p. 1083](https://link.springer.com/content/pdf/10.1007/s00153-017-0553-8.pdf#page=39).
逐坐标捕获使用同一个加强条件。Laver 性质只对已有基模型逐点上界的名称提出捕获要求。

[Countably closed presentations](../InfinitaryCombinatorics/Forcing/Closed.lean) admit simultaneous decisions and singleton captures. The lower bound is taken in the original preorder. 可数闭性给出同时决定全名称的加强条件，闭性假设施加在原偏序上。

For a nonempty index set, [Cohen forcing](../InfinitaryCombinatorics/Forcing/CohenBounding.lean) preserves every ground unbounded family, while no ground family dominates a Cohen row. [A bounded name](../InfinitaryCombinatorics/Forcing/CohenSlalom.lean) with h(n)+1 possible digits at each fresh coordinate refutes Laver capture for width h. 非空 Cohen 乘积保持无界族，却不保持支配族，也不满足 Laver 性质。

## Finite stems · 有限初段

[Conditions](../InfinitaryCombinatorics/Forcing/Stem.lean) consist of a finite sequence and finitely many ground functions. Extensions keep the stem, include the old requirements, and meet them at all new positions. Equal stems center finite families. [The generic name](../InfinitaryCombinatorics/Forcing/StemNames.lean) satisfies every old requirement eventually. 有限函数族给出逐坐标约束，阈值为加入该要求时的初段长度。两种力迫均为 σ-centered。

| Forcing · 力迫 | New digits · 新位约束 | Effect on ground families · 对基模型族的作用 |
| --- | --- | --- |
| [Hechler](../InfinitaryCombinatorics/Forcing/Hechler.lean) | ≥ each promised value · 不低于每个承诺值 | The generic dominates every ground real. 原无界族有了共同上界。 |
| [Eventually different](../InfinitaryCombinatorics/Forcing/EDPreservation.lean) | ≠ each promised value · 避开每个承诺值 | The generic is unbounded and eventually different from every ground real. Every ground unbounded family stays unbounded. 加入无界实数，保持无界族。 |

[Fréchet-linkedness](../InfinitaryCombinatorics/Forcing/FrechetLinked.lean) is equivalent to the positive Boolean value of infinitely many hits for each sequence. A countable cover by such pieces gives ℵ₁-goodness for eventual domination. Fixed stem and fixed number of requirements suffice for the eventually different case by an ultrafilter argument. Hechler forcing fails this property. Compare [Filter-linkedness and its effect on preservation of cardinal characteristics](https://arxiv.org/abs/1809.05004).
逐个 Fréchet-linked 块及逐坐标可为名称取统一的可能值上界。最终不同实数力迫可按初段和要求个数分块，Hechler 力迫不能这样分解。

[Small ccc forcings](../InfinitaryCombinatorics/Forcing/SmallCCC.lean) of size at most the ground continuum preserve the continuum by antichain counting and ground real distinctness. Under ground CH, `Stem.ch_values` gives 𝔟 = 𝔡 = 𝔠 = ℵ₁ in Boolean semantics for both single steps. The strict diagonal lower bound for 𝔡 needs no CH. 两种单步力迫均保持连续统。𝔟 和 𝔡 的这项精确计算假设基模型满足 CH，不包含长迭代的取值。

### Single steps with small proper orders · 小型 proper 偏序的单步取值

All entries refer to Boolean values in the regular open completion. CH in the table is a **ground** hypothesis. Each pair includes both an upper family and a lower bound against arbitrary shorter lists of names.
表中 CH 指基模型的假设。每对数值都给出见证族，并排除任意较短的名称列。这些结论使用正则开代数的布尔值语义。

| Forcing · 力迫 | Under CH · CH 下 | Without CH · 不要求 CH |
| --- | --- | --- |
| [Miller](../InfinitaryCombinatorics/Forcing/MillerValues.lean) | Common row below · 下列公共取值 | [Every ground unbounded family stays unbounded](../InfinitaryCombinatorics/Forcing/MillerBounding.lean). Thus 𝔟 = ℵ₁ if initially so. 保持所有旧无界族，因而保持 𝔟 = ℵ₁。 |
| [Classical Mathias](../InfinitaryCombinatorics/Forcing/MathiasValues.lean) | Common row · 公共取值 | Master conditions for [arbitrary infinite reservoirs](../InfinitaryCombinatorics/Forcing/Mathias.lean). 任意无限余集，有限初段记账后对角选取主条件。 |
| [Hechler and eventually different](../InfinitaryCombinatorics/Forcing/StemValues.lean) | Common row · 公共取值 | Both preserve 𝔠. [ED](../InfinitaryCombinatorics/Forcing/EDValues.lean) preserves 𝔟 = ℵ₁ and 𝔡 = 𝔠 separately. 两者保持连续统，ED 还分别保持这两个等式。 |

Under CH, [both Baire and slalom values](../InfinitaryCombinatorics/Forcing/SmallProper.lean) and [splitting values](../InfinitaryCombinatorics/Forcing/SmallSplitting.lean) give **𝔟 = 𝔡 = 𝔯 = 𝔰 = 𝔰ω = 𝔞 = 𝔲 = 𝔦 = 𝔠 = ℵ₁**. The bounding and dominating numbers for eventual difference, localization (width tending to infinity) and anti-localization (positive width infinitely often) are all ℵ₁. The width is a ground function.
公共取值还包括最终不同、局部化和反局部化关系的两侧基数，均为 ℵ₁。局部化的宽度趋向无穷，反局部化只要求无穷多处为正。宽度为基模型函数。

[Local covers](../InfinitaryCombinatorics/Forcing/LocalNames.lean) code real names below stronger conditions by countable traces. [Local comparison](../InfinitaryCombinatorics/Forcing/LocalComparison.lean) transfers the diagonal arguments to those covers. For the continuum, checked reals stay distinct, properness rules out a countable enumeration and the cover gives the upper bound under CH. The [three maximality arguments](../InfinitaryCombinatorics/Forcing/ProperFamilies.lean) also work without ccc. [Schedule](../InfinitaryCombinatorics/Forcing/SubsetSchedule.lean) infinite names for 𝔞 and arbitrary subset names for 𝔦. For 𝔲, [thin an ultrafilter base](../InfinitaryCombinatorics/Forcing/LocalUltra.lean) by taking representatives inside it, then restore directedness by finite intersections. Long iterations require separate limit arguments.
局部覆盖用可数迹编码加强条件下的实数名称，局部比较把对角论证传给代表族。旧实数互异，proper 性排除可数枚举，CH 下覆盖给出连续统上界。四种力迫均有 𝔞 = 𝔲 = 𝔦 = ℵ₁。计算 𝔞 时枚举无限集的局部代表，计算 𝔦 时枚举任意子集的局部代表。计算 𝔲 时在超滤基内部取代表，再对有限交封闭以恢复有向性。长迭代的极限步骤另计。

### Long limits and successor reals · 长极限与后继步实数

[Internal countable support](../Forcing/CountableSupport/README.md) uses YesMetaZFC for the recursion, regular embeddings and proper preservation. In a generic extension at a limit of uncountable ground cofinality, every real is the value of a name over a strict prefix. The cut may depend on the generic. The Boolean calculations below have their own hypotheses.
[内部可数支撑迭代](../Forcing/CountableSupport/README.md) 直接调用 YesMetaZFC 的递归、正则嵌入和 proper 保持定理。在地模型共尾数不可数的极限阶段，每个扩张实数都可由严格前段的名称读出，截点允许依赖泛型。以下布尔值计算另有各自的前提。

[Intermediate extensions](../Forcing/CountableSupport/Intermediate.lean) embed compatibly into the final model. In the proper case above, `Reads.union_of_prefixes` gives the exact union of their real images.
[中间扩张](../Forcing/CountableSupport/Intermediate.lean) 到终模型的嵌入彼此相容。在上述 proper 且极限共尾数不可数的条件下，各严格前段的实数之像的并恰为终模型的全部实数。

[Internal family reading](../Forcing/CountableSupport/FamilyReading.lean) gives a single strict prefix containing each member of an internal family below the final cofinality. This applies also to function graphs and requires uncountable ground cofinality.
[内部小族读取](../Forcing/CountableSupport/FamilyReading.lean) 在地模型共尾数不可数时，给终扩张中大小小于终模型共尾数的实数族找出包含每个成员的共同严格前段，也适用于函数图。

[Successor factors](../Forcing/CountableSupport/FactorAt.lean) recovers the generic filter at each coordinate as a set in the final model, generic over the actual prefix model.

[后继因子](../Forcing/CountableSupport/FactorAt.lean) 在终模型中恢复每一坐标的泛型滤子集合，泛型性相对于实际前段模型。

[Internal Mathias iteration](../Forcing/CountableSupport/MathiasValues.lean) proves 𝔟 = 𝔡 = cf(γ) in the extension for lengths of uncountable ground cofinality. [Simultaneous values](../Forcing/CountableSupport/MathiasExact.lean) also gives 𝔰 = cf(γ). The calculation at ω₂ below includes preservation.

[内部 Mathias 迭代](../Forcing/CountableSupport/MathiasValues.lean) 对地模型中共尾数不可数的长度给出扩张中的 𝔟 = 𝔡 = cf(γ)。[同时取值](../Forcing/CountableSupport/MathiasExact.lean) 还给出 𝔰 = cf(γ)。下文的 ω₂ 计算包含所需的保持性证明。

[Internal Miller iteration](../Forcing/CountableSupport/MillerLower.lean) gives 𝔡 ≥ cf(γ) in the extension when the length has uncountable ground cofinality.

[内部 Miller 迭代](../Forcing/CountableSupport/MillerLower.lean) 在地模型中长度共尾数不可数时，给出扩张中的 𝔡 ≥ cf(γ)。

[Continuum criterion](../Forcing/CountableSupport/PrefixContinuum.lean) reduces the simultaneous values including 𝔠 to bounds on the prefix power sets when |γ| = cf(γ) in the final model.

[连续统判据](../Forcing/CountableSupport/PrefixContinuum.lean) 在终模型满足 |γ| = cf(γ) 时，把包含 𝔠 的同时取值归结到前段幂集的大小界。

[Density estimates](../Forcing/CountableSupport/DensePrefixes.lean) suffice for these prefix bounds if the old continuum has size at most final cf(γ). The density and preservation hypotheses are explicit.

[稠密度估计](../Forcing/CountableSupport/DensePrefixes.lean) 在旧连续统的大小不超过终共尾数时给出上述前段界。稠密度和保持性条件仍显式保留。

[Preservation at ω₂](../Forcing/CountableSupport/OmegaTwo.lean) proves both classical calculations under CH and density ≤ ℵ₁ at all strict prefixes. The ω₂-chain condition, regularity and upper bound on 𝔠 are conclusions.

[ω₂ 保持](../Forcing/CountableSupport/OmegaTwo.lean) 在 CH 与所有严格前段稠密度 ≤ ℵ₁ 下推出两种经典取值。ω₂ 链条件、正则性和连续统上界均由证明得到。

[Long iterations](../Forcing/CountableSupport/LongIterations.lean) discharge the density assumption via [internal induction and reflection](../Forcing/CountableSupport/Density.lean). In every generic extension by the indicated countable-support iteration of length ω₂ over a CH ground, Miller gives 𝔡 = 𝔠 = ℵ₂ and classical Mathias gives 𝔟 = 𝔡 = 𝔰 = 𝔠 = ℵ₂.

[长迭代](../Forcing/CountableSupport/LongIterations.lean) 通过[内部归纳和反射](../Forcing/CountableSupport/Density.lean) 消去稠密度假设。在 CH 地模型上取长度 ω₂ 的可数支撑迭代，对任意相应的泛型扩张，Miller 给出 𝔡 = 𝔠 = ℵ₂，经典 Mathias 给出 𝔟 = 𝔡 = 𝔰 = 𝔠 = ℵ₂。

**Miller with countable support.** [`Miller.omega_two_exact`](../Forcing/CountableSupport/MillerOmegaTwoExact.lean) gives **𝔟 = 𝔰 = 𝔯 = ℵ₁ < 𝔡 = 𝔠 = ℵ₂** in every such Miller extension. [Preservation of each ground ω-splitting family](../Forcing/CountableSupport/MillerArbitraryGround.lean) holds at arbitrary internal lengths without CH. [Object derivations](../Forcing/CountableSupport/MillerDerivations.lean) prove the forcing assertions in ZFC. The [model and consistency theorem](../Forcing/CountableSupport/MillerSentence.lean) concern the joint values themselves.

**Miller 可数支撑迭代。** [`Miller.omega_two_exact`](../Forcing/CountableSupport/MillerOmegaTwoExact.lean) 在上述每个 Miller 扩张中给出 **𝔟 = 𝔰 = 𝔯 = ℵ₁ < 𝔡 = 𝔠 = ℵ₂**。[地模型 ω-分裂族的保持](../Forcing/CountableSupport/MillerArbitraryGround.lean) 对任意内部长度成立，无需 CH。[对象层推导](../Forcing/CountableSupport/MillerDerivations.lean) 在 ZFC 中证明相应的力迫断言，[模型与一致性定理](../Forcing/CountableSupport/MillerSentence.lean) 则针对联合取值句本身。

[Model witnesses](../Forcing/CountableSupport/LongModels.lean) and [object sentences](../Forcing/CountableSupport/ValueSentences.lean) yield Project consistency and independence of the two complete value statements. Each includes 𝔠 = ℵ₂, so CH supplies both countermodels.

[模型见证](../Forcing/CountableSupport/LongModels.lean) 与[对象句子](../Forcing/CountableSupport/ValueSentences.lean) 给出两个完整取值陈述在 Project 中的一致性及独立性。两句都包含 𝔠 = ℵ₂，故 CH 模型可同时作为反例。

[Mathias reaping](../Forcing/CountableSupport/MathiasReaping.lean) also gives 𝔯 = cf(γ) for lengths of uncountable ground cofinality. [Joint consistency](../Forcing/CountableSupport/ReapingSentence.lean) adds 𝔯 to the Mathias calculation at ω₂ over CH.

[Mathias 收割数](../Forcing/CountableSupport/MathiasReaping.lean) 对地模型中共尾数不可数的长度还给出 𝔯 = cf(γ)。[联合一致性](../Forcing/CountableSupport/ReapingSentence.lean) 在 CH 上的 ω₂ 长度 Mathias 取值中加入 𝔯。

[LongReading](../InfinitaryCombinatorics/Forcing/LongReading.lean) treats nested complete embeddings whose ranges have dense union. With uncountable cofinality ν and the ν-chain condition, every list of fewer than ν real names comes from a common stage. [LongValues](../InfinitaryCombinatorics/Forcing/LongValues.lean) computes 𝔡, 𝔟 and 𝔰 separately when ν equals the size of the index order, using the respective earlier upper families and later real hypotheses. [LongContinuum](../InfinitaryCombinatorics/Forcing/LongContinuum.lean) lifts local covers and obtains distinct names from the diagonal lower bound on domination.
若嵌套的完备嵌入像之并稠密，共尾数 ν 不可数且满足 ν 链条件，则少于 ν 个实数名称能在同一阶段读取。当指标集大小等于 ν 时，分别利用相应的早期上界族与后期新增实数计算 𝔡、𝔟 和 𝔰。局部覆盖给出连续统上界，支配数的对角下界提供互异名称。

[Countable supports](../InfinitaryCombinatorics/Forcing/LongSupport.lean) give the [κ-chain condition](../InfinitaryCombinatorics/Forcing/LongChain.lean) for nested complete embeddings indexed by regular κ > ℵ₁ with earlier orders of size < κ. Every cut above a support must contain the Boolean value of the condition. Press down at points of cofinality ω₁ and thin again to a fixed reduction. [Preservation of ℵ₁](../InfinitaryCombinatorics/Forcing/LongPreservation.lean) follows by reading a putative enumeration at one proper stage.
设 κ > ℵ₁ 正则，较早偏序大小均小于 κ，完备嵌入嵌套。若每个条件的布尔值属于其可数支撑以上的每个截断，则在共尾数为 ω₁ 的点上压低，再固定共同约化条件，得到 κ 链条件。将假想的可数枚举读回某一 proper 阶段，即得到 ℵ₁ 保持。

[Exact limit values](../InfinitaryCombinatorics/Forcing/LongExact.lean) under ground CH and proper earlier orders of size ≤ ℵ₁ require witnesses over **all names of each earlier stage**. Unbounded reals give 𝔡 = 𝔠 = κ, dominating reals additionally give 𝔟 = κ, and unsplit sets give 𝔰 = κ independently.
在基模型 CH、早期偏序 proper 且大小至多 ℵ₁ 的条件下，见证必须针对每个早期阶段的**全部名称**。无界实数给出 𝔡 = 𝔠 = κ，支配实数还给出 𝔟 = κ，不被分裂的无限集单独给出 𝔰 = κ。

The internal [Miller](../Forcing/CountableSupport/Miller.lean) and [Mathias](../Forcing/CountableSupport/Mathias.lean) systems exist through every internal ordinal. [Mathias](../Forcing/CountableSupport/MathiasProper.lean) and [Miller](../Forcing/CountableSupport/MillerProper.lean) both have internal one-step and all-stage properness proofs.
两种内部迭代均已构造到任意内部序数，并证明单步及迭代各阶段的 proper 性。

[Miller](../InfinitaryCombinatorics/Forcing/MadMillerBranch.lean) adds an unbounded branch. [Classical Mathias](../InfinitaryCombinatorics/Forcing/MathiasReal.lean) adds an unsplit infinite set and a dominating real. Both results extend over an arbitrary earlier preorder P.
Miller 加入无界分支，经典 Mathias 加入不被分裂的无限集和支配实数。两项结论都已推广到任意前序力迫 P 之上。

* [Relative Miller](../InfinitaryCombinatorics/Forcing/RelativeMiller.lean) uses a tree name and a decided stem. First locate an infinite split, then decide the old bound at its length. The [branch](../InfinitaryCombinatorics/Forcing/MillerSuccessor.lean) escapes every function name over P.
  相对 Miller 后继步采用树名称和已决定的初段，先找到无限分裂节点，再决定旧函数在该层的值。同一分支逃逸 P 上的全部函数名称。
* [Relative Mathias](../InfinitaryCombinatorics/Forcing/RelativeMathias.lean) allows all reservoir names forced infinite below the first component. Thinning to a side gives [nonsplitting](../InfinitaryCombinatorics/Forcing/MathiasUnsplit.lean). [Boolean greedy thinning](../InfinitaryCombinatorics/Forcing/SparseReservoir.lean) makes pairs of generic points yield a [dominating real](../InfinitaryCombinatorics/Forcing/MathiasSuccessor.lean).
  相对 Mathias 后继步允许第一分量下被迫无限的任意余集名称。选取一侧可排除分裂。对布尔值余集贪心抽稀后，用泛型集的点对给出支配实数。

[Applications to towers](../InfinitaryCombinatorics/Forcing/SuccessorValues.lean) need the stage embeddings to factor through these completions. They derive the real witnesses, leaving the countable support tower, its factorization, the size bounds and properness of its initial segments to be constructed.
长极限应用从阶段嵌入经相应后继步完备化的分解推出实数见证。具体可数支撑塔及其分解、初段大小上界与 proper 性仍需构造和证明。

## Finite support Hechler and ED iterations · Hechler 与 ED 有限支撑迭代

Assume κ is regular uncountable and κ^ℵ₀ = κ. Use the initial ordinal of κ, with finite support. Each row concerns one Boolean completion. No ground CH is required.
取正则不可数基数 κ，满足 κ^ℵ₀ = κ，沿其初始序数作有限支撑迭代。每行中的所有值在同一个布尔完备化中取得，无须 CH。

| [Final theorem · 联合取值](../InfinitaryCombinatorics/Forcing/StemJoint.lean) | Common · 共同取值 | Further values · 其他取值 |
| --- | --- | --- |
| `StemIteration.hechler_values` | 𝔡 = 𝔯 = 𝔲 = 𝔦 = 𝔠 = κ | 𝔟 = 𝔞 = κ |
| `StemIteration.ed_coordinate_values` | 𝔡 = 𝔯 = 𝔲 = 𝔦 = 𝔠 = κ | 𝔟 = 𝔰 = 𝔰ω = ℵ₁. Both sides of eventual difference and anti-localization equal κ. 最终不同关系和反局部化关系的两侧均为 κ。 |

For anti-localization the ground width must be positive infinitely often. For κ > ℵ₁ the [joint calculation](../InfinitaryCombinatorics/Forcing/EDJoint.lean) gives **𝔟 = 𝔰 = 𝔰ω = ℵ₁ < 𝔡 = 𝔯 = 𝔲 = 𝔦 = 𝔠 = κ**, with no assumption on the initial bounding or splitting numbers. With an additional ground AD family of size ℵ₁ satisfying strong Md, [`Presentation.small_a`](../InfinitaryCombinatorics/Forcing/EDSeparation.lean) gives 𝔞 = ℵ₁.
反局部化的基模型宽度须在无穷多处为正。若 κ > ℵ₁，ED 迭代给出上述严格分离，无需假设基模型的无界数或分裂数。若基模型另有大小为 ℵ₁ 的强 Md 几乎不交族，则还得到 𝔞 = ℵ₁。

Any ℵ₁ coordinates give an [unbounded family](../InfinitaryCombinatorics/Forcing/EDUnbounded.lean). Color t by the parity of the [first digit above t](../InfinitaryCombinatorics/Forcing/EDBlock.lean) to obtain a [simultaneous splitting family](../InfinitaryCombinatorics/Forcing/EDSplit.lean). The common [diagonal argument](../InfinitaryCombinatorics/Forcing/EDDiagonal.lean) thins the supports before choosing the last digit. A failure would yield a sequence with a cluster condition whose terms exclude successively longer initial segments of one fixed countable cover.
任取 ℵ₁ 个坐标即得无界族。按首个大于 t 的数字的奇偶性给 t 染色，即得同时分裂族。两者共用同一对角论证，先抽稀支撑再选择最后一位。若结论失败，就能构造一列有聚点条件的条件，逐项排除同一可数覆盖越来越长的初段。

[Fréchet–Knaster](../InfinitaryCombinatorics/Forcing/EDKnaster.lean) holds at every regular uncountable parameter for this ED iteration. Thin to a Δ-system with equal stems and promise counts on its root. At a [shared coordinate](../InfinitaryCombinatorics/Forcing/EDRoot.lean), an [ultrafilter base](../InfinitaryCombinatorics/Forcing/UltCluster.lean) in the earlier algebra selects limit names whose finite tests can be met arbitrarily late. [Amalgamation](../InfinitaryCombinatorics/Forcing/EDGlue.lean) and [induction on the root](../InfinitaryCombinatorics/Forcing/EDAccum.lean) give the cluster condition. Apply the strong unboundedness theorem to a ground family of length 𝔟.
该 ED 迭代在任意正则不可数参数下具有 Fréchet–Knaster 性。先取根上初段和承诺数一致的 Δ 系统。对每个公共坐标，在较早的布尔代数内利用超滤基选择极限名称，保证任一有限检验可由任意晚的序列项实现。对根归纳并合并条件，再应用强无界族保持定理。

1. [Order](../InfinitaryCombinatorics/Forcing/StemOrder.lean) and [recursion](../InfinitaryCombinatorics/Forcing/StemRecursion.lean). Conditions use finite stems and finite lists of indices for promises. A Δ-system with matching stems on the root gives Knaster independently of the promises. Nice-name counting then permits an enumeration of **all** Baire names over the preceding completion. A new digit must respect each old promise as forced by the stronger earlier condition.
   有限初段加有限承诺编号构成条件。Δ 系统根上的初段一致即相容，先得到 Knaster 性再数名称。承诺可取前面各阶段新增的函数，每个新位都要由加强后的早期条件保证满足旧承诺。
2. [Projections](../InfinitaryCombinatorics/Forcing/StemStages.lean) splice a stronger initial segment into a condition. This proves the complete embeddings are nested and their union is dense. [Digit extension](../InfinitaryCombinatorics/Forcing/StemDigit.lean) decides finitely many promised values before appending. [Continuum](../InfinitaryCombinatorics/Forcing/StemContinuum.lean) separates coordinate names, bounds all Baire names and excludes a collapse of κ.
   初段拼接给出完备嵌入的嵌套性和并的稠密性。添加一位之前先判定有限多个承诺值。连续统计算同时证明坐标实数互异、名称数上界与 κ 不坍缩。
3. [Interaction](../InfinitaryCombinatorics/Forcing/StemInteraction.lean) and [limit](../InfinitaryCombinatorics/Forcing/StemLimit.lean). A list shorter than the cofinality is read at one earlier stage. The next real meets each earlier challenge. For the dual lower bound [ED](../InfinitaryCombinatorics/Forcing/StemModels.lean) decodes the first component of a pairing function, allowing arbitrarily large digits to match a prescribed value. [Parity](../InfinitaryCombinatorics/Forcing/StemSplitting.lean) splits every earlier infinite name.
   小于共尾性的名称族可在同一早期阶段读取。新坐标应对所有早期挑战。ED 的对偶下界取配对函数逆映射的第一分量，因此任意高处仍能选出解码后与指定值相等的数。奇偶位同时分裂所有早期无限集名称。

## Strong families · 强无界族与强 Md 族

The [Fréchet-Knaster theorem](../InfinitaryCombinatorics/Forcing/FrechetKnaster.lean) uses regular uncountable θ. It also handles indexed lists of conditions with repetitions. A cover by fewer than θ Fréchet-linked sets suffices. Erdős–Dushnik–Miller gives linked subsets, hence [the θ-chain condition on the completion](../InfinitaryCombinatorics/Forcing/FrechetCardinals.lean) and cardinal preservation from θ upwards.
对正则不可数 θ，按指标取同样大小的子族时允许条件重复。由二元划分定理得到相容子族，再将链条件传到布尔完备化。

* `strong_test` handles relations of the form ∃ k ∈ ℕ, ∀ t, T(k,x,t,g(t)) with T increasing in the last digit. For each partition name g, fewer than θ indices of a strongly unbounded family have even positive Boolean value for the relation. There is no countability restriction on the coordinate set. `strong` specializes this to eventual domination.
  检验允许不可数多个坐标。对任意响应名称，关系布尔值非零的指标少于 θ。最终支配是特例。
* [Md](../InfinitaryCombinatorics/Forcing/Md.lean) uses one threshold for all finite subfamilies. Each ideal-positive set supplies a response. A strongly θ-Md-unbounded almost disjoint family is maximal. [Preservation](../InfinitaryCombinatorics/Forcing/MdPreservation.lean) rules out any positive condition forcing an infinite name almost disjoint from all members. It constructs a total response even for such a local condition.
  强 Md 无界的几乎不交族具有极大性，θ-Fréchet-Knaster 力迫保持这项性质。例子将结论用于最终不同实数力迫。此处要求强 Md 无界性，未声称任意 MAD 族都能保持。

Paper comparison · 文献对应 — [Filter-linkedness and its effect on preservation of cardinal characteristics, §3.2](https://arxiv.org/pdf/1809.05004#page=15), Theorems 3.12 and 3.16 in Boolean semantics, using Definition 3.13 and the positive-set argument of Lemma 3.14. The construction of such families by iterations is a separate obligation. 迭代构造这种族仍待证明。

## Filter-linked products · 滤子与乘积保持

[FilterLinked](../InfinitaryCombinatorics/Forcing/FilterLinked.lean) requires one condition below which the compatible indices of every refinement meet every member of the ground filter. The equivalent Boolean expression takes the meet over all ground filter sets. For free filters generated by fewer than 𝔭 sets, a pseudointersection thins the test sequence. For a 𝔭-cc forcing a predense antichain supplies fewer than 𝔭 obstructions even for a larger filter. This proves both parts of [Brendle–Cardona–Mejía, Lemma 3.2](https://arxiv.org/pdf/1809.05004#page=13) and in particular the equivalence of uf-linkedness and Fréchet-linkedness under ccc.
对每个测试序列，存在一个条件，使每次加强后相容的指标都与基模型滤子中的每个集合相交。若自由滤子的生成族小于 𝔭，取伪交即可。若偏序满足 𝔭-cc，则从稠密的反例条件中抽取极大反链，再对相应的滤子成员取伪交。两种情形都使用 𝔭 的原生定义。

[Finite products](../InfinitaryCombinatorics/Forcing/LinkedProduct.lean) of σ-Fréchet-linked orders remain σ-Fréchet-linked. For [finite-support products](../InfinitaryCombinatorics/Forcing/LinkedSupport.lean) over arbitrary index sets, assume a greatest condition in each factor. At any regular uncountable κ, ccc κ-Fréchet-Knaster factors yield a κ-Fréchet-Knaster product. For κ = ℵ₁ the factor ccc follows automatically. Thin the [Δ-system](../InfinitaryCombinatorics/Partitions/RegularDelta.lean) on each root coordinate, then use the same ultrafilter on the whole root. Outside the root, a coordinate occurs in at most one distinct condition. A sequence concentrating on a single term is handled separately.
有限乘积保持 σ-Fréchet-linked。任意指标集的有限支撑乘积要求各因子有最大元。对正则不可数 κ，若各因子满足 ccc 和 κ-Fréchet-Knaster，则乘积满足 κ-Fréchet-Knaster。先在 Δ 系统的有限根上逐坐标抽稀，再用同一超滤子求交。根外每个坐标至多出现在一个不同的条件中，另行处理超滤子集中在某个重复项的情况。这给出固定因子乘积对强无界族和强 Md 族的保持。依赖中间扩张的迭代仍需另证。

## Random forcing · 随机力迫

[Exact bounding and dominating values](../InfinitaryCombinatorics/Forcing/BoundingValues.lean) apply to any ccc complete Boolean algebra with ω^ω-bounding. Refine the cover of possible ground bounds to an antichain, then dominate its countable support. This gives a single eventual ground bound per name. The lower bound for 𝔡 uses `ground_sandwich` to exclude even a positive overlap of the two comparisons. No CH assumption is used.
对 ccc 且满足 ω^ω-bounding 的完备布尔代数，给每个名称选取一个布尔值为一的最终上界。任意小于原 𝔟 的名称族都有共同上界，任意小于原 𝔡 的名称族都遗漏某个基模型函数。

[Random](../InfinitaryCombinatorics/Forcing/Random.lean) orders positive measurable sets by inclusion. For a finite measure, sets of measure at least ε > 0 are Fréchet-linked by continuity from above. This proves σ-Fréchet-linkedness, ccc and the strong-family preservation results above. [Measurable representatives](../InfinitaryCombinatorics/Forcing/RandomValue.lean) identify the completion order with inclusion modulo null sets. Every Boolean element is represented, including arbitrary name digits.
有限测度下用尾并的交见证 Fréchet-linked 性。由可数反链读取每个布尔值，得到模零包含与布尔序的对应。

| Scope · 范围 | Boolean calculation · 布尔值结论 | Proof · 证明 |
| --- | --- | --- |
| Any nonzero finite measure · 任意非零有限测度 | 𝔟 and 𝔡 retain their ground values · 𝔟 和 𝔡 不变 | [Finite cuts with summable error](../InfinitaryCombinatorics/Forcing/RandomBounding.lean) below each condition · 用总和小于条件测度的误差得到逐点上界 |
| The existing Cichoń law · 仓库已有的乘积概率测度 | 𝔠 retains its ground value and a new real splits every ground infinite subset of ℕ · 连续统不变，加入分裂实数 | [Countably generated σ-algebra and row zero](../InfinitaryCombinatorics/Forcing/RandomReal.lean) · 可数生成的 σ 代数及第零行独立公平位 |

## Random products · 随机实数乘积模型

For κ = |I| ≥ ℵ₁ take the measure algebra of the product of I copies of the existing probability law. This uses the product σ-algebra. [Support](../InfinitaryCombinatorics/Forcing/RandomSupport.lean) gives each subset name a measurable reading independent of every row outside a countable set. [Fubini](../InfinitaryCombinatorics/Forcing/RandomFubini.lean) applied to this joint law gives [splitting of new infinite sets](../InfinitaryCombinatorics/Forcing/RandomSplitting.lean). The same countable-exception argument works for Cohen forcing via [StrongSplitting](../InfinitaryCombinatorics/Forcing/SplittingValues.lean).
在乘积 σ 代数上取测度代数。对每个无限集名称取可测读法。支撑外每个坐标与它独立，利用截面零测得到两种颜色都在每个尾段出现。可数列名称的例外集仍可数。

| Quantity · 不变量 | Value · 取值 | Additional hypothesis · 附加假设 |
| --- | --- | --- |
| 𝔟, 𝔡 | Their respective ground values · 各自的基模型值 | None · 无 |
| 𝔰, 𝔰ω | ℵ₁ | None · 无 |
| 𝔯, 𝔠 | κ | κ^ℵ₀ = κ |

[Distinct coordinates](../InfinitaryCombinatorics/Forcing/RandomDistinct.lean) use the null diagonal. [Counting cylinders](../InfinitaryCombinatorics/Forcing/RandomCounting.lean) bounds all subset names. No regularity of κ is used. [Product.separation](../InfinitaryCombinatorics/Forcing/RandomSeparation.lean) takes κ = 2^𝔠 in the ground universe and proves 𝔡 < 𝔯 in Boolean semantics without CH.
对角线零测给出连续统下界，柱集生成的 σ 代数给出上界。κ 可为奇异基数。取基模型的 2^𝔠 得到布尔值意义的严格分离，尚需对象理论解释才能得到句法相对一致性。

## Random × Cohen · 随机与 Cohen 直积

[RandomCohen](../InfinitaryCombinatorics/Forcing/RandomCohen.lean) works in the Boolean completion of the ground direct product. Let κ = |I| ≥ ℵ₁ with κ^ℵ₀ = κ. Use independent random coordinates indexed by I and Cohen rows indexed by J. The computation includes singular κ satisfying the indicated power equation.
这里使用基模型两个偏序的直积，随机部分由 I 个独立概率坐标构成。设 κ = |I| ≥ ℵ₁ 且 κ^ℵ₀ = κ。允许满足幂等式的奇异 κ。

| Hypotheses · 条件 | Boolean result · 布尔值结论 | Proof · 证明 |
| --- | --- | --- |
| Any I, J · 任意指标 | ccc | `ccc` |
| #J ≤ κ · 至多 κ 行 | 𝔠 = κ | `distinct`, `count` |
| #J ≤ κ, h → ∞ | (𝔟,𝔡) of localization · 局部化 = (ℵ₁,κ) | `localization_values` |
| J = I | 𝔟 = ℵ₁, 𝔡 = κ | `baire_values` |
| J = I | (𝔟,𝔡) of eventual difference · 最终不同 = (ℵ₁,κ) | `ed_values` |
| J = I, h positive infinitely often · 无限多处为正 | (𝔟,𝔡) of anti-localization · 反局部化 = (ℵ₁,κ) | `anti_values` |

[Countable rectangles](../InfinitaryCombinatorics/Forcing/ProductCount.lean) and [coordinate restriction](../InfinitaryCombinatorics/Forcing/CohenProjection.lean) bound the number of names. The random bits still separate all indices. For localization, [relative goodness preserves the strong family](../InfinitaryCombinatorics/Forcing/RelativeFamilies.lean) on the random side. For the other rows, [fresh Cohen coordinates](../InfinitaryCombinatorics/Forcing/ProductRows.lean) defeat response names in the full product with any nonempty ccc first factor.
可数矩形与坐标限制给出名称上界，随机比特给出连续统下界。局部化取值通过相对 goodness 保持随机一侧的强无界族得到。其余计算使用 Cohen 一侧的新鲜行，适用于任意非空 ccc 第一因子下的乘积名称，取值上界另用名称计数。

## Bounding and almost disjointness · 无界数与几乎不交数

[Ground comparison](../InfinitaryCombinatorics/Forcing/MadGround.lean) proves uniqueness over nontrivial algebras and `MADValue Prop κ ↔ κ = almostDisjointnessNumber`. In particular, disjointness of distinct indices forces injectivity of the two-valued enumeration.
在非平凡布尔代数中取值唯一。在二值代数上恢复原生的几乎不交数，互异指标的几乎不交性排除了重复计数。

[The lower bound](../InfinitaryCombinatorics/Forcing/MadLower.lean) works with arbitrary full names over a complete Boolean algebra. Take a countable subsequence of a small infinite AD family. For each member encode where its intersections with the subsequence end, ignoring its own index. A common eventual bound allows one choice per row beyond these cutoffs. A finite decision takes care of the initial exceptions. Thus `bounding_le_madValue` gives 𝔟 ≤ 𝔞.
在任意完备布尔代数的名称上，从小的无穷几乎不交族中选可数子列。给每个成员记录它与子列各项的交集截止位置，跳过它自己所在的坐标。取共同最终上界后逐行选点，有限例外由加强条件处理。这给出 𝔟 ≤ 𝔞。

[The extension step](../InfinitaryCombinatorics/Forcing/MadExtension.lean) uses the scheduled subset on the region where it is infinite and orthogonal to the current family. Elsewhere it uses the lower-bound construction. [Transfinite recursion](../InfinitaryCombinatorics/Forcing/MadValues.lean) starts with a countably infinite AD family. If 𝔟 has value κ and there are at most κ subset names, the resulting MAD family witnesses 𝔞 = κ. In particular, ground CH gives 𝔞 = ℵ₁ after any nonempty ccc forcing of size at most the old continuum.
每个阶段仅在待处理的集合无穷且与此前各成员几乎不交的区域使用它，其他区域用下界证明构造的新成员补足。从可数无穷几乎不交族出发沿初始序数递归。若无界数为 κ 且子集名称总数至多为 κ，就得到 𝔞 = κ。基模型满足 CH 时，对大小不超过原连续统的非空 ccc 力迫可直接应用。

In a random product with as many factors as the old continuum, the ground assumption **ℵ₁ < 𝔟 = 𝔠** gives **𝔰 = ℵ₁ < 𝔞 = 𝔟 = 𝔠**. The proof constructs a new family of names. It requires no indestructibility assumption about a specified ground MAD family.
对因子数等于原连续统的随机乘积，在基模型满足 ℵ₁ < 𝔟 = 𝔠 时得到上述严格分离。证明在布尔代数内构造名称族，无需假定某个基模型 MAD 族保持极大性。

## Ultrafilters and independence · 超滤与独立族

The same computation applies to both Cohen and random products for κ ≥ ℵ₁ with κ^ℵ₀ = κ, giving **𝔯 = 𝔲 = 𝔦 = 𝔠 = κ** in Boolean name semantics. The calculation needs a common splitter for every list of fewer than κ infinite names and at most κ subset names. It uses no regularity assumption on κ.
Cohen 乘积与随机乘积共用同一证明。对每个小于 κ 的无限集名称族，需要一个同时分裂所有成员的名称。另需全部子集名称的数量至多为 κ。

* [Ultrafilter bases](../InfinitaryCombinatorics/Forcing/UltraNames.lean) use exact inclusion. Start with all cofinite tails and take a maximal directed family of forced infinite sets. If a region remains undecided, intersect each member with the proposed set on that region. The tail condition keeps the intersections infinite. [The lower bound](../InfinitaryCombinatorics/Forcing/UltraValues.lean) rules out decision on any positive condition for one common splitter.
  超滤基从余有限尾段出发作极大扩张。决定一个集合时允许不同条件选取不同基成员。较小的候选族连共同分裂集都无法决定。
* [Independence](../InfinitaryCombinatorics/Forcing/IndependentNames.lean) tests disjoint finite combinations, including the empty combination. [The successor step](../InfinitaryCombinatorics/Forcing/IndependentExtension.lean) copies the scheduled name where it splits every previous cell and mixes in a common splitter elsewhere. Thus the enlarged family is independent and that name can no longer split all cells anywhere. [Recursion on the initial ordinal](../InfinitaryCombinatorics/Forcing/IndependentValues.lean) handles every name. The lower bound applies the splitting property to the set of cells.
  对每个候选名称，在它能分裂全部旧组合的区域取它自身，其余区域取共同分裂集。超限递归遍历全部名称，极限处只需处理有限组合。下界把小独立族的全部组合同时分裂。
* Over the two truth values of `Prop`, [the base](../InfinitaryCombinatorics/Forcing/UltraGround.lean) and [maximal independence](../InfinitaryCombinatorics/Forcing/IndependentGround.lean) agree with the native ideal and finite-intersection definitions. 在二值代数上两种定义都能还原为原生定义。

## Tail comparisons · 最终关系的模型取值

For κ ≥ ℵ₁ and κ^ℵ₀ = κ, each entry is the pair **(bounding, dominating)** of the indicated relation on partition names. These are relational characteristics. A separate Boolean comparison is needed to identify an ideal characteristic in an extension.
以下每格顺序为关系系统的无界数、支配数。假定 κ ≥ ℵ₁ 且 κ^ℵ₀ = κ。在扩张内转为理想不变量还要另证对应关系。

| Relation · 关系 | [Cohen](../InfinitaryCombinatorics/Forcing/CohenLocalization.lean) | [Random](../InfinitaryCombinatorics/Forcing/RandomLocalization.lean) |
| --- | --- | --- |
| Eventually different · 最终不同 | (ℵ₁, κ) | (κ, ℵ₁) |
| Localization, h tending to infinity · 宽度趋于无穷的局部化 | (ℵ₁, κ) | (ℵ₁, κ) |
| Anti-localization, h positive infinitely often · 无穷多个坐标宽度为正的反局部化 | (ℵ₁, κ) | (κ, ℵ₁) |

[Boolean Galois–Tukey connections](../InfinitaryCombinatorics/Forcing/NameGT.lean) compare truth values on all valid names. Reductions in both directions transport the upper witnesses and every smaller-family obstruction. [Packing finite blocks](../InfinitaryCombinatorics/Forcing/SlalomBlocks.lean) reduces anti-localization on the natural number alphabet to eventual difference for **every** ground width. Each forbidden code receives a different input coordinate. [The reverse reduction](../InfinitaryCombinatorics/Forcing/SlalomTransfer.lean) uses the increasing enumeration of positive-width coordinates. On a nontrivial algebra it exists exactly when there are infinitely many such coordinates. This gives the last row above by applying `SlalomBlocks.transfer` to each product’s `ed_values`.
布尔值 Galois–Tukey 映射对所有有效名称比较真值。双向归约同时迁移上界见证和小族下界。对自然数字母表，把每个禁用编码分配到不同输入坐标，即可从最终不同得到反局部化。非平凡布尔代数上，反方向恰好要求宽度在无穷多个坐标为正。若只有有限多个，任意响应都最终避开禁集。

[Ground interpretation](../InfinitaryCombinatorics/Forcing/EDSlaloms.lean) gives the native relational equivalence and a name in eventually different forcing that avoids every ground slalom of the chosen width. The name can depend on the width. 原生等价与强制扩张中的读取共用这组映射。每个基模型宽度对应一个统一逃逸名称。

[Thin trials](../InfinitaryCombinatorics/Forcing/RandomTrials.lean) choose a response at a successful trial, with digit probabilities small enough for the given ground widths. Off the countable support of the forbidden sets, [the probability of a hit](../InfinitaryCombinatorics/Forcing/RandomCollision.lean) is at most the width times the trial probability. [Borel–Cantelli](../InfinitaryCombinatorics/Forcing/RandomAvoidance.lean) gives eventual avoidance. [Diagonal escape](../InfinitaryCombinatorics/Forcing/TailEscape.lean) defeats each member of a countable list at infinitely many coordinates. [Countable exceptions](../InfinitaryCombinatorics/Forcing/TailFamilies.lean) give the shared cardinal bounds.
随机试验的成功概率按基模型给定的宽度选取，使碰撞概率之和有限。每个新禁集名称只有可数多个例外坐标。可数族的对角逃逸及反方向的基数估计同时适用于两种力迫。

Even [one random factor](../InfinitaryCombinatorics/Forcing/RandomSlalom.lean) is bounding and fails both Laver and Sacks capture for every width. For each fixed width a single name eventually avoids every ground slalom of that width. 单个随机因子已经给出有界但没有 Laver 性质的例子。每个固定宽度都有一个统一逃逸名称。

## Localization forcing · 局部化力迫

For any ground width h tending to infinity, [conditions](../InfinitaryCombinatorics/Forcing/Localizer.lean) reserve twice the size of the finite family at every future coordinate. This allows two conditions with the same stem to merge even if h decreases locally. The forcing is σ-linked, hence Knaster and ccc. [Prefix names](../InfinitaryCombinatorics/Forcing/PrefixNames.lean) also handle the constant digit types used for Hechler and eventually different forcing.
对任意趋于无穷的宽度 h，条件在所有未来坐标预留有限函数族大小两倍的空间。同前缀的两个条件总可合并，不要求 h 单调。因而力迫是 σ-linked，满足 Knaster 和 ccc。依坐标变化的前缀名称也供 Hechler 和最终不同力迫使用。

[The generic slalom](../InfinitaryCombinatorics/Forcing/LocalizerNames.lean) eventually captures each ground function. Its coordinatewise maximum dominates them all, ruling out both ω^ω-bounding and σ-Fréchet-linkedness. Size at most 𝔠 and ccc give the old continuum via `CCC.continuum`. Under ground CH one step gives 𝔟 = 𝔡 = 𝔠 = ℵ₁.
泛型窄集序列最终捕获每个基模型函数。逐坐标取最大值得到支配实数，故该力迫既不保持有界性，也不是 σ-Fréchet-linked。单步保持连续统大小，基模型满足 CH 时得到上述三个取值。

[Centered pieces](../InfinitaryCombinatorics/Forcing/CenteredCapture.lean) each yield one ground slalom of the same width. Any finite collection of values required at a coordinate must fit a single possible digit. Hence a cover by fewer than θ centered pieces gives θ-goodness for capture, and diagonal escape rules out a σ-centered cover of this forcing.
每个中心化子集在每个坐标强制要求的值都能放进一个宽度为 h 的槽中。因此少于 θ 个中心化子集的覆盖给出捕获关系的 θ-goodness。对角逃逸排除了局部化力迫的可数中心化覆盖。

## Comparison and model interfaces · 比较与模型接口

1. Boolean name estimates → a verified interpretation in the chosen extension semantics → value tables with matching lower and upper bounds. 布尔值估计在指定模型接口下需要解释定理。
2. Relate the Boolean comparison to forcing names for general quotient posets. Countable support preservation requires separate fusion or properness arguments. 仍需接通一般商偏序名称的解释，并另证可数支撑保持。
3. [Countable-support bounding](../Forcing/CountableSupport/BoundIteration.lean) and [Sacks and Silver values](../InfinitaryCombinatorics/Forcing/Boolean/ConcreteDiagrams.lean) use properness and fusion. 可数支撑迭代通过 proper 性与融合保持有界性。
4. [Matrix coherence](../Forcing/CountableSupport/MatrixCoherence.lean) and [Cichoń’s maximum](../Forcing/CountableSupport/CichonMaximum.lean) have separate object-theory entries. The [ccc construction](../Forcing/CountableSupport/MaximumBuild.lean) works in ZFC. 矩阵相容性和最大分离各有对象理论入口，ccc 构造不需要大基数假设。
5. [𝔭 = 𝔱](Invariants.md) follows from finite selection and interpolation in both the main library and [object ZFC](../Forcing/CountableSupport/TowerEquality.lean). The earlier comparisons remain independent of the equality. 主库和对象 ZFC 都用有限选择与插值证明反向界，先前的比较不依赖该等式。

## Laver and localization / Laver 与定位力迫

Read [trees](../InfinitaryCombinatorics/Forcing/Laver.lean) → [pure refinement](../InfinitaryCombinatorics/Forcing/LaverDecision.lean) → [fusion](../InfinitaryCombinatorics/Forcing/LaverFusion.lean).
Finite decisions give the [Laver property](../InfinitaryCombinatorics/Forcing/LaverReading.lean).
Countable predense refinements give [properness](../InfinitaryCombinatorics/Forcing/LaverValues.lean).
The [generic branch](../InfinitaryCombinatorics/Forcing/LaverReal.lean) dominates every ground function.

For [localization](../InfinitaryCombinatorics/Forcing/LocalizerValues.lean), residues of the row maxima witness failure of the Laver property at every width. Under ground CH each single step has both ends of the relations in `BaireSlalomValues`, `SplittingValues` and `FamilyValues` equal to ℵ₁, subject to the stated width conditions.

Laver 树经纯加细与融合给出 Laver 性质和 proper 性，泛型枝支配每个地模型函数。
定位力迫 允许任意趋于无穷的宽度。用新行最大值的余数构造有界名字，证明每个指定宽度的 Laver 性质均失败。
两种单步力迫的 invariants_ch 均在地模型 CH 下给出 𝔟、𝔡、𝔯、𝔰、ω-分裂数、𝔞、𝔲、𝔦 及最终不同、定位、反定位关系的两端取值 ℵ₁。宽度条件见 BaireSlalomValues。连续统的覆盖与保持见 ProperOnClub.continuum，分别代入 Laver.properOnClub 和定位力迫的 ccc 推论。
### Successors and long limits · 后继步与长极限

* [Prefix reading](../InfinitaryCombinatorics/Forcing/RelativePrefix.lean) → [Laver trees](../InfinitaryCombinatorics/Forcing/RelativeLaver.lean) → [domination](../InfinitaryCombinatorics/Forcing/LaverSuccessor.lean). Each old name determines a pruning. 每个前阶段实数名字决定一次剪枝，各节点仍有无穷多个直接后继。
* [Relative localization](../InfinitaryCombinatorics/Forcing/RelativeLocalizer.lean) → [chain conditions](../InfinitaryCombinatorics/Forcing/LocalizerChain.lean). Equal stems over compatible bases amalgamate. This gives ccc over ccc and σ-linkedness over σ-linkedness. 前缀相同且底条件相容时可合并有限承诺，由此分别传递两种链条件。
* [Collect names](../InfinitaryCombinatorics/Forcing/LongDomination.lean) → [escape via ceilings](../InfinitaryCombinatorics/Forcing/LongSlalom.lean) → [transport](../InfinitaryCombinatorics/Forcing/LongResponses.lean) → [values](../InfinitaryCombinatorics/Forcing/LongLaverLocalizer.lean). For either forcing, 𝔟 = 𝔡 = cf(I). For localization both ends of capture at the forcing width also equal cf(I). 两种力迫均得到支配关系两端的取值，定位力迫还给出了相同宽度下捕获关系两端的取值。

These Boolean calculations require `LongLimit` (injective nested stage maps with dense union, uncountable cofinality and the chain condition at that cofinality) and commuting maps from the corresponding successor algebras. For 𝔠 = |I| also assume CH, proper stages of size at most the ground continuum and regular |I| = cf(I).
上述布尔值计算要求阶段映射单射、像递增且并稠密、共尾性不可数、极限满足相应链条件，并给出后继代数到极限的交换映射。连续统结论另需 CH、各阶段 proper 且大小不超过地模型连续统、指标大小正则且等于其共尾数。具体支撑迭代须另行验证这些条件。

[Order projections](../InfinitaryCombinatorics/Forcing/ProjectedSupport.lean) give a second entry point. The [ω₂ applications](../InfinitaryCombinatorics/Forcing/AlephTwoValues.lean) derive the limit hypotheses from commuting truncations, countable support bounds and small stages under CH. They require projections onto the two-step orders and proper earlier stages for Laver or ccc earlier stages for localization.
也可从偏序投影出发。ω₂ 应用由相容的截断映射、可数支撑界和 CH 下的小阶段推出极限条件。还需投影到两步偏序，Laver 情形要求前阶段 proper，定位情形要求前阶段 ccc。
