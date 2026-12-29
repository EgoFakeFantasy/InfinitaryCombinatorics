# Filters and ideals · 滤子与理想

The public import is `InfinitaryCombinatorics`. Use `InfinitaryCombinatorics.SetIdeal` for ideals and their dual filters, and `InfinitaryCombinatorics.Invariants` for 𝔲.
统一入口为 `InfinitaryCombinatorics`。理想及其对偶滤子沿用 `InfinitaryCombinatorics.SetIdeal`，超滤子数在 `InfinitaryCombinatorics.Invariants` 下。

| Source / 源码 | Proven results / 已证内容 |
| --- | --- |
| [Blass](../InfinitaryCombinatorics/Filters/Blass.lean) | A witness for J ≤KB K goes from the base of K to the base of J. KB and RB agree if J is dual to an ultrafilter and K is proper. RK implies Tukey reducibility under reverse inclusion. / KB 见证从 K 的底集映到 J 的底集。J 对偶于超滤子且 K 为真理想时 KB 与 RB 等价。RK 推出反包含序下的 Tukey 归约。 |
| [Points](../InfinitaryCombinatorics/Filters/Points.lean) | P-ideal and P-filter duality. A free ultrafilter on ω is selective iff it is both P and Q, equivalently Ramsey for pairs. The positive direction works for every finite color type. / P 理想与 P 滤子对偶。ω 上自由超滤子的选择性、同时为 P 点和 Q 点、二元 Ramsey 性三者等价，正向适用于任意有限色。 |
| [Operations](../InfinitaryCombinatorics/Filters/Operations.lean) | A Fréchet ideal equals its double orthogonal and is nowhere tall, with both converses. Direct sums preserve P. Fubini sums, projections and product associativity reuse the existing PCF ideal. / Fréchet、等于双正交、处处非高三者等价。直和保持 P 性，Fubini 和、投影与积结合律复用 PCF 理想。 |
| [Preservation](../InfinitaryCombinatorics/Filters/Preservation.lean) | P and selectivity descend along RK, Q along RB. Products of two admissible ideals on ω fail P. Fin ⊗ Fin is tall. / P 与选择性沿 RK 向下保持，Q 沿 RB 向下保持。ω 上两个含单点的真理想之积不具 P 性。Fin ⊗ Fin 为高理想。 |
| [UltrafilterNumber](../InfinitaryCombinatorics/Filters/UltrafilterNumber.lean) | Exact-inclusion bases for free ultrafilters give 𝔯 ≤ 𝔲 ≤ 𝔠. / 用实际包含关系定义自由超滤子基，证明 𝔯 ≤ 𝔲 ≤ 𝔠。 |
| [Saturation](../InfinitaryCombinatorics/Filters/Saturation.lean) | Quotient Boolean algebra via germs of predicates, saturation as the quotient chain condition and disjoint refinement of antichains when earlier indices are below the completeness bound. / 用谓词的芽给出商布尔代数，饱和性等价于商的链条件。若每个真初段的大小低于完备性界，模理想反链可逐项取两两不交的等价代表。 |
| [Submeasure](../InfinitaryCombinatorics/Filters/Submeasure.lean) | Finite approximation, countable subadditivity and Exh ⊆ Fin. For a lower semicontinuous submeasure, Exh is a P-ideal and is tall iff singleton weights tend to zero. / 有限逼近、可数次可加性与 Exh ⊆ Fin。下半连续次测度的 Exh 是 P 理想，且 tall 当且仅当单点权趋于零。 |
| [Summable](../InfinitaryCombinatorics/Filters/Summable.lean) | Nonnegative finite weights give Fin = Exh. Properness requires exactly divergence of the total weight. / 对非负有限权，Fin = Exh，且为真理想当且仅当总权发散。 |
| [Density](../InfinitaryCombinatorics/Filters/Density.lean) | The supremum of initial segment ratios gives a submeasure. Its Exh consists precisely of the sets of asymptotic density zero and is a proper tall P-ideal. / 初段比例的上确界给出次测度，其 Exh 恰好由自然密度为零的集合组成，是真 tall P 理想。 |
| [Borel](../InfinitaryCombinatorics/Filters/Borel.lean) | Explicit closed pieces in Cantor space give Fσ for Fin and Fσδ for Exh. Hence Exh is analytic and coanalytic. / 在 Cantor 空间显式给出闭集分解，Fin 属于 Fσ，Exh 属于 Fσδ，因而 Exh 既解析又共解析。 |
| [TukeyMaximum](../InfinitaryCombinatorics/Filters/TukeyMaximum.lean) | Binary products give joins of nonempty directed types. On every infinite X, an independent family yields a uniform ultrafilter of the type of finite subsets of 𝒫(X), above all filters on X. / 非空有向集的积给出 Tukey 上确界。对任意无限 X，从独立族构造一致超滤子，其型等于 𝒫(X) 上的有限子集序，支配 X 上的一切滤子。 |
| [TukeyProduct](../InfinitaryCombinatorics/Filters/TukeyProduct.lean) | With a free first filter F on ω and proper second filter G, the Fubini product has type F × G^ω. A Fubini square has type F iff F dominates its countable power. / 首滤子 F 是 ω 上的自由滤子、G 为真滤子时，Fubini 积的型为 F × G^ω。Fubini 平方与 F 同型当且仅当 F 支配自己的可数幂。 |

Properness is a separate predicate. The converse representation of every analytic P-ideal as Exh and the existence of special ultrafilters are separate problems.

真性是独立谓词。将任意解析 P 理想表示成 Exh 的逆向定理、特殊超滤子的存在性仍待证明。

[Blass](https://www.math.cmu.edu/~eschimme/Appalachian/BLASS.pdf) · [Ultrafilters and the Katětov order](https://matmor.unam.mx/~oguzman/ultrasurvey.pdf) · [Cardinal characteristics / 基数不变量](Invariants.md).

## Fréchet exhaustion ideals / Fréchet 型耗竭理想

For a lower semicontinuous submeasure φ, the orthogonal of Exh(φ) consists of the sets on which singleton masses are bounded away from zero outside a finite set. Its double orthogonal contains exactly the sets on which those masses tend to zero. A summable subideal built from the same singleton masses has the same orthogonal.

对下半连续次测度 φ，Exh(φ) 的正交理想由单点质量除有限例外外有正下界的集合组成。双正交理想中的集合恰好使单点质量在其上趋于零。用这些质量构造的可和子理想具有相同的正交理想。

- [ExhaustionOrthogonal](../InfinitaryCombinatorics/Filters/ExhaustionOrthogonal.lean) → [FrechetRows](../InfinitaryCombinatorics/Filters/FrechetRows.lean) → [FrechetRepresentation](../InfinitaryCombinatorics/Filters/FrechetRepresentation.lean). For a Fréchet ideal J on ω, admitting an Exh presentation is equivalent to being finite on each fibre of some map r from ω to ω. The reverse construction uses weights 1/(r(i)+1). / 对 ω 上的 Fréchet 理想，具有 Exh 表示等价于小集恰好是与某个分块的每一行交有限的集合。反向构造取每行权重的上确界。
- [FrechetBasis](../InfinitaryCombinatorics/MAD/FrechetBasis.lean). The same condition is equivalent to J⊥ having a countable basis for inclusion. In the row presentation J⊥ consists of sets supported on finitely many rows. / 这也等价于正交理想 J⊥ 按包含关系有可数基。分块表示下，J⊥ 正是能被有限多行覆盖的集合。
- [FrechetClassification](../InfinitaryCombinatorics/Filters/FrechetClassification.lean) → [FrechetFSigma](../InfinitaryCombinatorics/MAD/FrechetFSigma.lean). Finitely many infinite rows give the Fσ case, a restriction of Fin. Infinitely many give an actual bijection with the ideal on ω × ω of sets finite in every row. The latter fails P⁺, witnessed by the decreasing row tails. / 只有有限多行无限时，所得理想是 Fin 的局部化，属于 Fσ。若有无限多行无限，则通过实际双射得到 ω × ω 上逐行有限的理想，递减的行尾序列见证 P⁺ 失败。

For Fréchet Exh ideals, Fσ is also equivalent to countable generation of the ideal itself. With admissibility it is equivalent to each of the library's positive-tree and FIN-selectivity properties. / 对 Fréchet 型 Exh 理想，Fσ 也等价于理想本身可数生成。若理想真且包含所有有限集，还分别等价于库中的正树性质和 FIN 选择性。

These equivalences use a supplied or constructed Exh presentation. They require no general representation theorem for analytic P-ideals. / 这里的 Exh 表示由假设给出或由分块构造，未用一般解析 P 理想表示定理。

## Summable ideals in the Katětov order / 可和理想的 Katětov 谱

[Theorem 1 and Corollary 1 of Guzmán-González and Meza-Alcántara](https://www.matmor.unam.mx/~oguzman/Katetovstructural.pdf#page=2) concern the order of tall summable ideals. The map here takes a class in 𝒫(ω)/Fin to a proper tall summable ideal. The same map reflects inclusion, Katětov–Blass and Katětov reducibility. In particular all parameters work, including the bottom and top classes.

同一个映射把 𝒫(ω)/Fin 嵌入真且高的可和理想。它同时保持和反映理想包含、Katětov–Blass 归约与 Katětov 归约。即使输入是最小元或最大元，也得到严格正、非增、趋零且总和发散的权重。

- [SummableComparison](../InfinitaryCombinatorics/Filters/SummableComparison.lean) · `summable_uniform_fiber_tail` bounds all fibres after a single truncation. / 删去同一有限初段，统一控制归约映射的全部纤维。
- [SummableScale](../InfinitaryCombinatorics/Filters/SummableScale.lean) → [SummableCoding](../InfinitaryCombinatorics/Filters/SummableCoding.lean) → [SummableSpectrum](../InfinitaryCombinatorics/Filters/SummableSpectrum.lean). Odd blocks encode the set, even blocks guarantee divergence. On a block coded differently, split the image at the left endpoint. The short part has a uniform pullback bound, and all the long parts fit into one small set. / 奇数块编码集合，偶数块保证发散。按块的左端点切开像集，低处的原像有统一估计，高处的像合起来仍属同一小集。
- [SummableQuotient](../InfinitaryCombinatorics/Filters/SummableQuotient.lean) → [SummableLattice](../InfinitaryCombinatorics/Filters/SummableLattice.lean). The ideal descends to the germ quotient. Binary meets and joins are preserved for **inclusion**. / 在商上定义理想，并证明按**包含序**保持二元交与生成并。
- [DominationQuotient](../InfinitaryCombinatorics/Filters/DominationQuotient.lean) → [SummableChains](../InfinitaryCombinatorics/MAD/SummableChains.lean). Subgraphs and their complements carry the existing increasing envelope to strict chains of length 𝔟 in both directions. / 函数下图及其补集把已有递增包络送到长度为 𝔟 的严格升链和降链。
- [SummableAntichain](../InfinitaryCombinatorics/MAD/SummableAntichain.lean) · `summable_antichain_of_ad` preserves the cardinality of any almost disjoint family, giving an antichain of size 𝔠. / 任意几乎不交族给出等势的 Katětov 反链，特别地可取连续统大小。

## Row powers and the Katětov spectrum / 逐行乘积与 Katětov 谱

For a bijection e from ω to ω × ω, `rowPower e J` transports {∅} ⊗ J back to ω. Every row of a small set must belong to J. The row power preserves and reflects the P-ideal property and hereditary Cantor FinBW. For an admissible J the tails of the row partition have no positive pseudointersection.

给定双射 e ∶ ω → ω × ω，`rowPower e J` 把 {∅} ⊗ J 搬回 ω。要求每一行都属于 J，不允许例外行。这个操作保持并反映 P-理想性质和遗传的 Cantor FinBW。若 J 是包含所有有限集的真理想，行尾序列没有正伪交。

- [RowPower](../InfinitaryCombinatorics/Filters/RowPower.lean) → [Reductions](../InfinitaryCombinatorics/Filters/RowPowerReductions.lean) + [P-ideals](../InfinitaryCombinatorics/Filters/RowPowerPIdeal.lean). The map (i,j) ↦ max(i,j) is finite-to-one. The zero row gives the reverse Katětov–Blass map. / 坐标最大值给出有限对一的 Rudin–Blass 归约，第零行提供反向 Katětov–Blass 归约。
- [FiniteCodes](../InfinitaryCombinatorics/Filters/FiniteCodes.lean) + [FiniteBlocksRB](../InfinitaryCombinatorics/MAD/FiniteBlocksRB.lean) → [RowPowerComplexity](../InfinitaryCombinatorics/MAD/RowPowerComplexity.lean). For admissible Fσ ideals, finite blocks witness Fin ≤RB J. Every Fσ set of Cantor space continuously reduces to the codes of J, and every Fσδ set reduces to the codes of its row power. / 对可容许 Fσ 理想，按有限块归约 Fin。Cantor 空间上任意 Fσ 集可连续归约到 J 的编码，任意 Fσδ 集可连续归约到逐行乘积的编码。
- [Borel upper bound](../InfinitaryCombinatorics/MAD/RowPowerBorel.lean) + [Diagonal lower bound](../InfinitaryCombinatorics/MAD/RowPowerDiagonal.lean). The latter codes are Fσδ and have no Gδσ presentation. / 逐行乘积的编码是 Fσδ，对角论证排除了任何 Gδσ 表示。
- [Positive restrictions](../InfinitaryCombinatorics/MAD/RowPowerPositive.lean) → [PairedSpectrum](../InfinitaryCombinatorics/MAD/PairedSpectrum.lean). Each summable representative in the quotient embedding has a partner strictly above it in the Rudin–Keisler order and equivalent in the Katětov–Blass order. The partners of a continuum antichain are again incomparable under arbitrary Katětov reductions. / 商嵌入中每个可和理想的逐行乘积都在 Rudin–Keisler 序中严格更高，二者在 Katětov–Blass 序中等价。连续统大小的 Katětov 反链由此给出同样大小的另一条反链。
- [Fréchet classification](../InfinitaryCombinatorics/MAD/FrechetComplexity.lean). For Fréchet Exh(φ) with lower semicontinuous φ, Gδσ is equivalent to Fσ. Every remaining case is Fσδ-complete under continuous reductions on Cantor space. / 对下半连续次测度给出的 Fréchet 耗竭理想，Gδσ 等价于 Fσ。其余情形在 Cantor 空间的连续归约下均为 Fσδ 完全。

## Finite supports modulo an ideal / 模理想的有限支撑

Let J be an ideal and A an almost disjoint family modulo J. The support of X consists of the members of A meeting X in a J-positive set. In the ideal generated by J and A, it is the least finite cover modulo J. With maximality, finite support alone characterizes membership. Without maximality one must also test the uncovered remainder. / 设 A 模 J 几乎不交。X 的支撑由与 X 的交为 J 正集的成员组成。若 X 属于 J 与 A 生成的理想，该支撑就是模 J 最小的有限覆盖。极大时，支撑有限等价于属于生成理想。没有极大性时还需检验未覆盖的余集。

- [ModuloSupport](../InfinitaryCombinatorics/MAD/ModuloSupport.lean) → [ModuloSupportOrder](../InfinitaryCombinatorics/MAD/ModuloSupportOrder.lean) → [ModuloBlocks](../InfinitaryCombinatorics/MAD/ModuloBlocks.lean). A fixed Rudin–Blass map lifts all ordinary AD families, preserving size and computing inverse-image supports. Every admissible Fσ ideal on ℕ has a maximal family of size 𝔠, obtained by extending a lifted family. / 同一有限对一映射可提升所有普通 AD 族，保持大小并计算逆像支撑。对 ℕ 上任意真且包含所有有限集的 Fσ 理想，提升后再扩张得到大小为 𝔠 的极大族。
- [ModuloSupportBorel](../InfinitaryCombinatorics/MAD/ModuloSupportBorel.lean) → [ModuloKatetov](../InfinitaryCombinatorics/MAD/ModuloKatetov.lean). Test a Katětov map in either direction. On continuous families of small sets, hitting one generator is Gδ and containment of the support in any fixed countable set is Fσ when J is Fσ. / 逐映射判别两个方向的 Katětov 归约。若 J 是 Fσ 理想，对连续参数化的小集族，命中一个生成元是 Gδ 条件，支撑落在指定可数族内是 Fσ 条件。

## Generalized MAD families and P-ideals / 广义 MAD 族与 P-理想

For an admissible P-ideal J on ℕ, exactly one of the following holds. If J fails P⁺ it has a countably infinite maximal family of pairwise disjoint positive sets. If J has P⁺ every infinite maximal almost disjoint family modulo J has size at least 𝔟. For a proper Exh(φ) of a lower semicontinuous submeasure these cases correspond to failure and truth of Fσ, respectively. / 对 ℕ 上包含所有有限集的真 P-理想 J，有两种互斥情形。P⁺ 失败时存在由两两不交正集组成的可数无限极大族。有 P⁺ 时，任一模 J 无限极大几乎不交族的大小至少为 𝔟。对下半连续次测度 φ 的真耗竭理想 Exh(φ)，这两种情形分别对应非 Fσ 和 Fσ。

- [Diagonal](../InfinitaryCombinatorics/MAD/ModuloDiagonal.lean) → [Countable](../InfinitaryCombinatorics/MAD/ModuloCountable.lean) → [Refinement](../InfinitaryCombinatorics/MAD/ModuloRefinement.lean). A positive set for the generated ideal can be refined against a countable family using P⁺ alone. The refinement has **finite** intersection with each member. / 对可数族，在可容许性之外只用 P⁺ 即可把生成理想的正集细化为 J 正集，与每个成员的交都有限。
- [Recursion](../InfinitaryCombinatorics/MAD/ModuloRecursion.lean) → [Multiplicity](../InfinitaryCombinatorics/MAD/ModuloMultiplicity.lean) → [Construction](../InfinitaryCombinatorics/MAD/ModuloConstruction.lean). Under CH, every countably infinite seed modulo an admissible Fσ ideal extends to a completely separable MAD. Under 𝔟 = 𝔠 and the additional P-ideal hypothesis, any infinite seed of size below 𝔠 works. Each positive set for the final generated ideal contains 𝔠 many whole members. / CH 下，模任一可容许 Fσ 理想的可数无限几乎不交族都可扩张为完全可分 MAD。若另有 P-理想条件，在 𝔟 = 𝔠 下允许任意大小小于 𝔠 的无限种子。最终生成理想的每个正集都完整包含 𝔠 多个成员。
- [ModuloPMap](../InfinitaryCombinatorics/MAD/ModuloPMap.lean). A Katětov map from a P-ideal needs only countably many generators of the target. With an admissible base and a finite-to-one map, finitely many suffice. The same function works after thinning. / 从 P-理想出发的 Katětov 映射只需目标的可数多个生成元。若目标底理想可容许且映射有限对一，只需有限多个。缩减后原映射仍然见证归约。
- [ModuloCategory](../InfinitaryCombinatorics/MAD/ModuloCategory.lean). For an Fσ base, countably many possible labels give local finite bounds on a dense open set in a Baire parameter space. Even a single possible label need not be locally constant. / 底理想为 Fσ 时，在 Baire 参数空间上，连续小集族若只用可数多个支撑指标，则在稠密开集上局部有有限界。即使只有一个可能指标，支撑也可处处不局部常值。

## Finite supports and compact partitions / 有限支撑与紧划分

[CompactPartition](../InfinitaryCombinatorics/Invariants/CompactPartition.lean) defines 𝔞_T as the least size of a partition of Baire space into nonempty compact sets, with 𝔡 ≤ 𝔞_T ≤ 𝔠. / 𝔞_T 是把 Baire 空间划分成非空紧集所需的最小基数，满足 𝔡 ≤ 𝔞_T ≤ 𝔠。

- [Fusion](../InfinitaryCombinatorics/MAD/SupportFusion.lean) → [Partition](../InfinitaryCombinatorics/MAD/SupportPartition.lean) → [Threshold](../InfinitaryCombinatorics/MAD/SupportThreshold.lean). For finite supports on a Polish space, assume that hitting a given label is Gδ and containment in a given finite set is Fσ. The total support is countable or has size at least 𝔞_T. [Sharpness](../InfinitaryCombinatorics/MAD/SupportSharp.lean) is for abstract singleton supports. [Multiplicity](../InfinitaryCombinatorics/MAD/SupportMany.lean) gives Cantor families of witnesses for at least 𝔞_T labels when the total is uncountable and below 𝔠. / 在 Polish 空间上，若有限支撑命中某个指标是 Gδ 条件，包含于指定有限集是 Fσ 条件，则总支撑至多可数或至少有 𝔞_T 大小。抽象单点支撑可达到此下界。总支撑不可数且小于 𝔠 时，至少 𝔞_T 个指标各自有一族由 Cantor 空间连续单射参数化的见证。
- [Refinement](../InfinitaryCombinatorics/MAD/SupportRefinement.lean). For a family A almost disjoint modulo an admissible Fσ ideal J, let Z be positive for the generated ideal with fewer than 𝔞_T active generators. One J-positive subset of Z is J-orthogonal to every output of a continuous Polish family whose traces on Z are small for the generated ideal. / 对模可容许 Fσ 理想 J 的几乎不交族 A，若生成理想正集 Z 的活跃生成元少于 𝔞_T 个，则对任意连续 Polish 参数族，只要每个输出在 Z 上的迹都属于生成理想，就能在 Z 中统一选出与所有输出模 J 正交的 J 正集。
- [Analytic maps](../InfinitaryCombinatorics/MAD/ModuloAnalyticMap.lean). If |A| < 𝔞_T, a Katětov map from an analytic ideal to the generated ideal works unchanged with a countable subfamily of A. In particular the generated ideal is nonanalytic when A is uncountable in that range. / 若 |A| < 𝔞_T，从解析理想到生成理想的 Katětov 映射保持不变即可将生成族缩到可数。特别地，在此范围内 A 不可数时生成理想不解析。

## Positive refinement and closed relations / 正集细化与闭关系

- [P⁺ after adjoining generators](../InfinitaryCombinatorics/MAD/ModuloPPlus.lean). If J is admissible and P⁺, adjoining **any** family A almost disjoint modulo J preserves P⁺. One may avoid a countable subfamily with finite intersections and still be positive for J + A. The strengthened [Polish refinement](../InfinitaryCombinatorics/MAD/SupportRefinement.lean) retains this positivity too. / 可容许 P⁺ 理想 J 加入任意模 J 几乎不交族 A 后仍有 P⁺。避开指定可数子族时，交集能做到有限，所得集合仍在 J + A 下为正。Polish 参数情形的加强版也保留该正性。
- [Closed sets](../InfinitaryCombinatorics/MAD/ClosedCrowded.lean) → [Sparse covers](../InfinitaryCombinatorics/MAD/SupportClosedCopy.lean) → [Weight bound](../InfinitaryCombinatorics/MAD/SupportHeredity.lean). Assume that every nonempty countable closed set in a metrizable parameter space has an isolated point. If containment of a finite support in any given finite set is Fσ and the total support has size below 𝔡, its size is bounded by any infinite bound on the size of a basis. [Compact reflection](../InfinitaryCombinatorics/MAD/SupportReflection.lean) gives a Cantor witness above the weight in the completely metrizable case. / 可度量参数空间中每个非空可数闭集若都有孤立点，则仅用有限支撑的有限上界测试为 Fσ 这一条件，即可把小于 𝔡 的总支撑压到任一无限的基大小上界以内。在完全可度量空间中，超过权的情形可在一个 Cantor 副本上见证。
- [Relations](../InfinitaryCombinatorics/MAD/ModuloClosedRelation.lean). With an admissible Fσ base and a countable basis as above, an Fσ relation with small traces on Z needs at least 𝔡 active generators across the traces to hit every (J + A)-positive subset of Z positively modulo J. For analytic output families, fewer than 𝔞_T active generators on Z suffice for simultaneous avoidance. / 在上述第二可数情形和可容许 Fσ 底理想下，若 Fσ 关系的每个输出在 Z 上的迹都属于 J + A，而它能模 J 正命中 Z 的每个生成理想正子集，则这些迹合计至少动用 𝔡 个生成元。对解析输出族，Z 上的活跃生成元少于 𝔞_T 即可统一回避。

## Local block tests and simultaneous avoidance / 局部块测试与统一回避

[BlockPresentation](../InfinitaryCombinatorics/MAD/BlockPresentation.lean) takes a locally finite sequence of finite blocks. A set is small if it passes one level on all blocks. The tests are hereditary and increase with the level. They include Fin and the [bounded-width ideal](../InfinitaryCombinatorics/MAD/BlockWidth.lean) even for overlapping blocks. / 取一列局部有限的有限块，允许重叠。小集须在每个块上通过同一层的测试。测试对取子集封闭，并随层数递增。有限集理想和有界宽度理想都满足这些条件。

- [Deleting open sets](../InfinitaryCombinatorics/MAD/PositiveOpenKernel.lean) → [Separating traces](../InfinitaryCombinatorics/MAD/BlockSelection.lean) → [Exceptions](../InfinitaryCombinatorics/MAD/BlockExceptions.lean) → [Baire argument](../InfinitaryCombinatorics/MAD/PositiveKernelTest.lean). Let A be almost disjoint modulo such an admissible J. Let Z be positive for J + A. Use any second countable parameter space whose closed subspaces are Baire. Require only open membership tests and that each output has small trace on Z for J + A. Then some subset Y of Z remains positive for J + A and meets **every** output in a J-small set. There is no size bound on A or on the support of Z. / 设 J 为有上述表示的可容许理想，A 模 J 几乎不交，Z 在 J + A 下为正。参数空间第二可数且每个闭子空间都是 Baire 空间。只要求每个坐标的归属条件是开集，且每个输出在 Z 上的迹属于 J + A。则存在同一个 Y ⊆ Z，在 J + A 下仍正，与每个输出的交都属于 J。这里不限制 A 的大小或 Z 的支撑大小。
- [Ordinary AD](../InfinitaryCombinatorics/MAD/OrdinaryAvoidance.lean) and [width](../InfinitaryCombinatorics/MAD/BlockWidthAvoidance.lean). An infinite MAD family cannot be the range of such a parametrization. For ordinary AD and bounded width, inactive generators can be discarded. The resulting width bound depends on the output and holds on all blocks. / 无限 MAD 族不能是这类参数化的值域。普通 AD 族与有界宽度理想配合时，可先删去不活跃的生成元。对每个输出，所得的交宽度界在所有块上统一，不同输出可用不同的界。

## Closed copies of ℚ and multiple outputs / 有理数空间的闭副本与多值输出

- [Complete Baireness](../InfinitaryCombinatorics/MAD/CompletelyBaire.lean) → [Relations](../InfinitaryCombinatorics/MAD/ClosedTraceAvoidance.lean). For the block presentations above and a second countable completely Baire metrizable parameter space, the same avoidance theorem works for an Fσ relation with arbitrarily many outputs per parameter. No cardinal bound on supports is required. / 对前述块测试理想和第二可数、可度量且每个闭子空间都是 Baire 空间的参数空间，统一回避定理还适用于每个参数可有任意多个输出的 Fσ 关系，无须支撑大小限制。
- [Closed crowded sets](../InfinitaryCombinatorics/MAD/ClosedCrowdedMAD.lean) → [Orienting bits](../InfinitaryCombinatorics/MAD/CantorOrientation.lean) → [Order topology](../InfinitaryCombinatorics/MAD/CantorRationals.lean) → [MAD application](../InfinitaryCombinatorics/MAD/ClosedRationalMAD.lean). Every infinite MAD family contains a copy of ℚ **closed relative to the family of codes**. This also holds for infinite maximal families modulo an admissible ideal with the block presentation above. More generally a family of codes with small traces on a positive set and positive hits on every further positive subset contains such a copy. / 每个无限 MAD 族都包含一个与 ℚ 同胚且在该族的编码空间中相对闭的子空间。对上述可容许块测试理想上的无限极大模几乎不交族也成立。更一般地，只需一族编码在某个正集上的迹都属于生成理想，而且能模底理想正命中每个进一步的生成理想正子集。

## Analytic predecessors and strict extensions / 解析前驱与严格扩张

For ideals I and J, a map witnessing I ≤K J pulls each I-small set back to a J-small set. All of the following comparisons keep the analytic ideal on the **left**. / 当 I ≤K J 时，见证映射把 I 中小集拉回为 J 中小集。下列比较中的解析理想始终放在左侧。

- [Analytic pullbacks](../InfinitaryCombinatorics/MAD/AnalyticTraceAvoidance.lean) → [Localization](../InfinitaryCombinatorics/MAD/AnalyticSpectrum.lean). A reduction of an analytic ideal to a positive restriction of J + A works with the same map on a further positive restriction of J. For the block presentations above, an analytic family almost disjoint modulo J always has a positive orthogonal refinement on any (J + A)-positive set. / 对上述块测试理想，解析理想到 J + A 的正限制的归约，可保持原映射，在进一步正限制上把目标换成 J。若几乎不交族本身可解析编码，每个生成理想正集都有与全族模 J 正交的正细化。
- [Separation](../InfinitaryCombinatorics/MAD/BlockSpectrumSeparation.lean) → [Maximality](../InfinitaryCombinatorics/MAD/BlockMaximality.lean). A maximal extension of a locally finite bounded-width ideal does not reduce to any proper width ideal on finite blocks. For disjoint blocks and a proper base, nonmaximality even gives a bijective reduction to the base. / 局部有限块宽度理想加入极大模几乎不交族后，不能 Katětov 归约到任何由有限块给出的真宽度理想。若块两两不交且底理想为真，族不极大时甚至存在回到底理想的双射归约。
- [Spectrum](../InfinitaryCombinatorics/MAD/BlockAnalyticSpectrum.lean) → [Dyadic example](../InfinitaryCombinatorics/MAD/DyadicWidthSpectrum.lean). For disjoint finite blocks, the proper extension and all its positive restrictions have the same analytic predecessors as the base for Katětov, Katětov–Blass and bijective reductions. In the case of Fin, analytic admissible Katětov predecessors of a positive restriction of an ordinary AD ideal are precisely the non-tall ones. The intervals [n,2n] give a concrete strict extension of a tall Fσ ideal, with 𝔠 generators, preserving P⁺ and all three analytic comparisons. / 对两两不交的有限块，真扩张及其正限制在 Katětov、Katětov–Blass 和双射归约下都与底理想有相同的解析前驱。对普通 AD 理想的正限制，可容许的解析 Katětov 前驱恰是非高理想。区间 [n,2n] 给出高 Fσ 理想的一个严格扩张，有 𝔠 个生成元，保持 P⁺ 和三种解析前驱比较。

## Exact Cantor tests / Cantor 空间中的精确原像

[Kernel](../InfinitaryCombinatorics/MAD/TraceKernel.lean) →
[Common block tests](../InfinitaryCombinatorics/MAD/CommonBlockTests.lean) →
[Selection](../InfinitaryCombinatorics/MAD/TraceSelection.lean) →
[Coding](../InfinitaryCombinatorics/MAD/ExactTraceCoding.lean) →
[MAD](../InfinitaryCombinatorics/MAD/CantorTraceMAD.lean)

For every ordinary MAD family on ω, `cantor_test_of_mad` gives one continuous
injection of Cantor space into itself. The inverse images of the family and
of its generated ideal are both exactly the finite supports. The same holds
for an infinite maximal family modulo an admissible base with a
`BlockPresentation`, including bounded width on locally finite blocks.

对 ω 上任意 MAD 族，`cantor_test_of_mad` 给出从 Cantor 空间到自身的连续单射，
原族与其生成理想的原像都恰为有限支撑集。对具有局部有限块检验表示的容许底理想，
模该理想的无限极大族也有此结论，包括有界块宽度的情形。

The local form `ADMod.traceCode_of_hits` only needs a family whose traces
on a positive Z are small in the generated ideal and meet every positive
refinement of Z positively for the base. Finite inputs give actual members
of this hitting family. For all infinite inputs the selected finite blocks
meet the same infinitely many generators positively. By
`TraceCode.small_iff_finite`, one map works on Z for every almost disjoint
extension over the same base ideal.

局部版本只要求命中族在正集 Z 上的迹属于生成理想，且对 Z 的任意正子集，
族中都有一个成员与它的交在底理想外。有限输入得到命中族的实际成员。
每个无限输入选出的块并都与同一批无穷多个生成元相交，且每个交集都在底理想外。
在同一底理想上任意扩张几乎不交族后，这个映射在 Z 上仍给出精确原像。

## Obstructions to positive selection / 正选择的障碍

[Chains](../InfinitaryCombinatorics/MAD/ChainPIdeal.lean) →
[Width loss](../InfinitaryCombinatorics/MAD/WidthLoss.lean) →
[Maximum](../InfinitaryCombinatorics/MAD/ChainWidthMaximum.lean) →
[Counterexample](../InfinitaryCombinatorics/MAD/TriangularMaximum.lean)

For a decreasing sequence the P-ideal of pseudointersections has an
active trace on T modulo an admissible P⁺ ideal iff every level meets T
positively. For locally finite finite blocks, existence of a maximum
trace modulo bounded width is exactly `WidthLoss`. There must be one
stage and one bound for all later stages. Only the initial segment of
ignored blocks can vary. In the triangular example all ultrafilters
avoiding the width ideal contain all levels, yet no maximum exists.

递减序列的伪交构成 P-理想。以容许 P⁺ 理想为底，其在 T 上的迹活跃当且仅当
每一级与 T 的交都在底理想外。对局部有限的有限块族，在模有界宽度的意义下有最大迹
当且仅当满足 `WidthLoss`。起始级与宽度界必须对所有后续级统一，忽略的块初段可以变化。
三角形例子中，所有避开宽度理想的超滤都包含各级，仍然没有最大迹。

[Small traces](../InfinitaryCombinatorics/MAD/TraceMaximumLemma.lean) →
[Obstruction](../InfinitaryCombinatorics/MAD/TraceObstruction.lean) →
[Pullback](../InfinitaryCombinatorics/MAD/TracePullback.lean) →
[Selection maps](../InfinitaryCombinatorics/MAD/SelectionMaps.lean)

Fix an admissible base J, pairwise orthogonal P-ideals, a domain T and
a size bound θ. Each J-positive member of the old AD family must belong
to some component. `positiveSelection_iff` characterizes failure for
some such family of size at most θ. The domain survives adding all
component sets to J, at most θ components are active and each active
trace has a maximum. The maxima give an explicit counterexample.
For a fixed finite-to-one map the exact target test uses the localized
pushforward, retaining multiplicities. No restriction on θ is needed.
For a prescribed old family, failure means the same map witnesses all
the Katětov reductions to the localized generated ideal.

固定容许底理想 J、两两正交的 P-理想族、域 T 及大小上界 θ。要求普通 AD 族中
每个 J 正的旧成员属于某个分量。对某个大小至多 θ 的此类旧族，正选择失败当且仅当
把所有分量加入 J 后 T 仍为正、活跃分量至多 θ 个、每个活跃迹都有最大元。
用这些最大元即可构造反例。给定有限对一映射时，像端以局部化后的推前理想保留重数，
对 θ 无额外限制。若预先指定旧族，则失败等价于同一映射同时见证各分量到局部生成理想的
Katětov 归约。

## Stable block widths / 块宽度稳定化

[Rows](../InfinitaryCombinatorics/MAD/BlockRows.lean) →
[Profiles](../InfinitaryCombinatorics/MAD/ResidualProfiles.lean) →
[Positive step](../InfinitaryCombinatorics/MAD/ResidualStep.lean) →
[Diagonal](../InfinitaryCombinatorics/MAD/ResidualDiagonal.lean) →
[Stable widths](../InfinitaryCombinatorics/MAD/StableWidths.lean)

Let C consist of disjoint finite blocks, A be an ordinary almost disjoint
family and Y be positive modulo bounded width plus A. If |A| < 𝔞,
`BlockRows.residual_rows` selects infinitely many blocks on which the
width of Y tends to infinity after deleting **any** finite subfamily of A.
Every infinite thinning therefore still gives a positive domain.
If also |A| < 𝔰, `BlockRows.stable_widths` simultaneously makes the
trace of each member either uniformly bounded or divergent to infinity.
The bound in the first case may depend on the member.

设 C 由两两不交的有限块组成，A 是普通几乎不交族，Y 在有界宽度理想添加 A 后仍为正。
若 |A| < 𝔞，能选出无穷多个块，使得从 Y 中删去 A 的任意有限子族的并后，
余下宽度仍趋于无穷。因此再取任意无限子列都能保留正性。若还有 |A| < 𝔰，
可以同时让每个旧成员与 Y 的交在所选块上的宽度或者一致有界，或者趋于无穷。
前一种情形的界可以依成员而变。

## Universal selection / 普遍正选择

[Density](../InfinitaryCombinatorics/MAD/WidthDensity.lean) →
[Positive refinement](../InfinitaryCombinatorics/MAD/InjectiveRefinement.lean) →
[Transport](../InfinitaryCombinatorics/MAD/ObstructionTransfer.lean) →
[Equivalence](../InfinitaryCombinatorics/MAD/UniversalSelection.lean) →
[Local use](../InfinitaryCombinatorics/MAD/LocalSelection.lean)

Let the components be pairwise orthogonal P-ideals on ω, with θ < 𝔞
and θ < 𝔰. By `universalSelection_iff`, absence of the three-part
obstruction for **ordinary disjoint finite blocks on the target** is
equivalent to positive selection along every finite-to-one map, for
both Fin and disjoint finite-block width on the source. Necessity uses
only the identity map. For decreasing sequences,
`universalSelection_chains_iff` replaces maxima by the uniform width
loss test. The blocks may omit points.

设分量为 ω 上两两正交的 P-理想，θ < 𝔞 且 θ < 𝔰。仅在**目标端的两两不交有限块**上
检验三项障碍，就能刻画对所有有限对一映射的普遍正选择。源端底理想可以是 Fin，
也可以是两两不交有限块的有界宽度理想。必要性只用恒等映射。递减链的版本可直接
使用统一宽度损失判据。块族不必覆盖底集。

The proof first replaces the old members by the maximal traces.
Infinitely many growing traces give an injective positive restriction
by taking distinct images across the retained rows. With only finitely
many, remove them and use component density to bound fiber widths.
On an injective restriction, pushing forward preserves the block test
exactly. `UniversalSelection.width` counts and assigns only the old
members with positive trace on the present domain. The selected set
remains positive modulo the **whole** old family.

先用最大迹替换旧族。若无穷多个迹的宽度趋于无穷，跨块选择不同的像即可得到正的
单射限制。若这样的迹只有有限多个，删去它们后用分量的稠密性控制纤维宽度。
在单射限制上，推前恰保留块检验。应用时只需计数并指派在当前域上有正迹的旧成员，
选出的集合对于**整个旧族**生成的理想仍然为正。

## A strict triangular upper bound / 三角形理想的严格上界

[Ideal](../InfinitaryCombinatorics/MAD/TriangleIdeal.lean) →
[Placement](../InfinitaryCombinatorics/MAD/TrianglePlacement.lean) →
[Reduction](../InfinitaryCombinatorics/MAD/TriangleReduction.lean) →
[Comparisons](../InfinitaryCombinatorics/MAD/TriangleSpectrum.lean)

On the coded pairs (k,i) with i ≤ k, adjoin sets finite in each column i
to the ideal of bounded row width. Points outside the triangle are ignored.
The resulting `Triangular.W` is proper. A set belongs to it exactly when
the width loss along the column tails has a uniform eventual bound.

在编码的三角形 i ≤ k 上，从每行 k 宽度一致有界的理想出发，加入每列 i
都只含有限点的集合。三角形外的点不影响检验。所得的 `Triangular.W` 是真理想，
其成员恰为沿列尾序列满足统一最终宽度损失界的集合。

For an ordinary AD family of size below 𝔞 and 𝔰, every positive restriction
of disjoint finite-block width plus the family is **strictly below** W.
The forward comparison even has a bijective witness. In the reverse
direction there is no Katětov map, since W cannot reduce to any admissible
P⁺ ideal. For Fin plus an ordinary family, the bound below 𝔞 alone suffices.

普通 AD 族大小小于 𝔞 和 𝔰 时，把该族加入不交有限块的有界宽度理想后，
所得理想的每个正限制都在 Katětov 序中严格低于 W。正向甚至可以用双射，
反向不存在 Katětov 映射，因为 W 无法归约到任何容许 P⁺ 理想。
若底理想是 Fin，则只需小于 𝔞。

[Products](../InfinitaryCombinatorics/MAD/TriangleProduct.lean) →
[Selection test](../InfinitaryCombinatorics/MAD/TriangleTest.lean).
For orthogonal chains below both cardinal bounds, universal selection
follows if every injective placement of the triangle gives one chain
whose levels all have W-positive preimages. It suffices that the same
product of two free ultrafilters reads every level for that placement.
The product and the chain can depend on the placement.

对两两正交的链，在上述两个基数界下，若三角形的每种单射放置都能找到一条链，
使其所有级的原像均为 W 正集，就能推出普遍正选择。一个充分条件是对每种放置，
有一对自由超滤的乘积同时包含所选链的各级原像。乘积和链都允许依赖放置。

### Detecting positive choices along decreasing chains / 递减链上正选择的检测

[PositivePackets](../InfinitaryCombinatorics/MAD/PositivePackets.lean) → [ChainDetection](../InfinitaryCombinatorics/MAD/ChainDetection.lean) → [UniversalDetection](../InfinitaryCombinatorics/MAD/UniversalDetection.lean).

Fix a family of pseudointersections of D before choosing the admissible Fσ base J, the almost disjoint family modulo J, the finite-to-one map p and the domain Y. A positive Z ⊆ Y with p[Z] almost contained in every level must exist exactly when some test has positive pullback inside Y. If every level loses infinitely many points at a later level, the least possible size of such a family is 𝔟. A single level suffices when the chain stabilizes modulo finite sets. / 给定递减链 D，测试集是 D 的伪交。先选定测试族，再任取容许 Fσ 理想 J、模 J 几乎不交族、有限对一映射 p 和域 Y。存在生成理想的正集 Z ⊆ Y 使 p[Z] 几乎包含于每一级，当且仅当某测试集在 Y 上的逆像为正。若每一级在某个后级都丢失无穷多点，则最小测试族大小恰为 𝔟。若链最终模有限稳定，一个层级即可。

[ChainUltrafilter](../InfinitaryCombinatorics/MAD/ChainUltrafilter.lean) → [LayerLocus](../InfinitaryCombinatorics/MAD/LayerLocus.lean) → [UniformChainRefinement](../InfinitaryCombinatorics/MAD/UniformChainRefinement.lean).

Under 𝔟 = ℵ₁, choose one increasing family modulo finite errors. For any system of pairwise disjoint chain loci in ω*, the first layers of these tests are disjoint closed Gδ sets. They preserve the existence of positive selections separately inside each parent for all the inputs above. Empty layers are allowed. No covering of all parent points or cofinality assertion for the chain ideal is needed. / 在 𝔟 = ℵ₁ 下先固定同一列模有限递增的函数。对 ω* 中任意两两不交的链轨迹，按首次命中得到不交的闭 Gδ 层，对每条母链分别保持上述所有输入的正选择存在性。允许空层，不要求覆盖母链的全部点，也不预设链理想的共尾数。

### Selection, coverage and product points / 正选择、覆盖与乘积点

[ClosedGDeltaChain](../InfinitaryCombinatorics/MAD/ClosedGDeltaChain.lean) identifies closed Gδ sets in ω* with decreasing chains. [ClopenSelectionBound](../InfinitaryCombinatorics/MAD/ClopenSelectionBound.lean) computes the least number of clopens whose union is dense and misses a point as 𝔭. Overlaps are allowed. The lower bound also holds for closed families satisfying the stronger condition that every infinite set can be thinned into one member. / ω* 中闭 Gδ 集恰由递减链给出。并集稠密且遗漏一点的开闭集族最小大小是 𝔭，此处允许重叠。对任意闭集族，若每个无限集都能缩成某个成员包含其影集的无限子集，同样有该下界。

[ProductsOnChains](../InfinitaryCombinatorics/MAD/ProductsOnChains.lean) → [ColumnNoncover](../InfinitaryCombinatorics/MAD/ColumnNoncover.lean). For a dense countably compact union of chain loci, every triangle placement admits a product point reading all levels of one chain. Under 𝔟 = ℵ₁ there are ℵ₁ pairwise disjoint nonempty closed Gδ sets with dense union missing every such product at the identity. Their union fails countable compactness, yet they admit positive selection for every finite-to-one map over **all** admissible Fσ bases and all old almost disjoint families modulo the base. There is no restriction on the size of the old family or on its previous assignments. / 若链轨迹的并稠密且可数紧，每个三角阵放置都有一个乘积点读取某条链的全部层级。若 𝔟 = ℵ₁，可构造 ℵ₁ 个不交非空闭 Gδ 集，其并稠密，却在恒等放置下漏掉所有乘积点。因此并集不可数紧。这族集合仍对所有容许 Fσ 基底、所有模基底几乎不交的旧族和任意有限对一映射提供正选择，无须限制旧族大小或指定已有回答。

### Positive cluster points and limits / 正聚点与收敛

[PositiveConvergence](../InfinitaryCombinatorics/MAD/PositiveConvergence.lean) → [ModuloConvergence](../InfinitaryCombinatorics/MAD/ModuloConvergence.lean) → [PositiveLimits](../InfinitaryCombinatorics/MAD/PositiveLimits.lean).

For an admissible ideal on ℕ, P⁺ is equivalent to realizing every positive cluster at the all-true Cantor point by ordinary convergence on a positive set. [ClusterCriterion](../InfinitaryCombinatorics/MAD/ClusterCriterion.lean) gives this single-point test. A compact space with countable approximation of ultrafilter limits admits positive convergence over any admissible P⁺ base extended by a family almost disjoint modulo it. / 对 ℕ 上的容许理想，P⁺ 等价于能够把 Cantor 空间全真点处的每次正聚集实现为正子集上的普通收敛。具有超滤子极限可数逼近性质的紧空间允许任意容许 P⁺ 基底及任意模基底几乎不交族。

[ArbitraryWidth](../InfinitaryCombinatorics/MAD/ArbitraryWidth.lean) permits arbitrary blocks, including infinite or overlapping ones. For the extended width ideal, either countable ultrafilter approximation or [bounded selection from countable π-networks](../InfinitaryCombinatorics/MAD/FiniteNetImages.lean) suffices at a specified positive cluster point. Countable compactness ensures that such a point exists on every positive domain. No separation axiom or size bound on the old family is needed. / 对有界宽度理想的上述扩张，允许无限块及重叠块。在指定正聚点处，超滤子可数逼近与可数 π 网的有界有限集选择条件二者任一即可。可数紧性保证每个正域都有正聚点。无需分离公理，也不限制旧族大小。

### Choosing a piece in ω* / 在 ω* 中选择分片

[WidthUltrafilter](../InfinitaryCombinatorics/MAD/WidthUltrafilter.lean) → [ModuloUltrafilter](../InfinitaryCombinatorics/MAD/ModuloUltrafilter.lean) → [ClosedGDeltaSelection](../InfinitaryCombinatorics/MAD/ClosedGDeltaSelection.lean).

Suppose a family of closed Gδ sets has dense countably compact union in ω*. Work on a positive domain Y for a width ideal extended by any family almost disjoint modulo it. For every map p on ℕ, either some fiber is positive on Y or a positive subset Z of Y has its entire image shadow (p[Z])* inside one piece. A finite-to-one map rules out the first alternative. This includes Fin and requires neither disjointness of pieces nor a bound on old generators. / 假设 ω* 中一族闭 Gδ 集的并稠密且可数紧。给宽度理想添加任意模它几乎不交的族，取所得理想的正域 Y。对 ℕ 上任意映射 p，或者某个纤维在 Y 上为正，或者有正子集 Z 使像的整个影集 (p[Z])* 落在同一片。有限对一时只会出现后一种情形。结论包含 Fin 的情况，不要求分片互斥或旧生成元个数受限。

[TriangleDual](../InfinitaryCombinatorics/MAD/TriangleDual.lean) and [GeometricSelection](../InfinitaryCombinatorics/MAD/GeometricSelection.lean) give the compact dual point test. [ConvergenceLocus](../InfinitaryCombinatorics/MAD/ConvergenceLocus.lean) and [ConvergenceChecks](../InfinitaryCombinatorics/MAD/ConvergenceChecks.lean) identify limit fibers and the splitting tests attached to each answer. / 三角阵对偶空间给出紧的检验集。收敛应用中可以直接取极限纤维，并按每个答案分别选取分裂检验。

### Counting supports by calibre / 用 calibre 控制支撑

[CalibreSupport](../InfinitaryCombinatorics/MAD/CalibreSupport.lean) → [CalibreLocalization](../InfinitaryCombinatorics/MAD/CalibreLocalization.lean) → [CalibreSpectrum](../InfinitaryCombinatorics/MAD/CalibreSpectrum.lean). [CalibreExtensions](../InfinitaryCombinatorics/MAD/CalibreExtensions.lean) → [CalibreExamples](../InfinitaryCombinatorics/MAD/CalibreExamples.lean).

`ModFinCalibre K κ` asks that among κ indexed K-small sets some infinite subfamily have a common K-small upper bound modulo finite sets. For uncountable κ, a reduction to J extended by an AD family modulo J has total support below κ. At κ = ℵ₁ and an admissible P⁺ base, the same map works over J alone on some smaller domain still positive for the entire extension. For an analytic source and an admissible Fσ base, κ = 𝔞_T suffices. Neither conclusion assumes a size bound on the old family. Global K and KB spectrum equalities also use the stated reduction of positive restrictions back to J. / `ModFinCalibre K κ` 表示在 κ 个带指标的 K 小集中，有无限多项模有限地受同一个 K 小集控制。κ 不可数时，到模 J 几乎不交扩张的归约总支撑小于 κ。在 κ = ℵ₁ 且基理想可容许并有 P⁺ 性质时，可保持原映射，缩到对整个扩张仍为正的子域，直接归约到 J。解析源和可容许 Fσ 基理想时用 κ = 𝔞_T 即可。两项都不限制旧族大小。全局 K 和 KB 下谱相等另用了正限制可归约回 J 的假设。

Over an admissible P-ideal the extended ideal has this calibre at infinite κ exactly when the number of AD generators is below κ. The examples realize all infinite cutoffs up to 𝔠. A tall summable base yields a continuum-sized maximal family whose extension has a tall, non-P, Fσ KB predecessor absent even from the K spectra of all positive restrictions of ordinary AD ideals. / 在可容许 P 理想上，对任意无限 κ，扩张后满足此 calibre 当且仅当所添几乎不交族大小小于 κ。例子实现直到 𝔠 的所有无限截点。在 tall 可和基理想上有大小为 𝔠 的极大家族，其扩张有一个 tall、非 P 的 Fσ 型 KB 前驱。这个前驱不能 K 归约到任何普通 AD 理想的正限制。

### Uniform finite rows in products / 乘积中统一的有限行长

[UniformIntervals](../InfinitaryCombinatorics/MAD/UniformIntervals.lean) and [WideRows](../InfinitaryCombinatorics/MAD/WideRows.lean) → [SimultaneousProducts](../InfinitaryCombinatorics/MAD/SimultaneousProducts.lean) → [ProductRows](../InfinitaryCombinatorics/MAD/ProductRows.lean) → [FiniteRowProducts](../InfinitaryCombinatorics/MAD/FiniteRowProducts.lean).

Fix a class of spaces and 𝔟 < cf(κ). Sequential compactness of all products of fewer than κ factors from that class is equivalent to the following uniform choice. For every positive integer weight h, choose lengths ℓ before the factors and the arrays. On infinitely many finite rows of length at least ℓ(n), select sets Hₙ of positions such that |Hₙ|/h(n) tends to infinity and the selected chunks eventually lie in each neighborhood of one point. Even unit weights suffice for the converse. / 固定一类空间，设 𝔟 < cf(κ)。该类任意少于 κ 个因子的乘积都序列紧，等价于如下统一选择。给定正整数权重 h，先于因子和数组选定行长下界 ℓ。对每行长度至少 ℓ(n) 的有限行数组，可以在无限多行选取位置集 Hₙ，使 |Hₙ|/h(n) 趋于无穷，且选出的整块最终都进入同一个点的每个邻域。反向只用单位权重即可。

[SplittingProducts](../InfinitaryCombinatorics/MAD/SplittingProducts.lean) → [ProductNumbers](../InfinitaryCombinatorics/MAD/ProductNumbers.lean) → [CompactSeparating](../InfinitaryCombinatorics/MAD/CompactSeparating.lean) → [StoneProducts](../InfinitaryCombinatorics/MAD/StoneProducts.lean) → [StoneFilters](../InfinitaryCombinatorics/MAD/StoneFilters.lean).

The threshold is exactly 𝔰 for compact second-countable factors. For first-countable Hausdorff factors let σ and σK denote the least sizes of counterexamples using countably compact and compact factors respectively. Then ℵ₁ ≤ σ ≤ σK ≤ 𝔰. A non-sequentially-compact Stone space whose Boolean algebra is covered by at most ℵ₁ subalgebras with first-countable Stone spaces gives σ = σK = ℵ₁. The embedding uses restriction of maximal proper filters. Existence of such an algebra is a hypothesis. / 对第二可数紧因子，阈值恰为 𝔰。对第一可数 Hausdorff 因子，分别用可数紧与紧因子定义反例最小规模 σ 和 σK，则 ℵ₁ ≤ σ ≤ σK ≤ 𝔰。若某布尔代数的 Stone 空间不序列紧，且至多 ℵ₁ 个子代数覆盖该代数、各子代数的 Stone 空间均第一可数，则 σ = σK = ℵ₁。嵌入由极大真滤子的限制给出，布尔代数的存在是前提。

### One family for every Fσ ideal / 同一族适配所有 Fσ 理想

[FSigmaPseudo](../InfinitaryCombinatorics/MAD/FSigmaPseudo.lean) → [ModuloPseudo](../InfinitaryCombinatorics/MAD/ModuloPseudo.lean) → [SimultaneousFSigma](../InfinitaryCombinatorics/MAD/SimultaneousFSigma.lean) → [SimultaneousFSigmaExtension](../InfinitaryCombinatorics/MAD/SimultaneousFSigmaExtension.lean) → [SimultaneousFSigmaStrong](../InfinitaryCombinatorics/MAD/SimultaneousFSigmaStrong.lean).

For an Fσ ideal, fewer than 𝔭 constraints with positive finite intersections inside X have a positive pseudointersection contained in X. In particular every infinite maximal family modulo an admissible Fσ ideal has size ≥ 𝔭. If 𝔭 = 𝔠, each infinite almost disjoint seed modulo such an ideal of size < 𝔠 extends to a completely separable family. For an ordinary infinite AD seed of that size one can choose a single ordinary completely separable, strongly tight, Shelah–Steprāns, Laflamme MAD family A. For **every** admissible Fσ ideal J the J-positive members of A form a maximal family modulo J. Every X with infinitely many J-positive traces contains 𝔠 whole J-positive members. / 对 Fσ 理想，少于 𝔭 个条件在 X 内的有限交都为正，则在 X 内有正伪交。因此模任意容许 Fσ 理想的无限极大族大小至少为 𝔭。设 𝔭 = 𝔠，模该理想的无限几乎不交种子若大小小于 𝔠，可扩充为完全可分族。对同样大小的普通无限几乎不交种子，可同时得到一个完全可分、强紧、Shelah–Steprāns 且 Laflamme 的 MAD 族 A。对每个容许 Fσ 理想 J，A 的 J 正成员构成模 J 的极大族。每个有无限多个 J 正迹的 X 都包含 𝔠 个完整的 J 正成员。

[CommonFiniteBlocks](../InfinitaryCombinatorics/MAD/CommonFiniteBlocks.lean) → [SimultaneousFSigmaSeed](../InfinitaryCombinatorics/MAD/SimultaneousFSigmaSeed.lean) · [SimultaneousFSigmaSpectrum](../InfinitaryCombinatorics/MAD/SimultaneousFSigmaSpectrum.lean).

The possible sizes of the positive subfamily are exactly the nonzero finite cardinals and 𝔠. Even the finite subfamily itself can be prescribed. Under 𝔭 = 𝔠 a preassigned list of fewer than 𝔠 ideals can all have continuum many positives in the same family, via a common finite-to-one projection to Fin. / 正成员数恰可取任意非零有限基数与 𝔠，有限情形还可指定具体子族。在 𝔭 = 𝔠 下，对事先指定的少于 𝔠 个理想，利用公共有限对一投影到 Fin，可使它们在同一个族中都有连续统多个正成员。

### Splitting traces above a single infinite set / 同一无限集上方的分裂迹

[CantorAvoidance](../InfinitaryCombinatorics/MAD/CantorAvoidance.lean) → [CantorCommon](../InfinitaryCombinatorics/MAD/CantorCommon.lean) → [MarkedTraces](../InfinitaryCombinatorics/MAD/MarkedTraces.lean) → [MarkedCopies](../InfinitaryCombinatorics/MAD/MarkedCopies.lean) → [MarkedRationals](../InfinitaryCombinatorics/MAD/MarkedRationals.lean) → [TraceConeDichotomy](../InfinitaryCombinatorics/MAD/TraceConeDichotomy.lean).

Given a splitting family T, choose an infinite D before any enlargement B ⊇ T. The traces in B containing D have size 𝔠 or contain a relatively closed copy of ℚ. Thus a completely Baire cone has size 𝔠. For arbitrary Polish marks on T one can first choose a common D for the marked construction. If the cone of a specified enlargement R there has size < 𝔠, construct 𝔠 continuous Cantor embeddings with pairwise finite overlaps. Their finite inputs use one countable stock of marked traces and are exactly the old traces in every intermediate family. The other inputs avoid a further prescribed family of size < 𝔠. / 给定分裂族 T，先取无限 D。对随后任取的扩张 B ⊇ T，B 中包含 D 的迹要么有 𝔠 个，要么含相对闭的 ℚ 副本，因而遗传 Baire 的锥有 𝔠 个元素。给 T 任意 Polish 空间中的标记，也能先选一个公共 D。若某个扩张 R 在该处的锥大小小于 𝔠，则可作 𝔠 份两两交叠有限的连续 Cantor 嵌入。有限输入共用一份可数的带标记旧迹，且恰好给出每个中间族在副本中的全部旧迹。其余输入还可避开另给的小于 𝔠 个例外。

### One ultrafilter for simultaneous missing traces and positive selectors / 缺失迹与正选择子共用一个超滤子

[SelectorCenters](../InfinitaryCombinatorics/MAD/SelectorCenters.lean) → [SelectorThinning](../InfinitaryCombinatorics/MAD/SelectorThinning.lean) → [MarkedSelector](../InfinitaryCombinatorics/MAD/MarkedSelector.lean) → [RelativeSplitting](../InfinitaryCombinatorics/MAD/RelativeSplitting.lean) → [SelectorData](../InfinitaryCombinatorics/MAD/SelectorData.lean)

Take pairwise disjoint nonempty finite blocks indexed by ℕ, an ordinary AD family A and U ⊆ A with Polish marks. Fix an infinite I. It suffices that the traces of U on I include uncountably many distinct traces with the strong finite intersection property. Relative splitting on I implies this premise. No definability of the marks or maximality of A is assumed. / 给定以 ℕ 为指标的非空两两不交有限块、普通几乎不交族 A 以及取值于 Polish 空间的带标记子族 U。固定无限 I，要求 U 在 I 上有不可数多个互异迹构成强有限交族，相对分裂可推出该条件。无需标记可定义或 A 极大。

[DepthAlignment](../InfinitaryCombinatorics/MAD/DepthAlignment.lean) → [SelectorExceptions](../InfinitaryCombinatorics/MAD/SelectorExceptions.lean) → [SelectorTree](../InfinitaryCombinatorics/MAD/SelectorTree.lean) → [AlignedSelectors](../InfinitaryCombinatorics/MAD/AlignedSelectors.lean) · [SelectorAssembly](../InfinitaryCombinatorics/MAD/SelectorAssembly.lean) → [SelectorGeometry](../InfinitaryCombinatorics/MAD/SelectorGeometry.lean) → [SelectorImages](../InfinitaryCombinatorics/MAD/SelectorImages.lean) → [SelectorClosedCopies](../InfinitaryCombinatorics/MAD/SelectorClosedCopies.lean) → [SelectorFamilies](../InfinitaryCombinatorics/MAD/SelectorFamilies.lean)

If fewer than 𝔡 members have unbounded block widths on I, fix one tree, an infinite D ⊆ I and a free ultrafilter p containing D. Assume fewer than 𝔠 members have trace in that p. For any additional list of fewer than 𝔠 forbidden traces there are 𝔠 continuous copies with pairwise finite overlaps. A single infinite-support input in any copy gives a new trace avoiding the list and a selector outside the generated ideal on **every** p-large restriction. Hits on old members are p-small and may be infinite. Finite-support inputs give relatively closed copies of ℚ both in the whole generated ideal and among old traces. / 若在 I 上块宽无界的成员少于 𝔡，可先固定一棵树、一个无限 D ⊆ I 和包含 D 的自由超滤子 p。设迹属于该 p 的成员少于 𝔠。对再给的少于 𝔠 个禁迹，有 𝔠 个两两交叠有限的连续副本。每个副本的同一无限支撑输入同时给出避开禁迹的新迹，以及限制到任一 p 大集仍在生成理想之外的选择子。与旧成员命中的指标集只保证 p 小，可能无限。有限支撑输入分别在整个生成理想和全部旧迹中给出相对闭的 ℚ 副本。

### Prescribing the ultrafilter / 预先指定超滤子

[FiniteDomination](../InfinitaryCombinatorics/MAD/FiniteDomination.lean) → [UltrafilterDomination](../InfinitaryCombinatorics/MAD/UltrafilterDomination.lean) → [GermCofinality](../InfinitaryCombinatorics/MAD/GermCofinality.lean) → [FiniteToOneCofinality](../InfinitaryCombinatorics/MAD/FiniteToOneCofinality.lean) → [DepthCofinality](../InfinitaryCombinatorics/MAD/DepthCofinality.lean)

The least number of non-finitely-dominating families covering Baire space is the domination number for pairs (p,g) with a variable free ultrafilter p. For one fixed p the number is the regular cardinal cof(ℕ^ℕ/p), between cov(𝒟_fin) and 𝔡, invariant under finite-to-one images. A cover using fewer than cov(𝒟_fin) distinct ultrafilters has a cofinal fiber. / 用非有限支配族覆盖 Baire 空间的最小个数，等于自由超滤子 p 可变时配对 (p,g) 的支配数。固定 p 时，该数为正则基数 cof(ℕ^ℕ/p)，介于 cov(𝒟_fin) 与 𝔡 之间，有限对一推前保持此值。若覆盖只用少于 cov(𝒟_fin) 个不同超滤子，则其中一个超滤子对应的函数族自身共尾。

[PrescribedDepth](../InfinitaryCombinatorics/MAD/PrescribedDepth.lean) → [SelectorPointWidths](../InfinitaryCombinatorics/MAD/SelectorPointWidths.lean) → [PrescribedSelectors](../InfinitaryCombinatorics/MAD/PrescribedSelectors.lean) → [PrescribedCopies](../InfinitaryCombinatorics/MAD/PrescribedCopies.lean) → [SelectorCofinality](../InfinitaryCombinatorics/MAD/SelectorCofinality.lean)

Choose the marked tree, common index set D and countable stock before a prescribed p containing D. Suppose fewer than 𝔠 old traces are active, counting members. It suffices that fewer than cov(𝒟_fin) members have unbounded width on the selected points at p. One may instead use fewer than cof(ℕ^ℕ/p) depth bounds provided their distinct induced ultrafilter images number less than cov(𝒟_fin). These hypotheses give actual selector copies for each list of < 𝔠 forbidden traces. / 先选树、公共指标集 D 和可数旧成员库，再指定含 D 的 p。假设有活跃迹的旧成员少于 𝔠。只要在树选出的点集上相对 p 宽度无界的成员少于 cov(𝒟_fin)，就能对每份大小小于 𝔠 的禁迹表作出选择子副本。也可改用少于 cof(ℕ^ℕ/p) 个深度界，此时要求它们诱导的不同超滤子像少于 cov(𝒟_fin)。

### Common positive partitions, seeds and finite-to-one projections / 公共正分划、种子和有限对一投影

[CommonReaping](../InfinitaryCombinatorics/MAD/CommonReaping.lean) → [RichIntervals](../InfinitaryCombinatorics/MAD/RichIntervals.lean) → [CommonPositivePartition](../InfinitaryCombinatorics/MAD/CommonPositivePartition.lean) → [CommonSeedThreshold](../InfinitaryCombinatorics/MAD/CommonSeedThreshold.lean) · [CommonProjectionBound](../InfinitaryCombinatorics/MAD/CommonProjectionBound.lean)

For any family of fewer than min(𝔡,𝔯) admissible Fσ ideals one coloring of ℕ has all its color classes positive in every ideal. The first failure for prescribed monochromatic intervals occurs at min(𝔡,𝔯), and the one for a common finite-to-one projection onto Fin at 𝔟. The first failure for a common countably infinite ordinary AD seed positive for all the ideals lies between min(𝔡,𝔯) and 𝔯. It is 𝔯 for non-tall ideals or under 𝔯 ≤ 𝔡. For each fixed index type, the universal partition, seed and binary splitting statements are equivalent by localization. / 任给少于 min(𝔡,𝔯) 个容许 Fσ 理想，一次可数染色可使每个颜色类对所有理想同时为正。指定长度的同色区间要求最早在 min(𝔡,𝔯) 失败，公共有限对一投影到 Fin 最早在 𝔟 失败。公共正可数无限普通几乎不交种子的首次失败基数介于 min(𝔡,𝔯) 和 𝔯 之间。限于非 tall 理想或假设 𝔯 ≤ 𝔡 时，恰为 𝔯。固定指标类型后，关于所有此类理想族的分划、种子和二分命题由局部化相互转换。

[PositiveTraceEscape](../InfinitaryCombinatorics/MAD/PositiveTraceEscape.lean) → [SimultaneousPIdeal](../InfinitaryCombinatorics/MAD/SimultaneousPIdeal.lean)

For ordinary AD seeds below 𝔟, infinitely many positive traces suffice for a new positive subset meeting all old members finitely, given positive pseudointersections. Under 𝔟 = 𝔠, the simultaneous extension theorem for all admissible Fσ P-ideals is equivalent to escaping old families contained entirely in a single ideal. The equivalence leaves the all-small case as a separate requirement. / 大小小于 𝔟 的普通几乎不交种子在具有正伪交性质的理想上，若有无穷多个正迹，就能取到与全部旧成员交有限的新正子集。在 𝔟 = 𝔠 下，所有容许 Fσ P 理想上的同时扩张定理等价于单一理想中避开全部由小集组成的旧族。等价式保留了全小情形这个待证条件。

### Weighted block ideals and both reduction orders / 加权块理想与两种归约

[WeightedWidth](../InfinitaryCombinatorics/MAD/WeightedWidth.lean) → [WeightUniformity](../InfinitaryCombinatorics/MAD/WeightUniformity.lean) → [WeightTest](../InfinitaryCombinatorics/MAD/WeightTest.lean) → [WeightTransfer](../InfinitaryCombinatorics/MAD/WeightTransfer.lean) → [WeightMaps](../InfinitaryCombinatorics/MAD/WeightMaps.lean) · [WeightedIntervals](../InfinitaryCombinatorics/MAD/WeightedIntervals.lean) → [WeightLimits](../InfinitaryCombinatorics/MAD/WeightLimits.lean) → [WeightCopies](../InfinitaryCombinatorics/MAD/WeightCopies.lean)

In W(C,h), one constant bounds all block occupancies in units of h(n). The ideal is Fσ even for arbitrary overlapping or infinite blocks. For two systems of pairwise disjoint finite blocks with positive integer weights, W(C,h) ≤K W(D,g) iff some positive integer k passes the following test. For every j and positive integer r with r·k·g(j) < |Dⱼ|, find n with h(n) ≤ k·g(j) and r·h(n) < |Cₙ|. For ≤KB the same k must work beyond every cutoff a, for all sufficiently late j, with n ≥ a. Neither system needs to cover ℕ. / 对 W(C,h)，存在同一个常数界定各块占用量与 h(n) 的比。即使块重叠或无限，这仍是 Fσ 理想。设两套块各自有限且两两不交，权重为正整数。W(C,h) ≤K W(D,g) 当且仅当存在正整数 k，使每个 j 和满足 r·k·g(j) < |Dⱼ| 的正整数 r 都有 n 满足 h(n) ≤ k·g(j) 且 r·h(n) < |Cₙ|。对 ≤KB，同一 k 须对每个截止点 a 和所有充分大的 j 生效，并要求 n ≥ a。两套块都不必覆盖 ℕ。

If W(C,h) is proper and g tends to infinity, ≤K already gives ≤KB. When h tends to infinity there is an exact extra test on bounded bands of g. Repeating each nonempty block of a proper ideal with divergent weights infinitely often preserves its Katětov degree while strictly decreasing its Katětov–Blass degree. / 若 W(C,h) 为真理想且 g 趋于无穷，≤K 即可推出 ≤KB。若 h 趋于无穷，可精确刻画 g 的有界部分上还需满足的条件。对权重趋于无穷且块非空的真理想，把每行不交地重复无限多次，Katětov 度不变而 Katětov–Blass 度严格下降。

### Almost inclusion on one partition / 固定分块上的模有限包含序

[WeightDegree](../InfinitaryCombinatorics/MAD/WeightDegree.lean) → [WeightLevels](../InfinitaryCombinatorics/MAD/WeightLevels.lean) → [LocalizedPIdeal](../InfinitaryCombinatorics/MAD/LocalizedPIdeal.lean) → [WeightedExtensions](../InfinitaryCombinatorics/MAD/WeightedExtensions.lean) → [WeightSpectra](../InfinitaryCombinatorics/MAD/WeightSpectra.lean)

On a single partition of ℕ, the family J(s) realizes almost inclusion simultaneously as ordinary ideal inclusion, Katětov–Blass reducibility and Katětov reducibility. Each J(s) is tall, admissible, Fσ and P⁺. No positive restriction is a P-ideal. The last two conclusions remain true after adjoining an arbitrary family almost disjoint modulo J(s). / 在同一个自然数分块上，J(s) 同时用理想包含、Katětov–Blass 归约和 Katětov 归约精确刻画模有限包含。每个 J(s) 都是容许的高 Fσ 理想，具 P⁺ 性，任一正集限制都不是 P-理想。后两个结论在加入任意模 J(s) 几乎不交族后仍成立。

More generally, for an AD family A modulo an admissible J and a J-positive X, the restriction of J+A to X is a P-ideal iff X has finite support in A and the restriction of J to X minus the union of that support is a P-ideal. / 更一般地，设 J 容许、A 模 J 几乎不交且 X 是 J 正集。J+A 在 X 上的限制是 P-理想，当且仅当 X 在 A 中的支撑有限，且从 X 中删去该支撑之并后，J 在余集上的限制是 P-理想。

### Positive subsequences in small products / 小乘积中的正集子列

[WeightedRows](../InfinitaryCombinatorics/MAD/WeightedRows.lean) → [WeightedProducts](../InfinitaryCombinatorics/MAD/WeightedProducts.lean) → [DenseProducts](../InfinitaryCombinatorics/MAD/DenseProducts.lean) → [ProductCofinality](../InfinitaryCombinatorics/MAD/ProductCofinality.lean)

Assume 𝔟 < cf κ. Sequential compactness of all products of < κ factors in a prescribed class is equivalent to the existence of one tall admissible Fσ ideal J for which all these products admit convergent subsequences with J-positive index sets for every sequence. Equivalently, for each positive integer weight h, choose lengths l(n) ≥ (n+1)²h(n) before choosing the factors, sequence, domain Y and blocks C. If |Y ∩ Cₙ| ≥ l(n) for every n, the index set can lie in Y and have unbounded relative width. Overlaps are allowed. / 设 𝔟 < cf κ。给定一类空间，其不足 κ 个因子的任意乘积都序列紧，当且仅当存在同一个容许的高 Fσ 理想 J，使所有这些乘积中的每个序列都有指标集为 J 正集的收敛子列。等价地，给定正整数权 h，先选长度 l(n) ≥ (n+1)²h(n)，再任取因子、序列、定义域 Y 与块 C。若逐行有 |Y ∩ Cₙ| ≥ l(n)，则可使指标集落在 Y 中且相对宽度无界。允许块重叠。

If a product with more than one factor fails sequential compactness but every subproduct of smaller cardinality succeeds, the number of factors has cofinality at least 𝔥. In particular 𝔥 ≤ cf σ, cf σK, cf 𝔰. This argument has no hypothesis on 𝔟. / 若一个多于一个因子的乘积不序列紧，而所有因子数严格更小的子乘积都序列紧，则其因子数的共尾数至少为 𝔥。特别地，cf σ、cf σK 和 cf 𝔰 都不小于 𝔥。这部分无需关于 𝔟 的假设。

### Avoiding intervals below positive sets / 正集之下同时避开区间

[IntervalPackets](../InfinitaryCombinatorics/MAD/IntervalPackets.lean) → [IntervalAvoidance](../InfinitaryCombinatorics/MAD/IntervalAvoidance.lean) → [IntervalThreshold](../InfinitaryCombinatorics/MAD/IntervalThreshold.lean) → [IntervalSelection](../InfinitaryCombinatorics/MAD/IntervalSelection.lean)

Let Y be positive modulo J+A for J admissible Fσ and A almost disjoint modulo J. Given tests (pᵢ, fᵢ) with fewer than 𝔠 distinct free ultrafilters, a positive X ⊆ Y misses [n,fᵢ(n)] for pᵢ-many n for each i iff one function bounds fᵢ modulo pᵢ for every i. Only the number of distinct filters is restricted here. / 设 J 是容许的 Fσ 理想，A 模 J 几乎不交，Y 是 J+A 正集。给定测试 (pᵢ, fᵢ)，其中不同的自由超滤子不足 𝔠 个。存在正集 X ⊆ Y 使得对每个 i 都有 pᵢ 多个 n 满足 X 避开 [n,fᵢ(n)]，当且仅当有一个函数同时模各 pᵢ 界定 fᵢ。这里仅限制不同超滤子的数量。

On each such Y the least number of tests that can fail is cov(𝒟_fin). For a prescribed single p it is cf(ω^ω/p). The same unrestricted threshold holds if the only demand on X is infinitude. / 每个这样的 Y 上，使选择失败的最小测试数均为 cov(𝒟_fin)。若固定单个 p，则为 cf(ω^ω/p)。只要求 X 无限时，一般测试的临界值仍然相同。

### Reading the next limit / 在原指标集上读取下一步的极限

[ReportSpace](../InfinitaryCombinatorics/MAD/ReportSpace.lean) → [ReportConvergence](../InfinitaryCombinatorics/MAD/ReportConvergence.lean) → [ReportCompactness](../InfinitaryCombinatorics/MAD/ReportCompactness.lean) → [ReportSoundness](../InfinitaryCombinatorics/MAD/ReportSoundness.lean) → [ReportCoordinates](../InfinitaryCombinatorics/MAD/ReportCoordinates.lean) → [ReportStep](../InfinitaryCombinatorics/MAD/ReportStep.lean)

For sequences u in K and v(y) in V(y), build 𝔟 coordinates in advance. If u converges to y on an infinite S and every auxiliary coordinate converges there, some coordinate reports (y,t), all nonempty reports agree and v(y) converges to t on the very same S. Each nonempty report already certifies both limits. / 对 K 中的序列 u 和依赖于 y 的 V(y) 中的序列 v(y)，预先构造 𝔟 个坐标。若 u 在无限集 S 上收敛到 y 且所有辅助坐标在 S 上都收敛，则某个坐标给出 (y,t)，所有非空读数一致，v(y) 在同一个 S 上收敛到 t。每个非空读数本身都能验证这两个极限。

The spaces are first countable Hausdorff. If the base and every fibre are countably compact, compact or zero dimensional, the new factors have the corresponding property. / 各空间满足第一可数和 Hausdorff 条件。若基空间与所有纤维都可数紧、紧致或零维，则新因子分别保留相应性质。

### A common strict interval between summable ideals / 两个固定可和理想之间的严格区间

[WeightSummableTest](../InfinitaryCombinatorics/MAD/WeightSummableTest.lean) → [WeightSummableBounds](../InfinitaryCombinatorics/MAD/WeightSummableBounds.lean) → [WeightSummableLower](../InfinitaryCombinatorics/MAD/WeightSummableLower.lean) → [WeightSummableUpper](../InfinitaryCombinatorics/MAD/WeightSummableUpper.lean) → [WeightSummableInterval](../InfinitaryCombinatorics/MAD/WeightSummableInterval.lean) → [WeightSummableSpectrum](../InfinitaryCombinatorics/MAD/WeightSummableSpectrum.lean) → [WeightEnvelope](../InfinitaryCombinatorics/MAD/WeightEnvelope.lean)

Let C be a partition into finite nonempty blocks and h a positive integral allowance tending to infinity. If ∑ h(n)/|Cₙ| is finite, the summable ideal with point weights 1/h(n) on Cₙ is strictly below W(C,h), which is strictly below the ideal for 1/|Cₙ|. Forward maps are finite-to-one and both reverse Katětov reductions fail. Even without growth, inclusion in the upper ideal is equivalent to finiteness of ∑ min(h(n),|Cₙ|)/|Cₙ|. / 设 C 是有限非空块构成的分划，正整数权 h 趋于无穷且 ∑ h(n)/|Cₙ| 收敛。每行点权为 1/h(n) 的可和理想严格低于 W(C,h)，后者严格低于点权为 1/|Cₙ| 的可和理想。正向映射有限对一，两个反向 Katětov 归约都不成立。即使不假定权增长，包含于上端理想也恰好等价于 ∑ min(h(n),|Cₙ|)/|Cₙ| 收敛。

One fixed pair of tall summable ideals works for every J(s) and every intermediate ideal between J(∅) and the enlarged upper width `ceilingWidth`. This interval contains a Katětov antichain of size 𝔠 consisting of tall Fσ ideals. / 同一对高可和理想适用于所有 J(s)，也适用于包含 J(∅) 且包含于放大后的 `ceilingWidth` 的每个理想。这个严格区间里有大小为 𝔠 的高 Fσ 理想 Katětov 反链。

### Countably determined histories / 可数决定的选择过程

[HistoryFactors](../InfinitaryCombinatorics/MAD/HistoryFactors.lean) → [HistoryReports](../InfinitaryCombinatorics/MAD/HistoryReports.lean) → [HistoryProtocol](../InfinitaryCombinatorics/MAD/HistoryProtocol.lean) → [HistoryLayer](../InfinitaryCombinatorics/MAD/HistoryLayer.lean) → [HistoryRecursion](../InfinitaryCombinatorics/MAD/HistoryRecursion.lean) → [HistoryCompilation](../InfinitaryCombinatorics/MAD/HistoryCompilation.lean) → [HistorySelection](../InfinitaryCombinatorics/MAD/HistorySelection.lean)

Index the questions by a well-order of size ≤ μ. For each legal history require some countable set of earlier messages determining the next question among legal histories. The determining set may depend on that history. If 𝔟 ≤ μ and cof([μ]^ω,⊆) ≤ μ, one fixed product of at most μ factors suffices. Convergence on any infinite S gives a legal transcript with every selected sequence converging on S. SSH supplies the covering bound for μ of uncountable cofinality. / 设问题按大小不超过 μ 的良序排列。每段合法历史中有可数个此前的消息，在所有合法历史中决定下一个问题，决定集可依历史而变。若 𝔟 ≤ μ 且 cof([μ]^ω,⊆) ≤ μ，则只需固定一个因子数至多 μ 的乘积。任意无限集 S 上的收敛都给出合法回答，所选序列全部在 S 上收敛。μ 共尾数不可数时，SSH 给出所需的覆盖数界。

At 𝔟 = ℵ₁, selection for every ω₁-stage protocol with arbitrary history dependence is equivalent to sequential compactness of the corresponding products of at most ℵ₁ factors. This applies to first countable Hausdorff countably compact, compact and zero-dimensional compact spaces. A binary system with no infinite follower would then imply σ = σK = ℵ₁. / 在 𝔟 = ℵ₁ 下，对任意依赖历史的 ω₁ 步方案都能作出选择，等价于相应类至多 ℵ₁ 个因子的乘积都序列紧。适用的类是第一可数 Hausdorff 空间中的可数紧、紧致及零维紧致空间。此时若存在没有无限跟随集的二元系统，就有 σ = σK = ℵ₁。

### Small generators and simultaneous pasting / 小生成元与同时拼接

[DenseSmall](../InfinitaryCombinatorics/MAD/DenseSmall.lean) → [WeightDensity](../InfinitaryCombinatorics/MAD/WeightDensity.lean) → [RestrictedMod](../InfinitaryCombinatorics/MAD/RestrictedMod.lean) → [PastedMod](../InfinitaryCombinatorics/MAD/PastedMod.lean) → [PastedSeparation](../InfinitaryCombinatorics/MAD/PastedSeparation.lean) → [PastedRows](../InfinitaryCombinatorics/MAD/PastedRows.lean)

For admissible Fσ J one can choose 𝔠 many maximal AD generators modulo J all small for L whenever every J-positive set contains an L-small J-positive set. With 𝔭 = 𝔠 the family can be completely separable modulo J with pairwise finite intersections. For J = W(C,h), L = W(C,g) on the same disjoint finite blocks, density holds iff for every k some r satisfies g(n) ≤ k h(n) ⇒ |Cₙ| ≤ r h(n) for every n. / 设 J 是容许的 Fσ 理想。若每个 J 正集均包含一个属于 L 的 J 正集，则能选出 𝔠 个全属于 L 的生成元，构成模 J 的极大几乎不交族。𝔭 = 𝔠 时还可同时要求模 J 完全可分且两两交有限。若 J = W(C,h)、L = W(C,g) 使用相同的不交有限块，上述稠密性恰好等价于对每个 k 存在 r，使得每个 n 都满足 g(n) ≤ k h(n) ⇒ |Cₙ| ≤ r h(n)。

Keep positive intersections with each side of a cut and combine the two families. Agreement of the base ideals on each piece transfers maximality and the full generated ideal there. Properness of the result suffices for pasting completely separable families. A common AD seed of row indices maintains size 𝔠 simultaneously for every cut into whole rows when the two specified layers stay positive on every infinite collection of rows. / 在切分的两侧分别保留为正的交集并合并两族。底理想在各自区域上的一致性传递极大性以及整个生成理想。拼接完全可分族时还需所得理想为真。在给定的两层对任意无限多行均保持正性的条件下，共用一批几乎不交的行指标种子，可对全部整行切分同时保持大小 𝔠。

### Maximal extensions for an entire spectrum / 整个谱系的极大扩张

[WeightDegree](../InfinitaryCombinatorics/MAD/WeightDegree.lean) → [WeightBand](../InfinitaryCombinatorics/MAD/WeightBand.lean) → [WeightRegion](../InfinitaryCombinatorics/MAD/WeightRegion.lean) → [WeightedPaste](../InfinitaryCombinatorics/MAD/WeightedPaste.lean) → [WeightedOrder](../InfinitaryCombinatorics/MAD/WeightedOrder.lean) → [WeightPasting](../InfinitaryCombinatorics/MAD/WeightPasting.lean) → [WeightedMaximalSpectrum](../InfinitaryCombinatorics/MAD/WeightedMaximalSpectrum.lean)

Choose two maximal families once, then paste them along the rows of each code s. In ZFC each resulting family is maximal modulo J(s) and has size 𝔠. Its generated ideal L(s) is tall and P⁺, nowhere P on positive sets and strictly between the same two tall summable ideals. Under 𝔭 = 𝔠 one can additionally require pairwise finite intersections and complete separability modulo J(s) for every s. / 先固定两族极大家族，再沿每个编码 s 的行拼接。在 ZFC 下每个拼接族都模 J(s) 极大且大小为 𝔠。生成理想 L(s) 是高的 P⁺ 理想，任一正集限制都不是 P-理想，并严格落在同一对高可和理想之间。若 𝔭 = 𝔠，还能对每个 s 同时要求两两交有限以及模 J(s) 完全可分。

For all s,t, almost inclusion s ⊆* t is equivalent to each of L(s) ⊆ L(t), L(s) ≤KB L(t), L(s) ≤K L(t) and J(s) ≤K L(t). In particular the original Fσ ideals already separate the enlarged degrees. The construction supplies a Katětov antichain of size 𝔠 among the extensions. / 对所有 s,t，s ⊆* t 分别等价于 L(s) ⊆ L(t)、L(s) ≤KB L(t)、L(s) ≤K L(t) 及 J(s) ≤K L(t)。因而单用原来的 Fσ 理想作测试就能区分扩张后的度。扩张理想中也有大小为 𝔠 的 Katětov 反链。

### Reverse comparisons / 反向比较

[WeightDiagonal](../InfinitaryCombinatorics/MAD/WeightDiagonal.lean) → [WeightJump](../InfinitaryCombinatorics/MAD/WeightJump.lean) → [WeightFibres](../InfinitaryCombinatorics/MAD/WeightFibres.lean) → [WeightExtremes](../InfinitaryCombinatorics/MAD/WeightExtremes.lean) → [WeightReverse](../InfinitaryCombinatorics/MAD/WeightReverse.lean)

For any A maximal modulo J(s), J(s)+A is strictly above J(s) in Katětov order. More generally, J(s)+A ≤K J(t) forces s finite and t cofinite. The proof bounds the pullback off the nearby rows before using maximality on the remaining image. / 对任意模 J(s) 极大的族 A，J(s)+A 的 Katětov 度严格大于 J(s)。更一般地，J(s)+A ≤K J(t) 蕴含 s 有限且 t 余有限。证明先控制邻近行以外的逆像，再对剩余的像使用极大性。

For the simultaneous L(s) above, that necessary condition suffices for L(s) ⊆ J(t), and hence for both reductions. Equivalently it characterizes when **some** maximal extension of J(s) reduces to J(t). Sufficiency is not asserted for every choice of A. / 对上面同时构造的 L(s)，该必要条件已足以得到 L(s) ⊆ J(t)，因而也给出两种归约。它还恰好刻画何时**存在**某个 J(s) 的极大扩张可归约到 J(t)。充分性限于上述构造或存在量词。

### Simultaneous positive diagonals / 同时保持正性的伪交

[DiagonalPackets](../InfinitaryCombinatorics/MAD/DiagonalPackets.lean) → [CommonChainBound](../InfinitaryCombinatorics/MAD/CommonChainBound.lean) → [SimultaneousRows](../InfinitaryCombinatorics/MAD/SimultaneousRows.lean) → [BranchPackets](../InfinitaryCombinatorics/MAD/BranchPackets.lean) → [CommonPositiveThreshold](../InfinitaryCombinatorics/MAD/CommonPositiveThreshold.lean) → [CommonPositiveTrace](../InfinitaryCombinatorics/MAD/CommonPositiveTrace.lean) → [CommonPacketThreshold](../InfinitaryCombinatorics/MAD/CommonPacketThreshold.lean)

Fix decreasing infinite sets Dₙ. Suppose every Dₙ is positive for every test ideal. Admissible Fσ ideals with arbitrary almost disjoint extensions supply the required finite packets. When every Dₙ loses infinitely many points at some later level, the first possible failure for one common positive pseudointersection is 𝔡. For two such sets with finite intersection it is min(𝔡,𝔯). For a common finite-to-one projection onto Fin on a pseudointersection it is 𝔟, even without the loss hypothesis. Non-tall Fσ ideals already witness the upper bounds. / 固定递减的无限集 Dₙ，要求每层对所有测试理想都正。容许的 Fσ 理想加任意模几乎不交族都提供所需的有限块。若每层都在某个后续层失去无穷多点，则一个共同正伪交首次可能失败的规模是 𝔡，两个交有限的共同正伪交对应 min(𝔡,𝔯)。要求在伪交上共同有限对一投影到 Fin 时门槛是 𝔟，此项无需失点条件。非高 Fσ 理想已能见证各上界。

Below min(𝔡,𝔯) each level may have its own nonempty finite menu. Every sequence of choices gives a positive diagonal. Binary prefixes give a perfect AD family when one test is admissible. With separate finite-to-one maps, a single AD family of indices of size 𝔠 gives 𝔠 distinct almost disjoint positive traces on every domain. / 低于 min(𝔡,𝔯) 时每层可给不同的非空有限选项，任意逐层选择都给出正伪交。有一个容许测试即可用二进制前缀得到完美几乎不交族。各域使用不同的有限对一映射时，同一个大小为 𝔠 的几乎不交指标族在每个域都给出 𝔠 个不同的几乎不交正迹。

### Choices along earlier answers / 依赖既往回答的选择

[ModuloSmallPseudo](../InfinitaryCombinatorics/MAD/ModuloSmallPseudo.lean) → [PositiveHistory](../InfinitaryCombinatorics/MAD/PositiveHistory.lean) → [HistoryChoices](../InfinitaryCombinatorics/MAD/HistoryChoices.lean) → [HistoryAnswers](../InfinitaryCombinatorics/MAD/HistoryAnswers.lean) → [AdaptiveGDelta](../InfinitaryCombinatorics/MAD/AdaptiveGDelta.lean)

For admissible Fσ J and any A almost disjoint modulo J, fewer than 𝔭 constraints have a common positive pseudointersection in J+A if all finite intersections are positive there. Under a fixed positive domain one may also answer a well-ordered sequence of fewer than 𝔭 dense questions. Each question can depend on the full earlier history. One positive pseudointersection works for all answers. / 设 J 为容许的 Fσ 理想，A 是任意模 J 几乎不交族。若少于 𝔭 个限制的各有限交在 J+A 中为正，则它们有一个在 J+A 中为正的伪交。给定正域，可依次回答按良序排列的少于 𝔭 个稠密问题，每一问都允许依赖全部先前回答。所有回答共用同一个正伪交。

EscapesExtensions tests every Fσ enlargement K of J with K+A proper. When |A| < 𝔭 as well, the common set can meet each generator only finitely. For a single cover of ω* by closed Gδ sets and a finite-to-one map, any admissible P⁺ ideal admits a positive set whose image has its whole remainder in one piece. The adaptive version uses the Fσ base and allows an arbitrary AD extension. / EscapesExtensions 检验所有使 K+A 真且扩张 J 的 Fσ 理想 K。若另有 |A| < 𝔭，可让共同集合与每个生成元只交有限点。对一个由闭 Gδ 集组成的 ω* 覆盖和一个有限对一映射，任意容许 P⁺ 理想都有正集使其像的整个余部落在一片中。自适应版使用 Fσ 基础，允许任意几乎不交扩张。

### Convergence on positive sets / 正集上的收敛

[CountableFUFin](../InfinitaryCombinatorics/MAD/CountableFUFin.lean) → [FUFinPositive](../InfinitaryCombinatorics/MAD/FUFinPositive.lean) → [AdaptiveLimits](../InfinitaryCombinatorics/MAD/AdaptiveLimits.lean) → [PositiveProducts](../InfinitaryCombinatorics/MAD/PositiveProducts.lean) → [PositiveProtocols](../InfinitaryCombinatorics/MAD/PositiveProtocols.lean) → [OmegaOneSelection](../InfinitaryCombinatorics/MAD/OmegaOneSelection.lean) → [LocalOmegaOne](../InfinitaryCombinatorics/MAD/LocalOmegaOne.lean)

For admissible Fσ J and A almost disjoint modulo J, a prescribed point in a T₁ space with CountableFUFin or CountableUltraApprox is the ordinary limit on a (J+A)-positive subdomain exactly when every neighborhood has positive trace. CountableFUFin permits unbounded packet sizes. In compact T₁ products of fewer than 𝔭 such factors, one positive set gives convergence in all coordinates. Each factor can use either criterion. / 设 J 为容许的 Fσ 理想，A 为模 J 几乎不交族。在满足 CountableFUFin 或 CountableUltraApprox 的 T₁ 空间中，指定点能在一个 J+A 正子域上成为通常极限，当且仅当每个邻域的迹都为正。前一条件允许无统一大小上界的有限块。少于 𝔭 个这样的紧 T₁ 因子的积中，存在一个正集使所有坐标收敛，各因子可各自选用判据。

OmegaOneOrthogonalSelection follows from ℵ₁ < 𝔭. It implies that σK, 𝔰, 𝔞 and the size of every infinite maximal family modulo any admissible Fσ ideal exceed ℵ₁. Thus all equal 𝔠 if also 𝔠 = ℵ₂. The local version counts only generators with positive trace and guarantees finite intersections with those generators. / ℵ₁ < 𝔭 蕴含 OmegaOneOrthogonalSelection。该选择原理使 σK、𝔰、𝔞 和任意容许 Fσ 理想上每个无限模极大家族的大小均超过 ℵ₁。若另有 𝔠 = ℵ₂，这些值都等于 𝔠。局部版只计算正迹生成元的数量，并保证与这些生成元交有限。

### Costs of finite witnesses / 有限见证的代价

[SmallPackets](../InfinitaryCombinatorics/MAD/SmallPackets.lean) → [SmallPacketExtensions](../InfinitaryCombinatorics/MAD/SmallPacketExtensions.lean) → [SmallTraceLimit](../InfinitaryCombinatorics/MAD/SmallTraceLimit.lean) → [SmallCostTest](../InfinitaryCombinatorics/MAD/SmallCostTest.lean)

Fix a lower semicontinuous submeasure φ, finite tests for Fσ J and a map p. The map reduces Exh(φ) to J on X exactly when finite ranges pull back to J-small traces on X and some test has a positive lower bound for the φ-costs of the images of all its witnesses inside X. The dual small-trace criterion works simultaneously for countably many tests and maps. / 固定下半连续次测度 φ、Fσ 理想 J 的有限检验与映射 p。该映射把 Exh(φ) 归约到 J 在 X 上的限制，当且仅当有限值集在 X 上的逆像都是 J 小集，且某一项检验在 X 内的所有见证的像有统一正代价下界。对偶的小迹判据可同时用于可数多个测试及映射。

After adjoining any modulo-AD family to a block width ideal, every positive set has a positive subset with small image in a prescribed tall admissible P-ideal. The blocks may overlap or be infinite. For countably many finite-to-one maps, one summable set of arbitrarily small positive budget keeps all required traces positive, contains countably many earlier small sets modulo finite error and leaves ultrafilters extending the dual unchanged off that cut. / 给块宽理想添加任意模几乎不交族后，每个正集仍有正子集，其像属于指定的高容许 P-理想。块允许重叠或无限。对可数多个有限对一映射，可在任意正预算内取同一个可和集，使所需各迹保持正、模有限包含先前可数多个小集，且从超滤子成员中删去该集后仍属于原来扩张对偶滤子的超滤子。

### One pseudointersection for many inverse images / 多个逆像的共同伪交

[JointPacketChoice](../InfinitaryCombinatorics/MAD/JointPacketChoice.lean) → [JointPositiveTraces](../InfinitaryCombinatorics/MAD/JointPositiveTraces.lean) → [JointTraceProjection](../InfinitaryCombinatorics/MAD/JointTraceProjection.lean) → [JointTraceSharp](../InfinitaryCombinatorics/MAD/JointTraceSharp.lean)

Fix fewer than 𝔭 tests. Each test has its own admissible Fσ ideal Jᵢ, arbitrary modulo-AD extension Aᵢ, domain Yᵢ and map pᵢ. Call Z successful when Yᵢ ∩ pᵢ⁻¹[Z] is positive for Jᵢ+Aᵢ for every i. If X intersected with any finite subcollection of fewer than 𝔭 constraints is successful, there is a successful common pseudointersection inside X. The maps need not be finite-to-one. / 固定少于 𝔭 个测试。各测试有各自的容许 Fσ 理想 Jᵢ、任意模几乎不交扩张 Aᵢ、域 Yᵢ 和映射 pᵢ。若每个 Yᵢ ∩ pᵢ⁻¹[Z] 对 Jᵢ+Aᵢ 都正，就称 Z 通过测试。给定少于 𝔭 个限制，若 X 与它们的每个有限交都通过测试，则 X 内有通过测试的共同伪交。映射无需有限对一。

For finite-to-one maps one can choose a finite-to-one q on the common indices so that the restriction of each trace to q⁻¹[B] stays positive exactly when B is infinite. For every fixed nonempty system of this kind and every successful X, the least number of centered constraints that can defeat the common positive pseudointersection is exactly 𝔭. Only the constraints vary in the upper bound. / 若各映射有限对一，可取公共指标上的有限对一映射 q，使各迹再限制到 q⁻¹[B] 后为正恰好等价于 B 无限。对每一套这样的非空固定测试及每个通过测试的 X，能阻断共同正伪交的中心限制族最小规模恰为 𝔭。上界构造只改变限制族。

### One family for prescribed ideals / 同时对指定理想为正的族

[SmallPowers](../InfinitaryCombinatorics/Invariants/SmallPowers.lean) → [JointOrthogonal](../InfinitaryCombinatorics/MAD/JointOrthogonal.lean) → [CommonRequirements](../InfinitaryCombinatorics/MAD/CommonRequirements.lean) → [CommonPositiveExtension](../InfinitaryCombinatorics/MAD/CommonPositiveExtension.lean) → [CommonPositiveMany](../InfinitaryCombinatorics/MAD/CommonPositiveMany.lean) → [CommonPositiveMaximal](../InfinitaryCombinatorics/MAD/CommonPositiveMaximal.lean) → [CommonPositiveSupport](../InfinitaryCombinatorics/MAD/CommonPositiveSupport.lean) → [CommonPositiveThresholds](../InfinitaryCombinatorics/MAD/CommonPositiveThresholds.lean)

Assume 𝔭 = 𝔠 and fix a nonempty list of fewer than 𝔠 admissible Fσ ideals. There is an ordinary Laflamme MAD family A of size 𝔠 that is maximal modulo each designated ideal **with every member retained**. Any common infinite AD seed of size below 𝔠 extends to such a family. For every further admissible Fσ ideal L the L-positive members are maximal modulo L. / 设 𝔭 = 𝔠，预先指定非空且规模小于 𝔠 的一组容许 Fσ 理想。存在大小为 𝔠 的普通 Laflamme MAD 族 A，模每个指定理想都极大，且**保留全部成员**。任何满足各理想正性要求、大小小于 𝔠 的无限普通 AD 种子都可扩张。对另外任意容许 Fσ 理想 L，留下的 L-正成员模 L 极大。

For fewer than 𝔠 further pairs (Lᵣ,Yᵣ), count a ∈ A with a ⊆ X and all Yᵣ ∩ a positive for Lᵣ. This number is finite or 𝔠. The latter holds exactly when X has infinite support for each designated ideal and every Yᵣ ∩ X has infinite support for Lᵣ. On every common positive X, even with all Lᵣ equal to one designated ideal, the first possible failure under these support conditions occurs at 𝔠 requests. / 再给少于 𝔠 个请求 (Lᵣ,Yᵣ)，要求 a ∈ A 整体包含于 X 且每个 Yᵣ ∩ a 都对 Lᵣ 为正。解数或有限或为 𝔠。后一种情形恰好要求 X 对各指定理想有无限支撑，且每个 Yᵣ ∩ X 对 Lᵣ 有无限支撑。在每个共同正域 X 上，即使所有 Lᵣ 都固定为某一个指定理想，满足支撑条件却无解的最小请求数仍为 𝔠。
