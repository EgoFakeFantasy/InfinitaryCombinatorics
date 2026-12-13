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
