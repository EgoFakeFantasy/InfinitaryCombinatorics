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

These are characterizations and transfer theorems. Only the unrestricted free ultrafilter base is constructed here. The existence of special ultrafilters and the analytic P-ideal representation theorem are separate questions.
此处证明刻画与传递定理。存在性构造覆盖普通自由超滤子基。特殊超滤子的存在性与解析 P 理想表示定理不在本批范围内。

[Blass](https://www.math.cmu.edu/~eschimme/Appalachian/BLASS.pdf) · [Ultrafilters and the Katětov order](https://matmor.unam.mx/~oguzman/ultrasurvey.pdf) · [Cardinal characteristics / 基数不变量](Invariants.md).
