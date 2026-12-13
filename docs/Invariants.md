# Cardinal characteristics · 基数不变量

[Proof inventory, forcing and preservation · 证明索引、力迫与保持](InvariantForcing.md)

Import `InfinitaryCombinatorics`. Names below are relative to `InfinitaryCombinatorics.Invariants` unless noted.
统一入口为 `InfinitaryCombinatorics`。除特别注明外，下表使用 `InfinitaryCombinatorics.Invariants` 下的名称。

| Module / 模块 | Results / 已证结论 |
| --- | --- |
| [Relational](../InfinitaryCombinatorics/Invariants/Relational.lean) | `Relational.GT R S` gives b(S) ≤ b(R) and d(R) ≤ d(S) when the source minima have witnesses. Duality, products, tagged sums, and both map characterizations of Tukey order. / 在相应极小值有见证时给出两个方向的比较，另有对偶、积、带标记和与 Tukey 序的无界映射及共尾映射刻画。 |
| [IdealSystems](../InfinitaryCombinatorics/Invariants/IdealSystems.lean) | In `InfinitaryCombinatorics.SetIdeal`, membership gives non and cov, inclusion gives add and cof. / 成员关系和包含关系分别恢复原理想的两对不变量。 |
| [Tower](../InfinitaryCombinatorics/Invariants/Tower.lean) | `tower_bounds`, `distributivity_le_splitting` prove 𝔭 ≤ 𝔱 ≤ 𝔥 ≤ 𝔰. The tower can terminate at a proper initial segment. / 在初段或整个良序上取得严格模有限递降、无无限伪交的塔。 |
| [Groupwise](../InfinitaryCombinatorics/Invariants/Groupwise.lean) | `distributes_iff`, `groupwise_bounds`, `distributivity_le_bounding` give density below every condition, 𝔥 ≤ 𝔤 ≤ 𝔡 and 𝔥 ≤ 𝔟. / 通过单射搬运到任意无限集合下方，利用间隔加细和避开区间证明比较。 |
| [Slaloms](../InfinitaryCombinatorics/Invariants/Slaloms.lean) | Variable alphabets and widths, width monotonicity, anti-localization duality, width-one equivalence with eventual difference, localization from the null ideal and 𝔟 ≤ 𝔞ₑ ≤ 𝔠. / 字母表与宽度可变，证明宽度单调性、反定位对偶、宽度一与最终不同关系的等价、从零测理想得到定位及极大最终不同族的基数界。 |

## Conventions · 约定

* A GT map sends challenges forward and responses backward. The product requires both answers. The sum lets the challenge choose a side. The maximum formulas for dominating numbers assume the maximum is infinite.
* GT 映射正向送出问题、反向取回应答。积要求同时满足两项，和由问题选择一侧。支配数的最大值公式要求该最大值为无限基数。
* Interval endpoints can start above zero. Adding or removing the finite initial block does not affect downward closure modulo finite. Anti-localization means eventual avoidance. Zero width is allowed, so existence of catching slaloms requires a width condition.
* 区间起点可大于零，首段的有限差异由模有限向下封闭吸收。反定位采用最终避开。允许零宽度，因此捕获见证需要宽度条件。
* The comparison 𝔭 ≤ 𝔱 is one direction. The reverse inequality and the general gap theory are outside this increment.
* 本批仅给出 𝔭 ≤ 𝔱 这一方向。逆向不等式和一般空隙理论尚未覆盖。

## Reading · 参考

[Blass, Ultrafilters and Cardinal Characteristics](https://www.math.cmu.edu/~eschimme/Appalachian/BLASS.pdf) · [Cardona & Mejía, Localization and anti-localization cardinals](https://arxiv.org/abs/2305.03248) · [Cichoń diagram / Cichoń 图](SquareCichon.md).

## Cofinalities, independence and permutations · 共尾度、独立族与置换

* [Cofinality](../InfinitaryCombinatorics/Invariants/Cofinality.lean) proves regularity of 𝔟, 𝔱 and 𝔥, and 𝔟 ≤ cf(𝔡). The two results on bounding and dominating numbers use transitivity and witnessed minima for an arbitrary relation on one base.
* [Generalized](../InfinitaryCombinatorics/Invariants/Generalized.lean) proves κ < 𝔟κ ≤ cf(𝔡κ), regularity of 𝔟κ, 𝔟κ ≤ 𝔯κ and 𝔰κ ≤ 𝔡κ for every infinite regular κ. The proof chooses two disjoint intervals at each stage, starting above all earlier endpoints. It identifies cofinal subsets of the initial ordinal with subsets of size κ.
* [Independence](../InfinitaryCombinatorics/Invariants/Independence.lean) extends any independent family to a maximal one. Applied to the PaperLib family it gives a maximal independent family of size 2^κ on every infinite κ. On ω the finite Boolean combinations are unreaped, hence 𝔯 ≤ 𝔦 ≤ 𝔠.
* [Permutations](../InfinitaryCombinatorics/Invariants/Permutations.lean) proves 𝔟 ≤ 𝔞ₚ ≤ 𝔠. Given fewer than 𝔟 permutations, bound their values and those of their inverses. Along each ray of a strictly increasing injection above these bounds, pair off successive points to obtain an involution eventually different from all the permutations.

𝔟、𝔱、𝔥 均为正则基数，并有 𝔟 ≤ cf(𝔡)。对每个无限正则 κ，以初始序数作为底集，证明 κ < 𝔟κ ≤ cf(𝔡κ)、𝔟κ 的正则性、𝔟κ ≤ 𝔯κ 与 𝔰κ ≤ 𝔡κ。每步取两段互不相交的区间，起点严格超过所有旧端点。

任意独立族都有极大扩张。将这一点用于基数划分库中的 PaperLib 构造，得到每个无限 κ 上大小为 2^κ 的极大独立族。在 ω 上考察所有有限布尔组合，得到 𝔯 ≤ 𝔦 ≤ 𝔠。对小于 𝔟 个置换同时控制正向与逆向函数，再把界以上的一条严格递增单射分解为射线，沿射线成对匹配便得到逃逸对合，从而 𝔟 ≤ 𝔞ₚ ≤ 𝔠。
