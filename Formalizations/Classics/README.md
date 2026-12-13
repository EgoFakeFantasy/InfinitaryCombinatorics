# MAD 与实数上的基数不变量

入口为 `import Formalizations`，命名空间为 `InfinitaryCombinatorics.Formalizations.Classics`。各项陈述都在根目录 CheckFormalizations.lean 复核。

| 定理 | 数学内容 | 证明 |
|---|---|---|
| [Psi.mad_iff_pseudocompact](Psi.lean) | 对无限 AD 族，MAD 等价于 Ψ 空间的伪紧性 | 每个非空开集选一个自然数。值域有限时取无限重复点，否则用极大性得到聚点。反向用正交无限集的孤立单点列。 |
| [bounding_le_reaping](Intervals.lean) | 𝔟 ≤ 𝔯 | 用共同最终上界产生交替区间，分裂族中每个无限集。 |
| [omegaSplitting_le_dominating](Intervals.lean) | 𝔰 ≤ 𝔰ω ≤ 𝔡 | 先对可数多个取下一点函数做对角控制，然后从支配族取一个函数。 |
| [bounding_regular](Cofinality.lean) | 𝔟 正则 | 按共尾子集覆盖最小无界族，分别取界再统一。 |
| [bounding_le_cof_dominating](Cofinality.lean) | 𝔟 ≤ cf(𝔡) | 每个小片取不被它支配的见证，共同上界将逃离整个支配族。 |

Ψ 的底集是 ℕ 与 A 的不交和。开集在每个所含附加点处包含相应成员的余有限部分。`Pseudocompact` 采用每列非空开集都有聚点的刻画，聚点的每个开邻域须与无穷多项相交。未在此证明它和连续实函数有界定义的一般等价。`tbe_open_iff` 对照了外部空间的开集。基础库另有 [van Douwen 分片](../../docs/TopologyByExample.md)。

文献背景可查 [Vaughan, Small uncountable cardinals and topology](https://staff.fnwi.uva.nl/j.vanmill/papers/papers1990/opit.pdf#page=196) 和 [Hrušák 等关于 Ψ 空间的回顾](https://www.matmor.unam.mx/~michael/reprints_files/pseudocompactness_of_hyperspaces.pdf#page=2)。这里按结论组织，不为逐条不等式判定最早归属。
