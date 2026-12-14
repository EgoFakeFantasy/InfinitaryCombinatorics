# MAD 与实数上的基数不变量

[中文](#中文) | [English](#english)

## 中文

入口为 `import Formalizations`，命名空间为 `InfinitaryCombinatorics.Formalizations.Classics`。各项陈述都在根目录 CheckFormalizations.lean 复核。

| 定理 | 数学内容 | 证明 |
|---|---|---|
| [Guzman.plus_ramsey_mad](Guzman.lean) | [Guzmán 定理 23](https://arxiv.org/pdf/1810.08763#page=11)：存在 ⁺-Ramsey MAD 族 | 𝔞 < 𝔰 时用 𝔞 < 𝔡 与 Miller 保持。𝔰 ≤ 𝔞 时沿正分枝树递归，另得完全可分与势 𝔠；推论 25 可限定在指定高理想中。 |
| [Guzman.simultaneous_separation](PlusObstruction.lean) | [Guzmán 推论 27](https://arxiv.org/pdf/1810.08763#page=14)：在 𝔰 ≤ 𝔞 下同一 ⁺-Ramsey MAD 族非弱紧、非 Laflamme 且被 Sacks 力迫破坏 | 同时落入三个高理想的交。 |
| [Psi.mad_iff_pseudocompact](Psi.lean) | 对无限 AD 族，MAD 等价于 Ψ 空间的伪紧性 | 每个非空开集选一个自然数。值域有限时取无限重复点，否则用极大性得到聚点。反向用正交无限集的孤立单点列。 |
| [bounding_le_reaping](Intervals.lean) | 𝔟 ≤ 𝔯 | 用共同最终上界产生交替区间，分裂族中每个无限集。 |
| [omegaSplitting_le_dominating](Intervals.lean) | 𝔰 ≤ 𝔰ω ≤ 𝔡 | 先对可数多个取下一点函数做对角控制，然后从支配族取一个函数。 |
| [bounding_regular](Cofinality.lean) | 𝔟 正则 | 按共尾子集覆盖最小无界族，分别取界再统一。 |
| [bounding_le_cof_dominating](Cofinality.lean) | 𝔟 ≤ cf(𝔡) | 每个小片取不被它支配的见证，共同上界将逃离整个支配族。 |

Ψ 的底集是 ℕ 与 A 的不交和。开集在每个所含附加点处包含相应成员的余有限部分。`Pseudocompact` 采用每列非空开集都有聚点的刻画，聚点的每个开邻域须与无穷多项相交。未在此证明它和连续实函数有界定义的一般等价。`tbe_open_iff` 对照了外部空间的开集。`mad_iff_open_cluster` 将同一判据转移到 Ψ 的拓扑实例。基础库另有 [van Douwen 分片](../../docs/TopologyByExample.md)。

文献背景可查 [Vaughan, Small uncountable cardinals and topology](https://staff.fnwi.uva.nl/j.vanmill/papers/papers1990/opit.pdf#page=196) 和 [Hrušák 等关于 Ψ 空间的回顾](https://www.matmor.unam.mx/~michael/reprints_files/pseudocompactness_of_hyperspaces.pdf#page=2)。这里按结论组织，不为逐条不等式判定最早归属。

## English

**MAD families and cardinal characteristics of the continuum**

Import `Formalizations` and open `InfinitaryCombinatorics.Formalizations.Classics`. [Statement checks](../../CheckFormalizations.lean) run with the main library.

- [Guzman.plus_ramsey_mad](Guzman.lean). [Guzmán, Theorem 23](https://arxiv.org/pdf/1810.08763#page=11): a ⁺-Ramsey MAD exists in ZFC. If 𝔞 < 𝔰, use Miller preservation below 𝔡. Under 𝔰 ≤ 𝔞, the tree recursion also gives complete separability, size 𝔠 and the tall-ideal variant (Corollary 25).
- [Guzman.simultaneous_separation](PlusObstruction.lean). [Guzmán, Corollary 27](https://arxiv.org/pdf/1810.08763#page=14): under 𝔰 ≤ 𝔞 a single ⁺-Ramsey MAD fails weak tightness, Laflamme and Sacks preservation. Intersect three tall obstruction ideals.
- [Ψ spaces](Psi.lean). For an infinite AD family, maximality is equivalent to pseudocompactness in the open-set sequence formulation. A cluster point has every neighbourhood meeting infinitely many terms. Choose one natural number from each open set and use either repetition or maximality. Conversely, an infinite orthogonal set supplies a sequence of isolated singletons without a cluster point. The proof uses the sum ℕ ⊕ A and compares its open sets with the bridge via `tbe_open_iff`. `mad_iff_open_cluster` transfers the criterion to the topological space instance. The general equivalence with boundedness of real-valued continuous functions is outside this file.
- [Intervals](Intervals.lean). Alternating intervals of a common eventual bound give 𝔟 ≤ 𝔯. Diagonal bounds for the next-point functions give 𝔰 ≤ 𝔰ω ≤ 𝔡.
- [Cofinality](Cofinality.lean). Bounding cofinal pieces yields regularity of 𝔟. Choosing one escaping function for each small piece of a dominating family gives 𝔟 ≤ cf(𝔡).

See also [van Douwen slicing](../../docs/TopologyByExample.md) and the references to Vaughan and Hrušák et al. above.
