# Stationary sets and trees · 驻集与树

Use the public import `InfinitaryCombinatorics`. The underlying well order is X, with labels in the same universe.
统一入口为 `InfinitaryCombinatorics`。良序底集 X 与树的标签处于同一宇宙层级。

| Source / 源码 | Results / 结论 |
| --- | --- |
| [Approachability](../InfinitaryCombinatorics/Principles/Approachability.lean) | The ideal of sets approachable modulo a club contains NS, is normal and closed under unions of size below cf(X). Its being improper is equivalent to the existing PCF approachability property. / 模 club 可达的集合构成包含非驻理想的正规理想，对小于 cf(X) 项的并封闭。全集属于该理想恰好等价于 PCF 库的 AP。 |
| [Guessing](../InfinitaryCombinatorics/Principles/Guessing.lean) | ◇⁺ guesses the club as well as the target. ◇* gives simultaneous initial-segment guesses and implies ◇ via ◇⁻ on every stationary subdomain. One-set reflection recovers the PCF definition. Common reflection points are stationary under simultaneous reflection. / ◇⁺ 同时猜测目标和 club，◇* 在对角交上同时猜测初段，并经 ◇⁻ 推出每个驻子域上的 ◇。单集反射与 PCF 版本等价，同时反射给出驻多共同反射点。 |
| [TreeStructure](../InfinitaryCombinatorics/Principles/TreeStructure.lean) | Level-preserving embeddings, branch cardinalities of products, Aronszajn products, Kurepa to weak Kurepa, and specialization iff partition into fewer than the height cardinal many antichains. / 保层嵌入、树积分支数、Aronszajn 积、Kurepa 推出弱 Kurepa、特殊化与少于高度基数个反链的分解等价。 |

The approachability and diagonal coding arguments assume uncountable cofinality, no last point and small initial segments. Reflection points have uncountable cofinality. The ideal need not be proper. Products require infinite height for the width bound.
可达理想和对角编码要求不可数共尾度、无末元和小初段。反射点要求不可数共尾度。理想允许非真。树积的宽度界要求高度无限。

[Existing square and scale results / 既有平方原则与尺度结果](SquareCichon.md) · [Sealing criterion / 封闭反链的判据](../InfinitaryCombinatorics/Principles/Sealing.lean).
