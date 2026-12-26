# Simplified gap two · 简化二阶 morass

[Object language and construction · 对象语言与构造](../../../docs/MorassTwo.md)

| Start · 起点 | Result · 结果 |
| --- | --- |
| [Arrows](Arrows.lean) → [Embeddings](Embeddings.lean) | The three actions, naturality and composition · 三种作用、自然性与复合 |
| [Left](Left.lean) → [Amalgamation](Amalgamation.lean) | All left branches and the unique right branch · 全部左分支和唯一右分支 |
| [Tail](Tail.lean) → [Fork](Fork.lean) → [Slide](Slide.lean) | Extending a translated tail and the one-step criterion · 由平移尾段构造右分支及单步判据 |
| [Stages](Stages.lean) → [Projection](Projection.lean) → [Joint](Joint.lean) | Agreement, projection and finite common lifts · 初段唯一、投影及有限共同提升 |
| [Cut](Cut.lean) → [Across](Across.lean) → [Lifts](Lifts.lean) | Restriction and lifting a given lower arrow · 截断与指定下层箭头的提升 |
| [Direct](Direct.lean) | Left embeddings and uniqueness of prolongations at a continuous target · 全部左支与连续目标处延长的唯一性 |
| [Bounded](Bounded.lean) → [Separation](Separation.lean) | Factoring between two images of a coordinate · 分解同坐标两像之间的箭头 |
| [Refinement](Refinement.lean) → [Terminal](Terminal.lean) → [Assembly](Assembly.lean) | Bounded pieces and the terminal assembly criterion · 有界片段与终行组装等价条件 |

[WidthGap](WidthGap.lean) proves that a full upper table forces strictly
smaller widths on a club than an independent gap-one diagram of the
same height. The comparison uses ranks in the two orders.

[WidthGap](WidthGap.lean) 证明，若有完整上层，则按序数秩对齐后，下图在一个 club
上的行宽严格小于另一张与上层同高的完整 gap-one 图的相应行宽。

`Atlas.criterion` still requires a coherent system of proper stages and
directed pieces. The lower diagram alone does not supply these data.

`Atlas.criterion` 仍要求相干的真阶段系统和有向片段族。单有下图还不够。
