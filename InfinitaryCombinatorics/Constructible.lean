import InfinitaryCombinatorics.Constructible.Inheritance
import InfinitaryCombinatorics.Constructible.MorassLower
import InfinitaryCombinatorics.Constructible.MorassLabelFamily
import InfinitaryCombinatorics.Constructible.MorassInitialFactors
import InfinitaryCombinatorics.Constructible.MorassCoordinateFactors
import InfinitaryCombinatorics.Constructible.MorassDimensions
import InfinitaryCombinatorics.StrongGuessing
import InfinitaryCombinatorics.MorassTwo

/-! # Square and morass diagrams / 平方与 morass 图

Opt-in import for both directions of the comparison with YesMetaZFC.
The object proofs live in `Jensen/SquareConstructible.lean`
and `Jensen/MorassExistence.lean`.
Open `InfinitaryCombinatorics.Constructible.Universe` for these applications.

* `diamond_in_L` works on each stationary subset of a regular uncountable
  cardinal in L. `square_with_diamondPlus_at_cardinal` gives square,
  diamond-plus and diamond-star at one and the same internal successor.
  `ostaszewski_in_L` gives one coherent square sequence that also
  guesses sequences of cofinal sets and clubs. Its successor is computed in L.
  See `docs/StrongGuessing.md` for the precise graph and width tests.

* For gap two, `Jensen.MorassTwo.bounded_in_L_derives_iff` reduces the
  original ZF proof target to proper stages and bounded pieces in L.
  `widthSeparation_derives` rules out every lower diagram sharing all
  its first κ rows with a full gap-one diagram of height κ. See `docs/MorassTwo.md`.
* `RegularInL.morass` gives a simplified (κ,1)-morass at each regular
  uncountable cardinal of L. Use `morass_in_L` for a specified L-successor
  or `morass_at_cardinal` for an ambient regular uncountable cardinal.
* `Constructible.simplified_code_iff` preserves the code in both directions.
  At the ambient successor, `simplified_native_iff` uses `N.Simplified κ` directly.
  `native_morass_in_L_iff` compares the relativized morass sentence
  with native diagrams having a single code in the inner model.
* `simplified_morass_of_successor` gives the usual native size bounds
  if the two successors agree. `simplified_morass_of_all` yields this
  diagram and a Kurepa tree under V=L.
* `native_lower` constructs all rows below the base in the same model.
* `native_of_prescriptions` completes such a diagram given a large
  separated family of cofinal prescriptions.
* `label_family` gives one family of ordinal charts in L. Use
  `LabelFamily.at_endpoint` for a club of rows ending at a label and
  `LabelFamily.captures` for eventual coverage of each smaller label.
* `bounded_label_family` bounds all embedding domains at a given row
  by a single ordinal below the base.
* `prefix_label_family` also gives agreement on the position of any
  shared label and on all earlier values within that row.
* `initial_label_family` gives unique factors on closed initial segments
  at any shared value of two charts on ordered rows.
* `coordinate_label_family` compares the factors even when the labels
  at their shared target coordinate differ.
* `native_of_pair_maps` is an alternative criterion using prescribed
  two-point maps and a retained family in a shared narrow diagram.
* `square_in_L` takes arbitrary ordinal indices for κ and its L-successor.
* `square_at_cardinal` finds the latter for any infinite mathlib cardinal.
* `jensenSquare_of_successor` uses agreement at that one successor.
* `statement_in_L_iff` reads the relativized sentence in native terms.
* `statement_iff` reads the unrelativized sentence in the same way.
* `successor_alternatives` compares the two Hartogs numbers for any ordinal.
* `square_for_every_cardinal` includes the empty systems at finite cardinals.

`diamond_in_L` 处理 L 中任意不可数正则基数上的每个驻集。
`square_with_diamondPlus_at_cardinal` 在同一个内部后继处给出平方、◇⁺ 和 ◇*。
`ostaszewski_in_L` 在 L 计算的后继处给出同时猜测共尾集列与 club 的同一条相干平方序列。
宽度见证和全图的解释见 `docs/StrongGuessing.md`。

简化二阶 morass 的原核目标已归约到 L 内的真阶段和有界片段。
`Jensen.MorassTwo.bounded_in_L_derives_iff` 给出双向推导。
`widthSeparation_derives` 排除与高为 κ 的完整 gap-one 图共享前 κ 行的下图。
`blocked_in_L_derives` 因而排除 `prepared_pair` 的见证。其他种子仍需构造。

用 `RegularInL.morass` 取得 L 中任意不可数正则基数上的简化 (κ,1)-morass。
`morass_in_L` 接受给定的 L 内后继，`morass_at_cardinal` 从外界的不可数正则基数出发。
`Constructible.simplified_code_iff` 在两个方向上保留同一份编码。
在外界后继处，可用 `simplified_native_iff` 从原生谓词直接恢复对象公式。
当内外后继一致时，`simplified_morass_of_successor` 给出原生 `N.Simplified κ`。
在 V=L 下，`simplified_morass_of_all` 同时给出这张图及其 Kurepa 树。

MorassLabelFamily 从 L 中同一族编码读出序嵌入。每个终点在闭无界多行出现，
每个更小的点最终都落在相应的值域里。
`bounded_label_family` 还给出每一行所有序嵌入定义域的统一序数界。
在 `prefix_label_family` 中，同一行的两张图在公共标记处和此前具有相同前缀。
`initial_label_family` 对任意公共值给出先前整段的唯一分解，比较映射也有 L 内编码。
`coordinate_label_family` 证明命中同一行同一坐标的比较映射前缀相同，即使该处的标签不同。
另有判据 `native_of_pair_maps`，可用同一下部图上保留的值域和指定的两点映射补齐顶层。

按需导入。先读 InnerStatement 中的 L 内结论，再读 NativeStatement
和 Transfer 中的外部推论。Inheritance 比较内外两套 Hartogs 数。L 内的后继基数可与外界不同。
CheckConstructible.lean 展示树、MAD 和尺度模块的直接用法。
-/
