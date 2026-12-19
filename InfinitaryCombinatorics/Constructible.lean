import InfinitaryCombinatorics.Constructible.Inheritance
import InfinitaryCombinatorics.Constructible.MorassLower
import InfinitaryCombinatorics.Constructible.MorassLabelFamily
import InfinitaryCombinatorics.Constructible.MorassInitialFactors
import InfinitaryCombinatorics.Constructible.MorassCoordinateFactors

/-! # Square and morass diagrams / 平方与 morass 图

Opt-in import for both directions of the comparison with YesMetaZFC.
The object proofs live in `Jensen/SquareConstructible.lean`,
`Jensen/MorassLowerDiagram.lean` and `Jensen/MorassCofinal.lean`.
Open `InfinitaryCombinatorics.Constructible.Universe` for these applications.

* `native_morass_in_L_iff` compares the relativized morass sentence
  with native diagrams having a single code in the inner model.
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
* `native_of_pair_maps` still requires a common narrow diagram and
  a retained family with the prescribed two-point maps.
* `square_in_L` takes arbitrary ordinal indices for κ and its L-successor.
* `square_at_cardinal` finds the latter for any infinite mathlib cardinal.
* `jensenSquare_of_successor` uses agreement at that one successor.
* `statement_in_L_iff` reads the relativized sentence in native terms.
* `statement_iff` reads the unrelativized sentence in the same way.
* `successor_alternatives` compares the two Hartogs numbers for any ordinal.
* `square_for_every_cardinal` includes the empty systems at finite cardinals.

MorassRepresentation 双向翻译有统一编码的图。MorassModel 中
的顶层构造仍要求一张下部图与足够大的路径链。

MorassLabelFamily 从 L 中同一族编码读出序嵌入。每个终点在闭无界多行出现，
每个更小的点最终都落在相应的值域里。
`bounded_label_family` 还给出每一行所有序嵌入定义域的统一序数界。
在 `prefix_label_family` 中，同一行的两张图在公共标记处和此前具有相同前缀。
`initial_label_family` 对任意公共值给出先前整段的唯一分解，比较映射也有 L 内编码。
`coordinate_label_family` 证明命中同一行同一坐标的比较映射前缀相同，即使该处的标签不同。
用 `native_of_pair_maps` 补齐顶层时，
仍需在同一下部图中保留足够多的值域并实现两点之间的映射。

按需导入。先读 InnerStatement 中的 L 内结论，再读 NativeStatement
和 Transfer 中的外部推论。Inheritance 比较内外两套 Hartogs 数。L 内的后继基数可与外界不同。
CheckConstructible.lean 展示树、MAD 和尺度模块的直接用法。
-/
