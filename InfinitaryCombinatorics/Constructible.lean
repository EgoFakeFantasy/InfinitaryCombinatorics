import InfinitaryCombinatorics.Constructible.Inheritance
import InfinitaryCombinatorics.Constructible.MorassLower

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
* `square_in_L` takes arbitrary ordinal indices for κ and its L-successor.
* `square_at_cardinal` finds the latter for any infinite mathlib cardinal.
* `jensenSquare_of_successor` uses agreement at that one successor.
* `statement_in_L_iff` reads the relativized sentence in native terms.
* `statement_iff` reads the unrelativized sentence in the same way.
* `successor_alternatives` compares the two Hartogs numbers for any ordinal.
* `square_for_every_cardinal` includes the empty systems at finite cardinals.

MorassRepresentation 双向翻译有统一编码的图。MorassModel 中
的顶层构造仍要求一张下部图与足够大的路径链。

按需导入。先读 InnerStatement 中的 L 内结论，再读 NativeStatement
和 Transfer 中的外部推论。Inheritance 比较内外两套 Hartogs 数。L 内的后继基数可与外界不同。
CheckConstructible.lean 展示树、MAD 和尺度模块的直接用法。
-/
