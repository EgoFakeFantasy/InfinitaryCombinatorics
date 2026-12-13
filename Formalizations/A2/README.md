# A2: monochromatic sets in strictly Delta-regressive colourings

[中文](#中文) | [English](#english)

## English

This directory formalizes the mathematical results of Haoxuan Ye,
*Monochromatic sets in strictly Delta-regressive colourings* (A2), using the
repository's first-difference and pair-colouring library.
The preprint is archived on [Zenodo](https://doi.org/10.5281/zenodo.22846175).
The entry point is:

```lean
import Formalizations.A2.Paper
open InfinitaryCombinatorics.Formalizations.A2
```

### Proved results

- **Theorem 2.2:** for every ordinal `κ > ω`, every Delta-regressive colouring on
  `2^κ` has a monochromatic four-element set inside the zero cone, in a colour
  below `ω`. The ordinal and its universe are arbitrary; no regularity hypothesis
  or finite approximation replaces this statement.
- **Theorem 2.3:** the explicit colouring on `2^(ω+1)` has no five-clique and has a
  four-clique of colour zero.
- **Theorem 2.4:** every such colouring on `2^ω` into `ω` has a triangle.
- Lemma 3.1 and Corollary 3.2; the normalized embedding of Remark 3.3, including
  resetting the unconstrained first-difference-zero case to colour zero.
- The finite-terminal-colour variation in Remark 4.1, and the canonical-copy
  statement of Proposition 4.2 (no claim of a global no-five bound on longer spaces).
- The complete diagonal proof of the Lambie-Hanson--Soukup maximality lemma
  (Lemma 5.1), rigidity on the zero cone (Lemma 5.2), the explicit three-point
  calculation for Observation 2.1 of arXiv v2, and Proposition 5.3 with the
  colour set enlarged to `ω+1`.

See [the paper-to-code map](PAPER_COVERAGE.md) for precise declarations and
[the input audit](SOURCE_REVIEW.md) for what was retained and replaced.

### Representation

`Branch κ` is `Set.Iio κ → Bool`. `PairColoring` is a symmetric function whose
values on the diagonal are irrelevant. `HasClique n` explicitly includes an
embedding of `Fin n`, so all vertices are distinct. Regressivity is required
only for distinct points with positive first difference. No constraint at first
difference zero is silently added.

The triangle proof uses `ℕ → Bool` internally. `omegaEquiv` and the
first-difference transport lemmas identify it with the ordinal-indexed space;
`theorem_2_4` is exported with the paper's original domain and colour set.
All ordinal statements are universe-polymorphic. The `Theorem22`, `Theorem23`,
`Theorem24`, and `Proposition53` proposition definitions are acceptance
interfaces; each now has an unconditional theorem witness.

### Verification

Run `./verify.ps1` from the repository root, with the pinned Lean 4.30.0 and
mathlib revision. This checks the entire library, expanded acceptance statements,
module coverage, forbidden constructs, the unchanged R0 snapshot, source hashes,
and every project's transitive kernel dependencies. Permitted logical axioms are
only `propext`, `Classical.choice`, and `Quot.sound`.

Current evidence is in [the source manifest](../../verification/manifest.json),
[expanded statements](../../verification/formalizations-statements.log), and
[the axiom audit](../../verification/axiom-audit.log). CI repeats the same gate.
A build alone is not the criterion for accepting the paper's statements.

### Scope and attribution

This is a formalization of the stated paper results, not a claim of mathematical
priority or independent peer review. The maximality lemma and original problem
are due to Lambie-Hanson and Soukup; this development proves the used special
case internally. The correction is restricted to the displayed formula in
arXiv:2002.02480v2. The earlier cycle theorem, literature discussion, and questions
about infinite or uncountable monochromatic sets are not new proved claims here.

The original WorkBuddy contribution supplied valid sharpness proofs and useful
binary lemmas. The completion supplies the two missing main proofs, their full
supporting lemmas, boundary examples, transfer results, and integrated acceptance
checks. [Input hashes](input-source-hashes.json) identify the reviewed input.

## 中文

**A2 严格 Δ 退化染色中的单色集**

本目录形式化 Haoxuan Ye 的[论文](https://doi.org/10.5281/zenodo.22846175)。导入 `Formalizations.A2.Paper`，打开命名空间 `InfinitaryCombinatorics.Formalizations.A2`。

- 定理 2.2 适用于任意序数 κ > ω。在 2^κ 的零锥中，存在颜色小于 ω 的单色四元集，无须假设 κ 正则。
- 定理 2.3 给出 2^(ω+1) 上的显式染色，排除五点团并实现颜色为零的四点团。定理 2.4 在 2^ω 和自然数颜色下得到单色三角形。
- 已证引理 3.1、推论 3.2、注记 3.3 的归一化嵌入、注记 4.1 的有限末端颜色变体及命题 4.2 的规范副本结论。更长空间上的整体五点上界不在该命题内。
- 第五节包含 Lambie-Hanson–Soukup 极大性引理的对角证明、零锥刚性、原文三点计算和颜色扩张到 ω+1 时的命题 5.3。

`Branch κ` 使用 κ 下初段到 Bool 的函数。染色对称，退化性只约束互异且首个差异位置大于零的点对。单色团要求顶点互异。三角形证明经 `omegaEquiv` 回到原序数定义域。

参见[论文对应表](PAPER_COVERAGE.md)和[来源审查](SOURCE_REVIEW.md)。在仓库根目录运行 `./verify.ps1` 核对公开陈述及传递公理依赖。文献中的圈定理和无限单色集等后续问题不在此次形式化范围内。
