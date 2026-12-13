# Manuscript source

[中文](#中文) | [English](#english)

## English

Title: Weak separation and finite-trace coding: independence of infinite fin-intersecting MAD families
Author: Haoxuan Ye
Date: 2026-09-29
Language: English

`main.tex` is a standalone LaTeX article. It uses standard article, fontenc, lmodern, amsmath, amssymb, amsthm, geometry, and hyperref packages, with an embedded bibliography and no external figures. Compile twice with pdflatex, or use Tectonic. The exported PDF was generated using bundled Tectonic.

The companion formalization is [Main.lean](../Main.lean). The [coverage table](../README.md) lists its verified results. The mathematical paper uses explicitly cited literature results. It must not be described as a fully machine-checked independence proof.

This is an English reconstruction and refinement of the supplied research manuscript, with a full proof of the finite-trace lemma, arbitrary-candidate obstruction, a CH construction, the exact BMZ consistency input, topology consequences, and a Cohen-model comparison. Known positive results are attributed. AI involvement and verification limits are disclosed in Section 8.

Zenodo preparation does not constitute an upload or publication. No DOI is fabricated. Select the manuscript and code licenses when depositing. This checkout currently has no root LICENSE file; this preparation does not assign a license on the author's behalf.

## 中文

**论文源码**

Haoxuan Ye 于 2026 年 9 月 29 日完成英文稿《弱分离与有限迹编码》，研究无限 fin-intersecting MAD 族的独立性。独立源文件 [main.tex](main.tex) 内含参考文献，无外部插图。用 pdfLaTeX 编译两次，或使用 Tectonic。随附的 [PDF](FI_MAD_independence.pdf) 由 Tectonic 导出。

本文根据研究手稿重构并补充有限迹引理、任意候选族的障碍、CH 构造、BMZ 相容性输入、拓扑推论及 Cohen 模型比较。已知正面结果注明来源。第八节说明 AI 参与及验证范围。

配套 Lean 入口为 [Main.lean](../Main.lean)。[覆盖表](../README.md) 区分已验证结论与外部文献输入。独立性论证仍依赖后者。准备 Zenodo 材料本身不意味着已经发布，也不替作者决定稿件或代码的许可。
