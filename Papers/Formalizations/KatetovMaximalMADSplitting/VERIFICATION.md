# Verification record

[中文](#中文) | [English](#english)

## 中文

- 基线：公开库 main `7fd126b0a720714550e09872ef5b5e228f3edf7b`，Lean 4.37.1，Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。
- 新增 **32 个 Lean 模块，7,416 行源码（6,727 非空行）**。使用全新输出目录，按导入拓扑顺序以 `lean --root Papers -o …` 重放，32/32 成功。所使用的 121 个本库原生依赖模块的源码与既有依赖缓存中的源码逐一比对一致（文本比较，忽略换行编码差异）。
- 主结果与关键环节共 22 个 `#print axioms` 检查全部只依赖 Lean 的三个标准公理；单成员弱紧见证另有一条公理打印。整个新项目命名空间（含私有及自动生成声明）的公理审计通过：**1,350 个声明，874 个定理常量**，未使用额外公理。
- 两个主定理分别以本库原生 MAD、完全可分、弱紧、Katětov-uniform、Katětov 极大和连续统规模谓词展开重新核对。
- 仓库 `verify.ps1 -SourcesOnly` 源码、导入范围及链接预检已成功。独立的本地依赖缓存不含旧项目 `Formalizations.Classics.Guzman.olean`，因此未在该缓存上重建全部既有项目的 umbrella；完整仓库构建和全仓公理审计留待 CI。
- [重放及公理审计记录](verification/replay.txt) · [新 Lean 源码 SHA-256 清单](verification/sources.sha256)。

## English

The new project was verified against public library baseline `7fd126b0a720714550e09872ef5b5e228f3edf7b`, Lean 4.37.1 and Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`.

A fresh output directory was used to replay all **32 new Lean modules** in dependency order with `lean --root Papers`; all 32 succeeded. The new files contain 7,416 source lines (6,727 nonblank lines). All 121 repository-native dependencies in the new import closure were compared with the existing compiled dependency cache and had identical source text.

All 22 critical named axiom checks passed, and the additional single-member weak-tightness witness was separately checked. The full new project-namespace audit includes generated and private declarations: **1,350 declarations, 874 theorem constants**, with no axioms other than `propext`, `Classical.choice` and `Quot.sound`. Both main endpoints were restated and checked with the native mathematical predicates unfolded from the result alias.

The source-only repository verification passed. The available dependency cache lacks the unrelated pre-existing `Formalizations.Classics.Guzman.olean`, so a full umbrella rebuild and repository-wide audit were not performed in that cache; those remain the CI gate.

[Replay and axiom audit record](verification/replay.txt) · [SHA-256 of new Lean sources](verification/sources.sha256).
