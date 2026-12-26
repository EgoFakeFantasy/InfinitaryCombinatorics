# 来源与可复现性

- 基础库模块由 Codex 编写与整合；`CountableSplitting.lean` 由 WorkBuddy 协作完成，Codex 复核并纳入统一构建与公理审计。相关可数 FI 与基数界推论位于 `Characteristics.lean`。
- 各具体形式化项目的数学来源、作者说明、主定理和证明导航保存在[应用索引](../Formalizations/README.md)指向的各项目目录。R0 与 FI MAD 的材料归入[同一论文目录](../Papers/README.md)。
- Mathlib 使用 `v4.37.1`，commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。Mathlib 和 YesMetaZFC 由 Lake 管理，源码包不包含它们的工作副本。

迁移至 Lean 4.36 时，R0 快照的 Basic 仅更新 Denumerable 导入路径，SplittingNumber 在原有集合差包含证明中显式给出类型。SnapshotMain 将同一子集证明分成两步。验证脚本还原这三处后核对原始哈希，另对实际参与构建的源码记录哈希。0.3 的依赖说明为历史记录。

按 `lean-toolchain` 和 `lake-manifest.json` 安装锁定依赖，运行 `./verify.ps1` 可复现构建、陈述检查及公理审计。检查时间和源文件哈希保存在 `verification/manifest.json`。

验收记录来自本地 Lean 内核检查，不代表 GitHub Actions 的运行结果。公开文档和源码包只包含基础库及已收录形式化项目的材料。


## 0.2 的来源

- 基线为 `0281fcb2ad562376d0752b613ef3dfe075825ed0`。从本库原有的 R0 和 FIMAD 项目提取通用部分，见[工具导航](ROADMAP.md)。旧论文路径通过 Lean 的 `export` 继续提供对应名称，审计按实际声明名称进行。
- 原始 R0 的主证明和树构造按字节移入论文目录，哈希清单只调整这两项的路径。原模块路径转发至移动后的文件。
- PCF 的来源、改动和许可见 [PCF 说明](PCF.md)。

## 0.3 的来源

- PCF 内部迁移的原文件和作用见 [PCF](PCF.md)。TBE 的固定源版本、许可、改动和对应声明见 [外部桥接](TopologyByExample.md)。
- [Jensen](../Jensen/README.md)、[CountableSupport](../Forcing/CountableSupport/README.md) 和 [Suslin](../Principles/Suslin/README.md) 与主库共用 Lean 4.37.1 和 [YesMetaZFC 7c3c00a3](https://github.com/lanxinge/YesMetaZFC/tree/7c3c00a3e12d30cc6026a53c7613f764ed708cc8)，各自保留锁文件和验收入口。

## 0.4 的来源

- [Roitman 第一种构造](../Formalizations/Roitman/README.md) 从 jjpelay/roitman-lean 的 31512df 迁移，Apache-2.0，保留在应用层。
- [PCF](PCF.md) 的原生同层证明替代原高层适配。保留上游算法来源，明确列出各大小假设。
- [Jensen](../Jensen/README.md) 在固定的 YesMetaZFC 层级、凝聚与强完备性接口上构造内部钻石序列和两条推导。Morass 的参考文献与结果对应见[工具导航](ROADMAP.md)。


## 原生基础与 R0 快照 · Native ownership and R0 snapshot

通用的 R0 有限迹、无限 AD、分裂数和嵌入搬运声明由 [MAD](../InfinitaryCombinatorics/MAD.lean) 与 [Invariants](../InfinitaryCombinatorics/Invariants.lean) 下的 native 模块唯一持有，保留原 `R0.*` 声明名和来源。历史 `R0.*` 模块路径在应用层转发。[归档的原 Lean 字节](../Papers/Formalizations/R0/Snapshot/) 不参与 live 原生依赖；验收用锁定 Mathlib 在单独对象目录重放，并保留原快照哈希。
