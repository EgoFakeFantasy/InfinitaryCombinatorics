# 验收证据 · Verification evidence

[中文](#中文) · [English](#english) · [Lean verification](https://github.com/EgoFakeFantasy/InfinitaryCombinatorics/actions/workflows/lean.yml)

## 中文

Git 中的 [manifest.json](manifest.json) 是 2026 年 12 月 15 日的 Lean 4.30.0 快照。判断某次 Lean 4.37.1 构建是否通过时，先确定要检查的提交。

1. **CI 记录**  在对应的成功工作流中下载 `lean-verification`，核对清单的 `workflow_revision`、工具链、依赖版本和源码哈希。PR 运行可能检查 GitHub 生成的试合并提交。局部检查只覆盖所选模块，不生成发布报告。
2. **本地验证**  在根目录用 PowerShell 7 运行 [`./verify.ps1`](../verify.ps1)，或在 Linux、macOS 运行 [`./verify.sh`](../verify.sh)。若解压后脚本没有执行权限，可运行 `sh ./verify.sh`。两个入口都需要 PowerShell 7 和 Python 3.9+。完整验证成功后会更新本地清单和日志。本地的 `workflow_revision` 可能为空，此时用源码哈希核对。传入 `-SourcesOnly` 只检查源码，磁盘上可能还留有旧清单。
3. **子工程与打包**  主库清单收录子工程的源码哈希。各工程的证明检查另见 [CountableSupport](../Forcing/CountableSupport/verify.sh)、[Suslin](../Principles/Suslin/verify.sh) 和 [Jensen](../Jensen/verify.ps1)。在同一份源码上运行根验证与 `./Jensen/verify.ps1`，再运行 [`./package.ps1`](../package.ps1)。打包脚本核对已验证文件的哈希和压缩包内的每个条目。

## English

The [manifest committed to Git](manifest.json) is a Lean 4.30.0 snapshot from December 15, 2026. For a Lean 4.37.1 build, identify the tested revision first.

1. **CI evidence**  Download `lean-verification` from the successful run for the commit. Match `workflow_revision` to the tested SHA and check the toolchain, dependencies and source hashes. A pull request run can test GitHub’s proposed merge commit. Scoped checks cover the selected modules and produce no release report.
2. **Local verification**  Run [`./verify.ps1`](../verify.ps1) in PowerShell 7 or [`./verify.sh`](../verify.sh) on Linux or macOS. If extraction did not preserve execute permissions, run `sh ./verify.sh`. Both entry points require PowerShell 7 and Python 3.9+. A successful full run refreshes the local manifest and logs. When `workflow_revision` is empty, compare the source hashes. The `-SourcesOnly` option checks sources and can leave an earlier manifest in place.
3. **Subprojects and packaging**  The root manifest includes source hashes for the subprojects. Their proof checks run separately in [CountableSupport](../Forcing/CountableSupport/verify.sh), [Suslin](../Principles/Suslin/verify.sh) and [Jensen](../Jensen/verify.ps1). Run the root verifier and `./Jensen/verify.ps1` on the same sources before [`./package.ps1`](../package.ps1). Packaging checks the verified file hashes and reads back every archive entry.
