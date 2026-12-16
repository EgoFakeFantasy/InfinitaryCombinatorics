# Verification evidence / 验收证据

The checked-in [manifest.json](manifest.json) is a historical snapshot from
December 15, 2026 (Lean 4.30.0). It is not evidence that the current checkout
passed on Lean 4.36.0 or that current files have the recorded hashes.

- For a Git commit, open its successful [Lean verification workflow run](https://github.com/EgoFakeFantasy/InfinitaryCombinatorics/actions/workflows/lean.yml)
  and retrieve the `lean-verification` artifact. Check that `workflow_revision`
  inside its report matches the run's tested SHA. For a pull request, the
  tested SHA can be the proposed merge commit rather than the branch head.
  Look for the toolchain, dependency revisions and source hashes in that report.
- For a local checkout, run `./verify.sh` (Linux/macOS with PowerShell 7) or
  `./verify.ps1` (PowerShell 7). A successful run writes fresh logs and
  overwrites the local manifest. For local runs, `workflow_revision` may
  be empty; use the recorded source hashes, not an assumed commit identity.
- Before running `./package.ps1`, generate fresh verification evidence for
  the files being packaged. The packager still checks the recorded source
  hashes and rejects stale evidence and unaudited modules.

Git 中的清单是 2026 年 12 月 15 日的 Lean 4.30.0 历史快照，不代表当前
4.36.0 主线已通过验收。指定提交的证据请看对应成功 CI 的
`lean-verification` artifact，核对 `workflow_revision`、工具链、依赖和源哈希；
本地请先重跑验证再打包。
