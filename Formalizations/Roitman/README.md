# Roitman 问题

[中文](#中文) | [English](#english)

## 中文

[上游 jjpelay/roitman-lean](https://github.com/jjpelay/roitman-lean/tree/31512df38d0ec2f5e7232c30d9592b7682e49eed) 的作者为 José de Jesús Pelayo Gómez。此次使用第一种构造，对应早期稿，采用计数和间隙不变量。上游另有与 [arXiv:2610.00639](https://arxiv.org/abs/2610.00639) 对应的 Recipe B。两种构造的目标相同。这里仅取第一种的主定理依赖，不包含 CH 加强、Recipe B 或强迫应用。

### 使用

```lean
import Formalizations.Roitman.NonFI
open InfinitaryCombinatorics Cardinal
open InfinitaryCombinatorics.Formalizations.Roitman

example (hd : Invariants.dominatingNumber = ℵ₁) :
    MADTheory.almostDisjointnessNumber = ℵ₁ :=
  a_eq_aleph_one_of_d_eq_aleph_one hd
```

- [Construction](Construction.lean) 证明 `d_eq_aleph_one_implies_a_eq_aleph_one`。保留上游的实质构造，包括 ω₁ 上的任务编排、逐阶段扩张和极大性。入口无构造假设。
- [Bridge](Bridge.lean) 证明上游的支配族和 MAD 定义与本库等价，核对两个极小基数的存在和下界。`dominating_to_mad` 从给定的 ℵ₁ 大小支配族获得同样大小的 MAD 族。
- [NonFI](NonFI.lean) 将上述结论和 `Classics.splitting_le_dominating` 及 R0 的推论 8.4 结合。若 𝔡 = ℵ₁，则 𝔰 ≤ 𝔡 = 𝔞，因此存在大小为 ℵ₁ 的非 FI MAD 族。这里允许替换见证族。

### 代码与许可

上游 [Apache 2.0](https://github.com/jjpelay/roitman-lean/blob/31512df38d0ec2f5e7232c30d9592b7682e49eed/LICENSE) 许可正文与本库其他 Apache-2.0 来源共用 [docs/PCF-LICENSE](../../docs/PCF-LICENSE)。原版为 Lean 4.35.0-rc3。移植合并了 Basic、Bookkeeping、ConstructionDefs、ConstructionSupport、Recursion、Stage、CaptureStage、NoCover、PrefixNoCover、Extension、Construction、Domination、Maximality、CardinalBounds 和 Main。源码中的章节名保留原模块名。调整包括收窄导入、封闭局部 section、命名空间隔离、显式递归前缀函数和 4.30.0 的条件式、有限集 API。

主库与此应用没有新增 Lake 依赖。从仓库根目录运行 `lake build Formalizations.Roitman.NonFI`。完整验收见 `verify.ps1`、`CheckFormalizations.lean` 与 `Audit.lean`。

## English

**Roitman's problem**

This port follows the first construction by José de Jesús Pelayo Gómez in [roitman-lean](https://github.com/jjpelay/roitman-lean/tree/31512df38d0ec2f5e7232c30d9592b7682e49eed). It uses counting and gap invariants. The upstream CH strengthening, Recipe B and forcing applications are outside this port.

[Construction](Construction.lean) carries out the ω₁ recursion and proves maximality. [Bridge](Bridge.lean) identifies the definitions and least cardinals in both developments. The theorem `dominating_to_mad` turns a dominating family of size ℵ₁ into a MAD family of that size. Import `Formalizations.Roitman.NonFI` for `a_eq_aleph_one_of_d_eq_aleph_one` and the [non-FI consequence](NonFI.lean). The latter uses 𝔰 ≤ 𝔡 and R0 Corollary 8.4 and may change the witness family.

The upstream modules were consolidated and adapted from Lean 4.35.0-rc3 to this project's pinned toolchain. The [Apache 2.0 license](../../docs/PCF-LICENSE) accompanies the port.
