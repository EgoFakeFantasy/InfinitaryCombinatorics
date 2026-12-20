# Getting started with PCF theory

[Detailed guide in Chinese](PCF.md) · [Lean entry point](../InfinitaryCombinatorics/PCF/Core.lean) · [Verification evidence](../verification/README.md)

Use `InfinitaryCombinatorics.PCF.Core` for the native library. The historical import `InfinitaryCombinatorics.PCF` also loads the [Sh:805 research modules](../Papers/Research/Sh805/README.md).

The indexed API labels coordinates `i : I` by cardinals `a i`.
A section takes values in `(a i).ord.ToType`. Both sections and ideals
use the original index type. Labels need not be injective. Many of
the core spectrum results assume **progressivity**, with regular factors
and `|I| < a i` for every coordinate. Check the statement of each
theorem for additional nonemptiness, regularity or ideal hypotheses.

```lean
import InfinitaryCombinatorics.PCF.Core
open InfinitaryCombinatorics

universe u

example {I : Type u} [Finite I] (a : I → Cardinal.{u})
    (h : ∀ i, (a i).IsRegular) (κ : Cardinal.{u}) :
    PCF.Possible a κ ↔ ∃ i, a i = κ :=
  PCF.finite_possible_iff a h κ
```

| Looking for | Start here |
|---|---|
| Reduced products and true cofinality | [IdealProduct](../InfinitaryCombinatorics/PCF/IdealProduct.lean), [TcfScale](../InfinitaryCombinatorics/PCF/TcfScale.lean) and the [indexed API](PCF.md#表示与使用) |
| The ideal of subsets with spectrum below a threshold | [Threshold](../InfinitaryCombinatorics/PCF/Threshold.lean) and the [threshold-ideal guide](PCF.md#阈值理想) |
| Maximum spectrum, scales, and pointwise cofinality | [LocalScale](../InfinitaryCombinatorics/PCF/LocalScale.lean) and [PointwiseCover](../InfinitaryCombinatorics/PCF/PointwiseCover.lean) |
| Generators | [ProgressiveGenerators](../InfinitaryCombinatorics/PCF/ProgressiveGenerators.lean), [GeneratorSystem](../InfinitaryCombinatorics/PCF/GeneratorSystem.lean), and [TransitiveGenerators](../InfinitaryCombinatorics/PCF/TransitiveGenerators.lean) |
| Covering and cardinal arithmetic | [cov–pp](PCF.md#covpp-定理) for uncountable regular σ and [revised GCH](PCF.md#修正-gch) |
| Pseudopowers, covering, and higher-completeness representations | [Singular cardinals and pseudopowers](PCF.md#奇异基数与伪幂) and [complete ideals and general PCF](PCF.md#完备理想与一般-pcf) |

The generator guide distinguishes closed generators on the spectrum from
transitivity on the original indexed coordinates. Do not substitute one
for the other without an explicit compatibility theorem. This is the
native mathlib API. See the [inner-model bridge](InnerModel.md) for the
object-language statements about pseudopowers, spectra and covering.
