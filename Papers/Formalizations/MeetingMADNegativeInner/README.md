# Meeting MAD series: native negative theorem

**Pinned environment:** Lean 4.37.1; upstream InfinitaryCombinatorics
`5f1c69f44a5ff3585319354e6fc090ec63c01f9e`, mathlib
`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`, YesMetaZFC
`7c3c00a3e12d30cc6026a53c7613f764ed708cc8`.

The direct native negative endpoint is
`Formalizations.MeetingMADNegativeInner.NativeFinalRelativeConsistency`.
It is distinct from the ambient one-factor forcing package in
`Formalizations.MeetingMADNegative`.

## Actual final results

* `exists_negative_mad_no_inner_measurable_model_of_consistency`:
  from ordinary syntactic `Consistent ZFC`, an actual structure
  modeling ZFC, satisfying the literal fixed-dyadic all-MAD sentence
  and the no-Laflamme-MAD sentence, and with no inner model with a
  measurable cardinal in the exact native sense.
* `fixed_dyadic_no_inner_measurable_consistency`: the first-order
  syntactic consistency conclusion for the fixed dyadic sentence and
  a sufficient literal no-inner-measurable sentence.
* `no_laflamme_no_inner_measurable_consistency`: from
  `Consistent ZFC`, consistency of ZFC with the assertions that
  every infinite MAD-generated ideal is contained in a proper
  (F_\sigma) ideal and that there is no transitive ZFC model in L.
  The latter implies the actual no-inner-measurable predicate.

The model construction starts from arbitrary countable models obtained
from syntactic consistency. No assumption of an externally well-founded
or transitive ground is inserted.

## Proof modules

1. `ConsistencyGround`, `ConstructibleAbsolute`, `ObjectNoMeasurable`,
   `DiamondGround`: literal countable constructible ground and the
   no-inner-measurable preservation argument.
2. `PositiveSupport`, `PersistentActors`, `PositiveSparse`,
   `SelectiveSupplyNative`, `FiniteRamsey`:
   internally finite/omega combinatorics and CH selective supply
   avoiding the actual reflected MAD.
3. `NativePacketTree` and the native rich row, budget, front, properness,
   all-node reads, `NativePacketLocalize`, `NativeBlockRecoding`:
   the genuine internally defined weighted forcing, proper and with
   full native Laver property.
4. `NativeGenericMapBundle`, `NativeActorSmall`, `NativeGenericPoison`:
   one actual ordered generic map, each genuine old actor's budget,
   and permanent certificates for each actual fixed old menu.
5. `MeetingMADNegativeGlobal.NativeWeightedChoice`, `NativeChosenRichStage`,
   `NativeWeightedHistory`:
   the actual history-indexed countable-support iteration, fixed
   constructible diamond reflection with actual stage names, and
   all-MAD terminal reduction.
6. `GenericEmbedding`, `FactorIntoFinal`, `ReflectedRichFactorReduction`:
   full immediate-factor to terminal embedding using internal
   supports and actual valuations, without external well-foundedness.
7. `DyadicKatetovSentence`, `NativeNoLaflammeSentence`,
   `NativeFinalRelativeConsistency`: exact first-order sentences and
   the final syntactic consistency receiver.

The full series entry is `Formalizations.MeetingMADSeriesFull`, which
also imports the positive no-inner-measurable square-MAD theorem and
the separate structural receiver/boundary theorems.

## Verification and scope

The core and all three final negative declarations are proved by
Lean's kernel; their explicit axiom checks give only `propext`,
`Classical.choice`, and `Quot.sound`. The source-only release does not
include object caches. Build the pinned dependencies, then run
`lake build PaperResults` (or the bounded direct source replay).

The **native global negative theorem fixes one actual canonical
dyadic summable ideal**. It is not a native assertion covering every
tall analytic P-ideal in the final universe. The ambient one-factor
package for general summable sources is separately scoped. Do not read
the proof as an arbitrary all-(F_\sigma) positive transfer result;
the positive downcone and the arithmetic/category boundaries are
separate proved theorems.

The source manifest records exact pre-integration Git blob IDs.
It refers to [the 418 archived Lean files](https://github.com/EgoFakeFantasy/InfinitaryCombinatorics/tree/78727b12a30679e28900f92eaafa0d370d2252d2/Papers/Formalizations).
The live tree rewords four comments and trims three trailing spaces.
The repository audit includes the additional entry points and checks.

冻结清单记录合入前的 418 个 Lean 文件。接入主库时仅改写四处注释、删除三处行尾空格。
新增的导入入口和检查模块由主库统一审计。
No public release or submission is performed by this archive.

## Named negative consequences in one model

`NamedNegativeConsistency.lean` proves the full joint
model and pure-syntax consistency endpoints:

* `exists_named_negative_no_inner_measurable_model`
* `named_negative_no_inner_measurable_consistency`

From ordinary `Consistent ZFC`, one and the same actual model
satisfies the literal fixed dyadic, harmonic, density-zero,
trace-null, no-random-indestructible-MAD and no-Laflamme-MAD
sentences, the sufficient no-transitive-ZFC-in-L sentence, and
the exact native no-inner-measurable predicate. The semantic
theorem uses the actual model of the weighted iteration;
the syntactic theorem takes the literal joint theory.

The additional exact arithmetic, relabelling, trace and random
receipts are recorded in `verification/native-named-supplement-437.txt`.
The final combined entry and `FinalAudit` were replayed against
the integrated verified objects. There are 418 source files;
422 successful individual or entry replay checks (some revised
roots and earlier positive checks repeated), and 1052 successful
printed axiom records (not necessarily distinct declarations).
All successful printed dependencies are standard Lean axioms
or subsets thereof.

The record uses a pinned dependency object overlay because the
full combined Lake dependency rebuild encountered a memory limit.
It verifies every own source and the combined entry, not a fresh
monolithic rebuild of every upstream dependency. In direct replay,
if separate object paths shadow the same top-level `Formalizations`
namespace, combine the pinned upstream object closure needed by
the additional paper imports into the isolated verification
output (without overwriting the source or dependency trees).
The ordinary Lake project is included as a source overlay.
