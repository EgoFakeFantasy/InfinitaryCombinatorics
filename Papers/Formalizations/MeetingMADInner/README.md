# MeetingMADInner — ambient inner-model and reader-calendar prerequisites

## Scope / 范围

This module instantiates the exact native Dodd–Jensen theorem from IC #644,
commit `5f1c69f44a5ff3585319354e6fc090ec63c01f9e`, Lean 4.37.1. It does not
assume that an internally constructed square automatically transfers to the
ambient universe. `HasInnerMeasurable` is the library's actual native semantic
predicate, not an auxiliary propositional parameter.

本模块接通 meeting-mad-v4 Proposition 9.1 的内模型输入，完整构造实际全域
reader calendar，使用 #644 的 ambient weak square 和 DJ countable cover。
每个新模块包含实证内核公理检查，不以额外公理或占位命题代替表构造。

## Actual ordinal construction

* `CardinalConditions.lean`: Countable-cofinality formula gives good successor
  cover stages cofinal below uncountable limits. The Prop. 9.1(iii) exceptional
  set is literally empty; regular local `Pr` tables follow.
* `NativePrerequisites.lean`: Actual ambient weak square, countable inclusion
  covering, H(ω₁,κ), regular/singular local `Pr`, and the three input clauses
  of Prop. 9.1 from exactly no inner measurable.
* `ReaderInput.lean`: Actual cf(s)>ω using `split_index_bound`; a family of
  countable sequences of cardinal ≤s covers all countable index sets.
* `BlockReaders.lean` and `RelativeBlockReaders.lean`: Full earlier-prefix
  readers on later planks, with actual bounded read indices and channels.
* `CoherentReaders.lean`: Chronological well-founded chart recursion. Each
  chart contains its genuine predecessor chart coordinates, and its own
  reserved outputs; the chart cardinal is exactly its capacity.
* `SquareChartSource.lean`: Actual local successor root indexing and native
  weak-square lists; countably cofinal regular levels for singular predecessors;
  concrete graded seed/slot channels and coherent chart tags.
* `SquareLimitReaders.lean`: At every uncountable-cofinality limit root over a
  countable-cofinality singular predecessor, countably many derived chunks
  cover the exact earlier local prefix. Each nonempty derived chunk reuses
  a nested family of already scheduled coherent charts.
* `SingularCompletedReaders.lean`: Every completed singular plank consists
  of countably many actual graded smaller reader sections, with literal
  initial-order and convexity proofs.
* `SuccessorFrameGeometry.lean`, `SuccessorFrames.lean`: Both successor-frame
  branches, integrated with the global calendar's exact `ReaderLocalFrame`.
  Child planks are smaller, convex, physically identified blocks; all parent
  output channels are disjoint and every proper earlier prefix is chunkable.
* `NativeCalendar.lean`: Actual no-inner-measurable regular reader supply,
  all successor and limit cardinal frames, and full `ReaderCalendar`.

Crucially, derived chunks at stationary many limit cuts freely reuse earlier
output jobs, rather than requiring disjoint fresh slot channels at those cuts.

## Main native calendar endpoints

```lean
Formalizations.MeetingMADInner.prop91Inputs_of_noInnerMeasurable
Formalizations.MeetingMADInner.reader_sequences_of_noInnerMeasurable
Formalizations.MeetingMADInner.successorFrame_of_noInnerMeasurable
Formalizations.MeetingMADInner.localFrame_of_noInnerMeasurable
Formalizations.MeetingMADInner.readerCalendar_of_noInnerMeasurable
```

The last endpoint has only the paper's actual `b<s` height case condition and
the native `¬ HasInnerMeasurable` hypothesis. The case `s≤b` is supplied by the
separate global detector construction. The final square-MAD endpoint in `NativeOrdinalInputs.lean` is kernel-checked
against the compiled `GlobalEndpoint` (all standard axioms only):

```lean
Formalizations.MeetingMADInner.square_mad_of_no_inner_measurable
Formalizations.MeetingMADInner.inner_measurable_of_no_square_mad
```

The first states existence of a MAD `A` such that
`¬ Katetov (generatedIdeal A) squareIdeal` under native no-inner-measurable.
The second is its literal measurable-inner-model lower bound.

After registration in the PaperResults lake target, build with
`lake build Formalizations.MeetingMADInner`. The individual proof modules
include endpoint `#print axioms` checks.