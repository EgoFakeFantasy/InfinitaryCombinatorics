import Formalizations.CHBracket.StrongSplits
import Formalizations.CHBracket.StrongEquivalence

/-!
# Question 10.1 from the elementary embedding definition

The only hypothesis is first-order consistency of ZFC with the existence
of a strongly Ramsey cardinal in Gitman's sense. The coloring is a
function on unordered pairs in the model. Both answers occur with the
continuum fixed at the second uncountable cardinal.

Haoxuan Ye
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project Cubical
open Object Object.Joint Cubical.Ramsey.Relative

/-- Independence of the full-spectrum coloring statement at fixed continuum
and under failure of CH, and independence of the original implication. -/
theorem question_10_1_from_embeddings (h : Consistent (add Embeddings.hasEmbedding ZFC)) :
    Object.Splits (add continuumTwo ZFC) Unordered.strong ∧
    Object.Splits (ZFC_not_CH kpair_convention_l) Unordered.strong ∧
    Object.Splits ZFC Unordered.question :=
  relative_pairs (embedding_consistent_iff.mp h)

/-- The two consistency and two non-derivability conclusions for the question. -/
theorem question_10_1_expanded (h : Consistent (add Embeddings.hasEmbedding ZFC)) :
    Consistent (add Unordered.question ZFC) ∧
    Consistent (add (negate Unordered.question) ZFC) ∧
    (¬ Derives ZFC Unordered.question) ∧
    (¬ Derives ZFC (negate Unordered.question)) :=
  (question_10_1_from_embeddings h).2.2

/-- In the countermodel every finite coloring has a large set using at most
two colors. A binary coloring shows this bound is optimal. Every countable
coloring omits an entire residue class modulo three on some large set. -/
theorem question_10_1_counterexample (h : Consistent (add Embeddings.hasEmbedding ZFC)) :
    Consistent (add Unordered.missingClass (add Unordered.binary (add Unordered.finite
      (add (negate Unordered.strong) (add continuumTwo ZFC))))) :=
  (relative_sharp (embedding_consistent_iff.mp h)).1

end InfinitaryCombinatorics.Formalizations.CHBracket
