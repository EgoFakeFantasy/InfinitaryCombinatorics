import Formalizations.CHBracket.ExactCounterexample
import Formalizations.CHBracket.Sharpness
import Formalizations.CHBracket.PairResult
import Formalizations.CHBracket.PairIteration

/-!
# The equivalence and sharpness under the strongly Ramsey hypothesis

These corollaries use precisely the sentences of the measurable case.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

open Cubical
variable {κ : Cardinal.{0}} (h : IsStronglyRamsey κ)
include h

theorem ramsey_sharp :
    Consistent (add binaryStrong (add twoColors (add (negate strong) (add continuumTwo ZFC)))) :=
  sharp_of_model (thin_model h.hasHulls)

theorem ramsey_equivalence : Splits ZFC equivalence := by
  obtain ⟨M,m,_,no⟩ := thin_model h.hasHulls
  exact equivalence_models ⟨M,m,no⟩

theorem ramsey_native : Splits (ZFC_not_CH kpair_convention_l) strong := by
  obtain ⟨M,m,_,no⟩ := thin_model h.hasHulls
  exact native_split_models ⟨M,m,no⟩

namespace Unordered

theorem ramsey_independence :
    Splits (add continuumTwo ZFC) strong ∧ Splits (ZFC_not_CH kpair_convention_l) strong ∧
      Splits ZFC question := by
  obtain ⟨L,m,_,no⟩ := thin_model h.hasHulls
  exact from_models ⟨L,m,no⟩

theorem ramsey_counterexample : Consistent countertheory :=
  counter_of_model (thin_model h.hasHulls)

theorem ramsey_iteration [OrderBot (Stage κ)] (T : System.{0} (WithTop (Stage κ)))
    (it : CS.Iterates T (@Chip (Stage κ) _)) :
    Nontrivial (T.BA ⊤) ∧
      atPairs (A := T.BA ⊤) (ordName (ℵ₁ : Cardinal).ord) (ordName κ.ord) = ⊤ ∧
      sentence (T.BA ⊤) missingClass = ⊤ := by
  have a := Object.ramsey_iteration h T it
  exact ⟨a.1,holds a,iteration_class a⟩

end Unordered

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
