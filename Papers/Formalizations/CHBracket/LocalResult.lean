import Formalizations.CHBracket.LocalMeasures
import Formalizations.CHBracket.ExactCounterexample
import Formalizations.CHBracket.PairResult
import Formalizations.CHBracket.PairIteration

/-!
# The countably closed version of the two-colour theorem

Author: Haoxuan Ye

The theorem applies to every presentation of the iteration. The same
sentences on unordered pairs are used for all three hypotheses.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}

theorem iteration_of_hulls [OrderBot (Stage κ)] (m : HasHulls κ)
    (T : System.{0} (WithTop (Stage κ))) (h : CS.Iterates T (@Chip (Stage κ) _)) :
    IterationConclusion κ (T.BA ⊤) := by
  obtain ⟨e⟩ := CS.fullIso h
  obtain ⟨M⟩ := m.witness
  exact along e (exact_truth M) (fun _ _ _ => M.two)

namespace Unordered

/-- The value statement includes all finite colour names and the two checked
ordinals, the graph sentence for genuine pairs and the missing residue class. -/
def Bound (κ : Cardinal.{0}) (A : Type) [CompleteBooleanAlgebra A] : Prop :=
  IterationConclusion κ A ∧
    atPairs (A := A) (ordName (ℵ₁ : Cardinal).ord) (ordName κ.ord) = ⊤ ∧
    sentence A missingClass = ⊤

theorem bound_of_hulls [OrderBot (Stage κ)] (m : HasHulls κ)
    (T : System.{0} (WithTop (Stage κ))) (it : CS.Iterates T (@Chip (Stage κ) _)) :
    Bound κ (T.BA ⊤) := by
  have a := iteration_of_hulls m T it
  exact ⟨a,holds a,iteration_class a⟩

theorem local_iteration [OrderBot (Stage κ)] (h : LocalMeasures κ)
    (T : System.{0} (WithTop (Stage κ))) (it : CS.Iterates T (@Chip (Stage κ) _)) :
    Bound κ (T.BA ⊤) :=
  bound_of_hulls h.hasHulls T it

theorem sectionNine [OrderBot (Stage κ)] (h : SectionNine κ)
    (T : System.{0} (WithTop (Stage κ))) (it : CS.Iterates T (@Chip (Stage κ) _)) :
    Bound κ (T.BA ⊤) :=
  local_iteration h.localMeasures T it

theorem local_exists [OrderBot (Stage κ)] (h : LocalMeasures κ) :
    ∃ T : System.{0} (WithTop (Stage κ)), CS.Iterates T (@Chip (Stage κ) _) ∧
      Bound κ (T.BA ⊤) :=
  ⟨system _,CS.charts _,local_iteration h _ (CS.charts _)⟩

theorem local_counterexample (h : LocalMeasures κ) : Consistent countertheory :=
  counter_of_model (thin_model h.hasHulls)

theorem local_independence (h : LocalMeasures κ) :
    Splits (add continuumTwo ZFC) strong ∧ Splits (ZFC_not_CH kpair_convention_l) strong ∧
      Splits ZFC question := by
  obtain ⟨L,m,_,no⟩ := thin_model h.hasHulls
  exact from_models ⟨L,m,no⟩

theorem sectionNine_independence (h : SectionNine κ) :
    Consistent countertheory ∧ Splits (add continuumTwo ZFC) strong ∧
    Splits (ZFC_not_CH kpair_convention_l) strong ∧ Splits ZFC question :=
  ⟨local_counterexample h.localMeasures,local_independence h.localMeasures⟩

end Unordered

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
end
