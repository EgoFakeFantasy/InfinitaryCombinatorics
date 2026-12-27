import Formalizations.CHBracket.PartEmbedding
import Formalizations.CHBracket.LocalResult

/-!
# The countably closed Ramsey cases for unordered pairs

Author: Haoxuan Ye

Both the embedding formulation and the normal filter formulation
imply the iteration conclusion. Each implication is proved directly.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}

namespace Unordered

theorem omegaOne_iteration [OrderBot (Stage κ)] (h : OmegaOneRamsey κ)
    (T : System.{0} (WithTop (Stage κ))) (it : CS.Iterates T (@Chip (Stage κ) _)) :
    Bound κ (T.BA ⊤) :=
  bound_of_hulls h.hasHulls T it

theorem filter_iteration [OrderBot (Stage κ)] (h : OmegaOneRamseyFilter κ)
    (T : System.{0} (WithTop (Stage κ))) (it : CS.Iterates T (@Chip (Stage κ) _)) :
    Bound κ (T.BA ⊤) :=
  bound_of_hulls h.hasHulls T it

theorem reflection_iteration [OrderBot (Stage κ)] (h : FilterReflection κ)
    (T : System.{0} (WithTop (Stage κ))) (it : CS.Iterates T (@Chip (Stage κ) _)) :
    Bound κ (T.BA ⊤) :=
  local_iteration h.localMeasures T it

def Conclusions : Prop :=
  Consistent countertheory ∧ Splits (add continuumTwo ZFC) strong ∧
    Splits (ZFC_not_CH kpair_convention_l) strong ∧ Splits ZFC question

theorem conclusions_of_hulls (m : HasHulls κ) : Conclusions := by
  refine ⟨counter_of_model (thin_model m),?_⟩
  obtain ⟨L,w,_,no⟩ := thin_model m
  exact from_models ⟨L,w,no⟩

theorem omegaOne_independence (h : OmegaOneRamsey κ) : Conclusions :=
  conclusions_of_hulls h.hasHulls

theorem omegaOne_counterexample (h : OmegaOneRamsey κ) : Consistent countertheory :=
  (omegaOne_independence h).1

theorem filter_independence (h : OmegaOneRamseyFilter κ) : Conclusions :=
  conclusions_of_hulls h.hasHulls

theorem reflection_independence (h : FilterReflection κ) : Conclusions :=
  conclusions_of_hulls h.hasHulls

end Unordered

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
end
