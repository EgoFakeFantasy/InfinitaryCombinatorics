import Formalizations.CHBracket.JointGoals
import Formalizations.CHBracket.StrongSentence

/-!
# Internal forceability of both sides

The witnesses are the positive cones of the actual Boolean completions.
For each theory, all its sentences are forced by every condition of one
and the same poset.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
open CountableModels CountableModels.SetForcing Constructible.Universe
variable {M : Structure.{1}}

variable {A : Type} [CompleteBooleanAlgebra A]

theorem positive_forced (t : Sentence) (p : positive t) :
    sentence ProductModel.B t = ⊤ :=
  top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ((positive_point U).2 _ p))

theorem positive_order :
    ∀ t, positive t → Witness_d (M := sets) t (carrier ProductModel.B) (order ProductModel.B) :=
  fun _ h => witnessed (positive_forced _ h)

theorem negative_order (it : IterationConclusion κ A) :
    ∀ t, negative t → Witness_d (M := sets) t (carrier A) (order A) := by
  let := it.1
  exact fun t h => witnessed ((forced it).1 t h)

theorem yes_order :
    Witness_d (M := sets) yesGoal (carrier ProductModel.B) (order ProductModel.B) :=
  witnessed (top_unique (le_of_points fun U _ =>
    (U.sentence_iff _).mp (positive_iff.mp (positive_point U)).2))

theorem no_order (it : IterationConclusion κ A) :
    Witness_d (M := sets) noGoal (carrier A) (order A) := by
  let := it.1
  exact witnessed (top_unique (le_of_points fun U _ =>
    (U.sentence_iff _).mp (negative_iff.mp (every_point it U).1).2))

def alternatives := both (forceable yesGoal) (forceable noGoal)

theorem yes_forceable : sets.SatisfiesSentence (forceable yesGoal) :=
  (forceable_iff _ sets_ext).mpr ⟨_,_,yes_order⟩

theorem options (it : IterationConclusion κ A) : sets.SatisfiesSentence alternatives :=
  (both_iff _ _).mpr ⟨yes_forceable,(forceable_iff _ sets_ext).mpr ⟨_,_,no_order it⟩⟩

theorem options_of_supply {L : World → Prop} (h : Supply κ L) :
    sets.SatisfiesSentence alternatives := by
  obtain ⟨M⟩ := h.sectionNine.hasHulls.witness
  let := M.botStructure
  exact options (iteration _ (CS.charts _) h)

theorem strong_forces :
    V.{0}.SatisfiesSentence (implies Axiomatization.hasStronglyRamsey alternatives) := by
  rw [implication_at]
  intro k
  obtain ⟨_,h⟩ := stronglyRamsey_sentence.mp k
  exact (Graph.sentence _).mp (options_of_supply (stronglyRamsey_iff_supply.mp h))

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
