import Formalizations.CHBracket.SentenceModels
import Formalizations.CHBracket.MeasurableModel
import Formalizations.CHBracket.ProductModel

/-!
# Independence at the same value of the continuum

Both models satisfy the negation of CH and have continuum ℵ₂.
We check syntactic nonderivability for one formula and its literal
negation using soundness of the original Project derivation relation.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

open Cubical

def Splits (T : YesMetaZFC.SetTheory.Theory) (s : Sentence) :=
  Consistent (add s T) ∧ Consistent (add (negate s) T) ∧ Undecided T s

theorem split_of_models {T : YesMetaZFC.SetTheory.Theory} {s : Sentence}
    {M N : Structure.{1}} (m : M.Models T) (n : N.Models T)
    (yes : M.SatisfiesSentence s) (no : ¬ N.SatisfiesSentence s) : Splits T s :=
  ⟨FirstOrderSemantics.consistent_l (insert_model m yes),
    FirstOrderSemantics.consistent_l (insert_model n ((neg_iff N.nonempty.some _).mpr no)),
    fun d => no (FirstOrderSemantics.sound_l n d),
    fun d => (neg_iff M.nonempty.some s).mp (FirstOrderSemantics.sound_l m d) yes⟩

theorem yes_model : ∃ M : Structure.{1}, Setting M ∧ M.SatisfiesSentence strong :=
  positive_model ProductModel.truth

theorem no_model {κ : Cardinal.{0}} (h : IsMeasurable κ) :
    ∃ M : Structure.{1}, Setting M ∧ ¬ M.SatisfiesSentence strong := by
  obtain ⟨m⟩ := h
  let := m.botStructure
  exact negative_model (iteration_truth m)

/-- With both backgrounds fixed, even the stronger hypothesis about
the value of the continuum leaves the full-spectrum assertion open. -/
theorem split_theories (neg : ∃ M : Structure.{1}, Setting M ∧ ¬ M.SatisfiesSentence strong) :
    Splits (add continuumTwo ZFC) strong ∧ Splits (add notCH ZFC) strong ∧
    Splits ZFC question := by
  obtain ⟨M,m,yes⟩ := yes_model
  obtain ⟨N,n,no⟩ := neg
  exact ⟨split_of_models (insert_model m.zfc m.cont) (insert_model n.zfc n.cont) yes no,
    split_of_models (insert_model m.zfc m.larger) (insert_model n.zfc n.larger) yes no,
    split_of_models m.zfc n.zfc ((question_iff_at M.nonempty.some).mpr fun _ => yes)
      (fun h => no ((question_iff_at N.nonempty.some).mp h n.larger))⟩

theorem hull_independence {κ : Cardinal.{0}} (h : HasHulls κ) :
    Splits (add continuumTwo ZFC) strong ∧ Splits (add notCH ZFC) strong ∧
    Splits ZFC question := by
  obtain ⟨M⟩ := h.witness
  let := M.botStructure
  exact split_theories (negative_model (hull_truth M))

theorem independence {κ : Cardinal.{0}} (h : IsMeasurable κ) :
    Splits (add continuumTwo ZFC) strong ∧ Splits (add notCH ZFC) strong ∧
    Splits ZFC question := split_theories (no_model h)

theorem question_undecided {κ : Cardinal.{0}} (h : IsMeasurable κ) :
    ¬ Derives ZFC question ∧ ¬ Derives ZFC (negate question) :=
  (independence h).2.2.2.2

theorem strong_unprovable {κ : Cardinal.{0}} (h : IsMeasurable κ) :
    ¬ Derives (add notCH ZFC) strong :=
  (independence h).2.1.2.2.1

theorem missing_unprovable :
    ¬ Derives (add continuumTwo ZFC) (negate strong) := by
  obtain ⟨M,m,yes⟩ := yes_model
  exact fun d => (neg_iff M.nonempty.some strong).mp
    (FirstOrderSemantics.sound_l (insert_model m.zfc m.cont) d) yes

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
