import Formalizations.CHBracket.PairSentences

/-!
# Independence in the literal unordered-pair notation

The background with the failure of CH uses YesMetaZFC's built-in
theory. Both signs are checked for functions in the model, including
all functions in the extension.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

namespace Unordered
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

open Cubical

theorem from_models (neg : ∃ N : Structure.{1}, Setting N ∧ ¬ N.SatisfiesSentence Object.strong) :
    Splits (add continuumTwo ZFC) strong ∧ Splits (ZFC_not_CH kpair_convention_l) strong ∧
      Splits ZFC question := by
  obtain ⟨M,m,yes⟩ := yes_model
  obtain ⟨N,n,no⟩ := neg
  have a := ZFC.models_zf_l m.zfc
  have b := ZFC.models_zf_l n.zfc
  have y := (strong_at a).mpr yes
  have t := mt (strong_at b).mp no
  refine ⟨split_of_models (insert_model m.zfc m.cont) (insert_model n.zfc n.cont) y t,
    split_of_models m.native n.native y t,split_of_models m.zfc n.zfc ?_ ?_⟩
  · exact (implication_at _ _).mpr fun _ => y
  exact fun h => t ((implication_at _ _).mp h ((native_notCH_at b).mp n.larger))

theorem independence {κ : Cardinal.{0}} (h : IsMeasurable κ) :
    Splits (add continuumTwo ZFC) strong ∧ Splits (ZFC_not_CH kpair_convention_l) strong ∧
      Splits ZFC question := from_models (no_model h)

theorem sharp_from_model (model : ∃ M : Structure.{1}, Setting M ∧ M.SatisfiesSentence twoColors ∧
    ¬ M.SatisfiesSentence Object.strong) :
    Consistent (add binary (add finite (add (negate strong) (add continuumTwo ZFC)))) := by
  obtain ⟨M,m,thin,no⟩ := model
  have zf := ZFC.models_zf_l m.zfc
  have p := (binary_at zf).mpr ((Object.binary_at m.zfc).mpr m.larger)
  have q := (finite_at zf).mpr thin
  have r := (neg_iff M.nonempty.some strong).mpr (mt (strong_at zf).mp no)
  exact FirstOrderSemantics.consistent_l (insert_model (insert_model (insert_model
    (insert_model m.zfc m.cont) r) q) p)

theorem sharp {κ : Cardinal.{0}} (h : IsMeasurable κ) :
    Consistent (add binary (add finite (add (negate strong) (add continuumTwo ZFC)))) :=
  sharp_from_model (thin_model h.some.hasHulls)

end Unordered

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
