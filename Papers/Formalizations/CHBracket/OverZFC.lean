import Formalizations.CHBracket.Sharpness
import YesMetaZFC.Model.Forcing.Applications.Continuum.CH

/-!
# What follows without a large cardinal in the metatheory

The internal CH collapse supplied by YesMetaZFC and the product
colouring already separate the two signs over ZFC alone. A model
with CH does not answer the question with the background fixed to
the failure of CH.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

theorem ch_model : ∃ M : Structure.{1}, M.Models ZFC ∧ M.SatisfiesSentence ch := by
  obtain ⟨M,m⟩ := YesMetaZFC.Model.Forcing.Internal.ch_model_l
  have z : M.Models ZFC := ⟨m.1,fun _ h => m.2 _ (.inl h)⟩
  exact ⟨M,z,(native_ch_at (ZFC.models_zf_l z)).mpr (m.2 _ (.inr rfl))⟩

theorem over_zfc : Splits ZFC strong ∧ Splits ZFC twoColors ∧ Splits ZFC binaryStrong := by
  obtain ⟨M,z,h⟩ := ch_model
  obtain ⟨N,n,r⟩ := yes_model
  have thin := (implication_at _ _).mp (FirstOrderSemantics.sound_l z ch_imp_finite) h
  exact ⟨split_of_models n.zfc z r (excludes_at z h),
    split_of_models z n.zfc thin (fun t => finite_forbids (ZFC.models_zf_l n.zfc) t r),
    split_of_models n.zfc z ((binary_at n.zfc).mpr n.larger)
      (fun b => (neg_iff M.nonempty.some _).mp ((binary_at z).mp b) h)⟩

theorem positive_background :
    Consistent (add strong (add continuumTwo ZFC)) ∧
    Consistent (add strong (ZFC_not_CH kpair_convention_l)) ∧
    ¬ Derives (ZFC_not_CH kpair_convention_l) (negate strong) := by
  obtain ⟨M,m,yes⟩ := yes_model
  exact ⟨FirstOrderSemantics.consistent_l (insert_model (insert_model m.zfc m.cont) yes),
    FirstOrderSemantics.consistent_l (insert_model m.native yes),
    fun d => (neg_iff M.nonempty.some _).mp (FirstOrderSemantics.sound_l m.native d) yes⟩

theorem positive_question :
    Consistent (add question ZFC) ∧ ¬ Derives ZFC (negate question) ∧
    Consistent (add equivalence ZFC) ∧ ¬ Derives ZFC (negate equivalence) := by
  obtain ⟨M,m,yes⟩ := yes_model
  have q := (question_iff_at M.nonempty.some).mpr fun _ => yes
  have e := (equivalence_at (M := M)).mpr ⟨fun _ => yes, fun _ => m.larger⟩
  exact ⟨FirstOrderSemantics.consistent_l (insert_model m.zfc q),
    fun d => (neg_iff M.nonempty.some _).mp (FirstOrderSemantics.sound_l m.zfc d) q,
    FirstOrderSemantics.consistent_l (insert_model m.zfc e),
    fun d => (neg_iff M.nonempty.some _).mp (FirstOrderSemantics.sound_l m.zfc d) e⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
