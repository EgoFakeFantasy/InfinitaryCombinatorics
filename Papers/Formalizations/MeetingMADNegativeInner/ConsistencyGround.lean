import Formalizations.MeetingMADNegativeInner.NoTransitiveModel
import YesMetaZFC.Model.SetTheory.ProjectCompleteness
import YesMetaZFC.Model.SetTheory.ProjectReflection

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Definitional.Project.FirstOrderSemantics
open YesMetaZFC.SetTheory.InnerModel
open scoped YesMetaZFC.Tactic.Slim

namespace Formalizations.MeetingMADNegativeInner

noncomputable section

universe u

/-- Pure object-language sentence. Its quantification is internal and uses
the uniform syntax/program certificate, including nonstandard codes. -/
def noTransitiveZfcSentence : Sentence :=
  ⟨.forallE (.neg (transitiveZfc_m .newest)),
    by exact transitiveZfc_m_freeClosed _ rfl⟩

theorem noTransitiveZfc_sentence_iff {M : Structure.{u}} (Z : M.Models ZF) :
    M.SatisfiesSentence noTransitiveZfcSentence ↔ NoTransitiveZfc M Z := by
  rw [Structure.satisfiesSentence_iff]
  constructor
  · intro h X
    obtain ⟨a⟩ := M.nonempty
    have h' := h (fun _ => a)
    simp only [noTransitiveZfcSentence,Formula.satisfies_forall_iff,Formula.satisfies_neg_iff] at h'
    exact fun bad => h' X ((transitiveZfc_read (kp_pair_l (ZF.modelsKP Z)) Z.1 _ .newest).mpr bad)
  · intro h free
    simp only [noTransitiveZfcSentence,Formula.satisfies_forall_iff,Formula.satisfies_neg_iff]
    intro X hx
    exact h X ((transitiveZfc_read (kp_pair_l (ZF.modelsKP Z)) Z.1 _ .newest).mp hx)

/-- Small model existence uses only the original Project syntactic consistency
premise and its strong completeness theorem, not the small-graph model. -/
theorem arbitrary_zfc_model_of_consistency (hcon : Consistent ZFC) :
    ∃ M : Structure.{0}, M.Models ZFC := by
  let bot : Sentence := ⟨.falsum,by simp [Definitional.Formula.FreeClosed]⟩
  have ext : Derives ZFC Axioms.extensionality :=
    Logic.FirstOrder.Derives.theory_axiom ⟨_, ZFC.Axiom.zf ZF.Axiom.extensionality, rfl⟩
  have nh : ¬ Derives ZFC bot := by
    intro h
    apply hcon
    exact h
  obtain ⟨M,hM,_⟩ := (not_derives_iff_countermodel_l ext).mp nh
  exact ⟨M,hM⟩

/-- Countable ground from syntactic consistency, preserving literal V=L and
the object-language no-certificate sentence. No external WF/CTM premise. -/
theorem countable_l_noTransitiveZfc_of_consistency (hcon : Consistent ZFC) :
    ∃ (M : Structure.{0}) (C : M.Models ZFC),
      M.SatisfiesSentence Axioms.vl_axiom ∧
      NoTransitiveZfc M (ZFC.models_zf_l C) ∧
      ∃ e : Nat → M.Domain, Function.Surjective e := by
  obtain ⟨W,CW⟩ := arbitrary_zfc_model_of_consistency hcon
  obtain ⟨V,C,vl,no⟩ := exists_l_noTransitiveZfc_from_model CW
  obtain ⟨a⟩ := V.nonempty
  let T : Definitional.Project.Theory := fun s => ZFC s ∨ s = Axioms.vl_axiom ∨ s = noTransitiveZfcSentence
  have models : V.Models T := ⟨C.1,fun s hs => by
    rcases hs with h | rfl | rfl
    · exact C.2 s h
    · exact vl
    · exact (noTransitiveZfc_sentence_iff (ZFC.models_zf_l C)).mpr no⟩
  let env : Env V 0 := ⟨Fin.elim0,fun _ => a⟩
  obtain ⟨M,_,tr,_,_,e,he⟩ := countable_env_l V C.1 env
  have hM := (tr T).mpr models
  have CM : M.Models ZFC := ⟨hM.1,fun s hs => hM.2 s (.inl hs)⟩
  exact ⟨M,CM,hM.2 _ (.inr (.inl rfl)),
    (noTransitiveZfc_sentence_iff _).mp (hM.2 _ (.inr (.inr rfl))),e,he⟩

#print axioms noTransitiveZfc_sentence_iff
#print axioms arbitrary_zfc_model_of_consistency
#print axioms countable_l_noTransitiveZfc_of_consistency

end

end Formalizations.MeetingMADNegativeInner

