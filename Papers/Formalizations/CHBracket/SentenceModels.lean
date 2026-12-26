import Formalizations.CHBracket.QuestionSentence

/-!
# Reading the same sentences in both models

A background witness determines the two uncountable cardinals
uniquely. In particular a full-spectrum colouring cannot be restored
by changing the witnesses for the initial ordinals.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

section
variable {M : Structure.{1}} (a : M.Domain)

theorem at_env (s : Sentence) (a : M.Domain) :
    M.SatisfiesSentence s ↔ Formula.satisfies (⟨Fin.elim0,fun _ => a⟩ : Env M 0) s.formula := by
  rw [Structure.satisfiesSentence_iff]
  exact ⟨fun k => k _,fun h _ => (Formula.closed_env_l _ s.freeClosed
    (Subsingleton.elim _ _)).mp h⟩

include a in
theorem neg_iff (s : Sentence) : M.SatisfiesSentence (negate s) ↔ ¬ M.SatisfiesSentence s := by
  rw [at_env _ a,at_env s a]
  exact Formula.satisfies_neg_iff _ _

include a in
theorem question_iff_at : M.SatisfiesSentence question ↔
    (M.SatisfiesSentence notCH → M.SatisfiesSentence strong) := by
  rw [at_env _ a,at_env notCH a,at_env strong a]
  exact Formula.satisfies_imp_iff _ _ _

theorem insert_model {T : YesMetaZFC.SetTheory.Theory} {s : Sentence}
    (base : M.Models T) (holds : M.SatisfiesSentence s) : M.Models (add s T) :=
  ⟨base.1,by
    rintro t (rfl|h)
    · exact holds
    exact base.2 _ h⟩

end

structure Setting (M : Structure.{1}) : Prop where
  zfc : M.Models ZFC
  cont : M.SatisfiesSentence continuumTwo
  larger : M.SatisfiesSentence notCH

theorem setting {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)
    (zfc : M.Models ZFC) (h : ContinuumTwo_d I) : Setting M := by
  let w := M.nonempty.some
  let e := (⟨Fin.elim0,fun _ => w⟩ : Env M 0)
  refine ⟨zfc,(at_env continuumTwo w).mpr ((continuumTwo_sat_l I zfc.1 e).mpr h),?_⟩
  exact (neg_iff w ch).mpr fun k => continuum_ne_ch I (ZFC.models_zf_l zfc) h
    ((ch_sat_l I zfc.1 e).mp ((at_env ch w).mp k))

variable {B : Type} [CompleteBooleanAlgebra B] [Nontrivial B]

theorem positive_model (truth : sentence B allColors = ⊤) :
    ∃ M : Structure.{1}, Setting M ∧ M.SatisfiesSentence strong := by
  obtain ⟨U,t⟩ := Point.exists_point (truth.trans_ne top_ne_bot)
  have a := U.proj naturals
  have phi := (at_env _ a).mp ((U.sentence_iff _).mpr t)
  obtain ⟨w,k,c,P,bg,yes⟩ := (existsStrong_sat_l U.pairs U.extensional _).mp phi
  refine ⟨U.model,setting U.pairs U.models_zfc ⟨w,k,c,P,bg⟩,(at_env _ a).mpr ?_⟩
  exact (strong_sat_l U.pairs U.extensional _).mpr ⟨w,k,c,bg.1,bg.2.1,bg.2.2.1,yes⟩

theorem negative_model (truth : sentence B missing = ⊤) :
    ∃ M : Structure.{1}, Setting M ∧ ¬ M.SatisfiesSentence strong := by
  obtain ⟨U,t⟩ := Point.exists_point (truth.trans_ne top_ne_bot)
  have a := U.proj naturals
  have phi := (at_env _ a).mp ((U.sentence_iff _).mpr t)
  have h := (noStrong_sat_l U.pairs U.extensional _).mp phi
  have no := noStrong_excludes U.pairs (ZFC.models_zf_l U.models_zfc) h
  obtain ⟨w,k,c,P,bg,_⟩ := h
  exact ⟨U.model,setting U.pairs U.models_zfc ⟨w,k,c,P,bg⟩,
    fun yes => no ((strong_sat_l U.pairs U.extensional _).mp ((at_env _ a).mp yes))⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
