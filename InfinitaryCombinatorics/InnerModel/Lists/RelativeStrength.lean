import InfinitaryCombinatorics.InnerModel.Lists.InaccessibleFailure

/-! # Consistency strength of a counterexample

Use ordinary structures for the original pure membership language.
There is no countability, iterability, or external well-foundedness
assumption on their membership. The target is consistency of ZFC
with an inaccessible, in the same proof system as the input.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}}


section
variable (p : M.Models KP)
local_alias "I" => kp_pair_l p

set_predicate HasInaccessibleLaw / hasInaccessibleLaw_m () in M using p,I,p.1 :=
  ⟪∃ w μ, Formula.satisfies_isOmega_iff(w) ∧ w ∈ μ ∧
    Formula.satisfies_isRegularCardinal_iff(μ) ∧
    Formula.satisfies_isStrongLimitCardinal_iff(μ)⟫

set_predicate FailsWeakLaw / failsWeakLaw_m () in M using p,I,p.1 :=
  ⟪∃ w χ μ ν, Formula.satisfies_isOmega_iff(w) ∧ w ∈ χ ∧
    Formula.satisfies_isCardinal_iff(χ) ∧ hartogs_sat_l(μ,χ) ∧ hartogs_sat_l(ν,w) ∧
    ¬ ObjectW(w,ν,μ)⟫

set_predicate FailsWithMeetingLaw / failsWithMeetingLaw_m () in M using p,I,p.1 :=
  ⟪∃ w χ μ ν, Formula.satisfies_isOmega_iff(w) ∧ w ∈ χ ∧
    Formula.satisfies_isCardinal_iff(χ) ∧ hartogs_sat_l(μ,χ) ∧ hartogs_sat_l(ν,w) ∧
    HasMeeting(w,ν,χ) ∧ ¬ LocalPr(w,μ,ν)⟫

end

def hasInaccessible : Sentence := ⟨hasInaccessibleLaw_m,hasInaccessibleLaw_m_freeClosed⟩

theoremₛ hasInaccessible_iff (Z : M.Models ZF) :
    M.SatisfiesSentence hasInaccessible ↔ HasInaccessibleLaw (ZF.modelsKP Z) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed hasInaccessible f).symm.trans
    (hasInaccessibleLaw_sat_l (ZF.modelsKP Z) (⟨Fin.elim0,f⟩ : Env M 0))

def failsWeak : Sentence := ⟨failsWeakLaw_m,failsWeakLaw_m_freeClosed⟩

theoremₛ failsWeak_iff (Z : M.Models ZF) :
    M.SatisfiesSentence failsWeak ↔ FailsWeakLaw (ZF.modelsKP Z) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed failsWeak f).symm.trans
    (failsWeakLaw_sat_l (ZF.modelsKP Z) (⟨Fin.elim0,f⟩ : Env M 0))

def failsWithMeeting : Sentence := ⟨failsWithMeetingLaw_m,failsWithMeetingLaw_m_freeClosed⟩

theoremₛ failsWithMeeting_iff (Z : M.Models ZF) :
    M.SatisfiesSentence failsWithMeeting ↔ FailsWithMeetingLaw (ZF.modelsKP Z) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed failsWithMeeting f).symm.trans
    (failsWithMeetingLaw_sat_l (ZF.modelsKP Z) (⟨Fin.elim0,f⟩ : Env M 0))

section
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k


theoremₛ InaccessibleAt.model {w χ μ : M.Domain}
    (hw : M.IsOmega w) (atμ : InaccessibleAt k w χ μ) :
    ∃ N : Structure.{u}, N.Models (SetTheory.Theory.insert hasInaccessible ZFC) := by
  obtainₛ A,empty := ⟪∅[M]⟫
  have rel : M.IsSetRelationOn I A w :=
    ⟨fun x hx => (empty x hx).elim, fun _ _ ⟨x,_,hx⟩ => (empty x hx).elim⟩
  let N := ja_model_l Z A
  let W := ja_model_zf_l Z A
  let e := (Subtype.val : N.Domain → M.Domain)
  have j := (ja_class_l Z A).inner_l
  let t : N.Domain := ⟨μ,ja_member_ordinal_l Z A atμ.2.1.isCardinal.1⟩
  obtainₛ o,ho := ⟪ωₛ[N]⟫ via W
  have eq : o.val = w := KP.kp_omega_image_eq_l (ZF.modelsKP W) k e j.inj j.full ho hw
  have ot : N.mem o t := show M.mem o.val μ from eq.symm ▸ atμ.1
  refine ⟨N,W.1,fun s hs => ?_⟩
  rcases hs with rfl | hs
  · exact (hasInaccessible_iff W).mpr ⟨o,t,ho,ot,atμ.read C atμ.1 rel⟩
  exact (ja_model_zfc_l Z A).2 s hs

end

/-- The contradiction sentence translates definitionally to falsity
in the underlying first-order proof kernel. -/
private theoremₛ model_from_consistency {T : SetTheory.Theory}
    (ext : T Axioms.extensionality) (h : Consistent T) :
    ∃ M : Structure.{0}, M.Models T := by
  apply Classical.byContradiction
  intro no
  have d : Derives T ⟨.falsum,trivial⟩ := by
    apply Jensen.of_models ext
    exact fun N model => (no ⟨N,model⟩).elim
  exact h d

theoremₛ failure_strength (proof : Derives ZFC inaccessibleFailure)
    (h : Consistent (SetTheory.Theory.insert failsWeak ZFC) ∨
      Consistent (SetTheory.Theory.insert failsWithMeeting ZFC)) :
    Consistent (SetTheory.Theory.insert hasInaccessible ZFC) := by
  have give : ∃ M : Structure.{0}, ∃ C : M.Models ZFC,
      ∃ w χ μ ν, BadGuess (ZF.modelsKP (ZFC.models_zf_l C)) w χ μ ν := by
    rcases h with weak | meet
    · obtain_dep ⟨M,m⟩ := model_from_consistency (.inr (.zf .extensionality)) weak
      have c : M.Models ZFC := ⟨m.1,fun s hs => m.2 s (.inr hs)⟩
      obtain_dep ⟨w,χ,μ,ν,hw,wc,cc,ht,one,bad⟩ :=
        (failsWeak_iff (ZFC.models_zf_l c)).mp (m.2 _ (.inl rfl))
      exact ⟨M,c,w,χ,μ,ν,hw,wc,cc,ht,one,.inl bad⟩
    obtain_dep ⟨M,m⟩ := model_from_consistency (.inr (.zf .extensionality)) meet
    have c : M.Models ZFC := ⟨m.1,fun s hs => m.2 s (.inr hs)⟩
    obtain_dep ⟨w,χ,μ,ν,hw,wc,cc,ht,one,bad⟩ :=
      (failsWithMeeting_iff (ZFC.models_zf_l c)).mp (m.2 _ (.inl rfl))
    exact ⟨M,c,w,χ,μ,ν,hw,wc,cc,ht,one,.inr bad⟩
  obtain_dep ⟨M,C,w,χ,μ,ν,bad⟩ := give
  have all := (inaccessibleFailure_iff (ZFC.models_zf_l C)).mp (FirstOrderSemantics.sound_l C proof)
  obtain_dep ⟨_,target⟩ := (all w χ μ ν bad).model C bad.1
  exact FirstOrderSemantics.consistent_l target


end InfinitaryCombinatorics.DoddJensen.Guessing
