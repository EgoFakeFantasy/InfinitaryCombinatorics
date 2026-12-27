import Formalizations.MeetingMADNegativeInner.StageDecode
import Formalizations.MeetingMADNegativeInner.DiamondExact

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.Jensen
open scoped YesMetaZFC.Tactic.Slim

namespace Formalizations.MeetingMADNegativeInner

noncomputable section

universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) (K : M.Models KP) in
set_predicate StageInput_d / stageInput_m (g w om γ S book α F H b B r) in M using I,K :=
  ⟪(α ∈ γ ∧ α ∈ S ∧ ∃ guess, rd_entry0_sat_l(α,guess,book) ∧
      DecodedName_d(g,w,om,α,F,H,b,guess,B,r)) ∨
    (¬ (α ∈ γ ∧ α ∈ S) ∧ Formula.satisfies_extensionalEq_iff_eq(r,b))⟫

variable (C : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l C
local notation "K" => ZF.modelsKP (ZFC.models_zf_l C)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

/-- Every valid stage with an actual earlier-row condition base receives one
literal name, even for a bad diamond guess. Outside the diamond domain the
literal empty name is used. Thus the history-aware factor selector does not
need to be assumed partial or depend on an external wellordering. -/
theorem stageInput_exists_unique {g w om γ S P book α F H b B : M.Domain}
    (seq : Diamond.Sequence_d γ S P book)
    (base : M.mem b B) (empty : ∀ x, ¬ M.mem x b) :
    ∃ r, StageInput_d I g w om γ S book α F H b B r ∧ Name_d M B r ∧
      ∀ r', StageInput_d I g w om γ S book α F H b B r' → r' = r := by
  classical
  by_cases valid : M.mem α γ ∧ M.mem α S
  · have fn := (Diamond.sequence_iff.mp seq).1
    obtain ⟨guess,hGuess,entry⟩ := fn.2.1 α valid.1
    obtain ⟨r,dec,uniq⟩ := decodedName_exists_unique C
      (g:=g) (w:=w) (om:=om) (α:=α) (F:=F) (H:=H) (guess:=guess) base
    refine ⟨r,Or.inl ⟨valid.1,valid.2,guess,entry,dec⟩,dec.1,fun r' h => ?_⟩
    rcases h with ⟨_,_,guess',entry',dec'⟩ | ⟨fail,_⟩
    · obtain ⟨p,hp,hpb⟩ := entry'
      obtain ⟨a,ha,y,hy,pair⟩ := fn.1 p hpb
      have ⟨rfl,rfl⟩ := kpair_injective_l M hp pair
      have eq := fn.2.2 α valid.1 guess hGuess guess' hy entry ⟨p,hp,hpb⟩
      subst guess'
      exact uniq r' dec'
    · exact (fail valid).elim
  · refine ⟨b,Or.inr ⟨valid,rfl⟩,name_empty_l M (KP.exists_pair K) B b empty,fun r' h => ?_⟩
    rcases h with ⟨ha,hs,_⟩ | ⟨_,eq⟩
    · exact (valid ⟨ha,hs⟩).elim
    · exact eq

/-- Pick one actual diamond point simultaneously in the fixed pair-code club,
the actual coefficient-reflection club and any additional club (e.g. family
reflection), above ω1. The selected literal book entry is the target trace. -/
theorem diamond_hit_three_clubs {om w γ S P book T C₀ C₁ C₂ : M.Domain}
    (hw : M.IsOmega om) (ow : M.mem om w) (wg : M.mem w γ)
    (reg : M.IsRegularCardinal I γ)
    (seq : Diamond.Sequence_d γ S P book)
    (sub : M.MemberSubset T γ)
    (h₀ : Oc_club_d γ C₀) (h₁ : Oc_club_d γ C₁) (h₂ : Oc_club_d γ C₂) :
    ∃ a guess, M.mem a C₀ ∧ M.mem a C₁ ∧ M.mem a C₂ ∧
      M.mem w a ∧ M.mem om a ∧ M.mem a γ ∧ M.mem a S ∧
      Rd_entry_d a guess book ∧
      ∀ t, M.mem t guess ↔ M.mem t T ∧ M.mem t a := by
  have og := reg.isCardinal.1.transitive w wg om ow
  obtain ⟨J,hJ,jrule⟩ := oc_inter_club_l I Z hw og reg h₀ h₁
  obtain ⟨L,hL,lrule⟩ := oc_inter_club_l I Z hw og reg hJ h₂
  obtain ⟨U,hU,urule⟩ := oc_tail_club_l K reg.isLimitOrdinal wg
  obtain ⟨D,hD,drule⟩ := oc_inter_club_l I Z hw og reg hL hU
  obtain ⟨a,ad,as',guess,entry,trace⟩ := (Diamond.sequence_iff.mp seq).2.2 T D sub hD
  obtain ⟨al,au⟩ := (drule a).mp ad
  obtain ⟨aj,ac₂⟩ := (lrule a).mp al
  obtain ⟨ac₀,ac₁⟩ := (jrule a).mp aj
  obtain ⟨ag,wa⟩ := (urule a).mp au
  exact ⟨a,guess,ac₀,ac₁,ac₂,wa,(reg.isCardinal.1.mem ag).transitive w wa om ow,
    ag,as',entry,trace⟩

/-- On a selected valid stage the unique stage-input name is the exact name
obtained by the decoder; this removes any choice ambiguity from the rule. -/
theorem stageInput_at_guess {g w om γ S P book α F H b B r r' guess : M.Domain}
    (seq : Diamond.Sequence_d γ S P book) (base : M.mem b B) (empty : ∀ x, ¬ M.mem x b)
    (hα : M.mem α γ) (hS : M.mem α S) (hg : Rd_entry_d α guess book)
    (actual : StageInput_d I g w om γ S book α F H b B r)
    (dec : DecodedName_d I g w om α F H b guess B r') : r = r' := by
  obtain ⟨u,_,_,uniq⟩ := stageInput_exists_unique C (g:=g) (w:=w) (om:=om)
    (F:=F) (H:=H) (α:=α) seq base empty
  exact (uniq r actual).trans (uniq r' (Or.inl ⟨hα,hS,guess,hg,dec⟩)).symm

#print axioms stageInput_exists_unique
#print axioms diamond_hit_three_clubs
#print axioms stageInput_at_guess

end

end Formalizations.MeetingMADNegativeInner

