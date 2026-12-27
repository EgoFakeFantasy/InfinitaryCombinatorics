import Formalizations.MeetingMADNegativeInner.NativeFrontPrune
import Formalizations.MeetingMADNegativeInner.NativeDyadicOne

namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w i r : M.Domain}

variable (M : Structure.{u}) in
set_predicate ReplaceValue_d / replaceValue_m (f i r j a) in M :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(j,i) ∧ Formula.satisfies_extensionalEq_iff_eq(a,r)) ∨
    (¬ Formula.satisfies_extensionalEq_iff_eq(j,i) ∧ entry_sat_l(j,a,f))⟫

theoremₛ native_replace_budget (hw : M.IsOmega w)
    (hi : M.mem i w) (hr : M.mem r w) :
    ReplaceBudgetAt_d Z w i r := by
  intro f fb
  obtainₛ f',fn,law := ⟪j ∈ w ↦ a ∈ w | replaceValue_sat_l(f,i,r,j,a)⟫ using pairs
  case total =>
    intro j hj
    by_cases eq : j=i
    · exact ⟨r,Or.inl ⟨eq,rfl⟩⟩
    obtain_dep ⟨v,hv,jv⟩ := fb.1.2.2 j hj
    exact ⟨v,Or.inr ⟨eq,jv⟩⟩
  case unique =>
    intro j hj a b ha hb
    rcases ha with ⟨e,ae⟩ | ⟨ne,ja⟩ <;> rcases hb with ⟨e',be⟩ | ⟨ne',jb⟩
    · exact ae.trans be.symm
    · exact (ne' e).elim
    · exact (ne e').elim
    exact fb.1.1.2 j a b ja jb
  case bound =>
    intro j a hj h
    rcases h with ⟨_,e⟩ | ⟨_,ja⟩
    · exact e.symm ▸ hr
    exact fb.1.output_mem_of_pairMember ja
  have ir := (law i r).mpr ⟨hi,Or.inl ⟨rfl,rfl⟩⟩
  have same j v (ne : j ≠ i) : Entry_d M j v f' ↔ Entry_d M j v f := by
    constructor
    · intro jv
      rcases ((law j v).mp jv).2 with ⟨e,_⟩ | ⟨_,jv⟩
      · exact (ne e).elim
      exact jv
    intro jv
    exact (law j v).mpr ⟨fb.1.input_mem_of_pairMember jv,Or.inr ⟨ne,jv⟩⟩
  exact ⟨f',dyadic_one_coordinate Z hw fb fn ir (fun j _ ne v jv => (same j v ne).mp jv),ir,same⟩

#print axioms native_replace_budget
end Formalizations.MeetingMADNegativeInner


