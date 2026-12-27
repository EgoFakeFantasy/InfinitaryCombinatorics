import Formalizations.MeetingMADNegativeInner.NativeFusionReceipt
import Formalizations.MeetingMADNegativeInner.NativeDyadicFusion

namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Descriptive

universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w A U K D S s H : M.Domain}

/-- Literal native countable fusion, with the actual dyadic bound proved
from the chosen front receipts. In particular the intersection is not
assumed to be a condition. -/
theoremₛ native_budget_fusion
    (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    (fnK : M.IsSetFunctionFromTo pairs K w w)
    (run : PacketFusionRows_d pairs w A U K D S s H)
    (charged : ∀ i j T Q, M.SuccessorOf j i → Entry_d M i T H → Entry_d M j Q H →
      ∃ B L, M.mem L w ∧ M.MemberSubset i L ∧
        PacketLevelFront_d pairs w A U K D S T B s L Q ∧
        ∀ V u l, M.mem V B → BudgetTree_d pairs w A U K D S V u →
          M.mem l w → M.IsSetFunctionFromTo pairs u l D →
            M.MemberSubset j l ∧ PacketTailReceipt_d pairs w A U K D V u j l) :
    ∃ Q, PacketFusionIntersection_d M w S H Q ∧ BudgetTree_d pairs w A U K D S Q s ∧
      ∀ i T, Entry_d M i T H → M.MemberSubset Q T := by
  obtain_dep ⟨Q,cut,qt,sq,sub,valid⟩ := native_fusion_intersection Z hw run
  have ranks := native_fusion_ranks Z hw run cut qt space
  refine ⟨Q,cut,⟨qt,sq,valid,ranks,?_⟩,sub⟩
  intro g bg
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtain_dep ⟨f,rs⟩ := native_rank_sequence_exists Z hw bg ho ranks
  obtain_dep ⟨Values,F,seq,stage⟩ := native_fusion_stage_functions Z hw run cut bg ho
  obtain_dep ⟨P,runfn⟩ := run.1
  obtain_dep ⟨T₀,_,ot⟩ := runfn.2.2 o ho
  obtain_dep ⟨base,_,ob⟩ := seq.2.2 o ho
  have gt := native_fusion_branch_each Z hw run cut bg ot
  have initial := native_rank_sequence_budget Z hw fnK gt empty (run.2.1 o T₀ ot)
    (stage o base ob T₀ ot)
  have budget : DyadicBudget_d pairs w f := by
    apply dyadic_budget_fusion Z hw empty ho seq ob initial rs.1
    · intro i hi
      obtain_dep ⟨j,ij,hj⟩ := hw.1.2 i hi
      obtain_dep ⟨T,_,it⟩ := runfn.2.2 i hi
      obtain_dep ⟨V,_,jv⟩ := runfn.2.2 j hj
      obtain_dep ⟨f₀,_,if₀⟩ := seq.2.2 i hi
      obtain_dep ⟨f₁,_,jf₁⟩ := seq.2.2 j hj
      obtain_dep ⟨B,L,hL,jL,front,small⟩ := charged i j T V ij it jv
      have bv := native_fusion_branch_each Z hw run cut bg jv
      obtain_dep ⟨l,hl,jl,tail,before⟩ := native_front_tail_receipt Z hw space fnK
        front small bv (stage i f₀ if₀ T it) (stage j f₁ jf₁ V jv)
      exact ⟨l,hl,jl i ij.predecessor_mem,j,f₀,f₁,ij,if₀,jf₁,tail,before⟩
    intro i r hi ir
    obtain_dep ⟨j,ij,hj⟩ := hw.1.2 i hi
    obtain_dep ⟨f',_,jf⟩ := seq.2.2 j hj
    obtain_dep ⟨T,_,jt⟩ := runfn.2.2 j hj
    obtain_dep ⟨r',_,ir'⟩ := (stage j f' jf T jt).1.2.2 i hi
    have e := native_fusion_rank_agrees Z hw fnK run cut qt space bg rs stage hj
      ij.predecessor_mem jf ir ir'
    exact ⟨j,f',ij,jf,e.symm ▸ ir'⟩
  refine ⟨f,budget,?_⟩
  intro i hi x xq xr sx r ir
  rcases native_rank_sequence_read Z hw bg rs xr ir with yes | no
  · exact yes.2
  exact (no.1 sx).elim

#print axioms native_budget_fusion
end Formalizations.MeetingMADNegativeInner

