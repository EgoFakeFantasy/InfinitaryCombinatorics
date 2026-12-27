import Formalizations.MeetingMADNegativeInner.NativePacketSerialBranch

namespace Formalizations.MeetingMADNegativeInner

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))

variable {w A U K D S T t : M.Domain}

/-- Every node of a valid budget condition lies on an actual
internal infinite branch. The proof uses the model's free filter
and DC, not any externally assembled branch. -/
theoremₛ packet_ground_branch_through (hw : M.IsOmega w)
    (free : ∀ Y, M.mem Y U → ¬Finite_d pairs w Y)
    (space : Fseq_space_d pairs w D S)
    (tree : BudgetTree_d pairs w A U K D S T t) {s} (hs : M.mem s T) :
    ∃ g, PacketBranch_d pairs w D T g ∧ M.MemberSubset s g := by
  have start : ∃ v, M.mem v T ∧ M.MemberSubset s v ∧ M.MemberSubset t v := by
    rcases (tree.2.2.1 s hs).2 with st | ts
    · exact ⟨t,tree.2.1,st,fun _ h => h⟩
    · exact ⟨s,hs,fun _ h => h,ts⟩
  obtain_dep ⟨v,hv,sv,tv⟩ := start
  obtainₛ X,cut := ⟪u ∈ T | t ⊆ u⟫
  obtainₛ E,graph,edge := ⟪x,y ∈ X | x ⊆ y ∧ ¬ y ⊆ x⟫ using pairs
  have serial : ∀ x, M.mem x X → ∃ y, M.mem y X ∧ Entry_d M x y E := by
    intro x hx
    obtain ⟨xt,tx⟩ := (cut x).mp hx
    obtain_dep ⟨r,rank⟩ := tree.2.2.2.1 x xt tx
    obtain_dep ⟨n,hn,fx,k,nk,R,row,_,min⟩ := rank
    obtain_dep ⟨Q,hQ⟩ := richAt_nonempty Z hw free min.1
    obtain_dep ⟨_,y,hy,end'⟩ := (row Q).mp hQ
    have xy := Fseq_end_d.subset_l pairs end'
    have yX := (cut y).mpr ⟨hy,fun a ha => xy a (tx a ha)⟩
    have no : ¬ M.MemberSubset y x := by
      intro yx
      have nQ := (Fseq_end_d.entries_l pairs Z.1 end' fx.2.1 n Q).mpr (.inr ⟨rfl,rfl⟩)
      obtain_dep ⟨p,pair,hp⟩ := nQ
      exact KP.mem_irrefl_d (ZF.modelsKP zf) n
        (fx.input_mem_of_pairMember (show Entry_d M n Q x from ⟨p,pair,yx p hp⟩))
    exact ⟨y,yX,(edge x y).mpr ⟨hx,yX,xy,no⟩⟩
  obtain_dep ⟨g,F,branch,ff,vg,embed,long,steps⟩ :=
    packet_branch_from_strict_serial Z hw space tree.1
      (X := X) (E := E) (fun x hx => ((cut x).mp hx).1)
      ((cut v).mpr ⟨hv,tv⟩) serial
      (fun x y hx hy xy => ((edge x y).mp xy).2.2)
  exact ⟨g,branch,fun p hp => vg p (sv p hp)⟩

end Formalizations.MeetingMADNegativeInner