import InfinitaryCombinatorics.InnerModel.Lists.Late
import InfinitaryCombinatorics.InnerModel.Guessing.Active
import InfinitaryCombinatorics.InnerModel.Guessing.Stages

/-! # An early hit from a coherent trace

For a full club C in γ use its original type τ to select ranks. Bound
the countably many active indices below γ. At a higher accumulation
point β of C, its exact trace B may be listed later at a stage δ < γ.
Select ranks with respect to B. Only the table containing the section
is taken at δ, so the change of index leaves every active point in it.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Ideal
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w ν χ μ G L H F A X γ B τ r : M.Domain}

theoremₛ club_acc (lim : M.IsLimitOrdinal γ) (club : Oc_club_d γ B) : Oc_acc_d B γ := by
  refine ⟨?_,?_⟩
  · obtain_dep ⟨a,ag⟩ := lim.2.1
    obtain_dep ⟨b,bb,_⟩ := club.2 a ag
    exact ⟨b,club.1.1 b bb,bb⟩
  intro a ag
  obtain_dep ⟨b,bb,ab⟩ := club.2 a ag
  exact ⟨b,club.1.1 b bb,ab,bb⟩

theoremₛ club_type_cofinality (club : Oc_club_d γ B) (cf : M.IsCofinality I ν γ)
    (rank : Or_subset_rank_d I B τ r) : M.IsCofinality I ν τ := by
  obtain_dep ⟨_,s⟩ := cf.hasCofinalSequence
  have lim := s.isLimitOrdinal
  have acc := club_acc lim club
  have full : Jensen.ClubIn (M := M) B γ := by
    refine ⟨club.1.1,?_,?_⟩
    · intro a h
      obtain_dep ⟨b,bb,ab⟩ := club.2 a h
      exact ⟨b,club.1.1 b bb,bb,ab⟩
    intro β bg ne un
    refine club.1.2 β bg ⟨?_,?_⟩
    · obtain_dep ⟨a,ab⟩ := ne
      obtain_dep ⟨b,bb,bc,_⟩ := un a ab
      exact ⟨b,bb,bc⟩
    intro a ab
    obtain_dep ⟨b,bb,bc,lt⟩ := un a ab
    exact ⟨b,bb,lt,bc⟩
  have lt' := Jensen.Square.rank_limit Z lim full rank
  obtain_dep ⟨d,ct⟩ := ZF.cofinality_exists_l I Z lt'
  have cg := test_cofinality C lim.1 club.1.1 acc ⟨r,rank⟩ ct
  exact cg.eq cf ▸ ct

include C in
theoremₛ endpoint_of_subset {a b : M.Domain} (ao : M.IsOrdinal a)
    (bo : M.IsOrdinal b) (sub : M.MemberSubset a b) : Endpoint a b := by
  rcases KP.ordinal_trichotomy_l k ao bo with e | h | h
  · exact .inr e
  · exact .inl h
  exact (KP.mem_irrefl_d k b (sub b h)).elim

theoremₛ early_of_late_trace (hw : M.IsOmega w) (one : M.IsHartogsNumber I ν w)
    (cc : M.IsCardinal I χ) (mo : M.IsOrdinal μ)
    (inj : Injections I χ μ G) (series : Sequences I χ ν L) (tests : FunctionTests I w ν χ H)
    {R : M.Domain} (fn : M.IsSetFunctionFromTo I F μ R)
    (st : ∀ β D, M.PairMember I β D F → Stage I w ν χ G L H A β D)
    (gm : M.mem γ μ) (cf : M.IsCofinality I ν γ)
    (club : Oc_club_d γ B) (rank : Or_subset_rank_d I B τ r) (tc : M.MemberSubset τ χ)
    (traces : LateTraces I A γ B) (sub : M.MemberSubset X γ) (ty : OfType I X ν) :
    ∃ β, M.mem β γ ∧ ∃ D, M.PairMember I β D F ∧ ∃ T, M.mem T D ∧ Hit I w T X := by
  have go := mo.mem gm
  have index := endpoint_of_subset C rank.1 cc.1 tc
  obtain_dep ⟨s,ts,seq,unique⟩ := series τ index (club_type_cofinality C club cf rank)
  obtain_dep ⟨t,th,Y,yx,eq,U,ug,count,active⟩ :=
    active_indices C inj tests mo gm club rank seq sub ty
  have wn := omega_one_gt C hw one
  obtain_dep ⟨a,ag,bound⟩ := (ZF.small_subset_bounded_l I Z cf ug wn count).exists_bound
  obtain_dep ⟨_,cof⟩ := cf.hasCofinalSequence
  obtain_dep ⟨β,bg,ab,acc⟩ := acc_between C hw wn cf (club_acc cof.isLimitOrdinal club) ag
  have bo := go.mem bg
  obtain_dep ⟨δ,dg,bd,dl,read⟩ := traces β bg acc
  have dm := mo.transitive γ gm δ dg
  obtain_dep ⟨D,_,entry⟩ := fn.2.2 δ dm
  obtain_dep ⟨P,dp,all⟩ := (st δ D entry).2.2 dl
  obtain_dep ⟨W,wp,cut⟩ := read P dp
  have wb : M.MemberSubset W β := fun x h => ((cut x).mp h).2
  obtain_dep ⟨σ,p,small⟩ := or_subset_rank_l I Z bo wb
  obtain_dep ⟨i,it,bi⟩ := rank.2.1.1.1.2.2 β (club.1.2 β bg acc)
  have short : M.mem σ τ := (Jensen.Square.rank_trace Z bo rank small cut bi).symm ▸ it
  obtain_dep ⟨T,sec⟩ := section_exists C ν G L δ W τ t
  have tw := section_small C hw one inj mo dm (fun x h => bd x (wb x h)) small short seq unique (tests.2.1 t th) sec
  have td := all T ⟨tw,W,wp,τ,index,t,th,sec⟩
  refine ⟨δ,dg,D,entry,T,td,hit_of_piece C tw yx ?_ (equi_le C (eq.symm Z I))⟩
  intro z h
  obtain_dep ⟨b,bu,bb,zb,ch,tag⟩ := active z h
  have lt : M.mem b β := by
    rcases bound b bu with e | m
    · exact e.symm ▸ ab
    exact bo.transitive a ab b m
  have bw := (cut b).mpr ⟨bb,lt⟩
  have sel := selected_trace C bo rank small cut bw ch
  exact (sec z).mpr ⟨bd z (bo.transitive b lt z zb),b,bw,⟨s,σ,p,ts,small,sel⟩,tag⟩

theoremₛ early_of_trace (hw : M.IsOmega w) (one : M.IsHartogsNumber I ν w)
    (cc : M.IsCardinal I χ) (mo : M.IsOrdinal μ)
    (inj : Injections I χ μ G) (series : Sequences I χ ν L) (tests : FunctionTests I w ν χ H)
    {R : M.Domain} (fn : M.IsSetFunctionFromTo I F μ R)
    (st : ∀ β D, M.PairMember I β D F → Stage I w ν χ G L H A β D)
    (gm : M.mem γ μ) (cf : M.IsCofinality I ν γ)
    (club : Oc_club_d γ B) (rank : Or_subset_rank_d I B τ r) (tc : M.MemberSubset τ χ)
    (traces : ListTraces I A γ B) (sub : M.MemberSubset X γ) (ty : OfType I X ν) :
    ∃ β, M.mem β γ ∧ ∃ D, M.PairMember I β D F ∧ ∃ T, M.mem T D ∧ Hit I w T X := by
  exact early_of_late_trace C hw one cc mo inj series tests fn st gm cf club rank tc
    (traces.late (mo.mem gm)) sub ty

end InfinitaryCombinatorics.DoddJensen.Guessing
