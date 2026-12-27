import Formalizations.MeetingMADNegativeInner.RichPoisonChoose
import Formalizations.MeetingMADNegativeInner.NativeRankSequence
import Formalizations.MeetingMADNegativeGlobal.NativeRankBudgetSplit

namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable (I : kpair_convention_l.Interpretation M) in
set_predicate NativeTreePoison_d / nativeTreePoison_m (w A U K D T s h G a) in M using I :=
  ⟪a ∈ A ∧ ∀ x ∈ T, s ⊆ x → ∀ i k r R b Menus,
    nativeMenuNode_sat_l(w,A,U,K,D,T,h,G,x,i,k,r,R,b,Menus) →
      ∀ Q ∈ R, ∀ B ∈ Menus,
        localSplit_sat_l(B,r,b) ∨ indexedPoisonHit_sat_l(k,Q,B,a,i)⟫

variable {w A U K D S T s h G P : M.Domain}

theorem local_split_mono_rank {B r r' b : M.Domain}
    (rr' : M.MemberSubset r r') (sp : LocalSplit_d pairs B r b) :
    LocalSplit_d pairs B r' b := by
  obtain ⟨X,Y,un,xr,yb⟩ := sp
  exact ⟨X,Y,un,CantorMass.trans Z xr (CantorMass.inc Z rr'),yb⟩

/-- Simultaneous permanent poison for every model-coded finite menu
book whose actual width has a dyadic budget. This is a genuine literal
stronger weighted tree of the same stem, not a new forcing premise. -/
theoremₛ native_tree_poison
    (hw : M.IsOmega w) (sel : NativeSelective pairs w A U)
    (fam : MadFamily_d pairs w A) (ram : RawHomFinite_d pairs w U)
    (alphabet : PacketAlphabet_d pairs w D) (space : Fseq_space_d pairs w D S)
    (tree : BudgetTree_d pairs w A U K D S T s)
    (kf : M.IsSetFunctionFromTo pairs K w w)
    (hb : DyadicBudget_d pairs w h)
    (gf : M.IsSetFunctionFromTo pairs G w P)
    (menus : ∀ i k b Menus, Entry_d M i k K → Entry_d M i b h → Entry_d M i Menus G →
      M.CardinalLessOrEqual pairs Menus b ∧ ∀ B, M.mem B Menus → M.MemberSubset B k) :
    ∃ Q a, BudgetTree_d pairs w A U K D S Q s ∧ M.MemberSubset Q T ∧
      NativeTreePoison_d pairs w A U K D Q s h G a := by
  have hf := hb.1
  obtain_dep ⟨a,X,L,P',aA,xLaw,lf,book⟩ := native_poison_choose_rows Z hw sel fam ram
    alphabet space tree kf hf gf menus
  have chosen x (xt : M.mem x T) (sx : M.MemberSubset s x) :
      ∃ R, Entry_d M x R L ∧ M.MemberSubset R D ∧
        ∀ q, M.mem q R → ∃ y, M.mem y T ∧ Fseq_end_d pairs w y x q := by
    obtain_dep ⟨R,_,xR⟩ := lf.2.2 x ((xLaw x).mpr ⟨xt,sx⟩)
    obtain_dep ⟨i,k,r,R₀,b,B,node,qgood⟩ := book x R xR
    exact ⟨R,xR,fun q hq => ((node.2.2.2.1 q).mp (qgood.1 q hq)).1,
      fun q hq => ((node.2.2.2.1 q).mp (qgood.1 q hq)).2⟩
  obtain_dep ⟨Q,qt,sub,sq,_,rows⟩ := native_prune_rows Z hw space tree ⟨X,lf⟩ chosen
  have at_node x (xQ : M.mem x Q) (sx : M.MemberSubset s x) :
      ∃ i k r R b B R' r', NativeMenuNode_d pairs w A U K D T h G x i k r R b B ∧
        NativeMenuNode_d pairs w A U K D Q h G x i k r' R' b B ∧
        IndexedPoisonRow_d pairs w A U k r b i R B a R' ∧
        M.MemberSubset r r' ∧ LocalSplit_d pairs r' r b := by
    obtain_dep ⟨R',xR',newRow⟩ := rows x xQ sx
    obtain_dep ⟨i,k,r,R,b,B,node,qgood⟩ := book x R' xR'
    obtain_dep ⟨r',minR,rr',split⟩ := qgood.2.2.1
    obtain ⟨iw,fs,ik,rr,card,min₀,ib,iB⟩ := node
    exact ⟨i,k,r,R,b,B,R',r',⟨iw,fs,ik,rr,card,min₀,ib,iB⟩,
      ⟨iw,fs,ik,newRow,qgood.2.1,minR,ib,iB⟩,qgood,rr',split⟩
  have rank_of_node {V x i k r R b B : M.Domain}
      (node : NativeMenuNode_d pairs w A U K D V h G x i k r R b B) :
      PacketRank_d pairs w A U K D V x r := by
    obtain ⟨iw,fs,ik,rr,card,mr,_,_⟩ := node
    exact ⟨i,iw,fs,k,ik,R,rr,card,mr⟩
  have ranks x (xQ : M.mem x Q) (sx : M.MemberSubset s x) :
      ∃ r, PacketRank_d pairs w A U K D Q x r := by
    obtain_dep ⟨i,k,r,R,b,B,R',r',_,nn,_,_,_⟩ := at_node x xQ sx
    exact ⟨r',rank_of_node nn⟩
  have sum_rank {x i b r r' : M.Domain} (xQ : M.mem x Q) (sx : M.MemberSubset s x)
      (fs : M.IsSetFunctionFromTo pairs x i D) (ib : Entry_d M i b h)
      (old : PacketRank_d pairs w A U K D T x r)
      (new : PacketRank_d pairs w A U K D Q x r') :
      LocalSplit_d pairs r' r b := by
    obtain_dep ⟨j,k,r₀,R,b₀,B,R',r₁,n₀,n₁,_,_,split⟩ := at_node x xQ sx
    have e₀ := packet_rank_unique Z hw kf old (rank_of_node n₀)
    have e₁ := packet_rank_unique Z hw kf new (rank_of_node n₁)
    have e : i=j := Z.1.eq_of_same_members i j (fun p => (fs.2.1 p).trans (n₀.2.1.2.1 p).symm)
    subst j
    have eb := hf.1.2 i b b₀ ib n₀.2.2.2.2.2.2.1
    exact e₀.symm ▸ e₁.symm ▸ eb.symm ▸ split
  have budget : PacketBranchBudget_d pairs w A U K D Q s := by
    intro g bg
    have oldg : PacketBranch_d pairs w D T g := ⟨bg.1,fun i hi => by
      obtain_dep ⟨x,xQ,xr⟩ := bg.2 i hi
      exact ⟨x,sub x xQ,xr⟩⟩
    obtain_dep ⟨o,empty,ow⟩ := hw.1.1
    obtain_dep ⟨f₀,rs₀⟩ := native_rank_sequence_exists Z hw oldg ow tree.2.2.2.1
    have b₀ := native_rank_sequence_budget Z hw kf oldg empty tree rs₀
    obtain_dep ⟨f₁,rs₁⟩ := native_rank_sequence_exists Z hw bg ow ranks
    have b₁ : DyadicBudget_d pairs w f₁ := by
      apply Formalizations.MeetingMADNegativeGlobal.dyadic_budget_of_arbitrary_rank_split Z hw b₀ hb rs₁.1
      intro i r b r' ir ib ir'
      have iw := rs₀.1.input_mem_of_pairMember ir
      obtain_dep ⟨x,xQ,xr⟩ := bg.2 i iw
      have read₀ := native_rank_sequence_read Z hw oldg rs₀ xr ir
      have read₁ := native_rank_sequence_read Z hw bg rs₁ xr ir'
      rcases read₀ with ⟨sx,pr⟩ | ⟨nsx,eq⟩ <;> rcases read₁ with ⟨sx',pr'⟩ | ⟨nsx',eq'⟩
      · have fx : M.IsSetFunctionFromTo pairs x i D := by
          refine ⟨⟨xr.1,fun j a b ja jb => bg.1.1.2 j a b ((xr.2 j a).mp ja).2 ((xr.2 j b).mp jb).2⟩,?_,?_⟩
          · intro j
            constructor
            · intro ji
              obtain_dep ⟨y,_,jy⟩ := bg.1.2.2 j ((hw.isOrdinal kp).transitive i iw j ji)
              exact ⟨y,(xr.2 j y).mpr ⟨ji,jy⟩⟩
            · rintro ⟨y,jy⟩
              exact ((xr.2 j y).mp jy).1
          · intro j ji
            obtain_dep ⟨y,yD,jy⟩ := bg.1.2.2 j ((hw.isOrdinal kp).transitive i iw j ji)
            exact ⟨y,yD,(xr.2 j y).mpr ⟨ji,jy⟩⟩
        exact sum_rank xQ sx fx ib pr pr'
      · exact (nsx' sx).elim
      · exact (nsx sx').elim
      · subst r
        subst r'
        exact localSplit_left Z (CantorMass.inc Z (fun _ h => h))
    refine ⟨f₁,b₁,?_⟩
    intro i iw x xQ xr sx r' ir'
    rcases native_rank_sequence_read Z hw bg rs₁ xr ir' with yes | no
    · exact yes.2
    · exact (no.1 sx).elim
  have newTree : BudgetTree_d pairs w A U K D S Q s := ⟨qt,sq,
    fun x xQ => tree.2.2.1 x (sub x xQ),ranks,budget⟩
  refine ⟨Q,a,newTree,sub,aA,?_⟩
  intro x xQ sx i k r R b B node p pR Mnu mb
  obtain_dep ⟨j,k₀,r₀,R₀,b₀,B₀,R₁,r₁,_,n₁,qgood,rr₁,_⟩ := at_node x xQ sx
  obtain ⟨ei,ek,er,eR,eb,eB⟩ := native_menu_node_unique Z hw kf hf gf node n₁
  subst j
  subst k₀
  subst r₁
  subst R₁
  subst b₀
  subst B₀
  by_cases sm : LocalSplit_d pairs Mnu r₀ b
  · exact .inl (local_split_mono_rank Z rr₁ sm)
  · exact .inr (qgood.2.2.2 p pR Mnu mb sm)

#print axioms native_tree_poison
end Formalizations.MeetingMADNegativeInner
