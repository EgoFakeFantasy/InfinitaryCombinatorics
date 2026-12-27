import Formalizations.MeetingMADNegativeInner.NativeActorRowBound
import Formalizations.MeetingMADNegativeInner.NativeRowPrune
import Formalizations.MeetingMADNegativeInner.NativePacketRankGeneric

/-! Native clipping on every live row of a condition. There is no
change to its minimum ranks or branch budget. -/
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
set_predicate ActorRowClip_d / actorRowClip_m (w A U K D T a x V) in M using I :=
  ⟪∃ n ∈ w, Formula.satisfies_isFunctionFromTo_iff(x,n,D) ∧
    ∃ k, entry_sat_l(n,k,K) ∧ ∃ r R,
      packetSuccRow_sat_l(w,D,T,x,R) ∧ packetRow_sat_l(w,k,R) ∧
      minRich_sat_l(w,A,U,k,r,R) ∧ minRich_sat_l(w,A,U,k,r,V) ∧
        (∀ Q, Q ∈ V ↔ Q ∈ R ∧ actorOverlapBound_sat_l(Q,a,r))⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate ActorTreeBound_d / actorTreeBound_m (w A U K D T s a) in M using I :=
  ⟪∀ x ∈ T, s ⊆ x → ∀ r, packetRank_sat_l(w,A,U,K,D,T,x,r) →
    ∀ y ∈ T, ∀ Q, fseq_end_sat_l(w,y,x,Q) → actorOverlapBound_sat_l(Q,a,r)⟫

variable {w A U K D S T s a C R top : M.Domain}

theoremₛ actor_clip_tree (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    (fnK : M.IsSetFunctionFromTo pairs K w w)
    (sel : NativeSelective pairs w A U) (ha : M.mem a A)
    (tree : BudgetTree_d pairs w A U K D S T s) :
    ∃ Q, BudgetTree_d pairs w A U K D S Q s ∧ M.MemberSubset Q T ∧
      ActorTreeBound_d pairs w A U K D Q s a := by
  obtainₛ X,xLaw := ⟪x ∈ T | s ⊆ x⟫
  obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet zf D
  let ρ := (((((((Definable.nilEnv w).push w).push A).push U).push K).push D).push T).push a
  let φ : BinarySchema 7 := {
    code := closedₛ actorRowClip_m (.bound 8) (.bound 7) (.bound 6) (.bound 5)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel x V : φ.denote ρ x V ↔ ActorRowClip_d pairs w A U K D T a x V :=
    readₛ actorRowClip_sat_l pairs Z.1 ((ρ.push x).push V)
      (.bound 8) (.bound 7) (.bound 6) (.bound 5)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,choice⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := X) (Y := P) (by
    intro x hx
    obtain_dep ⟨xt,sx⟩ := (xLaw x).mp hx
    obtain_dep ⟨r,n,hn,fx,k,nk,R,row,card,min⟩ := tree.2.2.2.1 x xt sx
    obtain_dep ⟨V,vc,minV⟩ := actor_overlap_subrow Z hw sel ha min
    exact ⟨V,(pow V).mpr (fun Q hQ => ((row Q).mp ((vc Q).mp hQ).1).1),
      (rel x V).mpr ⟨n,hn,fx,k,nk,r,R,row,card,min,minV,vc⟩⟩)
  have chosen x (xt : M.mem x T) (sx : M.MemberSubset s x) :
      ∃ V, Entry_d M x V F ∧ M.MemberSubset V D ∧
        ∀ Q, M.mem Q V → ∃ y, M.mem y T ∧ Fseq_end_d pairs w y x Q := by
    obtain_dep ⟨V,hV,xV⟩ := fn.2.2 x ((xLaw x).mpr ⟨xt,sx⟩)
    obtain_dep ⟨n,hn,fx,k,nk,r,R,row,card,min,minV,vc⟩ := (rel x V).mp (choice x V xV)
    exact ⟨V,(show Entry_d M x V F from xV),(pow V).mp hV,
      fun Q hQ => ((row Q).mp ((vc Q).mp hQ).1).2⟩
  have same x V (_xt : M.mem x T) (_sx : M.MemberSubset s x) (xV : Entry_d M x V F)
      i k r R (hi : M.mem i w) (fx : M.IsSetFunctionFromTo pairs x i D)
      (ik : Entry_d M i k K) (row : PacketSuccRow_d pairs w D T x R)
      (card : PacketRow_d pairs w k R) (min : MinRich_d pairs w A U k r R) :
      PacketRow_d pairs w k V ∧ MinRich_d pairs w A U k r V := by
    obtain_dep ⟨n,hn,fx',k',nk,r',R',row',card',min',minV,vc⟩ := (rel x V).mp (choice x V xV)
    have eq := Z.1.eq_of_same_members i n (fun z => (fx.2.1 z).trans (fx'.2.1 z).symm)
    subst n
    have eq := fnK.1.2 i k k' ik nk
    subst k'
    have eq := packet_succ_row_unique Z row row'
    subst R'
    have eq := minRich_unique Z hw min min'
    subst r'
    exact ⟨⟨card.1,fun Q hQ => card.2 Q ((vc Q).mp hQ).1⟩,minV⟩
  obtain_dep ⟨Q,qt,sub,rows⟩ := native_prune_rows_same Z hw space tree ⟨X,fn⟩ chosen same
  refine ⟨Q,qt,sub,?_⟩
  intro x xQ sx r rank y yQ p ep
  obtain_dep ⟨V,xV,row⟩ := rows x xQ sx
  obtain_dep ⟨n,hn,fx,k,nk,r',R,row',card,min,minV,vc⟩ := (rel x V).mp (choice x V xV)
  obtain_dep ⟨i,hi,fy,k',ik,W,wLaw,cW,mW⟩ := rank
  have eq := Z.1.eq_of_same_members n i (fun z => (fx.2.1 z).trans (fy.2.1 z).symm)
  subst i
  have eq := fnK.1.2 n k k' nk ik
  subst k'
  have eq := packet_succ_row_unique Z row wLaw
  subst W
  have eq := minRich_unique Z hw mW minV
  subst r'
  have pd : M.mem p D := by
    obtain_dep ⟨i,hi,fy'⟩ := (space y).mp (qt.1.1 y yQ)
    exact fy'.output_mem_of_pairMember ((Fseq_end_d.entries_l pairs Z.1 ep fx.2.1 n p).mpr (.inr ⟨rfl,rfl⟩))
  exact ((vc p).mp ((row p).mpr ⟨pd,y,yQ,ep⟩)).2

#print axioms actor_clip_tree
end Formalizations.MeetingMADNegativeInner
