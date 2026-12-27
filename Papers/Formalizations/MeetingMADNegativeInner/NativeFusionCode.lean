import Formalizations.MeetingMADNegativeInner.NativeLevelDense
import Formalizations.MeetingMADNegativeInner.NativeDyadicTail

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

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PacketFusionRows_d / packetFusionRows_m (w A U K D S s H) in M using I :=
  ⟪(∃ P, Formula.satisfies_isFunctionFromTo_iff(H,w,P)) ∧
    (∀ i T, entry_sat_l(i,T,H) → budgetTree_sat_l(w,A,U,K,D,S,T,s)) ∧
    (∀ i j T Q, Formula.satisfies_isSuccessor_iff(j,i) → entry_sat_l(i,T,H) →
      entry_sat_l(j,Q,H) → Q ⊆ T ∧
      ∀ x ∈ Q, s ⊆ x → ∀ l ∈ i, Formula.satisfies_isFunctionFromTo_iff(x,l,D) →
        ∀ a y, fseq_end_sat_l(w,y,x,a) → (y ∈ Q ↔ y ∈ T))⟫

variable (M : Structure.{u}) in
set_predicate PacketFusionIntersection_d / packetFusionIntersection_m (w S H Q) in M :=
  ⟪∀ x, x ∈ Q ↔ x ∈ S ∧ ∀ i ∈ w, ∀ T, entry_sat_l(i,T,H) → x ∈ T⟫

variable (M : Structure.{u}) in
set_predicate PacketFusionChainAt_d / packetFusionChainAt_m (w H j) in M :=
  ⟪∀ T, entry_sat_l(j,T,H) → ∀ i ∈ j, ∀ Q, entry_sat_l(i,Q,H) → T ⊆ Q⟫

variable (M : Structure.{u}) in
set_predicate PacketFusionStableAt_d / packetFusionStableAt_m (H j T y v) in M :=
  ⟪∀ L, entry_sat_l(v,L,H) → j ⊆ v → (y ∈ L ↔ y ∈ T)⟫

variable {w A U K D S s H : M.Domain}

theoremₛ native_fusion_chain
    (hw : M.IsOmega w)
    (run : PacketFusionRows_d pairs w A U K D S s H) :
    ∀ i j T Q, M.mem i j → Entry_d M i Q H → Entry_d M j T H → M.MemberSubset T Q := by
  obtain_dep ⟨P,fn⟩ := run.1
  have chain : ∀ j, M.mem j w → PacketFusionChainAt_d M w H j := by
    apply hw.induction (PacketFusionChainAt_d M w H)
    · obtainₛ C,law := ⟪j ∈ w | packetFusionChainAt_sat_l(w,H,j)⟫
      exact ⟨C,law⟩
    · intro o empty T ot i io
      exact (empty i io).elim
    intro j hj ih l jl T lt i il Q iq
    obtain_dep ⟨P',_,jp⟩ := fn.2.2 j hj
    have sub := (run.2.2 j l P' T jl jp lt).1
    rcases (jl i).mp il with ij | e
    · exact fun x hx => ih P' jp i ij Q iq x (sub x hx)
    have ei := Z.1.eq_of_same_members i j e
    subst i
    exact fun x hx => (fn.1.2 j P' Q jp iq) ▸ sub x hx
  intro i j T Q ij iq jt
  exact chain j (fn.input_mem_of_pairMember jt) T jt i ij Q iq

theoremₛ native_fusion_intersection
    (hw : M.IsOmega w)
    (run : PacketFusionRows_d pairs w A U K D S s H) :
    ∃ Q, PacketFusionIntersection_d M w S H Q ∧
      Tree_d (M := M) S Q ∧ M.mem s Q ∧
      (∀ i T, Entry_d M i T H → M.MemberSubset Q T) ∧
      (∀ x, M.mem x Q → PacketValidWord_d pairs w K D x ∧
        (M.MemberSubset x s ∨ M.MemberSubset s x)) := by
  obtainₛ Q,law := ⟪x ∈ S | ∀ i ∈ w, ∀ T, entry_sat_l(i,T,H) → x ∈ T⟫
  obtain_dep ⟨P,fn⟩ := run.1
  have sub i T (it : Entry_d M i T H) : M.MemberSubset Q T :=
    fun x xq => ((law x).mp xq).2 i (fn.input_mem_of_pairMember it) T it
  have tree : Tree_d (M := M) S Q := by
    refine ⟨fun x hx => ((law x).mp hx).1,?_⟩
    intro x hx v vs vx
    exact (law v).mpr ⟨vs,fun i hi T it => (run.2.1 i T it).1.2 x (sub i T it x hx) v vs vx⟩
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtain_dep ⟨T,_,ot⟩ := fn.2.2 o ho
  have tb := run.2.1 o T ot
  have sq := (law s).mpr ⟨tb.1.1 s tb.2.1,fun i hi T it => (run.2.1 i T it).2.1⟩
  exact ⟨Q,law,tree,sq,sub,fun x hx => tb.2.2.1 x (sub o T ot x hx)⟩

theoremₛ native_fusion_row_stable
    (hw : M.IsOmega w)
    (run : PacketFusionRows_d pairs w A U K D S s H)
    {Q} (cut : PacketFusionIntersection_d M w S H Q)
    {x i j T} (xq : M.mem x Q) (sx : M.MemberSubset s x)
    (fx : M.IsSetFunctionFromTo pairs x i D)
    (ij : M.mem i j) (jt : Entry_d M j T H)
    {a y} (ys : M.mem y S) (end' : Fseq_end_d pairs w y x a) :
    M.mem y Q ↔ M.mem y T := by
  obtain_dep ⟨P,fn⟩ := run.1
  have stable : ∀ v, M.mem v w → PacketFusionStableAt_d M H j T y v := by
    apply hw.induction (PacketFusionStableAt_d M H j T y)
    · obtainₛ C,law := ⟪v ∈ w | packetFusionStableAt_sat_l(H,j,T,y,v)⟫
      exact ⟨C,law⟩
    · intro o empty V ov jo
      exact (empty i (jo i ij)).elim
    intro v hv ih l vl L ll jl
    obtain_dep ⟨V,_,vv⟩ := fn.2.2 v hv
    have hl := fn.input_mem_of_pairMember ll
    have hj := fn.input_mem_of_pairMember jt
    rcases (hw.isOrdinal kp).wellOrder.linear.compare j hj l hl with eq | lt | gt
    · have e := Z.1.eq_of_same_members j l eq
      subst l
      exact (fn.1.2 j L T ll jt) ▸ Iff.rfl
    · have jv : M.MemberSubset j v := by
        rcases (vl j).mp lt with jv | eq
        · exact ((hw.isOrdinal kp).mem hv).transitive.memberSubset jv
        · exact fun p hp => (eq p).mp hp
      have xL := ((cut x).mp xq).2 l hl L ll
      have il := jv i ij
      exact ((run.2.2 v l V L vl vv ll).2 x xL sx i il fx a y end').trans
        (ih V vv jv)
    exact (KP.mem_irrefl_d kp l (jl l gt)).elim
  refine ⟨fun yq => ((cut y).mp yq).2 j (fn.input_mem_of_pairMember jt) T jt,?_⟩
  intro yt
  refine (cut y).mpr ⟨ys,?_⟩
  intro v hv V vv
  have hj := fn.input_mem_of_pairMember jt
  rcases (hw.isOrdinal kp).wellOrder.linear.compare v hv j hj with eq | lt | gt
  · exact (stable v hv V vv (fun p hp => (eq p).mpr hp)).mpr yt
  · exact native_fusion_chain Z hw run v j T V lt vv jt y yt
  · exact (stable v hv V vv (((hw.isOrdinal kp).mem hv).transitive.memberSubset gt)).mpr yt

#print axioms native_fusion_chain
#print axioms native_fusion_intersection
#print axioms native_fusion_row_stable
end Formalizations.MeetingMADNegativeInner


