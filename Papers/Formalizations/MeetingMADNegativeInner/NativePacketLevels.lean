import Formalizations.MeetingMADNegativeInner.NativePacketTop
import Formalizations.MeetingMADNegativeInner.NativePacketCone
import Formalizations.MeetingMADNegativeInner.RichColor
import MillerBranch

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

variable {w A U K D S T t : M.Domain}

/-- Every node has a strict extension through a genuine nonempty
rich successor row. The free filter assumption rules out vacuity. -/
theoremₛ packet_push (hw : M.IsOmega w)
    (free : ∀ Y, M.mem Y U → ¬Finite_d pairs w Y)
    (h : BudgetTree_d pairs w A U K D S T t)
    {s} (hs : M.mem s T) :
    ∃ u k, M.mem u T ∧ M.mem k w ∧ (∀ i x, Entry_d M i x s → M.mem i k) ∧
      ∀ i, (M.mem i k ∨ i = k) → ∃ y, Entry_d M i y u := by
  have vchoice : ∃ v, M.mem v T ∧ M.MemberSubset s v ∧ M.MemberSubset t v := by
    rcases (h.2.2.1 s hs).2 with st | ts
    · exact ⟨t,h.2.1,st,fun _ h => h⟩
    · exact ⟨s,hs,fun _ h => h,ts⟩
  obtain_dep ⟨v,hv,sv,tv⟩ := vchoice
  obtain_dep ⟨r,rank⟩ := h.2.2.2.1 v hv tv
  obtain_dep ⟨n,hn,fv,k,nk,R,row,pr,min⟩ := rank
  obtain_dep ⟨Q,hQ⟩ := richAt_nonempty Z hw free min.1
  obtain_dep ⟨qd,u,hu,l,j,last⟩ := (row Q).mp hQ
  have len := last.prefix_sequence
  refine ⟨u,j,hu,len.1,?_,?_⟩
  · rintro i x ⟨p,pair,ps⟩
    exact (len.2.2.2 i).mpr ⟨x,p,pair,sv p ps⟩
  · rintro i (ij | rfl)
    · obtain_dep ⟨y,p,pair,pv⟩ := (len.2.2.2 i).mp ij
      exact ⟨y,p,pair,Fseq_end_d.subset_l pairs
        (show Fseq_end_d pairs w u v Q from ⟨l,j,last⟩) p pv⟩
    · exact ⟨Q,last.last_value⟩

/-- Actual all-length reachability by the model's induction, not an
external iteration over standard natural-number indices. -/
theorem packet_levels (hw : M.IsOmega w)
    (free : ∀ Y, M.mem Y U → ¬Finite_d pairs w Y)
    (h : BudgetTree_d pairs w A U K D S T t) :
    ∀ i, M.mem i w → Miller.Reached_d M T i := by
  let ρ := (Definable.nilEnv T).push T
  let φ : UnarySchema 1 := { code := closedₛ Miller.reached_m (.bound 1) .newest }
  have rel i : φ.denote ρ i ↔ Miller.Reached_d M T i :=
    readₛ Miller.reached_sat_l M Z.1 (ρ.push i) (.bound 1) .newest
  apply hw.induction (Miller.Reached_d M T)
  · obtain_dep ⟨C,hC⟩ := ZF.separation_exists_d zf φ ρ w
    exact ⟨C,fun i => (hC i).trans (and_congr Iff.rfl (rel i))⟩
  · intro o empty
    obtain_dep ⟨u,k,hu,hk,_,all⟩ := packet_push Z hw free h h.2.1
    obtain_dep ⟨z,hz,zw⟩ := hw.1.1
    have eq := Z.1.eq_of_same_members o z (fun i => ⟨fun h => (empty i h).elim,fun h => (hz i h).elim⟩)
    refine ⟨u,hu,all o ?_⟩
    rcases (hw.isOrdinal kp).wellOrder.linear.compare o (eq.symm ▸ zw) k hk with e|ok|ko
    · exact Or.inr (Z.1.eq_of_same_members o k e)
    · exact Or.inl ok
    · exact (empty k ko).elim
  · rintro i hi ⟨s,hs,x,ix⟩ j succ
    obtain_dep ⟨u,k,hu,hk,dom,all⟩ := packet_push Z hw free h hs
    have ik := dom i x ix
    obtain_dep ⟨l,il,hl⟩ := hw.1.2 i hi
    have hj : M.mem j w := il.eq Z.1 succ ▸ hl
    have ord := hw.isOrdinal kp
    refine ⟨u,hu,all j ?_⟩
    rcases ord.wellOrder.linear.compare j hj k hk with e|jk|kj
    · exact Or.inr (Z.1.eq_of_same_members j k e)
    · exact Or.inl jk
    · rcases (succ k).mp kj with ki|eq
      · exact (KP.mem_irrefl_d kp k ((ord.mem hk).transitive i ik k ki)).elim
      · exact (KP.mem_irrefl_d kp i ((Z.1.eq_of_same_members k i eq) ▸ ik)).elim

variable (M : Structure.{u}) in
set_predicate PacketNodeDecision_d / packetNodeDecision_m (T i) in M :=
  ⟪∃ s ∈ T, (∃ x, entry_sat_l(i,x,s)) ∧
    ∀ v ∈ T, v ⊆ s ∨ s ⊆ v⟫

variable {C R top : M.Domain}

/-- The actual order is reverse literal inclusion, hence each finite
node can be made a common prefix without modifying future row ranks. -/
theoremₛ packet_decide_dense (hw : M.IsOmega w)
    (free : ∀ Y, M.mem Y U → ¬Finite_d pairs w Y)
    (space : Fseq_space_d pairs w D S) (pos : PacketPoset_d pairs w A U K D S C R top)
    {G : M.Domain → Prop} (gen : Generic_d M C R C G)
    {i} (hi : M.mem i w) : ∃ T, G T ∧ PacketNodeDecision_d M T i := by
  let ρ := (Definable.nilEnv i).push i
  let φ : UnarySchema 1 := { code := closedₛ packetNodeDecision_m .newest (.bound 1) }
  have read T : φ.denote ρ T ↔ PacketNodeDecision_d M T i :=
    readₛ packetNodeDecision_sat_l M Z.1 (ρ.push T) .newest (.bound 1)
  suffices h : ∃ T, G T ∧ φ.denote ρ T from by
    obtain_dep ⟨T,hT,dec⟩ := h
    exact ⟨T,hT,(read T).mp dec⟩
  apply Mathias.meet Z gen φ ρ
  intro T hT
  obtain_dep ⟨t,tree⟩ := ((pos.2.1 T).mp hT).2
  obtain_dep ⟨s,hs,x,ix⟩ := packet_levels Z hw free tree i hi
  obtain_dep ⟨Q,v,hQ,sub,sv,comp⟩ := packet_cone_at Z hw space tree hs
  have qC := (pos.2.1 Q).mpr ⟨hQ.1.1,v,hQ⟩
  have sq := hQ.1.2 v hQ.2.1 s (tree.1.1 s hs) sv
  exact ⟨Q,qC,(pos.2.2.2.1 Q T).mpr ⟨qC,hT,sub⟩,
    (read Q).mpr ⟨s,sq,⟨x,ix⟩,comp⟩⟩

end Formalizations.MeetingMADNegativeInner