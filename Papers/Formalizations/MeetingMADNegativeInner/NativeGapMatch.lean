import Formalizations.MeetingMADNegativeInner.NativeOrderedMatch
import YesMetaZFC.SetTheory.Card.FiniteOrdinal

/-! Each gap of a finite ordered packet has an actual independently
chosen match of all of its required masked positions. A sentinel at d
handles the last gap, including when the mask is the whole domain. -/
namespace Formalizations.MeetingMADNegativeInner

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable (M : Structure.{u}) in
set_predicate GapSlot_d / gapSlot_m (Mask R v i) in M :=
  ⟪i ∈ Mask ∧ i ∈ v ∧ ∀ r ∈ R, i ∈ r → ¬ r ∈ v⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate GapMatch_d / gapMatch_m (Mask R C lo E v g) in M using I :=
  ⟪∃ L T, (∀ i, i ∈ L ↔ gapSlot_sat_l(Mask,R,v,i)) ∧ increasingMatch_sat_l(L,T,g) ∧
    ∀ i x, entry_sat_l(i,x,g) → x ∈ C ∧ lo ∈ x ∧
      ∀ r y, entry_sat_l(r,y,E) → (r ∈ i → y ∈ x) ∧ (i ∈ r → x ∈ y)⟫

variable {w d Mask R P C lo E : M.Domain}

include Z in
theorem gap_slot_exists_unique (hw : M.IsOmega w) (dw : M.mem d w)
    (md : M.MemberSubset Mask d) (rd : M.MemberSubset R d) {i : M.Domain}
    (im : M.mem i Mask) : ∃ v, (M.mem v R ∨ v = d) ∧ GapSlot_d M Mask R v i ∧
      ∀ v', (M.mem v' R ∨ v' = d) → GapSlot_d M Mask R v' i → v' = v := by
  let od := hw.members_areOrdinals kp d dw
  obtainₛ B,hB := ⟪r ∈ R | i ∈ r⟫
  classical
  have existsV : ∃ v, (M.mem v R ∨ v = d) ∧ GapSlot_d M Mask R v i := by
    by_cases ne : ∃ r, M.mem r B
    · obtain ⟨v,vB,least⟩ := od.wellOrder.least B (fun r hr => rd r ((hB r).mp hr).1) ne
      have ⟨vr,iv⟩ := (hB v).mp vB
      refine ⟨v,.inl vr,im,iv,fun r rr ir rv => ?_⟩
      rcases least r ((hB r).mpr ⟨rr,ir⟩) with eq | h
      · exact KP.mem_irrefl_d kp v ((Z.1.eq_of_same_members v r eq).symm ▸ rv)
      · exact KP.mem_irrefl_d kp v ((od.mem (rd v vr)).transitive r rv v h)
    · exact ⟨d,.inr rfl,im,md i im,fun r rr ir _ => ne ⟨r,(hB r).mpr ⟨rr,ir⟩⟩⟩
  obtain ⟨v,vR,hv⟩ := existsV
  have vw : M.mem v w := vR.elim (fun vr => (hw.isOrdinal kp).transitive d dw v (rd v vr)) (fun e => e.symm ▸ dw)
  refine ⟨v,vR,hv,fun v' vR' hv' => ?_⟩
  have vw' : M.mem v' w := vR'.elim (fun vr => (hw.isOrdinal kp).transitive d dw v' (rd v' vr)) (fun e => e.symm ▸ dw)
  rcases (hw.isOrdinal kp).compare_eq_l Z.1 vw' vw with e | lt | gt
  · exact e
  · have vr' : M.mem v' R := by
      rcases vR' with h | e
      · exact h
      · subst v'
        rcases vR with h | e
        · exact (KP.mem_irrefl_d kp d (od.transitive v (rd v h) d lt)).elim
        · exact (KP.mem_irrefl_d kp v (e.symm ▸ lt)).elim
    exact (hv.2.2 v' vr' hv'.2.1 lt).elim
  · have vr : M.mem v R := by
      rcases vR with h | e
      · exact h
      · subst v
        rcases vR' with h | e
        · exact (KP.mem_irrefl_d kp d (od.transitive v' (rd v' h) d gt)).elim
        · exact (KP.mem_irrefl_d kp v' (e.symm ▸ gt)).elim
    exact (hv'.2.2 v vr hv.2.1 gt).elim

include Z in
/-- Different gaps of ordered masked positions are separated by an
actual unmasked pivot, namely the upper boundary of the earlier gap. -/
theorem gap_slot_order (hw : M.IsOmega w) (dw : M.mem d w)
    (rd : M.MemberSubset R d) (disj : ∀ i, M.mem i Mask → ¬ M.mem i R)
    {i j v v' : M.Domain} (ij : M.mem i j) (vR : M.mem v R ∨ v = d)
    (vR' : M.mem v' R ∨ v' = d) (hi : GapSlot_d M Mask R v i) (hj : GapSlot_d M Mask R v' j) :
    v = v' ∨ (M.mem v R ∧ M.mem i v ∧ M.mem v j) := by
  let ow := hw.isOrdinal kp
  let od := ow.mem dw
  have vw : M.mem v w := vR.elim (fun h => ow.transitive d dw v (rd v h)) (fun e => e.symm ▸ dw)
  have vw' : M.mem v' w := vR'.elim (fun h => ow.transitive d dw v' (rd v' h)) (fun e => e.symm ▸ dw)
  rcases ow.compare_eq_l Z.1 vw vw' with e | lt | gt
  · exact .inl e
  · have vr : M.mem v R := by
      rcases vR with h | e
      · exact h
      · subst v
        rcases vR' with h | e
        · exact (KP.mem_irrefl_d kp d (od.transitive v' (rd v' h) d lt)).elim
        · exact (KP.mem_irrefl_d kp v' (e.symm ▸ lt)).elim
    have jw := ow.transitive v' vw' j hj.2.1
    have vj : M.mem v j := by
      rcases ow.compare_eq_l Z.1 vw jw with e | h | h
      · exact (disj j hj.1 (e ▸ vr)).elim
      · exact h
      · exact (hj.2.2 v vr h lt).elim
    exact .inr ⟨vr,hi.2.1,vj⟩
  · have vr' : M.mem v' R := by
      rcases vR' with h | e
      · exact h
      · subst v'
        rcases vR with h | e
        · exact (KP.mem_irrefl_d kp d (od.transitive v (rd v h) d gt)).elim
        · exact (KP.mem_irrefl_d kp v (e.symm ▸ gt)).elim
    have iv' := (ow.mem vw').transitive j hj.2.1 i ij
    exact (hi.2.2 v' vr' iv' gt).elim

/-- Choose one actual increasing match for the masked slots whose next
unmasked position is v (or whose next boundary is the terminal sentinel).
The chosen map is separated from ALL unmasked positions, not just its
adjacent two. -/
theorem native_gap_match_exists (hw : M.IsOmega w) (dw : M.mem d w) (low : M.mem lo w)
    (md : M.MemberSubset Mask d) (rd : M.MemberSubset R d) (Pw : M.MemberSubset P w)
    {m v : M.Domain} (hm : M.mem m w) (size : M.Equinumerous pairs m Mask)
    (Ebody : IncreasingMatch_d pairs R P E) (after : ∀ x, M.mem x P → M.mem lo x)
    (inf : InfiniteReal_d M w C)
    (first : ∀ y, M.mem y P → GapRoom_d pairs C m lo y)
    (between : ∀ x y, M.mem x P → M.mem y P → M.mem x y → GapRoom_d pairs C m x y)
    (vR : M.mem v R ∨ v = d) : ∃ g, GapMatch_d pairs Mask R C lo E v g := by
  classical
  let ow := hw.isOrdinal kp
  have od := ow.mem dw
  obtainₛ L,hL := ⟪i ∈ Mask | i ∈ v ∧ ∀ r ∈ R, i ∈ r → ¬ r ∈ v⟫
  have Lm : M.MemberSubset L Mask := fun i il => ((hL i).mp il).1
  have Lw : M.MemberSubset L w := fun i il => ow.transitive d dw i (md i (Lm i il))
  obtain ⟨I,hI⟩ := size.symm zf pairs
  obtain ⟨J,hJ⟩ := ZF.exists_inclusionInjection zf pairs Lm
  have bound := ZF.exists_compositionInjection zf pairs hJ hI.1
  obtainₛ S,hS := ⟪r ∈ R | r ∈ v⟫
  have finS : Finite_d pairs w S := ⟨d,dw,ZF.exists_inclusionInjection zf pairs (fun r hr => rd r ((hS r).mp hr).1)⟩
  have lowerChoice : ∃ a, M.mem a w ∧ (lo = a ∨ M.mem lo a) ∧
      ((a = lo ∧ ∀ r, M.mem r R → ¬ M.mem r v) ∨
      ∃ r, M.mem r R ∧ M.mem r v ∧ Entry_d M r a E ∧
        ∀ r', M.mem r' R → M.mem r' v → r' = r ∨ M.mem r' r) := by
    by_cases ne : ∃ r, M.mem r S
    · obtain ⟨r,rs,max⟩ := ZF.finite_max_l pairs zf hw od finS (fun r hr => rd r ((hS r).mp hr).1) ne
      obtain ⟨rr,rv⟩ := (hS r).mp rs
      obtain ⟨a,aP,ra⟩ := Ebody.1.1.1.2.2 r rr
      exact ⟨a,Pw a aP,.inr (after a aP),.inr ⟨r,rr,rv,ra,fun r' rR' rV' =>
        (max r' ((hS r').mpr ⟨rR',rV'⟩)).symm⟩⟩
    · exact ⟨lo,low,.inl rfl,.inl ⟨rfl,fun r rr rv => ne ⟨r,(hS r).mpr ⟨rr,rv⟩⟩⟩⟩
  obtain ⟨a,aw,loa,lowerSpec⟩ := lowerChoice
  have upperChoice : ∃ b, M.mem b w ∧ GapRoom_d pairs C m a b ∧ (v = d ∨ Entry_d M v b E) := by
    rcases vR with vr | vd
    · obtain ⟨b,bP,vb⟩ := Ebody.1.1.1.2.2 v vr
      refine ⟨b,Pw b bP,?_,.inr vb⟩
      rcases lowerSpec with ⟨e,_⟩ | ⟨r,rr,rv,ra,_⟩
      · exact e.symm ▸ first b bP
      · exact between a b (Ebody.1.1.1.output_mem_of_pairMember ra) bP (Ebody.2 r v a b rv ra vb)
    · obtain ⟨b,bw,h⟩ := gap_room_exists Z hw inf hm aw
      exact ⟨b,bw,h,.inl vd⟩
  obtain ⟨b,bw,room,upperSpec⟩ := upperChoice
  obtain ⟨T,Tsize,Troom⟩ := room
  have Tw : M.MemberSubset T w := fun x hx => inf.1 x (Troom x hx).1
  obtain ⟨Q,g,QT,body⟩ := finite_ordered_packet_match Z hw Lw Tw hm Tsize bound
  refine ⟨g,L,Q,hL,body,fun i x ix => ?_⟩
  have il := body.1.1.1.input_mem_of_pairMember ix
  have ⟨im,iv,no⟩ := (hL i).mp il
  have xT := QT x (body.1.1.1.output_mem_of_pairMember ix)
  have ⟨xc,ax,xb⟩ := Troom x xT
  have xw := inf.1 x xc
  refine ⟨xc,loa.elim (fun e => e.symm ▸ ax) (fun h => (ow.mem xw).transitive a ax lo h),?_⟩
  intro r y ry
  have rr := Ebody.1.1.1.input_mem_of_pairMember ry
  have rw := ow.transitive d dw r (rd r rr)
  have yw := Pw y (Ebody.1.1.1.output_mem_of_pairMember ry)
  refine ⟨fun ri => ?_,fun ir => ?_⟩
  · have vw : M.mem v w := vR.elim (fun vr => ow.transitive d dw v (rd v vr)) (fun e => e.symm ▸ dw)
    have rv := (ow.mem vw).transitive i iv r ri
    rcases lowerSpec with ⟨_,none⟩ | ⟨r',rr',rv',ra,max⟩
    · exact (none r rr rv).elim
    · rcases max r rr rv with e | lt
      · have eq := Ebody.1.1.1.1.2 r y a ry (e.symm ▸ ra)
        exact eq.symm ▸ ax
      · exact (ow.mem xw).transitive a ax y (Ebody.2 r r' y a lt ry ra)
  · have vw : M.mem v w := vR.elim (fun vr => ow.transitive d dw v (rd v vr)) (fun e => e.symm ▸ dw)
    have vr : v = r ∨ M.mem v r := by
      rcases ow.compare_eq_l Z.1 vw rw with e | lt | gt
      · exact .inl e
      · exact .inr lt
      · exact (no r rr ir gt).elim
    rcases upperSpec with vd | vb
    · subst v
      exact (vr.elim (fun e => KP.mem_irrefl_d kp d (e.symm ▸ rd r rr))
        (fun dr => KP.mem_irrefl_d kp d (od.transitive r (rd r rr) d dr))).elim
    · rcases vr with e | lt
      · have eq := Ebody.1.1.1.1.2 r b y (e ▸ vb) ry
        exact eq ▸ xb
      · exact (ow.mem yw).transitive b (Ebody.2 v r b y lt vb ry) x xb

end Formalizations.MeetingMADNegativeInner
