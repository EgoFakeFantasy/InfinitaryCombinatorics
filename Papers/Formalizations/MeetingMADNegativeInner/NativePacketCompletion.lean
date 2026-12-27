import Formalizations.MeetingMADNegativeInner.NativeGapMatch

/-! Complete an arbitrary finite ordered packet at a prescribed mask.
The independent gap matches are selected in one actual internal book;
their union with the unmasked ordered match is a single actual graph.
No external finite enumeration or nonstandard-length recursion. -/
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
set_predicate PacketCompletionEntry_d / packetCompletionEntry_m (E J i x) in M :=
  ⟪entry_sat_l(i,x,E) ∨ ∃ v g, entry_sat_l(v,g,J) ∧ entry_sat_l(i,x,g)⟫

variable {w d Mask R P C lo E : M.Domain}

theorem native_packet_completion_of_ordered_match (hw : M.IsOmega w) (dw : M.mem d w)
    (low : M.mem lo w) (md : M.MemberSubset Mask d) (rd : M.MemberSubset R d)
    (split : ∀ i, M.mem i d → (M.mem i R ↔ ¬ M.mem i Mask))
    (Pw : M.MemberSubset P w) {m : M.Domain} (hm : M.mem m w)
    (size : M.Equinumerous pairs m Mask) (Ebody : IncreasingMatch_d pairs R P E)
    (after : ∀ x, M.mem x P → M.mem lo x) (inf : InfiniteReal_d M w C)
    (first : ∀ y, M.mem y P → GapRoom_d pairs C m lo y)
    (between : ∀ x y, M.mem x P → M.mem y P → M.mem x y → GapRoom_d pairs C m x y) :
    ∃ T F, IncreasingMatch_d pairs d T F ∧ M.MemberSubset P T ∧
      (∀ x, M.mem x T → (M.mem x P ∨ M.mem x C) ∧ M.mem lo x) ∧
      (∀ i x, Entry_d M i x F →
        (M.mem i Mask → M.mem x C ∧ M.mem lo x) ∧ (¬ M.mem i Mask → M.mem x P)) ∧
      (∀ i x, M.mem i R → (Entry_d M i x F ↔ Entry_d M i x E)) := by
  classical
  let ow := hw.isOrdinal kp
  have disj i (im : M.mem i Mask) : ¬ M.mem i R := fun ir => ((split i (md i im)).mp ir) im
  obtain_dep ⟨S,hS⟩ := KP.exists_insert kp R d
  obtain_dep ⟨D,prod⟩ := ZF.exists_cartesianProduct zf pairs d w
  obtain_dep ⟨Q,powQ⟩ := ZF.exists_powerSet zf D
  let ρ := (((((Definable.nilEnv Mask).push Mask).push R).push C).push lo).push E
  let φ : BinarySchema 5 := {code := closedₛ gapMatch_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have read v g : φ.denote ρ v g ↔ GapMatch_d pairs Mask R C lo E v g :=
    readₛ gapMatch_sat_l pairs Z.1 ((ρ.push v).push g) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨J,bookfn,book⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X:=S) (Y:=Q) (by
    intro v vs
    obtain ⟨g,L,T,hL,body,fit⟩ := native_gap_match_exists Z hw dw low md rd Pw hm size Ebody after inf first between ((hS v).mp vs)
    have gd : M.MemberSubset g D := by
      intro p pg
      obtain ⟨i,x,px⟩ := body.1.1.1.1.1 p pg
      have ix : Entry_d M i x g := ⟨p,px,pg⟩
      exact (prod p).mpr ⟨i,md i ((hL i).mp (body.1.1.1.input_mem_of_pairMember ix)).1,
        x,inf.1 x (fit i x ix).1,px⟩
    exact ⟨g,(powQ g).mpr gd,(read v g).mpr ⟨L,T,hL,body,fit⟩⟩)
  have gapData {v g} (vg : Entry_d M v g J) := (read v g).mp (book v g vg)
  have gapRole {v g i x} (vg : Entry_d M v g J) (ix : Entry_d M i x g) :
      (M.mem v R ∨ v = d) ∧ GapSlot_d M Mask R v i ∧ M.mem x C ∧ M.mem lo x ∧
        ∀ r y, Entry_d M r y E → (M.mem r i → M.mem y x) ∧ (M.mem i r → M.mem x y) := by
    obtain ⟨L,T,hL,body,fit⟩ := gapData vg
    exact ⟨(hS v).mp (bookfn.input_mem_of_pairMember vg),
      (hL i).mp (body.1.1.1.input_mem_of_pairMember ix),fit i x ix⟩
  have roles {i x} (h : PacketCompletionEntry_d M E J i x) :
      (M.mem i Mask → M.mem x C ∧ M.mem lo x) ∧ (¬ M.mem i Mask → M.mem x P) := by
    constructor
    · intro im
      rcases h with h | ⟨v,g,vg,ix⟩
      · exact (disj i im (Ebody.1.1.1.input_mem_of_pairMember h)).elim
      · have q := gapRole vg ix
        exact ⟨q.2.2.1,q.2.2.2.1⟩
    · intro ni
      rcases h with h | ⟨v,g,vg,ix⟩
      · exact Ebody.1.1.1.output_mem_of_pairMember h
      · exact (ni (gapRole vg ix).2.1.1).elim
  obtainₛ F,fn,law := ⟪i ∈ d ↦ x ∈ w | packetCompletionEntry_sat_l(E,J,i,x)⟫ using pairs
  case total =>
    intro i id
    by_cases im : M.mem i Mask
    · obtain ⟨v,vr,hv,_⟩ := gap_slot_exists_unique Z hw dw md rd im
      obtain_dep ⟨g,_,vg⟩ := bookfn.2.2 v ((hS v).mpr vr)
      obtain ⟨L,T,hL,body,_⟩ := gapData vg
      obtain ⟨x,_,ix⟩ := body.1.1.1.2.2 i ((hL i).mpr hv)
      exact ⟨x,.inr ⟨v,g,vg,ix⟩⟩
    · obtain ⟨x,_,ix⟩ := Ebody.1.1.1.2.2 i ((split i id).mpr im)
      exact ⟨x,.inl ix⟩
  case unique =>
    intro i id x y ix iy
    rcases ix with ix | ⟨v,g,vg,ix⟩ <;> rcases iy with iy | ⟨v',g',vg',iy⟩
    · exact Ebody.1.1.1.1.2 i x y ix iy
    · exact (disj i (gapRole vg' iy).2.1.1 (Ebody.1.1.1.input_mem_of_pairMember ix)).elim
    · exact (disj i (gapRole vg ix).2.1.1 (Ebody.1.1.1.input_mem_of_pairMember iy)).elim
    · have gx := gapRole vg ix
      have gy := gapRole vg' iy
      obtain ⟨v₀,_,_,uniq⟩ := gap_slot_exists_unique Z hw dw md rd gx.2.1.1
      have ev : v = v' := (uniq v gx.1 gx.2.1).trans (uniq v' gy.1 gy.2.1).symm
      subst v'
      have eg := bookfn.1.2 v g g' vg vg'
      subst g'
      obtain ⟨L,T,hL,body,fit⟩ := gapData vg
      exact body.1.1.1.1.2 i x y ix iy
  case bound =>
    intro i x id ix
    rcases ix with ix | ⟨v,g,vg,ix⟩
    · exact Pw x (Ebody.1.1.1.output_mem_of_pairMember ix)
    · exact inf.1 x (gapRole vg ix).2.2.1
  have inc : ∀ i j x y, M.mem i j → Entry_d M i x F → Entry_d M j y F → M.mem x y := by
    intro i j x y ij ix jy
    rcases ((law i x).mp ix).2 with ie | ⟨v,g,vg,ig⟩ <;>
      rcases ((law j y).mp jy).2 with je | ⟨v',g',vg',jg⟩
    · exact Ebody.2 i j x y ij ie je
    · exact ((gapRole vg' jg).2.2.2.2 i x ie).1 ij
    · exact ((gapRole vg ig).2.2.2.2 j y je).2 ij
    · have gx := gapRole vg ig
      have gy := gapRole vg' jg
      rcases gap_slot_order Z hw dw rd disj ij gx.1 gy.1 gx.2.1 gy.2.1 with eq | ⟨vr,iv,vj⟩
      · subst v'
        have eq := bookfn.1.2 v g g' vg vg'
        subst g'
        obtain ⟨L,T,hL,body,fit⟩ := gapData vg
        exact body.2 i j x y ij ig jg
      · obtain ⟨z,zP,vz⟩ := Ebody.1.1.1.2.2 v vr
        have xz := (gx.2.2.2.2 v z vz).2 iv
        have zy := (gy.2.2.2.2 v z vz).1 vj
        exact (ow.mem (fn.output_mem_of_pairMember jy)).transitive z zy x xz
  have injective : M.IsSetInjective pairs F := by
    intro i j x ix jx
    rcases (ow.mem dw).compare_eq_l Z.1 (fn.input_mem_of_pairMember ix) (fn.input_mem_of_pairMember jx) with e | lt | gt
    · exact e
    · exact (KP.mem_irrefl_d kp x (inc i j x x lt ix jx)).elim
    · exact (KP.mem_irrefl_d kp x (inc j i x x gt jx ix)).elim
  obtainₛ T,hT := ⟪x ∈ w | ∃ i ∈ d, entry_sat_l(i,x,F)⟫
  have bij : M.IsSetBijectionFromTo pairs F d T := by
    refine ⟨⟨⟨fn.1,fn.2.1,fun i id => ?_⟩,injective⟩,?_⟩
    · obtain ⟨x,xw,ix⟩ := fn.2.2 i id
      exact ⟨x,(hT x).mpr ⟨xw,i,id,ix⟩,ix⟩
    · intro x xt
      exact ((hT x).mp xt).2
  refine ⟨T,F,⟨bij,inc⟩,?_,?_,fun i x ix => roles ((law i x).mp ix).2,?_⟩
  · intro x xp
    obtain ⟨i,ir,ix⟩ := Ebody.1.2 x xp
    exact (hT x).mpr ⟨Pw x xp,i,rd i ir,(law i x).mpr ⟨rd i ir,.inl ix⟩⟩
  · intro x xt
    obtain ⟨_,i,id,ix⟩ := (hT x).mp xt
    by_cases im : M.mem i Mask
    · have h := (roles ((law i x).mp ix).2).1 im
      exact ⟨.inr h.1,h.2⟩
    · have xp := (roles ((law i x).mp ix).2).2 im
      exact ⟨.inl xp,after x xp⟩
  · intro i x ir
    refine ⟨fun ix => ?_,fun ix => (law i x).mpr ⟨rd i ir,.inl ix⟩⟩
    rcases ((law i x).mp ix).2 with ix | ⟨v,g,vg,ix⟩
    · exact ix
    · exact (disj i (gapRole vg ix).2.1.1 ir).elim

/-- User-facing receiver: only an actual equinumerosity of unmasked
indices and the original packet is needed. The canonical ordered match
is constructed before filling all masked positions. -/
theorem native_packet_completion (hw : M.IsOmega w) (dw : M.mem d w) (low : M.mem lo w)
    (md : M.MemberSubset Mask d) (Pw : M.MemberSubset P w)
    {m : M.Domain} (hm : M.mem m w) (size : M.Equinumerous pairs m Mask)
    (eq : ∃ R, (∀ i, M.mem i R ↔ M.mem i d ∧ ¬ M.mem i Mask) ∧ M.Equinumerous pairs R P)
    (after : ∀ x, M.mem x P → M.mem lo x) (inf : InfiniteReal_d M w C)
    (first : ∀ y, M.mem y P → GapRoom_d pairs C m lo y)
    (between : ∀ x y, M.mem x P → M.mem y P → M.mem x y → GapRoom_d pairs C m x y) :
    ∃ T F, IncreasingMatch_d pairs d T F ∧ M.MemberSubset P T ∧
      (∀ x, M.mem x T → (M.mem x P ∨ M.mem x C) ∧ M.mem lo x) ∧
      ∀ i x, Entry_d M i x F →
        (M.mem i Mask → M.mem x C ∧ M.mem lo x) ∧ (¬ M.mem i Mask → M.mem x P) := by
  obtain ⟨R,hR,eq⟩ := eq
  have rd : M.MemberSubset R d := fun i ir => ((hR i).mp ir).1
  have Rw : M.MemberSubset R w := fun i ir => (hw.isOrdinal kp).transitive d dw i (rd i ir)
  obtain ⟨E,Ebody⟩ := finite_subsets_increasing_match Z hw Rw Pw
    (show Finite_d pairs w R from ⟨d,dw,ZF.exists_inclusionInjection zf pairs rd⟩) eq
  obtain ⟨T,F,hF,hP,hT,hMask,_⟩ := native_packet_completion_of_ordered_match Z hw dw low md rd
    (fun i id => ⟨fun ir => ((hR i).mp ir).2,fun ni => (hR i).mpr ⟨id,ni⟩⟩)
    Pw hm size Ebody after inf first between
  exact ⟨T,F,hF,hP,hT,hMask⟩

end Formalizations.MeetingMADNegativeInner
