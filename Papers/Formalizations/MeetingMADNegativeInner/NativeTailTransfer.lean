import Formalizations.MeetingMADNegativeInner.NativeFusionRanks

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
variable {w A U K D S Q V u j l g f h o : M.Domain}

theoremₛ dyadic_tail_transfer
    (tail : DyadicTailSmall_d pairs w f j l)
    (same : ∀ i r, ¬ M.mem i l → (Entry_d M i r f ↔ Entry_d M i r h)) :
    DyadicTailSmall_d pairs w h j l := by
  intro n hn ln
  obtain_dep ⟨R,P,J,H,code,pow,powJ,prod,bound⟩ := tail n hn ln
  have code' : DyadicTailCode_d M h l n R := by
    intro p
    constructor
    · intro pr
      obtain_dep ⟨tok,no⟩ := (code p).mp pr
      obtain_dep ⟨i,hi,r,a,B,q,ir,ar,bn,bl,aq,iq⟩ := tok
      have il : ¬ M.mem i l := fun il => no ⟨i,il,q,iq⟩
      exact ⟨⟨i,hi,r,a,B,q,(same i r il).mp ir,ar,bn,bl,aq,iq⟩,no⟩
    rintro ⟨tok,no⟩
    obtain_dep ⟨i,hi,r,a,B,q,ir,ar,bn,bl,aq,iq⟩ := tok
    have il : ¬ M.mem i l := fun il => no ⟨i,il,q,iq⟩
    exact (code p).mpr ⟨⟨i,hi,r,a,B,q,(same i r il).mpr ir,ar,bn,bl,aq,iq⟩,no⟩
  exact ⟨R,P,J,H,code',pow,powJ,prod,bound⟩

theoremₛ packet_branch_desc
    (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    (bg : PacketBranch_d pairs w D Q g)
    (tree : Tree_d (M := M) S V) (uv : M.mem u V)
    (hl : M.mem l w) (ur : M.IsRestrictionOf pairs u g l)
    (desc : ∀ x, M.MemberSubset u x → (M.mem x Q ↔ M.mem x V)) :
    PacketBranch_d pairs w D V g := by
  refine ⟨bg.1,?_⟩
  intro i hi
  obtain_dep ⟨x,xq,xr⟩ := bg.2 i hi
  have iw := (hw.isOrdinal kp).transitive.memberSubset hi
  have lw := (hw.isOrdinal kp).transitive.memberSubset hl
  have fx := xr.isSetFunctionFromTo bg.1 iw
  have xs := (space x).mpr ⟨i,hi,fx⟩
  rcases (hw.isOrdinal kp).wellOrder.linear.compare i hi l hl with eq | lt | gt
  · have xu := native_restriction_mono Z bg.1 iw xr ur (fun p hp => (eq p).mp hp)
    exact ⟨x,tree.2 u uv x xs xu,xr⟩
  · have xu := native_restriction_mono Z bg.1 iw xr ur
      (((hw.isOrdinal kp).mem hl).transitive.memberSubset lt)
    exact ⟨x,tree.2 u uv x xs xu,xr⟩
  have ux := native_restriction_mono Z bg.1 lw ur xr
    (((hw.isOrdinal kp).mem hi).transitive.memberSubset gt)
  exact ⟨x,(desc x ux).mp xq,xr⟩

theoremₛ native_tail_rank_agree
    (hw : M.IsOmega w) (fnK : M.IsSetFunctionFromTo pairs K w w)
    {s : M.Domain}
    (bg : PacketBranch_d pairs w D Q g) (bv : PacketBranch_d pairs w D V g)
    (hl : M.mem l w) (ur : M.IsRestrictionOf pairs u g l) (su : M.MemberSubset s u)
    (desc : ∀ x, M.MemberSubset u x → (M.mem x Q ↔ M.mem x V))
    (rs : PacketRankSequence_d pairs w A U K D Q s g o h)
    (fr : M.IsSetFunctionFromTo pairs f w w)
    (law : ∀ i, M.mem i w → ∀ x, M.mem x V → M.IsRestrictionOf pairs x g i →
      M.MemberSubset u x → ∀ r, Entry_d M i r f → PacketRank_d pairs w A U K D V x r) :
    ∀ i r, ¬ M.mem i l → (Entry_d M i r f ↔ Entry_d M i r h) := by
  have agree i r r' (hi : M.mem i w) (il : ¬ M.mem i l)
      (ir : Entry_d M i r f) (ir' : Entry_d M i r' h) : r=r' := by
    obtain_dep ⟨x,xv,xr⟩ := bv.2 i hi
    have ux : M.MemberSubset u x := by
      rcases (hw.isOrdinal kp).wellOrder.linear.compare i hi l hl with eq | lt | gt
      · exact native_restriction_mono Z bg.1 ((hw.isOrdinal kp).transitive.memberSubset hl)
          ur xr (fun p hp => (eq p).mpr hp)
      · exact (il lt).elim
      exact native_restriction_mono Z bg.1 ((hw.isOrdinal kp).transitive.memberSubset hl)
        ur xr (((hw.isOrdinal kp).mem hi).transitive.memberSubset gt)
    have sx : M.MemberSubset s x := fun p hp => ux p (su p hp)
    have rV := law i hi x xv xr ux r ir
    have rQ := packet_rank_of_desc_equal Z (fun v xv => (desc v
      (fun p hp => xv p (ux p hp))).symm) rV
    rcases native_rank_sequence_read Z hw bg rs xr ir' with yes | no
    · exact packet_rank_unique Z hw fnK rQ yes.2
    exact (no.1 sx).elim
  intro i r il
  constructor
  · intro ir
    have hi := fr.input_mem_of_pairMember ir
    obtain_dep ⟨r',_,ir'⟩ := rs.1.2.2 i hi
    exact (agree i r r' hi il ir ir').symm ▸ ir'
  intro ir'
  have hi := rs.1.input_mem_of_pairMember ir'
  obtain_dep ⟨r',_,ir⟩ := fr.2.2 i hi
  exact (agree i r' r hi il ir ir') ▸ ir

#print axioms dyadic_tail_transfer
#print axioms packet_branch_desc
#print axioms native_tail_rank_agree
end Formalizations.MeetingMADNegativeInner
