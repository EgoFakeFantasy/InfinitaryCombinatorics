import Formalizations.MeetingMADNegativeInner.NativeFrontChildren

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
variable {w A U K D S T B s : M.Domain}

theoremₛ native_front_prune
    (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    (tree : BudgetTree_d pairs w A U K D S T s)
    (fnK : M.IsSetFunctionFromTo pairs K w w)
    (free : ∀ Y, M.mem Y U → ¬ Finite_d pairs w Y)
    (ram : RawHomFinite_d pairs w U)
    (change : ∀ i r, M.mem i w → M.mem r w → ReplaceBudgetAt_d Z w i r)
    (bad : ¬ PacketGood_d pairs w A U K D S T B s) :
    ∃ Q, BudgetTree_d pairs w A U K D S Q s ∧ M.MemberSubset Q T ∧
      ∀ x, M.mem x Q → M.MemberSubset s x →
        ¬ PacketGood_d pairs w A U K D S T B x := by
  obtainₛ H,hH := ⟪x ∈ T | packetGood_sat_l(w,A,U,K,D,S,T,B,x)⟫ using pairs
  obtain_dep ⟨Q,qt,sub,sq,cut,edge⟩ :=
    native_prune_avoid Z hw space tree.1 tree.2.1 (G := H)
      (fun hs' => bad ((hH s).mp hs').2)
  have stay x (xq : M.mem x Q) (sx : M.MemberSubset s x) :
      ¬ PacketGood_d pairs w A U K D S T B x := by
    intro gx
    have xt := sub x xq
    exact ((cut x).mp xq).2.2 x xt sx (fun _ h => h) ((hH x).mpr ⟨xt,gx⟩)
  have rank x (xq : M.mem x Q) (sx : M.MemberSubset s x) :
      ∀ r, PacketRank_d pairs w A U K D T x r → PacketRank_d pairs w A U K D Q x r := by
    intro r old
    obtain_dep ⟨i,hi,fs,k,ik,R,rr,card,minR⟩ := old
    obtainₛ G,gG := ⟪a ∈ R | ∃ y ∈ T, fseq_end_sat_l(w,y,x,a) ∧ y ∈ H⟫ using pairs
    obtain_dep ⟨V,vR⟩ := packet_succ_row_exists Z w D Q x
    have subG : M.MemberSubset G R := fun a ga => ((gG a).mp ga).1
    have subV : M.MemberSubset V R := by
      intro a av
      obtain_dep ⟨ad,y,yq,ext⟩ := (vR a).mp av
      exact (rr a).mpr ⟨ad,y,sub y yq,ext⟩
    have cover a (ar : M.mem a R) : M.mem a G ∨ M.mem a V := by
      obtain_dep ⟨ad,y,yt,ext⟩ := (rr a).mp ar
      by_cases yh : M.mem y H
      · exact Or.inl ((gG a).mpr ⟨ar,y,yt,ext,yh⟩)
      exact Or.inr ((vR a).mpr ⟨ad,y,(edge x xq sx a y ext yt).mpr yh,ext⟩)
    have richV : RichAt_d pairs w A U k r V := by
      rcases richAt_binary Z ram minR.1 cover with richG | richV
      · exfalso
        apply stay x xq sx
        have minG := minRich_subrow Z minR subG richG
        have cardG : PacketRow_d pairs w k G :=
          ⟨card.1,fun a ag => card.2 a (subG a ag)⟩
        have subD : M.MemberSubset G D :=
          fun a ag => ((rr a).mp (subG a ag)).1
        have rw := (hw.isOrdinal kp).transitive k card.1 r richG.2.1
        refine native_front_join Z hw space tree.1 (sub x xq) fnK hi fs ik cardG
          (richAt_nonempty Z hw free richG) minG subD ⟨i,hi,fs,k,ik,R,rr,card,minR⟩ (change i r hi rw) ?_
        intro a ag
        obtain_dep ⟨_,y,yt,ext,yh⟩ := (gG a).mp ag
        obtain_dep ⟨L,front⟩ := ((hH y).mp yh).2
        exact ⟨L,y,ext,front⟩
      exact richV
    exact ⟨i,hi,fs,k,ik,V,vR,⟨card.1,fun a av => card.2 a (subV a av)⟩,
      minRich_subrow Z minR subV richV⟩
  refine ⟨Q,⟨qt,sq,?_,?_,?_⟩,sub,stay⟩
  · intro x xq
    exact ⟨(tree.2.2.1 x (sub x xq)).1,((cut x).mp xq).2.1⟩
  · intro x xq sx
    obtain_dep ⟨r,rx⟩ := tree.2.2.2.1 x (sub x xq) sx
    exact ⟨r,rank x xq sx r rx⟩
  exact packetBudget_mono_same_rank Z tree.2.2.2.2 sub (fun _ h => h) rank

/-- Actual density in the weighted tree space, with the trunk
extension made explicit. The stop set can be any literal model set
of weighted trees, including a dense set with an extra budget bound. -/
theoremₛ native_front_dense
    (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    (tree : BudgetTree_d pairs w A U K D S T s)
    (fnK : M.IsSetFunctionFromTo pairs K w w)
    (free : ∀ Y, M.mem Y U → ¬ Finite_d pairs w Y)
    (ram : RawHomFinite_d pairs w U)
    (change : ∀ i r, M.mem i w → M.mem r w → ReplaceBudgetAt_d Z w i r)
    (dense : ∀ Q, BudgetTree_d pairs w A U K D S Q s → M.MemberSubset Q T →
      ∃ Y t, M.mem Y B ∧ BudgetTree_d pairs w A U K D S Y t ∧
        M.MemberSubset Y Q ∧ M.MemberSubset s t) :
    PacketGood_d pairs w A U K D S T B s := by
  apply Classical.byContradiction
  intro bad
  obtain_dep ⟨Q,bt,sub,stay⟩ := native_front_prune Z hw space tree fnK free ram change bad
  obtain_dep ⟨Y,t,yb,by',yq,st⟩ := dense Q bt sub
  exact stay t (yq t by'.2.1) st ⟨Y,native_front_stop Z hw space by'
    (fun x hx => sub x (yq x hx)) yb⟩

#print axioms native_front_prune
#print axioms native_front_dense
end Formalizations.MeetingMADNegativeInner

