import GroupwisePairs
import GroupwisePackets

/-! Simultaneous gaps against an arbitrary family of size less than 𝔡. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Characteristics.Groupwise
open YesMetaZFC.SetTheory.Combinatorics

variable {w k P B X Y f g i j n m a b z s t D F H A L E R Q U V N d γ α β T v x y u c e r h l μ δ C : M.Domain}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Gaps_d / gaps_m (w B Y) in M using I :=
  ⟪sp_inf_sat_l(w,Y) ∧ ∀ f ∈ B, ¬ frequent_sat_l(w,f,Y)⟫

include Z in
private theoremₛ move_tail (hw : M.IsOmega w) (ha : M.mem a w)
    (lt : M.mem k a) (out : ¬ M.mem n a) : ¬ M.mem n k :=
  fun nk => out (((hw.isOrdinal kp).mem ha).transitive k lt n nk)

theoremₛ hereditary (hw : M.IsOmega w) (gap : Gaps_d pairs w B X)
    (big : Sp_inf_d pairs w Y) (sub : Fe_subset_d pairs w Y X) : Gaps_d pairs w B Y := by
  obtain_dep ⟨k,hk,tail⟩ := (fe_subset_tail_l pairs zf hw big.1).mp sub
  refine ⟨big,?_⟩
  rintro f hf ⟨l,hl,hit⟩
  obtain_dep ⟨a,ha,ka,la⟩ := above_two Z hw hk hl
  apply gap.2 f hf
  refine ⟨a,ha,fun n hn na b nb => ?_⟩
  obtain_dep ⟨t,ht,tn,tb⟩ := hit n hn (move_tail Z hw ha la na) b nb
  have kn : M.mem k n := by
    rcases (hw.isOrdinal kp).compare_eq_l Z.1 hn ha with e | lt | gt
    · exact e.symm ▸ ka
    · exact (na lt).elim
    exact ((hw.isOrdinal kp).mem hn).transitive a gt k ka
  exact ⟨t,tail t ht (fun tk => tn (((hw.isOrdinal kp).mem hn).transitive k kn t tk)),tn,tb⟩

private theoremₛ forced_bound (hw : M.IsOmega w)
    (fg : M.IsSetFunctionFromTo pairs g w w) (fu : M.IsSetFunctionFromTo pairs u w w)
    (ff : M.IsSetFunctionFromTo pairs f w w) (fh : M.IsSetFunctionFromTo pairs h w w)
    (up : Higher_d M f h u)
    (apart : ∀ n c, Entry_d M n c g → Window_d M Y n c → ¬ Window_d M U n c)
    (left : Frequent_d M w f Y) (right : Frequent_d M w h U) : Ev_le_d pairs w g u := by
  obtain_dep ⟨k,hk,pick⟩ := left
  obtain_dep ⟨l,hl,choose⟩ := right
  obtain_dep ⟨a,ha,ka,la⟩ := above_two Z hw hk hl
  refine ⟨a,ha,fun n hn na c e nc ne => ?_⟩
  have o := hw.isOrdinal kp
  rcases o.compare_eq_l Z.1 (fg.output_mem_of_pairMember nc)
      (fu.output_mem_of_pairMember ne) with eq | lt | ec
  · exact .inr eq
  · exact .inl lt
  obtain_dep ⟨b,_,nb⟩ := ff.2.2 n hn
  obtain_dep ⟨d,_,nd⟩ := fh.2.2 n hn
  obtain_dep ⟨t,ht,tn,tb⟩ := pick n hn (move_tail Z hw ha ka na) b nb
  obtain_dep ⟨s,hs,sn,sd⟩ := choose n hn (move_tail Z hw ha la na) d nd
  have oc := o.mem (fg.output_mem_of_pairMember nc)
  obtain ⟨be,de⟩ := up n b d e nb nd ne
  exact (apart n c nc ⟨t,ht,tn,.inl (ev_ord_le_lt_l oc tb (oc.transitive e ec b be))⟩
    ⟨s,hs,sn,.inl (ev_ord_le_lt_l oc sd (oc.transitive e ec d de))⟩).elim

/-- For any family B smaller than 𝔡, the sets missing cofinally
many windows of each member of B form a groupwise dense family.
The two choices rule out two possibly different obstructions. -/
theoremₛ thick_gaps (hw : M.IsOmega w) (space : M.IsFunctionSpace pairs N w w)
    (dc : M.IsCardinal pairs d) (hd : Ev_d_d pairs w N d)
    (sub : M.MemberSubset B N) (lt : M.mem α d) (cap : M.CardinalLessOrEqual pairs B α)
    (big : Sp_inf_d pairs w X) :
    ∃ Y, Gaps_d pairs w B Y ∧ ContainsBlocks_d M w X Y := by
  obtain_dep ⟨g,fg,out⟩ := pair_escape Z hw space dc hd sub lt cap
  obtain_dep ⟨Y,U,yi,ui,yc,uc,apart⟩ := alternatives Z hw ((Cone.infinite Z hw).mp big) fg
  by_cases bad : ∃ f, M.mem f B ∧ Frequent_d M w f Y
  · obtain_dep ⟨f,hf,hits⟩ := bad
    refine ⟨U,⟨(Cone.infinite Z hw).mpr ui,fun h hh frequent => ?_⟩,uc⟩
    obtain_dep ⟨u,fu,up,esc⟩ := out f h hf hh
    exact esc (forced_bound Z hw fg fu ((space f).mp (sub f hf)) ((space h).mp (sub h hh))
      up apart hits frequent)
  exact ⟨Y,⟨(Cone.infinite Z hw).mpr yi,fun f hf hit => bad ⟨f,hf,hit⟩⟩,yc⟩

end Characteristics.Groupwise
end InfinitaryCombinatorics.CountableSupport
