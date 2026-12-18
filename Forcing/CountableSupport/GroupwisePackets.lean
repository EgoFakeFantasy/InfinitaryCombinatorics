import GroupwiseRoom
import StemPair

/-! Separating two choices of unions of blocks. -/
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

variable (M : Structure.{u}) in
/-- Eventually every window at n ending at f(n) meets Y. -/
set_predicate Frequent_d / frequent_m (w f Y) in M :=
  ⟪∃ N ∈ w, ∀ n ∈ w, n ∉ N → ∀ b, entry_sat_l(n,b,f) →
    ∃ t ∈ Y, t ∉ n ∧ (t ∈ b ∨ Formula.satisfies_extensionalEq_iff_eq(t,b))⟫

variable (M : Structure.{u}) in
set_predicate Window_d / window_m (Y n b) in M :=
  ⟪∃ t ∈ Y, t ∉ n ∧ (t ∈ b ∨ Formula.satisfies_extensionalEq_iff_eq(t,b))⟫

private theoremₛ separate (hw : M.IsOmega w) (fn : M.IsSetFunctionFromTo pairs A w w)
    (inc : Ev_incr_d pairs A) (ij : M.mem i j)
    (p : Packet_d M g A i t) (q : Packet_d M g A j s)
    (nc : Entry_d M n c g) (tn : ¬ M.mem t n) (sc : M.mem s c ∨ s = c) : False := by
  obtain_dep ⟨k,x,y,succ,ix,ky,_,_,last⟩ := p
  obtain_dep ⟨_,v,_,_,jv,_,sv,_⟩ := q
  have vc := (hw.isOrdinal kp).mem (fn.output_mem_of_pairMember jv)
  have cy := last n c tn nc
  have sy := ev_ord_le_lt_l ((hw.isOrdinal kp).mem (fn.output_mem_of_pairMember ky)) sc cy
  rcases (hw.isOrdinal kp).compare_eq_l Z.1 (fn.input_mem_of_pairMember ky)
      (fn.input_mem_of_pairMember jv) with e | lt | gt
  · subst k
    exact sv (fn.1.2 j y v ky jv ▸ sy)
  · exact sv (vc.transitive y (inc k j y v lt ky jv) s sy)
  rcases (succ j).mp gt with ji | eq
  · exact KP.mem_irrefl_d kp j (((hw.isOrdinal kp).mem
      (fn.input_mem_of_pairMember jv)).transitive i ij j ji)
  exact KP.mem_irrefl_d kp j ((Z.1.eq_of_same_members j i eq).symm ▸ ij)

/-- Two thick sets relative to X with separated windows. Each
window meets at most one of the two sets. -/
theoremₛ alternatives (hw : M.IsOmega w) (big : InfiniteReal_d M w X)
    (fg : M.IsSetFunctionFromTo pairs g w w) :
    ∃ Y U, InfiniteReal_d M w Y ∧ InfiniteReal_d M w U ∧
      ContainsBlocks_d M w X Y ∧ ContainsBlocks_d M w X U ∧
      ∀ n c, Entry_d M n c g → Window_d M Y n c → ¬ Window_d M U n c := by
  obtain_dep ⟨A,fn,inc,get⟩ := packets Z hw big fg
  obtain_dep ⟨I,J,hi,hj,disj⟩ := Stem.two_colors Z hw
  obtain_dep ⟨Y,yb,yt,yp⟩ := get I hi
  obtain_dep ⟨U,ub,ut,up⟩ := get J hj
  refine ⟨Y,U,yb,ub,yt,ut,?_⟩
  rintro n c nc ⟨t,ht,tn,tc⟩ ⟨s,hs,sn,sc⟩
  obtain_dep ⟨i,ii,p⟩ := yp t ht
  obtain_dep ⟨j,jj,q⟩ := up s hs
  rcases (hw.isOrdinal kp).compare_eq_l Z.1 (hi.1 i ii) (hj.1 j jj) with e | ij | ji
  · exact disj j jj (e ▸ ii)
  · exact separate Z hw fn inc ij p q nc tn sc
  exact separate Z hw fn inc ji q p nc sn tc

end Characteristics.Groupwise
end InfinitaryCombinatorics.CountableSupport
