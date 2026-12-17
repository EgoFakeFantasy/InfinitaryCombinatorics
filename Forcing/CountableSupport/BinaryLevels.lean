import BinaryIterations
import YesMetaZFC.SetTheory.CumulativeOmega
import MillerCone

/-! Internal levels of perfect trees. All finite sets and all inductions here use the model's ω. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace BinaryTree
open YesMetaZFC.SetTheory.Descriptive
variable {ω B S A T p q r s t x y u v a n m k i j : M.Domain}
local_alias "sp" => Fseq_space_d pairs ω B S
local_alias "perf" => Perfect_d pairs ω B S

include Z in
theoremₛ two_nat (hw : M.IsOmega ω) (two : Two_d M B) : M.mem B ω := by
  obtain_dep ⟨o,a,empty,one,succ⟩ := two
  obtain_dep ⟨e,h,he⟩ := hw.1.1
  have eq := Z.1.eq_of_same_members e o (fun x => ⟨fun t => (h x t).elim,fun t => (empty x t).elim⟩)
  subst e
  obtain_dep ⟨a',ha',mem⟩ := hw.1.2 o he
  obtain_dep ⟨b,hb,mem'⟩ := hw.1.2 a (ha'.eq Z.1 one ▸ mem)
  exact hb.eq Z.1 succ ▸ mem'

include Z in
theorem two_unique {C} (a : Two_d M B) (b : Two_d M C) : B = C := by
  obtain_dep ⟨o,i,e,h,s⟩ := a
  obtain_dep ⟨u,j,f,g,t⟩ := b
  have eq := Z.1.eq_of_same_members o u (fun x => ⟨fun t => (e x t).elim,fun t => (f x t).elim⟩)
  subst u
  have ei := h.eq Z.1 g
  subst j
  exact s.eq Z.1 t

theorem digits (two : Two_d M B) : ∃ a, M.mem a B := by
  obtain ⟨_,i,_,_,hi⟩ := two
  exact ⟨i,hi.predecessor_mem⟩

theoremₛ length (hw : M.IsOmega ω) (hn : M.mem n ω)
    (f : M.IsSetFunctionFromTo pairs s n B) : M.IsSequenceOfLength pairs s n :=
  ⟨(hw.isOrdinal kp).mem hn,f.1,f.2.1⟩

theoremₛ at_length (hw : M.IsOmega ω) (space : sp) (hs : M.mem s S)
    (len : M.IsSequenceOfLength pairs s n) : M.mem n ω ∧ M.IsSetFunctionFromTo pairs s n B := by
  obtain_dep ⟨m,hm,f⟩ := (space s).mp hs
  have eq := Structure.IsSequenceOfLength.length_eq Z.1 len (length Z hw hm f)
  subst m
  exact ⟨hm,f⟩

theoremₛ shorter (fs : M.IsSequenceOfLength pairs s n)
    (ft : M.IsSequenceOfLength pairs t m) (st : M.MemberSubset s t) : M.MemberSubset n m := by
  intro i hi
  obtain_dep ⟨a,c,pair,cs⟩ := (fs.2.2 i).mp hi
  exact (ft.2.2 i).mpr ⟨a,c,pair,st c cs⟩

theoremₛ shorter_prefix (fs : M.IsSetFunctionFromTo pairs s n B)
    (ft : M.IsSetFunctionFromTo pairs t m B) (fx : M.IsSetFunction pairs x)
    (sx : M.MemberSubset s x) (tx : M.MemberSubset t x)
    (nm : M.MemberSubset n m) : M.MemberSubset s t :=
  ds_prefix_mono_l pairs fs ft.1 ((ds_restrict_iff_l pairs fs fx).mpr sx)
    ((ds_restrict_iff_l pairs ft fx).mpr tx) nm

theoremₛ comparable (hw : M.IsOmega ω) (space : sp)
    (hs : M.mem s S) (ht : M.mem t S) (hx : M.mem x S)
    (sx : M.MemberSubset s x) (tx : M.MemberSubset t x) : M.MemberSubset s t ∨ M.MemberSubset t s := by
  obtain_dep ⟨n,hn,fs⟩ := (space s).mp hs
  obtain_dep ⟨m,hm,ft⟩ := (space t).mp ht
  obtain_dep ⟨_,_,fx⟩ := (space x).mp hx
  exact ds_prefix_compare_l pairs Z.1 (hw.isOrdinal kp) hn hm fs ft fx.1 sx tx

theoremₛ cut (space : sp) (hn : M.mem n ω)
    (ft : M.IsSetFunctionFromTo pairs t m B) (nm : M.MemberSubset n m) :
    ∃ s, M.mem s S ∧ M.IsSetFunctionFromTo pairs s n B ∧ M.MemberSubset s t := by
  obtainₛ s,h := ⟪t ↾ n⟫ using pairs
  have fs := h.isSetFunctionFromTo ft nm
  exact ⟨s,(space s).mpr ⟨n,hn,fs⟩,fs,(ds_restrict_iff_l pairs fs ft.1).mp h⟩

theoremₛ finite_level (hw : M.IsOmega ω) (space : sp) (two : Two_d M B)
    (hn : M.mem n ω) {L} (level : ∀ t, M.mem t L → M.mem t S ∧ M.IsSequenceOfLength pairs t n) :
    Finite_d pairs ω L := by
  obtainₛ W,prod := ⟪n × B⟫ using pairs
  obtainₛ H,power := ⟪𝒫(W)⟫
  have fin {x} (h : M.mem x ω) : Finite_d pairs ω x :=
    ⟨x,h,ZF.exists_inclusionInjection zf pairs (fun _ a => a)⟩
  have small := ZF.finite_product_l pairs zf hw (fin hn) (fin (two_nat Z hw two)) prod
  apply ZF.finite_subset_l pairs zf (ZF.finite_power_l zf pairs hw small power)
  intro t ht
  obtain ⟨ts,len⟩ := level t ht
  have f := (at_length Z hw space ts len).2
  apply (power t).mpr
  intro c hc
  obtain_dep ⟨i,a,pair⟩ := f.1.1 c hc
  have ia : M.PairMember pairs i a t := ⟨c,pair,hc⟩
  exact (prod c).mpr ⟨i,f.input_mem_of_pairMember ia,a,f.output_mem_of_pairMember ia,pair⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate High_d / high_m (ω p s n) in M using I :=
  ⟪∃ u ∈ p, s ⊆ u ∧ ∃ k ∈ ω, n ⊆ k ∧ Formula.satisfies_isSequenceOfLength_iff(u,k)⟫

theoremₛ high (hw : M.IsOmega ω) (h : perf p) (hs : M.mem s p) :
    ∀ n, M.mem n ω → High_d pairs ω p s n := by
  have tree := h.2.2.1
  apply hw.induction (High_d pairs ω p s)
  · obtainₛ L,law := ⟪n ∈ ω | high_sat_l(ω,p,s,n)⟫ using pairs
    exact ⟨L,law⟩
  · intro o empty
    obtain_dep ⟨m,hm,f⟩ := (h.2.1 s).mp (tree.1 s hs)
    exact ⟨s,hs,fun _ e => e,m,hm,fun a ha => (empty a ha).elim,length Z hw hm f⟩
  rintro n hn ⟨x,hx,sx,m,_,nm,lx⟩ j succ
  obtain_dep ⟨t,ht,xt,split⟩ := h.2.2.2.2 x hx
  obtain_dep ⟨a,ha⟩ := digits h.1
  obtain_dep ⟨u,hu,k,l,last⟩ := split a ha
  have nl := Miller.go nm (shorter Z lx last.prefix_sequence.2 xt)
  refine ⟨u,hu,Miller.go (Miller.go sx xt) (Fseq_end_d.subset_l pairs
    (show Fseq_end_d pairs ω u t a from ⟨k,l,last⟩)),k,last.source.1,?_,last.source.2⟩
  intro i hi
  apply (last.length_successor i).mpr
  rcases (succ i).mp hi with ni | e
  · exact .inl (nl i ni)
  have eq := Z.1.eq_of_same_members i n e
  subst i
  rcases (hw.isOrdinal kp).wellOrder.linear.compare n hn l last.prefix_sequence.1 with same | lt | gt
  · exact .inr same
  · exact .inl lt
  exact (KP.mem_irrefl_d kp l (nl l gt)).elim

theoremₛ through (hw : M.IsOmega ω) (h : perf p) (hs : M.mem s p) (hn : M.mem n ω) :
    ∃ t, M.mem t p ∧ M.IsSequenceOfLength pairs t n ∧ (M.MemberSubset s t ∨ M.MemberSubset t s) := by
  obtain_dep ⟨u,hu,su,k,_,nk,lu⟩ := high Z hw h hs n hn
  have tree := h.2.2.1
  have fu := (at_length Z hw h.2.1 (tree.1 u hu) lu).2
  obtain_dep ⟨t,ts,ft,tu⟩ := cut Z h.2.1 hn fu nk
  exact ⟨t,tree.2 u hu t ts tu,length Z hw hn ft,comparable Z hw h.2.1 (tree.1 s hs) ts (tree.1 u hu) su tu⟩

end BinaryTree
end InfinitaryCombinatorics.CountableSupport
