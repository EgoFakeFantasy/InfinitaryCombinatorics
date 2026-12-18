import NaturalDense

/-! The union of the natural stems, read as a single function
in the larger model. A tail of its graph satisfies every old promise. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Stem
open Localization
variable {ω A T b i s F H n : M.Domain} {U : M.Domain → Prop} {R : BinarySchema 1}

include Z in
/-- The same union of slots works for function and slalom side
conditions. The graph and its exact reading belong to the later model. -/
theoremₛ slot_graph_of_cells {N : Structure.{u}} (nz : N.Models ZFC)
    (j : M.Domain → N.Domain) (inj : Function.Injective j)
    (full : ∀ a y, N.mem y (j a) ↔ ∃ c, M.mem c a ∧ j c = y)
    {H} (sub : N.MemberSubset H (j A))
    (single : ∀ {i a c}, Cell M (fun p => N.mem (j p) H) i a →
      Cell M (fun p => N.mem (j p) H) i c → a = c)
    (inside : ∀ {k u}, Cell M (fun p => N.mem (j p) H) k u → M.mem u ω)
    (total : ∀ i, M.mem i ω → ∃ a, Cell M (fun p => N.mem (j p) H) i a) :
    let I := kpair_interpretation_l N nz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l nz)))
    ∃ g, N.IsSetFunctionFromTo I g (j ω) (j ω) ∧
      ∀ i a, Entry_d N i a g ↔ N.mem i (j ω) ∧ Slot_d N H i a := by
  intro I
  have pull {i a} (h : Slot_d N H i a) := slot_pull Z nz j inj full sub h
  have hz := ZFC.models_zf_l nz
  let w := j ω
  obtainₛ g,fn,read := ⟪i ∈ w ↦ a ∈ w | slot_sat_l(H,i,a)⟫ using I
  case total =>
    intro i hi
    obtain ⟨k,hk,rfl⟩ := (full ω i).mp hi
    obtain_dep ⟨a,h⟩ := total k hk
    exact ⟨j a,slot_image Z nz j inj full h⟩
  case unique =>
    intro i _ a c ha hc
    obtain_dep ⟨k,u,x,rfl,rfl⟩ := pull ha
    obtain_dep ⟨l,v,y,eq,rfl⟩ := pull hc
    have e := inj eq
    subst l
    exact congrArg j (single x y)
  case bound =>
    intro i a _ h
    obtain_dep ⟨k,u,hc,_,rfl⟩ := pull h
    exact (image_member_l j inj full).mpr (inside hc)
  exact ⟨g,fn,read⟩

theoremₛ slot_graph {N : Structure.{u}} (nz : N.Models ZFC) {C}
    (pos : Order_d C R pairs ω A T b)
    (j : M.Domain → N.Domain) (inj : Function.Injective j)
    (full : ∀ a y, N.mem y (j a) ↔ ∃ c, M.mem c a ∧ j c = y)
    {H} (sub : N.MemberSubset H (j A))
    (gen : Generic_d M A T A (fun p => N.mem (j p) H))
    (info : ∀ p s F, N.mem (j p) H → KPair_d M p s F →
      ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo pairs s n ω)
    (total : ∀ i, M.mem i ω → ∃ a, Cell M (fun p => N.mem (j p) H) i a) :
    let I := kpair_interpretation_l N nz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l nz)))
    ∃ g, N.IsSetFunctionFromTo I g (j ω) (j ω) ∧
      ∀ i a, Entry_d N i a g ↔ N.mem i (j ω) ∧ Slot_d N H i a := by
  let U := fun p => N.mem (j p) H
  have single {i a c} (x : Cell M U i a) (y : Cell M U i c) : a = c := by
    refine common_cell Z pos gen ?_ x y
    intro p s F hp ps
    obtain_dep ⟨_,_,fn⟩ := info p s F hp ps
    exact fn.1
  have inside {k u} (h : Cell M U k u) : M.mem u ω := by
    obtain_dep ⟨p,s,F,hp,ps,e⟩ := h
    obtain_dep ⟨_,_,fn⟩ := info p s F hp ps
    exact fn.output_mem_of_pairMember e
  exact slot_graph_of_cells Z nz j inj full sub single inside total

theoremₛ natural_real {N : Structure.{u}} (nz : N.Models ZFC) (hw : M.IsOmega ω)
    (pos : Order_d natStemTest R pairs ω A T b) (accept : AcceptHigh M R ω)
    (j : M.Domain → N.Domain) (inj : Function.Injective j)
    (full : ∀ a y, N.mem y (j a) ↔ ∃ c, M.mem c a ∧ j c = y)
    {H} (sub : N.MemberSubset H (j A))
    (gen : Generic_d M A T A (fun p => N.mem (j p) H)) :
    let I := kpair_interpretation_l N nz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l nz)))
    ∃ g, N.IsSetFunctionFromTo I g (j ω) (j ω) ∧
      ∀ f, M.IsSetFunctionFromTo pairs f ω ω →
        ∃ n, M.mem n ω ∧ ∀ i, M.mem i ω → M.mem n i →
          ∃ a v, M.mem a ω ∧ Entry_d N (j i) (j a) g ∧ KPair_d M v i a ∧ Admits (M := M) R ω v f := by
  intro I
  have pull {i a} (h : Slot_d N H i a) := slot_pull Z nz j inj full sub h
  obtain_dep ⟨g,fn,read⟩ := slot_graph Z nz pos j inj full sub gen
    (fun _ _ _ hp ps => (natural_info Z pos gen hp ps).1) (by
      intro k hk
      obtainₛ d,hd := ⟪idₛ(ω)⟫ using pairs
      obtain_dep ⟨p,hp,t,F,a,pt,_,ka⟩ := natural_meets Z hw pos accept gen hk hd.1.1
      exact ⟨a,p,t,F,hp,pt,ka⟩)
  refine ⟨g,fn,?_⟩
  intro f ff
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtain_dep ⟨p,hp,s,F,_,ps,hf,_⟩ := natural_meets Z hw pos accept gen ho ff
  obtain_dep ⟨n,hn,sf⟩ := (natural_info Z pos gen hp ps).1
  refine ⟨n,hn,?_⟩
  intro i hi ni
  obtain_dep ⟨a,ia⟩ := (fn.2.1 (j i)).mp ((image_member_l j inj full).mpr hi)
  obtain_dep ⟨k,u,hc,eq,rfl⟩ := pull ((read (j i) a).mp ia).2
  have e := inj eq
  subst k
  obtain_dep ⟨v,vu,ok⟩ := promised Z hw pos gen hp ps hf sf hi ni hc
  exact ⟨u,v,(image_member_l j inj full).mp (fn.output_mem_of_pairMember ia),ia,vu,ok⟩

include Z in
theoremₛ dom_read (ω p f : M.Domain) :
    Admits (M := M) domTest ω p f ↔ Dom_d M ω p f := by
  unfold Admits domTest
  exact readₛ dom_sat_l M Z.1
    (((⟨Surface.sp_cons ω Fin.elim0, fun _ => ω⟩ : Env M 1).push p).push f)
    (.bound 2) (.bound 1) .newest

include Z in
theoremₛ diff_read (ω p f : M.Domain) :
    Admits (M := M) diffTest ω p f ↔ Diff_d M ω p f := by
  unfold Admits diffTest
  exact readₛ diff_sat_l M Z.1
    (((⟨Surface.sp_cons ω Fin.elim0, fun _ => ω⟩ : Env M 1).push p).push f)
    (.bound 2) (.bound 1) .newest

include Z in
theoremₛ dom_high (hw : M.IsOmega ω) : AcceptHigh M domTest ω := by
  intro i a v f _ ha code large
  apply (dom_read Z ω v f).mpr
  intro j _ x y vx jy
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M code vx
  exact ((hw.isOrdinal kp).mem ha).transitive.memberSubset (large y jy)

include Z in
theoremₛ diff_high (ω : M.Domain) : AcceptHigh M diffTest ω := by
  intro i a v f _ _ code large
  apply (diff_read Z ω v f).mpr
  intro j _ x y vx jy
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M code vx
  exact fun eq => KP.mem_irrefl_d kp a ((Z.1.eq_of_same_members y a eq) ▸ large y jy)

end Stem
end InfinitaryCombinatorics.CountableSupport
