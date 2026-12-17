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
  let U := fun p => N.mem (j p) H
  have pull {i a} (h : Slot_d N H i a) := slot_pull Z nz j inj full sub h
  have single {i a c} (x : Cell M U i a) (y : Cell M U i c) : a = c := by
    refine common_cell Z pos gen ?_ x y
    intro p s F hp ps
    obtain_dep ⟨_,_,fn⟩ := (natural_info Z pos gen hp ps).1
    exact fn.1
  have inside {k u} (h : Cell M U k u) : M.mem u ω := by
    obtain_dep ⟨p,s,F,hp,ps,e⟩ := h
    obtain_dep ⟨_,_,fn⟩ := (natural_info Z pos gen hp ps).1
    exact fn.output_mem_of_pairMember e
  have hz := ZFC.models_zf_l nz
  let w := j ω
  obtainₛ g,fn,read := ⟪i ∈ w ↦ a ∈ w | slot_sat_l(H,i,a)⟫ using I
  case total =>
    intro i hi
    obtain ⟨k,hk,rfl⟩ := (full ω i).mp hi
    obtainₛ d,hd := ⟪idₛ(ω)⟫ using pairs
    obtain_dep ⟨p,hp,t,F,a,pt,_,ka⟩ := natural_meets Z hw pos accept gen hk hd.1.1
    exact ⟨j a,slot_image Z nz j inj full ⟨p,t,F,hp,pt,ka⟩⟩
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
  exact ⟨u,v,inside hc,ia,vu,ok⟩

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
