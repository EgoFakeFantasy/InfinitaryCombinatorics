import LocalizationDense
import YesMetaZFC.Model.Forcing.Ground.CheckPool

/-! In an extension containing the generic filter, the union of the
stems is a slalom localizing every old function. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Localization
open Stem

variable {ω A T b : M.Domain} {U : M.Domain → Prop}

def Cell (M : Structure.{u}) (U : M.Domain → Prop) (i a : M.Domain) : Prop :=
  ∃ p s F, U p ∧ KPair_d M p s F ∧ Entry_d M i a s

variable (M : Structure.{u}) in
set_predicate Slot_d / slot_m (H i a) in M :=
  ⟪∃ p ∈ H, ∃ s F, kpair_sat_l(p,s,F) ∧ entry_sat_l(i,a,s)⟫

theoremₛ cell_info (pos : Order_d locStemTest catchTest pairs ω A T b)
    (gen : Generic_d M A T A U) {p s F} (hp : U p) (ps : KPair_d M p s F) :
    LocStem_d pairs ω s F := by
  obtain_dep ⟨_,_,mem,_⟩ := pos
  obtain_dep ⟨_,t,G,pt,ok⟩ := (mem p).mp (gen.proper p hp).1
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ps pt
  exact (loc_read Z ω s F).mp ok

theoremₛ common_cell_of_directed {C R} (pos : Order_d C R pairs ω A T b)
    (dir : ∀ p q, U p → U q → ∃ r, U r ∧ Entry_d M r p T ∧ Entry_d M r q T)
    (functional : ∀ p s F, U p → KPair_d M p s F → M.IsSetFunction pairs s)
    {i a c} (x : Cell M U i a) (y : Cell M U i c) : a = c := by
  obtain_dep ⟨p,s,F,hp,ps,v,va,vs⟩ := x
  obtain_dep ⟨q,t,G,hq,qt,w,wc,wt⟩ := y
  obtain_dep ⟨r,hr,rp,rq⟩ := dir p q hp hq
  have spec := pos
  obtain_dep ⟨_,_,_,_,edge,_⟩ := spec
  obtain_dep ⟨_,_,u,H,s',F',ru,ps',su,_⟩ := (edge r p).mp rp
  obtain_dep ⟨_,_,u',H',t',G',ru',qt',tu,_⟩ := (edge r q).mp rq
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ps ps'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M qt qt'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ru ru'
  exact (functional r u H hr ru).2 i a c ⟨v,va,su v vs⟩ ⟨w,wc,tu w wt⟩

theoremₛ common_cell {C R} (pos : Order_d C R pairs ω A T b)
    (gen : Generic_d M A T A U)
    (functional : ∀ p s F, U p → KPair_d M p s F → M.IsSetFunction pairs s)
    {i a c} (x : Cell M U i a) (y : Cell M U i c) : a = c :=
  common_cell_of_directed Z pos gen.directed functional x y

theoremₛ cell_unique (pos : Order_d locStemTest catchTest pairs ω A T b)
    (gen : Generic_d M A T A U) {i a c} (x : Cell M U i a) (y : Cell M U i c) : a = c := by
  refine common_cell Z pos gen ?_ x y
  intro p s F hp ps
  obtain_dep ⟨⟨_,_,⟨_,_,fn,_⟩,_⟩,_⟩ := cell_info Z pos gen hp ps
  exact fn.1

theoremₛ promised_of_directed {C R} (hw : M.IsOmega ω) (pos : Order_d C R pairs ω A T b)
    (dir : ∀ p q, U p → U q → ∃ r, U r ∧ Entry_d M r p T ∧ Entry_d M r q T) {p s F n Y f i a} (hp : U p) (ps : KPair_d M p s F)
    (hf : M.mem f F) (fn : M.IsSetFunctionFromTo pairs s n Y)
    (hi : M.mem i ω) (ni : M.mem n i) (cell : Cell M U i a) :
    ∃ v, KPair_d M v i a ∧ Admits (M := M) R ω v f := by
  obtain_dep ⟨q,t,G,hq,qt,v,va,vt⟩ := cell
  obtain_dep ⟨r,_,rp,rq⟩ := dir p q hp hq
  obtain_dep ⟨_,_,_,_,edge,_⟩ := pos
  obtain_dep ⟨_,_,u,H,s',F',ru,ps',_,_,added⟩ := (edge r p).mp rp
  obtain_dep ⟨_,_,u',H',t',G',ru',qt',tu,_⟩ := (edge r q).mp rq
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ps ps'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M qt qt'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ru ru'
  rcases added v (tu v vt) with old | fresh
  · have lt := fn.input_mem_of_pairMember (show M.PairMember pairs i a s from ⟨v,va,old⟩)
    exact (KP.mem_irrefl_d kp i (((hw.isOrdinal kp).mem hi).transitive n ni i lt)).elim
  exact ⟨v,va,fresh f hf⟩

theoremₛ promised {C R} (hw : M.IsOmega ω) (pos : Order_d C R pairs ω A T b)
    (gen : Generic_d M A T A U) {p s F n Y f i a} (hp : U p) (ps : KPair_d M p s F)
    (hf : M.mem f F) (fn : M.IsSetFunctionFromTo pairs s n Y)
    (hi : M.mem i ω) (ni : M.mem n i) (cell : Cell M U i a) :
    ∃ v, KPair_d M v i a ∧ Admits (M := M) R ω v f :=
  promised_of_directed Z hw pos gen.directed hp ps hf fn hi ni cell

theoremₛ old_capture (hw : M.IsOmega ω)
    (pos : Order_d locStemTest catchTest pairs ω A T b) (gen : Generic_d M A T A U)
    {f} (ff : M.IsSetFunctionFromTo pairs f ω ω) :
    ∃ n, M.mem n ω ∧ ∀ i, M.mem i ω → M.mem n i →
      ∀ a x, Cell M U i a → Entry_d M i x f → M.mem x a := by
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtain_dep ⟨p,hp,s,F,_,ps,hf,_⟩ := meets Z hw pos gen ho ff
  obtain_dep ⟨⟨n,hn,⟨_,_,fn,_⟩,_⟩,_⟩ := cell_info Z pos gen hp ps
  refine ⟨n,hn,?_⟩
  intro i hi ni a x cell fx
  obtain_dep ⟨v,va,fresh⟩ := promised Z hw pos gen hp ps hf fn hi ni cell
  exact (catch_read Z ω v f).mp fresh i hi a x va fx

include Z in
theoremₛ slot_pull {N : Structure.{u}} (nz : N.Models ZFC)
    (j : M.Domain → N.Domain) (inj : Function.Injective j)
    (full : ∀ a y, N.mem y (j a) ↔ ∃ c, M.mem c a ∧ j c = y)
    {H} (sub : N.MemberSubset H (j A)) {i a} (h : Slot_d N H i a) :
    ∃ k u, Cell M (fun p => N.mem (j p) H) k u ∧ j k = i ∧ j u = a := by
  obtain_dep ⟨p,hp,s,F,ps,e⟩ := h
  obtain ⟨q,hq,rfl⟩ := (full A p).mp (sub p hp)
  obtain_dep ⟨t,G,qt,rfl,rfl⟩ := image_kpair_pull_l kp nz.1 j inj full ps
  obtain_dep ⟨k,u,edge,rfl,rfl⟩ := image_entry_pull_l kp nz.1 j inj full e
  exact ⟨k,u,⟨q,t,G,hp,qt,edge⟩,rfl,rfl⟩

include Z in
theoremₛ slot_image {N : Structure.{u}} (nz : N.Models ZFC)
    (j : M.Domain → N.Domain) (inj : Function.Injective j)
    (full : ∀ a y, N.mem y (j a) ↔ ∃ c, M.mem c a ∧ j c = y)
    {H i a} (h : Cell M (fun p => N.mem (j p) H) i a) : Slot_d N H (j i) (j a) := by
  obtain_dep ⟨p,s,F,hp,ps,e⟩ := h
  exact ⟨j p,hp,j s,j F,image_kpair_l j full ps,
      (image_entry_iff_l j inj full (KP.exists_pair kp) nz.1 i a s).mp e⟩

/-- A total compatible family of slalom stems has an internal union
in the later model, independently of the stock of promises. -/
theoremₛ slalom_of_cells {N : Structure.{u}} (nz : N.Models ZFC)
    (j : M.Domain → N.Domain) (inj : Function.Injective j)
    (full : ∀ a y, N.mem y (j a) ↔ ∃ c, M.mem c a ∧ j c = y)
    {H} (sub : N.MemberSubset H (j A))
    (single : ∀ {i a c}, Cell M (fun p => N.mem (j p) H) i a →
      Cell M (fun p => N.mem (j p) H) i c → a = c)
    (info : ∀ {p t F}, N.mem (j p) H → KPair_d M p t F → LocStem_d pairs ω t F)
    (total : ∀ i, M.mem i ω → ∃ a, Cell M (fun p => N.mem (j p) H) i a) :
    let I := kpair_interpretation_l N nz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l nz)))
    ∃ s, Slalom_d I (j ω) s (j ω) ∧
      ∀ i a, Entry_d N i a s ↔ N.mem i (j ω) ∧ Slot_d N H i a := by
  intro I
  let U := fun p => N.mem (j p) H
  have mem {x y} : N.mem (j x) (j y) ↔ M.mem x y := image_member_l j inj full
  have pull {i a} (h : Slot_d N H i a) := slot_pull Z nz j inj full sub h
  have slot {i a} (h : Cell M U i a) := slot_image Z nz j inj full (H := H) h
  have hz := ZFC.models_zf_l nz
  let w := j ω
  obtainₛ Y, py := ⟪𝒫(w)⟫
  obtainₛ s, fn, read := ⟪i ∈ w ↦ a ∈ Y | slot_sat_l(H,i,a)⟫ using I
  case total =>
    intro i hi
    obtain ⟨k,hk,rfl⟩ := (full ω i).mp hi
    obtain_dep ⟨a,c⟩ := total k hk
    exact ⟨j a,slot c⟩
  case unique =>
    intro i _ a c ha hc
    obtain_dep ⟨k,u,x,rfl,rfl⟩ := pull ha
    obtain_dep ⟨l,v,y,eq,rfl⟩ := pull hc
    have e := inj eq
    subst l
    exact congrArg j (single x y)
  case bound =>
    intro i a _ h
    obtain_dep ⟨k,u,⟨p,t,F,hp,pt,ku⟩,_,rfl⟩ := pull h
    obtain_dep ⟨⟨_,_,⟨V,pv,tf,_⟩,_⟩,_⟩ := info hp pt
    have subu := (pv u).mp (tf.output_mem_of_pairMember ku)
    apply (py _).mpr
    intro x hx
    obtain ⟨y,hy,rfl⟩ := (full u x).mp hx
    exact mem.mpr (subu y hy)
  refine ⟨s,⟨Y,py,fn,?_⟩,read⟩
  · intro i a e
    obtain_dep ⟨k,u,⟨p,t,F,hp,pt,ku⟩,rfl,rfl⟩ := pull ((read i a).mp e).2
    obtain_dep ⟨⟨_,_,⟨_,_,_,width⟩,_⟩,_⟩ := info hp pt
    obtain_dep ⟨g,hg⟩ := width k u ku
    exact ⟨j g,image_injection_l j inj full hg⟩

theoremₛ slalom {N : Structure.{u}} (nz : N.Models ZFC) (hw : M.IsOmega ω)
    (pos : Order_d locStemTest catchTest pairs ω A T b)
    (j : M.Domain → N.Domain) (inj : Function.Injective j)
    (full : ∀ a y, N.mem y (j a) ↔ ∃ c, M.mem c a ∧ j c = y)
    {H} (sub : N.MemberSubset H (j A))
    (gen : Generic_d M A T A (fun p => N.mem (j p) H)) :
    let I := kpair_interpretation_l N nz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l nz)))
    ∃ s, Slalom_d I (j ω) s (j ω) ∧
      ∀ f, M.IsSetFunctionFromTo pairs f ω ω →
        ∃ n, N.mem n (j ω) ∧ ∀ i, N.mem i (j ω) → N.mem n i →
          ∀ a x, Entry_d N i a s → Entry_d N i x (j f) → N.mem x a := by
  intro I
  let U := fun p => N.mem (j p) H
  have mem {x y} : N.mem (j x) (j y) ↔ M.mem x y := image_member_l j inj full
  have pull {i a} (h : Slot_d N H i a) := slot_pull Z nz j inj full sub h
  obtain_dep ⟨s,sl,read⟩ := slalom_of_cells Z nz j inj full sub
    (fun x y => cell_unique Z pos gen x y) (fun hp pt => cell_info Z pos gen hp pt) (by
      intro k hk
      obtainₛ g, hg := ⟪idₛ(ω)⟫ using pairs
      obtain_dep ⟨p,hp,t,F,a,pt,_,ka⟩ := meets Z hw pos gen hk hg.1.1
      exact ⟨a,p,t,F,hp,pt,ka⟩)
  refine ⟨s,sl,?_⟩
  intro f ff
  obtain_dep ⟨n,hn,tail⟩ := old_capture Z hw pos gen ff
  refine ⟨j n,mem.mpr hn,?_⟩
  intro i hi ni a x e fx
  obtain_dep ⟨k,u,cell,rfl,rfl⟩ := pull ((read i a).mp e).2
  obtain_dep ⟨l,y,fy,eq,rfl⟩ := image_entry_pull_l kp nz.1 j inj full fx
  have same := inj eq
  subst l
  exact mem.mpr (tail k (mem.mp hi) (mem.mp ni) u y cell fy)

end Localization
end InfinitaryCombinatorics.CountableSupport
