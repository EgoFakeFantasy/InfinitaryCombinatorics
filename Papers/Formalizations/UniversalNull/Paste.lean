import Formalizations.UniversalNull.Forest

/-! Simultaneous reindexing and pasting of normalized conditions. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable (sys : System_d pairs w P X T R b D V)
include sys

theoremₛ constant_top (hw : M.IsOmega w) (hb : M.mem b T) (greatest : ∀ x, M.mem x T → ent x b R) :
    ∃ p, M.mem p D ∧ (∀ q, M.mem q D → ent q p V) ∧
      ∀ k, M.mem k w → ∀ x, M.mem x P → Label_d M p k x b := by
  obtainₛ p,fp,read := ⟪i ∈ X ↦ a ∈ T | a = b⟫ using pairs
  have all k (hk : M.mem k w) x (hx : M.mem x P) : Label_d M p k x b := by
    obtain_dep ⟨i,key⟩ := (pairs).total k x
    exact ⟨i,key,(read i b).mpr ⟨(sys.1 i).mpr ⟨k,hk,x,hx,key⟩,rfl⟩⟩
  obtain_dep ⟨n,_,hn⟩ := hw.1.1
  have hd : M.mem p D := by
    refine (sys.2.1 p).mpr ⟨fp,n,hn,fun k hk _ => all k hk,?_⟩
    intro k hk x hx y hy _ a h
    exact (unique Z fp (all k hk x hx) h) ▸ all k hk y hy
  refine ⟨p,hd,?_,all⟩
  intro q hq
  refine (sys.2.2 q p).mpr ⟨hq,hd,?_⟩
  intro k hk x hx a c ha hc
  exact (unique Z fp (all k hk x hx) hc) ▸ greatest a (label_mem Z ((sys.2.1 q).mp hq).1 ha)

theoremₛ top (hw : M.IsOmega w) (hb : M.mem b T) (greatest : ∀ x, M.mem x T → ent x b R) :
    ∃ p, M.mem p D ∧ ∀ q, M.mem q D → ent q p V := by
  obtain_dep ⟨p,hp,high,_⟩ := constant_top Z sys hw hb greatest
  exact ⟨p,hp,high⟩

variable (M : Structure.{u}) in
set_predicate Paste_d / paste_m (n f p q k x a) in M :=
  ⟪(k ∈ n ∧ label_sat_l(q,k,x,a)) ∨
    (k ∉ n ∧ ∃ j, entry_sat_l(k,j,f) ∧ label_sat_l(p,j,x,a))⟫

/-- Keep q below n and read the moved p everywhere else. -/
theoremₛ paste (hw : M.IsOmega w) (hn : M.mem n w) (swap : Swap_d pairs w f)
    (hp : M.mem p D) (hq : M.mem q D) :
    ∃ r, M.mem r D ∧ ∀ k, M.mem k w → ∀ x, M.mem x P → ∀ a,
      Label_d M r k x a ↔ Paste_d M n f p q k x a := by
  obtain_dep ⟨fp,i,hi,li⟩ := (sys.2.1 p).mp hp
  obtain_dep ⟨fq,j,hj,lj⟩ := (sys.2.1 q).mp hq
  obtain_dep ⟨fn,_,l,hl,away⟩ := swap
  obtainₛ r,fr,read := ⟪u ∈ X ↦ a ∈ T | ∃ k x, kpair_sat_l(u,k,x) ∧ paste_sat_l(n,f,p,q,k,x,a)⟫ using pairs
  case total =>
    intro u hu
    obtain_dep ⟨k,hk,x,hx,key⟩ := (sys.1 u).mp hu
    by_cases kn : M.mem k n
    · obtain_dep ⟨a,_,ha⟩ := lookup Z sys.1 fq hk hx
      exact ⟨a,k,x,key,.inl ⟨kn,ha⟩⟩
    obtain_dep ⟨s,hs,ks⟩ := fn.2.2 k hk
    obtain_dep ⟨a,_,ha⟩ := lookup Z sys.1 fp hs hx
    exact ⟨a,k,x,key,.inr ⟨kn,s,ks,ha⟩⟩
  case unique =>
    rintro u _ a c ⟨k,x,e,A⟩ ⟨s,y,d,C⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M e d
    rcases A with ⟨h,a⟩ | ⟨h,u,ku,a⟩ <;> rcases C with ⟨g,c⟩ | ⟨g,v,kv,c⟩
    · exact unique Z fq a c
    · exact (g h).elim
    · exact (h g).elim
    have eq := fn.1.2 k u v ku kv
    subst v
    exact unique Z fp a c
  case bound =>
    rintro u a _ ⟨k,x,_,h⟩
    rcases h with ⟨_,h⟩ | ⟨_,s,_,h⟩
    · exact label_mem Z fq h
    exact label_mem Z fp h
  have law k (hk : M.mem k w) x (hx : M.mem x P) a :
      Label_d M r k x a ↔ Paste_d M n f p q k x a := by
    constructor
    · rintro ⟨u,key,e⟩
      obtain_dep ⟨_,s,y,d,h⟩ := (read u a).mp e
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M key d
      exact h
    intro h
    obtain_dep ⟨u,key⟩ := (pairs).total k x
    exact ⟨u,key,(read u a).mpr ⟨(sys.1 u).mpr ⟨k,hk,x,hx,key⟩,k,x,key,h⟩⟩
  obtain_dep ⟨s,hs,ns,ls⟩ := join_nat Z hw hn hl
  obtain_dep ⟨d,hd,id',jd⟩ := join_nat Z hw hi hj
  obtain_dep ⟨m,hm,sm,dm⟩ := join_nat Z hw hs hd
  have lp := level_mono li (m := m) (fun a h => dm a (id' a h))
  have lq := level_mono lj (m := m) (fun a h => dm a (jd a h))
  refine ⟨r,(sys.2.1 r).mpr ⟨fr,m,hm,?_,?_⟩,law⟩
  · intro k hk out x hx
    exact (law k hk x hx b).mpr (.inr ⟨fun h => out (sm k (ns k h)),k,
      away k hk (fun h => out (sm k (ls k h))),lp.1 k hk out x hx⟩)
  intro k hk x hx y hy eq a ha
  apply (law k hk y hy a).mpr
  rcases (law k hk x hx a).mp ha with ⟨kn,h⟩ | ⟨kn,v,kv,h⟩
  · exact .inl ⟨kn,lq.2 k hk x hx y hy eq a h⟩
  exact .inr ⟨kn,v,kv,lp.2 v (fn.output_mem_of_pairMember kv) x hx y hy eq a h⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
