import RandomCoding
import BoundTable

/-! Normalize a monotone reading table by choosing the least still possible answer. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomCode
open CantorMass Bounding
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

section
variable (M : Structure.{u})

set_predicate Packed_d / packed_m (w D H) in M :=
  ⟪∀ t ∈ H, ∃ a, ∃ p ∈ D, kpair_sat_l(t,a,p) ∧
    ∃ i ∈ w, ∃ x ∈ w, kpair_sat_l(a,i,x)⟫

/-- Only one answer can be charged at each index and condition. -/
set_predicate Decisions_d / decisions_m (w D V H) in M :=
  ⟪Packed_d(w,D,H) ∧
    (∀ p ∈ D, ∀ i ∈ w, ∃ q ∈ D, entry_sat_l(q,p,V) ∧
      ∃ x ∈ w, Bounding.mark_sat_l(H,i,x,q)) ∧
    (∀ p ∈ D, ∀ q ∈ D, entry_sat_l(q,p,V) → ∀ i x, Bounding.mark_sat_l(H,i,x,p) →
      Bounding.mark_sat_l(H,i,x,q)) ∧
    ∀ p ∈ D, ∀ i x y, Bounding.mark_sat_l(H,i,x,p) → Bounding.mark_sat_l(H,i,y,p) →
      Formula.satisfies_extensionalEq_iff_eq(x,y)⟫

set_predicate Fixed_d / fixed_m (w D V H i x p) in M :=
  ⟪Bounding.mark_sat_l(H,i,x,p) ∧ ∀ q ∈ D, entry_sat_l(q,p,V) →
    ∀ y ∈ w, Bounding.mark_sat_l(H,i,y,q) → y ∉ x⟫

end

theoremₛ coordinates (packed : Packed_d M w D H) (m : Mark_d M H i x p) :
    M.mem i w ∧ M.mem x w ∧ M.mem p D := by
  obtain_dep ⟨a,k,t,l,ht⟩ := m
  obtain_dep ⟨b,q,hq,qb,j,hj,y,hy,jy⟩ := packed t ht
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M l qb
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M k jy
  exact ⟨hj,hy,hq⟩

theorem Decisions_d.table (O : Cond_order_d M D V D) (h : Decisions_d M w D V H) :
    Table M w D V H :=
  ⟨O.refl,O.trans,fun p q hp hq => h.2.2.1 p hp q hq,fun p hp => h.2.1 p hp⟩

include Z in
theoremₛ lock (tab : Table M w D V H) (hp : M.mem p D) (hi : M.mem i w) :
    ∃ q, M.mem q D ∧ ent q p V ∧ ∃ x, M.mem x w ∧ Fixed_d M w D V H i x q := by
  obtainₛ Y,cut := ⟪x ∈ w | ∃ q ∈ D, entry_sat_l(q,p,V) ∧ Bounding.mark_sat_l(H,i,x,q)⟫
  obtain_dep ⟨q,hq,qp,x,hx,ok⟩ := tab.total p hp i hi
  obtain_dep ⟨a,ha,least⟩ := KP.mem_minimal_exists_d kp
    (show ∃ y, M.mem y Y from ⟨x,(cut x).mpr ⟨hx,q,hq,qp,ok⟩⟩)
  obtain_dep ⟨aw,r,hr,rp,hit⟩ := (cut a).mp ha
  refine ⟨r,hr,rp,a,aw,hit,?_⟩
  intro s hs sr y hy sy
  exact least y ((cut y).mpr ⟨hy,s,hs,tab.trans s r p hs hr hp sr rp,sy⟩)

include Z in
theoremₛ clean (hw : M.IsOmega w) (tab : Table M w D V H) :
    ∃ K, Decisions_d M w D V K ∧ ∀ i x p, Mark_d M K i x p → Mark_d M H i x p := by
  obtainₛ U,sq := ⟪w × w⟫ using pairs
  obtainₛ W,rect := ⟪U × D⟫ using pairs
  obtainₛ K,cut := ⟪t ∈ W | ∃ a i x p, kpair_sat_l(t,a,p) ∧ kpair_sat_l(a,i,x) ∧
    fixed_sat_l(w,D,V,H,i,x,p)⟫
  have pack : Packed_d M w D K := by
    intro t ht
    obtain_dep ⟨a,ha,p,hp,code⟩ := (rect t).mp ((cut t).mp ht).1
    exact ⟨a,p,hp,code,(sq a).mp ha⟩
  have law i x p : Mark_d M K i x p ↔
      M.mem i w ∧ M.mem x w ∧ M.mem p D ∧ Fixed_d M w D V H i x p := by
    constructor
    · intro hit
      obtain ⟨hi,hx,hp⟩ := coordinates pack hit
      obtain_dep ⟨a,tag,t,code,ht⟩ := hit
      obtain_dep ⟨_,b,j,y,q,atq,by',h⟩ := (cut t).mp ht
      obtain ⟨rfl,rfl⟩ := pairs.injective code atq
      obtain ⟨rfl,rfl⟩ := pairs.injective tag by'
      exact ⟨hi,hx,hp,h⟩
    rintro ⟨hi,hx,hp,h⟩
    obtain_dep ⟨a,tag⟩ := pairs.total i x
    obtain_dep ⟨t,code⟩ := pairs.total a p
    exact ⟨a,tag,t,code,(cut t).mpr ⟨(rect t).mpr ⟨a,(sq a).mpr ⟨i,hi,x,hx,tag⟩,
      p,hp,code⟩,a,i,x,p,code,tag,h⟩⟩
  refine ⟨K,⟨pack,?_,?_,?_⟩,fun i x p h => ((law i x p).mp h).2.2.2.1⟩
  · intro p hp i hi
    obtain_dep ⟨q,hq,qp,x,hx,good⟩ := lock Z tab hp hi
    exact ⟨q,hq,qp,x,hx,(law i x q).mpr ⟨hi,hx,hq,good⟩⟩
  · intro p hp q hq qp i x h
    obtain ⟨hi,hx,_,hit,first⟩ := (law i x p).mp h
    exact (law i x q).mpr ⟨hi,hx,hq,tab.down p q hp hq qp i x hit,
      fun r hr rq => first r hr (tab.trans r q p hr hq hp rq qp)⟩
  intro p hp i x y hx hy
  obtain ⟨_,xw,_,a,u⟩ := (law i x p).mp hx
  obtain ⟨_,yw,_,b,v⟩ := (law i y p).mp hy
  rcases (hw.isOrdinal kp).compare_eq_l Z.1 xw yw with eq | lt | gt
  · exact eq
  · exact (v p hp (tab.refl p hp) x xw a lt).elim
  exact (u p hp (tab.refl p hp) y yw b gt).elim

end RandomCode
end InfinitaryCombinatorics.CountableSupport
