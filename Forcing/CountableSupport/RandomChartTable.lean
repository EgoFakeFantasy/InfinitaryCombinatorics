import RandomFactor

/-! Sending a functional dense decision table along a partial chart. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomPreservation RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs

local_alias "mark" => Bounding.Mark_d M
local_alias "tagged" => RandomTree.Tag_d M
variable {Ω : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B Ω
variable {π : M.Domain}

section
variable (M : Structure.{u})

/-- All old marks survive. This direction is important since the
answer will be pulled back from the factor to an old table. -/
set_predicate Retains_d / retains_m (D π H K) in M :=
  ⟪∀ p ∈ D, ∀ v, entry_sat_l(p,v,π) → ∀ i x,
    Bounding.mark_sat_l(H,i,x,p) → Bounding.mark_sat_l(K,i,x,v)⟫

set_predicate Inherited_d / inherited_m (D π H T z) in M :=
  ⟪∃ a i x r, kpair_sat_l(z,a,r) ∧ kpair_sat_l(a,i,x) ∧
    ∃ p ∈ D, ∃ v, entry_sat_l(p,v,π) ∧ entry_sat_l(r,v,T) ∧ Bounding.mark_sat_l(H,i,x,p)⟫
end

include Z in
/-- Downward closure of all projected decisions is a decision table
if the labels are dense and are coherent on compatible images. -/
theoremₛ inherited (O : Cond_order_d M A T A)
    (coords : ∀ p, M.mem p D → ∀ v, ent p v π → M.mem v A ∧
      ∀ i x, mark H i x p → M.mem i w ∧ M.mem x w)
    (dense : ∀ r, M.mem r A → ∀ i, M.mem i w →
      ∃ p v x, M.mem p D ∧ ent p v π ∧ ent v r T ∧ M.mem x w ∧ mark H i x p)
    (compat : ∀ p q u v, M.mem p D → M.mem q D → ent p u π → ent q v π →
      Cmp_d M A T A u v → ∀ i x y, mark H i x p → mark H i y q → x = y) :
    ∃ K, Decisions_d M w A T K ∧ Retains_d M D π H K := by
  obtainₛ W,sq := ⟪w × w⟫ using pairs
  obtainₛ P,pr := ⟪W × A⟫ using pairs
  obtainₛ K,cut := ⟪z ∈ P | Inherited_d(D,π,H,T,z)⟫
  have pack : Packed_d M w A K := by
    intro z hz
    obtain_dep ⟨a,ha,r,hr,ar⟩ := (pr z).mp ((cut z).mp hz).1
    exact ⟨a,r,hr,ar,(sq a).mp ha⟩
  have law i x r : mark K i x r ↔ M.mem r A ∧
      ∃ p v, M.mem p D ∧ ent p v π ∧ ent r v T ∧ mark H i x p := by
    constructor
    · intro h
      have hr := (coordinates pack h).2.2
      obtain_dep ⟨a,ax,z,ar,hz⟩ := h
      obtain_dep ⟨_,c,j,y,u,cu,jy,p,hp,v,pv,uv,hit⟩ := (cut z).mp hz
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M ar cu
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M ax jy
      exact ⟨hr,p,v,hp,pv,uv,hit⟩
    rintro ⟨hr,p,v,hp,pv,rv,hit⟩
    obtain ⟨hi,hx⟩ := (coords p hp v pv).2 i x hit
    obtain_dep ⟨a,ax⟩ := (pairs).total i x
    obtain_dep ⟨z,ar⟩ := (pairs).total a r
    exact ⟨a,ax,z,ar,(cut z).mpr ⟨(pr z).mpr ⟨a,(sq a).mpr ⟨i,hi,x,hx,ax⟩,r,hr,ar⟩,
      a,i,x,r,ar,ax,p,hp,v,pv,rv,hit⟩⟩
  refine ⟨K,⟨pack,?_,?_,?_⟩,?_⟩
  · intro r hr i hi
    obtain_dep ⟨p,v,x,hp,pv,vr,hx,hit⟩ := dense r hr i hi
    have hv := (coords p hp v pv).1
    exact ⟨v,hv,vr,x,hx,(law i x v).mpr ⟨hv,p,v,hp,pv,O.refl v hv,hit⟩⟩
  · intro r hr s hs sr i x m
    obtain_dep ⟨_,p,v,hp,pv,rv,hit⟩ := (law i x r).mp m
    exact (law i x s).mpr ⟨hs,p,v,hp,pv,O.trans s r v hs hr (coords p hp v pv).1 sr rv,hit⟩
  · intro r hr i x y mx my
    obtain_dep ⟨_,p,u,hp,pu,ru,hx⟩ := (law i x r).mp mx
    obtain_dep ⟨_,q,v,hq,qv,rv,hy⟩ := (law i y r).mp my
    exact compat p q u v hp hq pu qv
      ⟨r,⟨hr,fun e => KP.mem_irrefl_d kp A (e ▸ hr),ru⟩,rv⟩ i x y hx hy
  intro p hp v pv i x hit
  have hv := (coords p hp v pv).1
  exact (law i x v).mpr ⟨hv,p,v,hp,pv,O.refl v hv,hit⟩

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
