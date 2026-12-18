import RandomZero

/-! Inserting a single column without changing a decision table on earlier columns. -/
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
variable (M : Structure.{u}) in
set_predicate Insert_d / insert_m (J l H U T) in M :=
  ⟪∀ i x p, Bounding.mark_sat_l(T,i,x,p) ↔
    (entry_sat_l(i,l,J) ∧ Bounding.mark_sat_l(U,i,x,p)) ∨
    (¬ entry_sat_l(i,l,J) ∧ Bounding.mark_sat_l(H,i,x,p))⟫

include Z in
/-- Reserve exactly the next column for a new table. At any given
digit the combined name still charges just one clopen event. -/
theoremₛ insert_column (h : Decisions_d M w D V H) (u : Decisions_d M w D V U)
    (J l : M.Domain) : ∃ T, Decisions_d M w D V T ∧ Insert_d M J l H U T := by
  obtain_dep ⟨B,both⟩ := KP.exists_unionOfTwo kp H U
  obtainₛ T,cut := ⟪t ∈ B | ∃ a i x p, kpair_sat_l(t,a,p) ∧ kpair_sat_l(a,i,x) ∧
    ((entry_sat_l(i,l,J) ∧ t ∈ U) ∨ (¬ entry_sat_l(i,l,J) ∧ t ∈ H))⟫
  have law : Insert_d M J l H U T := by
    intro i x p
    constructor
    · rintro ⟨a,c,t,d,ht⟩
      obtain_dep ⟨_,a',i',x',p',d',c',ok⟩ := (cut t).mp ht
      obtain ⟨rfl,rfl⟩ := pairs.injective d d'
      obtain ⟨rfl,rfl⟩ := pairs.injective c c'
      exact ok.imp (fun v => ⟨v.1,a,c,t,d,v.2⟩) (fun v => ⟨v.1,a,c,t,d,v.2⟩)
    rintro (⟨yes,a,c,t,d,ht⟩ | ⟨no,a,c,t,d,ht⟩)
    · exact ⟨a,c,t,d,(cut t).mpr ⟨(both t).mpr (.inr ht),a,i,x,p,d,c,.inl ⟨yes,ht⟩⟩⟩
    exact ⟨a,c,t,d,(cut t).mpr ⟨(both t).mpr (.inl ht),a,i,x,p,d,c,.inr ⟨no,ht⟩⟩⟩
  refine ⟨T,⟨?_,?_,?_,?_⟩,law⟩
  · intro t ht
    exact ((both t).mp ((cut t).mp ht).1).elim (h.1 t) (u.1 t)
  · intro p hp i hi
    by_cases yes : ent i l J
    · obtain_dep ⟨q,hq,qp,x,hx,m⟩ := u.2.1 p hp i hi
      exact ⟨q,hq,qp,x,hx,(law i x q).mpr (.inl ⟨yes,m⟩)⟩
    obtain_dep ⟨q,hq,qp,x,hx,m⟩ := h.2.1 p hp i hi
    exact ⟨q,hq,qp,x,hx,(law i x q).mpr (.inr ⟨yes,m⟩)⟩
  · intro p hp q hq qp i x m
    exact (law i x q).mpr (((law i x p).mp m).imp
      (fun v => ⟨v.1,u.2.2.1 p hp q hq qp i x v.2⟩)
      (fun v => ⟨v.1,h.2.2.1 p hp q hq qp i x v.2⟩))
  intro p hp i x y hx hy
  rcases (law i x p).mp hx with ⟨a,r⟩ | ⟨a,r⟩ <;>
    rcases (law i y p).mp hy with ⟨c,s⟩ | ⟨c,s⟩
  · exact u.2.2.2 p hp i x y r s
  · exact (c a).elim
  · exact (a c).elim
  exact h.2.2.2 p hp i x y r s

theoremₛ restrict_column (part : Partition_d pairs w J) (mix : Insert_d M J l H U T)
    (hj : M.mem j l) (ij : ent i j J) (m : mark H i v p) : mark T i v p :=
  (mix i v p).mpr (.inr ⟨fun il => KP.mem_irrefl_d kp l (part.1.1.2 i j l ij il ▸ hj),m⟩)

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
