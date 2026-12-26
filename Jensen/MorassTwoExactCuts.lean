import MorassTwoPivotLaw
import MorassTwoReflection

/-! # A club of exact cuts at the level κ

For any upper row at κ that goes above κ, trace the lower levels
seen together with κ through one incoming map. Each trace is small
and at a limit it is the union of the earlier traces. Close both
this trace and the previous endpoint function on the same club.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


theoremₛ LimitRow.earlier_pair (top : LimitRow Z D U H k c C)
    (lim : M.IsLimitOrdinal i) (p : SeenPair_d U i k y t) :
    ∃ j, M.mem j i ∧ SeenPair_d U j k y t := by
  obtain ⟨a,A,f,ci,l,⟨x,xa,xy⟩,u,ua,ut⟩ := p
  have ih := top.ord.transitive _ top.mem _ l.1
  have row : LimitRow Z D U H i a A := ⟨top.stages,top.ord,ih,lim,ci⟩
  obtain ⟨j,ji,b,B,g,cj,m,⟨r,rb,rx⟩,s,sb,su⟩ := row.pair xa ua
  obtain ⟨h,w,prod⟩ := ((top.stages.row top.mem top.cell).triple ji l.1 cj).1 _ _ m l
  exact ⟨j,ji,b,B,h,cj,w,⟨r,rb,prod.1 _ _ _ (.inr rb) rx xy⟩,
    s,sb,prod.1 _ _ _ (.inr sb) su ut⟩

structure HighRow (Z : M.Models ZF) (ω κ D N U H θ C : M.Domain) : Prop where
  base : Base Z ω κ
  diagram : UpperDiagram Z D N U H
  mem : M.mem κ H
  cell : Cell_d U κ θ C
  high : M.mem κ θ
  small : Low_d κ U

set_predicate CutStep_d / morassTwoCutStep_m (U κ i j) in M :=
  ⟪SeenPair_d(U,j,κ,κ,i) ∧ (∀ a A, Cell_d(U,i,a,A) → a ∈ j) ∧
    ∀ t ∈ κ, SeenPair_d(U,i,κ,κ,t) → t ∈ j⟫

set_predicate ExactCut_d / morassTwoExactCut_m (U κ i) in M :=
  ⟪i ∈ κ ∧ Formula.satisfies_isLimitOrdinal_iff(i) ∧
    (∀ j ∈ i, ∀ b B, Cell_d(U,j,b,B) → b ∈ i) ∧
    ∀ t ∈ κ, SeenPair_d(U,i,κ,κ,t) ↔ t ∈ i⟫

namespace HighRow
variable (ctx : HighRow Z ω κ D N U H θ C)
include ctx

theoremₛ top : LimitRow Z D U H κ θ C :=
  ⟨ctx.diagram.stages,ctx.diagram.ord,ctx.mem,ctx.base.lim,ctx.cell⟩

theoremₛ down (ik : M.mem i κ) : M.mem i H := ctx.diagram.ord.transitive _ ctx.mem _ ik

theoremₛ row : Transition_d D U κ θ := ctx.diagram.stages.row ctx.mem ctx.cell

theoremₛ ot : M.IsOrdinal θ := ctx.diagram.stages.ord ctx.mem ctx.cell

theoremₛ kn : M.mem κ N :=
  ctx.diagram.low.down (ctx.diagram.bound _ ctx.mem _ _ ctx.cell) ctx.high

theoremₛ bounds (ik : M.mem i κ) :
    ∃ j, M.mem j κ ∧ ∀ t, M.mem t κ → SeenPair_d U i κ κ t → M.mem t j := by
  let I := pairs Z
  by_cases e : ∃ t, SeenPair_d U i κ κ t
  · obtain ⟨_,a,A,f,ci,l,⟨x,xa,xk⟩,_⟩ := e
    have xκ := ctx.base.ord.transitive _ (ctx.small _ ik _ _ ci) _ xa
    have oa := ctx.diagram.stages.ord (ctx.down ik) ci
    have em := ctx.row.map ci l
    obtainₛ T, un := ⟪x ∪ κ⟫
    obtainₛ R, _rel, read := ⟪u, j ∈ T | ∃ v ∈ j, Level_d(f,u,v)⟫ using I
    obtain ⟨j,jk,all⟩ := ctx.base.stage_of_table un read (few_mem Z xκ) (by
      intro u ux
      obtain ⟨v,_,uv,_⟩ := em.fn.level (.inr (oa.transitive _ xa _ ux))
      have vk := em.2.1.2.1 _ _ _ _ ux (.inr xa) uv xk
      obtain ⟨r,rk,vr⟩ := ctx.base.lim.2.2 _ vk
      exact ⟨r,rk,v,vr,uv⟩) (by
      rintro _ _ _ _ _ qk rq ⟨v,vr,h⟩
      exact ⟨v,(ctx.base.ord.mem qk).transitive _ rq _ vr,h⟩)
    refine ⟨j,jk,?_⟩
    intro t tk p
    obtain ⟨u,ux,ut⟩ := ctx.top.pair_below ci l xa xk tk p
    obtain ⟨_,vj,uv⟩ := all _ ux
    exact em.level_eq (.inr (oa.transitive _ xa _ ux)) uv ut ▸ vj
  exact ⟨ω,ctx.base.wk,fun t _ h => (e ⟨t,h⟩).elim⟩

theoremₛ step (ik : M.mem i κ) : ∃ j, M.mem j κ ∧ CutStep_d U κ i j := by
  obtain ⟨a,A,ci⟩ := ctx.diagram.stages.1.cell (ctx.down ik)
  obtain ⟨p,pk,h⟩ := ctx.top.pair ctx.high (ctx.ot.transitive _ ctx.high _ ik)
  obtain ⟨q,qk,b⟩ := ctx.bounds ik
  obtain ⟨r,rk,pr,qr⟩ := higher Z ctx.base.lim pk qk
  obtain ⟨j,jk,rj,aj⟩ := higher Z ctx.base.lim rk (ctx.small _ ik _ _ ci)
  have oj := ctx.base.ord.mem jk
  exact ⟨j,jk,ctx.top.pair_mono h (oj.transitive _ rj _ pr) jk,fun _ _ d =>
    (ctx.diagram.stages.1.eq (ctx.down ik) ci d).1 ▸ aj,
    fun _ t m => oj.transitive _ (oj.transitive _ rj _ qr) _ (b _ t m)⟩

theoremₛ club : ∃ K, Oc_club_d κ K ∧ ∀ i, M.mem i K → ExactCut_d U κ i := by
  let I := pairs Z
  obtainₛ R, _rel, read := ⟪i, j ∈ κ | CutStep_d(U,κ,i,j)⟫ using I
  obtain ⟨K,q,t⟩ := ctx.base.closure_points read fun _ => ctx.step
  refine ⟨K,q,?_⟩
  intro i m
  obtain ⟨ik,lim,h⟩ := t _ m
  refine ⟨ik,lim,?_,?_⟩
  · intro j ji b B cj
    obtain ⟨_,l,_,c,_⟩ := h _ ji
    exact lim.1.transitive _ l _ (c _ _ cj)
  intro x xk
  constructor
  · intro p
    obtain ⟨_,u,s⟩ := ctx.top.earlier_pair lim p
    obtain ⟨_,l,_,_,c⟩ := h _ u
    exact lim.1.transitive _ l _ (c _ xk s)
  intro xi
  obtain ⟨j,ji,d,_⟩ := h _ xi
  exact ctx.top.pair_mono d ji ik

end HighRow

end InfinitaryCombinatorics.Jensen.MorassTwo
