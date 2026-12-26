import MorassTwoTraceOrder
import MorassTwoStatement
import MorassSmallClub
import MorassUniformStage

/-! # Simultaneous closure of level and point requests

Fix the target level κ in a genuine upper table. Follow the points
of D at κ into the initial segment below α in the independent diagram V,
where α is the width of D at κ. Only small source rows are enumerated.
Neither a sequence of external choices nor a top-row enumeration is used.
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

structure TraceComparison (Z : M.Models ZF) (ω κ θ α D U V h H N : M.Domain) : Prop where
  base : Base Z ω κ
  top : LimitRow Z D U H κ θ N
  below : M.mem κ θ
  upperLow : Low_d κ U
  lower : Stage Z D h
  lowerMem : M.mem κ h
  lowerLow : Low_d κ D
  width : ∃ A, Cell_d D κ α A
  other : Stage Z V H
  mark : Pt_d V κ α

set_predicate TraceStep_d / morassTwoTraceStep_m (D U V κ α i j) in M :=
  ⟪SeenPair_d(U,j,κ,κ,i) ∧
    ∀ v, RowTrace_d(D,U,i,κ,κ,v) → BelowTrace_d(V,j,κ,α,v)⟫

set_predicate TraceClosed_d / morassTwoTraceClosed_m (D U V κ α i) in M :=
  ⟪i ∈ κ ∧ Formula.satisfies_isLimitOrdinal_iff(i) ∧
    (∀ t ∈ i, SeenPair_d(U,i,κ,κ,t)) ∧
    ∀ v, RowTrace_d(D,U,i,κ,κ,v) → BelowTrace_d(V,i,κ,α,v)⟫

namespace TraceComparison
variable (ctx : TraceComparison Z ω κ θ α D U V h H N)
include ctx

theoremₛ label (p : Label_d D κ v) : M.mem v α := by
  obtain ⟨_,c⟩ := ctx.width
  exact ctx.lower.point ctx.lowerMem c p

theoremₛ previous (ci : Cell_d U i a A) (fi : Leg_d U i κ f) (xa : M.mem x a)
    (xk : Level_d f x κ) :
    ∃ j, M.mem j κ ∧ ∀ v, RowTrace_d D U i κ κ v → BelowTrace_d V j κ α v := by
  let I := pairs Z
  have xκ := ctx.base.ord.transitive _ (ctx.upperLow _ fi.1 _ _ ci) _ xa
  obtain ⟨w,B,dx⟩ := ctx.lower.cell (ctx.lower.down ctx.lowerMem xκ)
  have wk := ctx.lowerLow _ xκ _ _ dx
  have m := (ctx.top.stages.row ctx.top.mem ctx.top.cell).map ci fi
  obtainₛ T, un := ⟪w ∪ κ⟫
  obtainₛ R, _rel, read := ⟪u, j ∈ T |
    ∃ v, Point_d(f,x,u,v) ∧ BelowTrace_d(V,j,κ,α,v)⟫ using I
  obtain ⟨j,jk,all⟩ := ctx.base.stage_of_table un read (few_mem Z wk) (by
    intro u uw
    have lu : Label_d D x u := ⟨w,B,dx,uw⟩
    obtain ⟨v,hv,uv,_⟩ := m.fn.point (.inr xa) xk lu
    obtain ⟨b,E,ck,ab⟩ := ctx.mark
    have vb := (ctx.other.row ctx.top.mem ck).1.transitive _ ab _ (ctx.label hv)
    obtain ⟨l,lk,hit⟩ := BelowTrace_d.exists_stage ctx.other ctx.top.mem ctx.top.lim
      ctx.mark (show Pt_d V κ v from ⟨b,E,ck,vb⟩)
    exact ⟨l,lk,v,uv,hit⟩) (by
    rintro _ _ _ _ _ lk jl ⟨v,uv,p⟩
    exact ⟨v,uv,p.later ctx.other ctx.top.mem jl lk⟩)
  refine ⟨j,jk,?_⟩
  intro v p
  obtain ⟨u,lu,uv⟩ := ctx.top.read_trace ci fi xa xk p
  obtain ⟨v',uv',q⟩ := all u (ctx.lower.point (ctx.lower.down ctx.lowerMem xκ) dx lu)
  exact m.point_eq (.inr xa) lu uv' uv ▸ q

theoremₛ step (ik : M.mem i κ) : ∃ j, M.mem j κ ∧ TraceStep_d D U V κ α i j := by
  obtain ⟨j,jk,req⟩ := ctx.top.pair ctx.below
    ((ctx.top.stages.ord ctx.top.mem ctx.top.cell).transitive _ ctx.below _ ik)
  by_cases q : ∃ v, RowTrace_d D U i κ κ v
  · obtain ⟨_,a,A,f,x,_,ci,fi,xa,xk,_⟩ := q
    obtain ⟨l,lk,c⟩ := ctx.previous ci fi xa xk
    obtain ⟨n,nk,jn,ln⟩ := higher Z ctx.base.lim jk lk
    exact ⟨n,nk,ctx.top.pair_mono req jn nk,fun v p =>
      (c v p).later ctx.other ctx.top.mem ln nk⟩
  exact ⟨j,jk,req,fun v p => (q ⟨v,p⟩).elim⟩

theoremₛ club : ∃ C, Oc_club_d κ C ∧ ∀ i, M.mem i C → TraceClosed_d D U V κ α i := by
  let I := pairs Z
  obtainₛ R, _rel, read := ⟪i, j ∈ κ | TraceStep_d(D,U,V,κ,α,i,j)⟫ using I
  obtain ⟨C,hc,close⟩ := ctx.base.closure_points read fun _ ik => ctx.step ik
  refine ⟨C,hc,?_⟩
  intro i ic
  obtain ⟨ik,lim,h⟩ := close _ ic
  refine ⟨ik,lim,?_,?_⟩
  · intro t ti
    obtain ⟨j,ji,req,_⟩ := h _ ti
    exact ctx.top.pair_mono req ji ik
  intro v p
  obtain ⟨t,ti,q⟩ := ctx.top.earlier_trace lim p
  obtain ⟨j,ji,_,bound⟩ := h _ ti
  exact (bound v q).later ctx.other ctx.top.mem ji ik

end TraceComparison

end InfinitaryCombinatorics.Jensen.MorassTwo
