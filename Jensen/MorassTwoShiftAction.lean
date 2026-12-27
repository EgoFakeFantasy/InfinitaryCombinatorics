import MorassTwoShiftProduct

/-! # The unique ordinary arrow at a shifting level

The graph is determined on its entire domain by upper agreement.
It may be read with a different representative of the upper leg.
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

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

set_predicate ShiftAction_d / morassTwoShiftAction_m (D U i x j y f) in M :=
  ⟪ShiftLeg_d(U,i,j,x,y) ∧ Map_d(D,x,y,f) ∧
    ∃ m, Leg_d(U,i,j,m) ∧ Level_d(m,x,y) ∧ First_d(D,x,f,m)⟫

theoremₛ ShiftLeg_d.action (l : ShiftLeg_d U i j x y) (ctx : UpperDiagram Z D N U H)
    (jh : M.mem j H) (xy : M.mem x y) : ∃ f, ShiftAction_d D U i x j y f := by
  obtain ⟨_,_,_,f,_,m,t⟩ := l.pivot ctx jh xy
  exact ⟨f,l,t.2.2.1,_,m,t.2.1,t.2.2.2.2⟩

theoremₛ ShiftAction_d.dest (m : ShiftAction_d D U i x j y f)
    (ctx : UpperDiagram Z D N U H) (jh : M.mem j H) : M.mem y N := by
  obtain ⟨_,_,c,l⟩ := m.1.at_rows.2.2
  exact ctx.low.down (ctx.bound _ jh _ _ c) l

theoremₛ ShiftAction_d.copy (m : ShiftAction_d D U i x j y f)
    (ctx : UpperDiagram Z D N U H) (jh : M.mem j H)
    (low : Copies_d N D E) (up : Copies_d H U V) : ShiftAction_d E V i x j y f := by
  have yn := m.dest ctx jh
  obtain ⟨s,p,_,l,v,t⟩ := m
  refine ⟨s.copy ctx.ord jh up,low.leg yn p,_,up.leg jh l,v,?_⟩
  rintro u w ⟨_,_,c,b⟩ e
  exact t _ _ ⟨_,_,(low _ (ctx.low.down yn p.1) _ _).mp c,b⟩ e

theoremₛ ShiftAction_d.unique (m : ShiftAction_d D U i x j y f)
    (n : ShiftAction_d D U i x j y g)
    (ctx : UpperDiagram Z D N U H) (jh : M.mem j H) : f = g := by
  have yn := m.dest ctx jh
  have xn := ctx.low.down yn m.2.1.1
  obtain ⟨_,_,ci,xa⟩ := m.1.at_rows.2.1
  obtain ⟨_,_,cj⟩ := ctx.stages.1.cell jh
  obtain ⟨_,_,cx⟩ := ctx.low.cell xn
  obtain ⟨_,_,cy⟩ := ctx.low.cell yn
  obtain ⟨_,a,_,p,l,r⟩ := m
  obtain ⟨_,b,_,q,t,s⟩ := n
  have e := (ctx.stages.agreement Z ctx.ord jh _ p.1 _ _ _ _ _ _ _ ci p q xa xa l t).2
  apply graph_eq Z (ctx.low.arrow yn cx cy a).fn (ctx.low.arrow yn cx cy b).fn
  intro u v w uv uw
  have lab := (ctx.low.bounds yn a uv).1
  exact ((ctx.stages.row jh cj).map ci q).point_eq (.inr xa) lab
    (e.2.1 _ _ _ (.inl rfl) lab (r _ _ lab uv)) (s _ _ lab uw)

end InfinitaryCombinatorics.Jensen.MorassTwo
