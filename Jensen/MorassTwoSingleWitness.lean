import MorassTwoPointGraph
import MorassTwoChangeStep

/-! # A single witness for the level and point actions

The two witnesses in ShiftAction may be different. Initial-segment agreement
lets us use the actual leg with one jump for both components.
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

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

set_predicate SingleWitness_d / morassTwoSingleWitness_m (D U i j x y m d) in M :=
  ⟪Leg_d(U,i,j,m) ∧ Map_d(D,x,y,d) ∧ First_d(D,x,d,m) ∧
    ∃ a A b B f, Cell_d(U,i,a,A) ∧ Cell_d(U,j,b,B) ∧ LevelMap_d(a,b,m,f) ∧ SingleGap_d(f,x,y)⟫

theoremₛ ShiftAction_d.witness (p : ShiftAction_d D U i x j y d)
    (ctx : UpperDiagram Z D N U H) (jh : M.mem j H) :
    ∃ m, SingleWitness_d D U i j x y m d := by
  obtain ⟨⟨_,_,_,_,m,_,ci,cj,l,v,t⟩,map,_,q,w,s⟩ := p
  have xa := (v.1.fn.bound_l t.2.1).1
  have same := (ctx.stages.agreement Z ctx.ord jh _ l.1 _ _ _ _ _ _ _
    ci q l xa xa w (v.level t.2.1)).2
  exact ⟨m,l,map,fun _ _ u e => same.2.1 _ _ _ (.inl rfl) u (s _ _ u e),
    _,_,_,_,_,ci,cj,v,t⟩

namespace SingleWitness_d
variable (p₀ : SingleWitness_d D U i j x y m d)
include p₀

theoremₛ action : ShiftAction_d D U i x j y d := by
  obtain ⟨l,r,s,_,_,_,_,_,ci,cj,v,t⟩ := p₀
  exact ⟨⟨_,_,_,_,_,_,ci,cj,l,v,t⟩,r,m,l,v.level t.2.1,s⟩

theoremₛ at_rows (ctx : UpperDiagram Z D N U H) (jh : M.mem j H)
    (ci : Cell_d U i a A) (cj : Cell_d U j b B) :
    ∃ f, LevelMap_d a b m f ∧ SingleGap_d f x y := by
  obtain ⟨l,_,_,_,_,_,_,_,u,v,k⟩ := p₀
  obtain ⟨rfl,_⟩ := ctx.stages.1.eq jh v cj
  obtain ⟨rfl,_⟩ := ctx.stages.1.eq (ctx.ord.transitive _ jh _ l.1) u ci
  exact ⟨_,k⟩

theoremₛ copy (ctx : UpperDiagram Z D N U H) (jh : M.mem j H)
    (low : Copies_d N D E) (up : Copies_d H U V) : SingleWitness_d E V i j x y m d := by
  have yn := p₀.action.dest ctx jh
  obtain ⟨l,r,s,_,_,_,_,_,ci,cj,v,t⟩ := p₀
  have ih := ctx.ord.transitive _ jh _ l.1
  refine ⟨up.leg jh l,low.leg yn r,?_,_,_,_,_,_,(up _ ih _ _).mpr ci,
    (up _ jh _ _).mpr cj,v,t⟩
  rintro _ _ ⟨_,_,c,u⟩ e
  exact s _ _ ⟨_,_,(low _ (ctx.low.down yn r.1) _ _).mp c,u⟩ e

end SingleWitness_d

end InfinitaryCombinatorics.Jensen.MorassTwo
