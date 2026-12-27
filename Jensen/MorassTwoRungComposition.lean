import MorassTwoRungLimit

/-! # Three simultaneous pullbacks on one upper leg

The action at the first moving coordinate is an actual horizontal
map. Together with the second point graph it transports the two marks
and every horizontal map between the source rows, with exact pullbacks.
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

set_predicate MarkedSquare_d / morassTwoMarkedSquare_m (D U i j x y z w f g p q s t) in M :=
  ⟪∃ a A b B m h d n, Cell_d(U,i,a,A) ∧ Cell_d(U,j,b,B) ∧
    Rail_d(U,i,x,z,j,y,w,m) ∧ LevelMap_d(a,b,m,h) ∧ TwinGap_d(h,x,y,z,w) ∧
    Leg_d(D,x,y,d) ∧ PointGraph_d(D,x,y,m,d) ∧ PointGraph_d(D,z,w,m,n) ∧
    MarkPullback_d(s,f,g,d) ∧ MarkPullback_d(t,p,q,n) ∧
    ∀ e, Leg_d(D,x,z,e) → ∃ r, Rung_d(D,U,i,x,z,e,j,y,w,r) ∧ Image_d(m,x,z,e,r) ∧
      MarkPullback_d(d,e,r,n)⟫

theoremₛ TwinGap_d.first_moves (twin : TwinGap_d f x y z w) (Z : M.Models ZF)
    (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) (af : Arrow_d a b f) : M.mem x y := by
  have xy := twin.2.2.2.1
  have ox := oa.mem (af.1.bound_l xy).1
  have oy := ob.mem (af.1.bound_l xy).2
  obtain ⟨_,e,t,ty,bound⟩ := (twin.2.2.2.2.2 _).mpr (.inl rfl)
  obtain rfl := af.eq e xy
  exact (Le_d.of_sub Z ox (oy.mem ty)
    (fun _ ux => bound _ ux _ (twin.2.2.1 _ ux))).inside oy ty

theoremₛ TwinArc_d.square (arc : TwinArc_d D U i j x y z w f g p q s t)
    (ctx : UpperDiagram Z D N U H) (jh : M.mem j H) :
    MarkedSquare_d D U i j x y z w f g p q s t := by
  obtain ⟨a,A,b,B,m,h,ci,cj,l,lev,gap,⟨d,pg,u⟩,n,pn,v⟩ := arc
  have ih := ctx.ord.transitive _ jh _ l.1
  have xy := gap.first_moves Z (ctx.stages.ord ih ci) (ctx.stages.ord jh cj) lev.1
  have xa : Le_d x a := .inr (lev.1.fn.bound_l gap.2.2.2.1).1
  have yn := ctx.low.down (ctx.bound _ jh _ _ cj) (lev.1.fn.bound_l gap.2.2.2.1).2
  have rail : Rail_d U i x z j y w m :=
    ⟨l,gap.1,⟨_,_,ci,(lev.1.fn.bound_l gap.2.2.2.2.1).1⟩,pg.1,pn.1⟩
  obtain ⟨_,_,_,leg,_,first⟩ := ctx.first_move jh ci l xa
    (fun _ ux => lev.level (gap.2.2.1 _ ux)) pg.1 xy
  obtain rfl := pg.eq_of_first ((ctx.stages.row jh cj).map ci l) ctx.low xa leg yn first
  refine ⟨a,A,b,B,m,h,d,n,ci,cj,rail,lev,gap,leg,pg,pn,u,v,?_⟩
  intro e ex
  obtain ⟨r,p₀⟩ := rail.carry ctx jh ex
  exact ⟨r,p₀,p₀.image ctx jh rail,p₀.pullback ctx jh rail pg pn⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
