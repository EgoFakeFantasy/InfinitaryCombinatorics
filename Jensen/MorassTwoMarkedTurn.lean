import MorassTwoAnchorLimit

/-! # The second move acts by postcomposition

When the first column is below the moving coordinate it is fixed.
The image of each horizontal leg into the moving coordinate is
therefore its composite with the prescribed point map.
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

theoremₛ SingleWitness_d.post (step : SingleWitness_d D U j k r w n l)
    (ctx : UpperDiagram Z D N U H) (kh : M.mem k H) (leg : Leg_d D y r e) :
    ∃ d, Rung_d D U j y r e k y w d ∧ Product_d e l d := by
  obtain ⟨_,_,_,_,_,cj,ck,m,s⟩ := step.2.2.2
  have rb := (m.1.fn.bound_l s.2.1).1
  have jh := ctx.ord.transitive _ kh _ step.1.1
  have yb := (ctx.stages.ord jh cj).transitive _ rb _ leg.1
  have yy := m.level (s.1 _ leg.1)
  have rw' := m.level s.2.1
  have rail : Rail_d U j y r k y w n := ⟨step.1,leg.1,⟨_,_,cj,rb⟩,yy,rw'⟩
  obtain ⟨_,v⟩ := rail.carry ctx kh leg
  have em := (ctx.stages.row kh ck).map cj step.1
  have fix := (ctx.old kh cj step.1 yb yb yy).2
  have rn := ctx.low.down (ctx.bound _ jh _ _ cj) rb
  refine ⟨_,v,?_⟩
  intro _ _ _ xy yz
  obtain ⟨a,b⟩ := ctx.low.bounds rn leg xy
  exact em.2.2.2 _ _ _ _ _ _ _ _ (.inr rb) leg xy (v.image ctx kh rail)
    (fix.2.1 _ _ (.inl rfl) a) (step.2.2.1 _ _ b yz)

set_predicate FollowsMark_d / morassTwoFollowsMark_m (s g h e) in M :=
  ⟪∀ a b x, rd_entry0_sat_l(a,b,s) → rd_entry0_sat_l(b,x,g) →
    ∃ y, rd_entry0_sat_l(a,y,h) ∧ rd_entry0_sat_l(x,y,e)⟫

theoremₛ TwinStart_d.horizontal (first : TwinStart_d D U i j x y z r f g p h s)
    (ctx : UpperDiagram Z D N U H) (jh : M.mem j H)
    (leg : Leg_d D x z e) (old : RowMark_d D x σ f) (new : RowMark_d D y β g)
    (as' : Arrow_d σ β s) (fe : Product_d f e p) :
    ∃ d, Rung_d D U i x z e j y r d ∧ FollowsMark_d s g h d := by
  obtain ⟨_,⟨_,_,ci,za⟩,⟨_,_,cj,rb⟩,m,d,u,act,_,change,pg,mul⟩ := first
  obtain ⟨_,lev,single⟩ := act.at_rows ctx jh ci cj
  have xy := lev.level single.2.1
  have rail : Rail_d U i x z j y r m := ⟨act.1,leg.1,⟨_,_,ci,za⟩,xy,pg.1⟩
  obtain ⟨_,v⟩ := rail.carry ctx jh leg
  have em := (ctx.stages.row jh cj).map ci act.1
  have ih := ctx.ord.transitive _ jh _ act.1.1
  have zn := ctx.low.down (ctx.bound _ ih _ _ ci) za
  have yn := act.action.dest ctx jh
  obtain ⟨_,_,cx,af⟩ := old
  obtain ⟨_,_,_,ag⟩ := new
  obtain ⟨_,_,_,_,cz,_,au⟩ := pg.2.2
  refine ⟨_,v,?_⟩
  intro _ _ _ ab bx
  obtain ⟨_,at'⟩ := af.get (as'.fn.bound_l ab).1
  have lab : Label_d D x _ := ⟨_,_,cx,(af.fn.bound_l at').2⟩
  obtain ⟨_,tx⟩ := ctx.low.get yn act.2.1 lab
  obtain rfl := ag.eq (change.1 _ _ _ _ at' ab tx) bx
  obtain ⟨_,tu⟩ := ctx.low.get zn leg lab
  have b' := (ctx.low.bounds zn leg tu).2
  obtain ⟨_,uy⟩ := au.get (ctx.low.point zn cz b')
  exact ⟨_,mul _ _ _ (fe _ _ _ at' tu) uy,
    em.2.2.2 _ _ _ _ _ _ _ _ (.inr za) leg tu (v.image ctx jh rail)
      (act.2.2.1 _ _ lab tx) (pg.2.1 _ _ b' uy)⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
