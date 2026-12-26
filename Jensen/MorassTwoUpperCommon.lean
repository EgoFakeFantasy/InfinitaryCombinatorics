import MorassTwoProlongChoice

/-! # Triangles and common factors at a direct upper limit

Any two descriptions may be moved to one later row. The inclusion
from that row into the limit works as the common last factor for
both arrows. This argument applies at countable cofinality as well.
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


namespace DirectUpper
variable (ctx : DirectUpper Z D N U H θ W K C)
include ctx

theoremₛ move (jh : M.mem j H) (jk : M.mem j k) (kh : M.mem k H)
    (ci : Cell_d U i a A) (p : Leg_d U i j f) (r : DirectMap_d D U K C H θ i g)
    (copy : Prolong_d D a f g) : ∃ t', Leg_d U i k t' ∧ Prolong_d D a t' g := by
  obtain ⟨_,_,cj⟩ := ctx.old.1.cell jh
  obtain ⟨_,_,ck⟩ := ctx.old.1.cell kh
  have row := ctx.old.row kh ck
  have kn := ctx.stage.down ctx.tn (ctx.small kh ck)
  obtain ⟨h,m,inc⟩ := (ctx.pair kh jk cj ck).inclusion ctx.stage kn row cj
  obtain ⟨t',l,v⟩ := (row.triple p.1 jk ci).1 _ _ p m
  have oa := ctx.ot.mem (ctx.small (ctx.idx r) ci)
  have ef := (ctx.old.row jh cj).map ci p
  have op := inc.prolong ef v oa
  exact ⟨t',l,(op.back ef (row.map ci l) oa).chain copy⟩

theoremₛ later (ci : Cell_d U i a A) (r : DirectMap_d D U K C H θ i g)
    (sh : M.mem s H) : ∃ k, M.mem k H ∧ M.mem s k ∧
      ∃ f, Leg_d U i k f ∧ Prolong_d D a f g := by
  obtain ⟨j,jh,f,p,l⟩ := ctx.origin ci r
  obtain ⟨k,kh,jk,sk⟩ := higher Z ctx.lim jh sh
  exact ⟨k,kh,sk,ctx.move jh jk kh ci p r l⟩

theoremₛ pre (ci : Cell_d U i a A) (e : Leg_d U i j f) (r : DirectMap_d D U K C H θ j g) :
    ∃ h, DirectMap_d D U K C H θ i h ∧ Vertical_d D a f g h := by
  have jh := ctx.idx r
  obtain ⟨_,_,cj⟩ := ctx.old.1.cell jh
  obtain ⟨k,kh,n,l,p⟩ := ctx.origin cj r
  obtain ⟨_,_,ck⟩ := ctx.old.1.cell kh
  have row := ctx.old.row kh ck
  obtain ⟨_,h,v⟩ := (row.triple e.1 l.1 ci).1 _ _ e l
  obtain ⟨z,d,q⟩ := ctx.extend kh ci h
  exact ⟨z,d,p.post q ((ctx.old.row jh cj).map ci e) v (row.map cj l) (ctx.map cj r)
    (ctx.map ci d) (ctx.old.ord jh cj)⟩

theoremₛ factor (ci : Cell_d U i a A) (ij : M.mem i j) (jh : M.mem j H)
    (r : DirectMap_d D U K C H θ i h) :
    ∃ f g, Leg_d U i j f ∧ DirectMap_d D U K C H θ j g ∧ Vertical_d D a f g h := by
  obtain ⟨k,kh,jk,_,p,q⟩ := ctx.later ci r jh
  obtain ⟨_,_,cj⟩ := ctx.old.1.cell jh
  obtain ⟨_,_,ck⟩ := ctx.old.1.cell kh
  have row := ctx.old.row kh ck
  obtain ⟨f,_,l,m,v⟩ := (row.triple ij jk ci).2 _ p
  obtain ⟨g,d,s⟩ := ctx.extend kh cj m
  exact ⟨f,g,l,d,s.post q ((ctx.old.row jh cj).map ci l) v (row.map cj m) (ctx.map cj d)
    (ctx.map ci r) (ctx.old.ord jh cj)⟩

theoremₛ left (ih : M.mem i H) (ci : Cell_d U i a A) (e : Leg_d D a θ f) :
    ∃ m, DirectMap_d D U K C H θ i m ∧ Left_d D a θ f m := by
  obtain ⟨x,xt,r⟩ := ctx.direct e
  obtain ⟨j,jh,b,B,cj,xb⟩ := ctx.cofinal.2 _ xt
  obtain ⟨k,kh,ik,jk⟩ := higher Z ctx.lim ih jh
  obtain ⟨_,_,ck⟩ := ctx.old.1.cell kh
  have kn := ctx.stage.down ctx.tn (ctx.small kh ck)
  have xc := (ctx.stage.ord.mem kn).transitive _ (ctx.pair kh jk cj ck).1 _ xb
  have l := ctx.stage.raise_map (Initial.inclusions ctx.stage) kn xc r
  obtain ⟨_,m,s⟩ := (ctx.pair kh ik ci ck).2 _ l
  obtain ⟨g,d,p⟩ := ctx.extend kh ci m
  exact ⟨g,d,p.left s e⟩

theoremₛ inclusion (ih : M.mem i H) (ci : Cell_d U i a A) :
    ∃ m, DirectMap_d D U K C H θ i m ∧ Inclusion_d D a θ m := by
  have l := ctx.small ih ci
  have an' := ctx.stage.down ctx.tn l
  obtain ⟨_,_,ca⟩ := ctx.stage.cell an'
  obtain ⟨_,f,p⟩ := ctx.stage.fixed_map (Initial.inclusions ctx.stage) ctx.tn l ca
  obtain ⟨m,r,s⟩ := ctx.left ih ci f
  exact ⟨m,r,s.inclusion (ctx.map ci r) ctx.stage ctx.tn fun _ lab => p _ (ctx.stage.point an' ca lab)⟩

theoremₛ joint (ci : Cell_d U i a A) (p : DirectMap_d D U K C H θ i f)
    (q : DirectMap_d D U K C H θ i g) :
    ∃ k, M.mem k H ∧ M.mem i k ∧ ∃ h x y, DirectMap_d D U K C H θ k h ∧
      Leg_d U i k x ∧ Leg_d U i k y ∧ Vertical_d D a x h f ∧ Vertical_d D a y h g := by
  obtain ⟨j,jh,_,d,r⟩ := ctx.origin ci p
  obtain ⟨l,lh,_,e,s⟩ := ctx.origin ci q
  obtain ⟨k,kh,jk,lk⟩ := higher Z ctx.lim jh lh
  obtain ⟨x,u,n⟩ := ctx.move jh jk kh ci d p r
  obtain ⟨y,v,t'⟩ := ctx.move lh lk kh ci e q s
  obtain ⟨_,_,ck⟩ := ctx.old.1.cell kh
  obtain ⟨h,w,z⟩ := ctx.inclusion kh ck
  have row := ctx.old.row kh ck
  exact ⟨k,kh,u.1,h,x,y,w,u,v,n.vertical z (row.map ci u) (ctx.map ci p) (ctx.old.ord kh ck),
    t'.vertical z (row.map ci v) (ctx.map ci q) (ctx.old.ord kh ck)⟩

end DirectUpper

end InfinitaryCombinatorics.Jensen.MorassTwo
