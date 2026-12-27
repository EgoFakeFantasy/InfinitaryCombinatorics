import MorassTwoNaturalSquare

/-! # Following two strict coordinates of one upper leg

The higher coordinate is strictly below the source top. Its target
therefore determines the restriction of the upper leg through both
coordinates. In particular it determines the action on every arrow
between them.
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

set_predicate Rail_d / morassTwoRail_m (U i x z j y w m) in M :=
  ⟪Leg_d(U,i,j,m) ∧ x ∈ z ∧ Pt_d(U,i,z) ∧ Level_d(m,x,y) ∧ Level_d(m,z,w)⟫

set_predicate Rung_d / morassTwoRung_m (D U i x z e j y w r) in M :=
  ⟪Leg_d(D,x,z,e) ∧ Leg_d(D,y,w,r) ∧
    ∃ m, Rail_d(U,i,x,z,j,y,w,m) ∧ Image_d(m,x,z,e,r)⟫

theoremₛ TwinLink_d.rail (c : TwinLink_d U i j x y z w) :
    ∃ m, Rail_d U i x z j y w m := by
  obtain ⟨_,_,_,_,_,_,ci,_,leg,lev,twin⟩ := c
  have e := twin.2.2.2.2.1
  exact ⟨_,leg,twin.1,⟨_,_,ci,(lev.1.fn.bound_l e).1⟩,
    lev.level twin.2.2.2.1,lev.level e⟩

namespace Rail_d
variable (rail : Rail_d U i x z j y w m) (ctx : UpperDiagram Z D N U H) (jh : M.mem j H)
include rail ctx jh

theoremₛ src (ci : Cell_d U i a A) : M.mem z a := by
  obtain ⟨_,_,c,h⟩ := rail.2.2.1
  exact (ctx.stages.1.eq (ctx.ord.transitive _ jh _ rail.1.1) c ci).1 ▸ h

theoremₛ bounds (ci : Cell_d U i a A) (cj : Cell_d U j b B) :
    M.mem z a ∧ M.mem w b ∧ M.mem y w := by
  have za := rail.src ctx jh ci
  have em := (ctx.stages.row jh cj).map ci rail.1
  exact ⟨za,em.lt za rail.2.2.2.2,
    em.2.1.2.1 _ _ _ _ rail.2.1 (.inr za) rail.2.2.2.1 rail.2.2.2.2⟩

theoremₛ target : Pt_d U j w := by
  obtain ⟨_,_,cj⟩ := ctx.stages.1.cell jh
  obtain ⟨_,_,ci,_⟩ := rail.2.2.1
  exact ⟨_,_,cj,(rail.bounds ctx jh ci cj).2.1⟩

theoremₛ source_eq (u : Rail_d U i x' z' j y w n) : x = x' ∧ z = z' := by
  obtain ⟨_,_,ci,za⟩ := rail.2.2.1
  have oa := ctx.stages.ord (ctx.ord.transitive _ jh _ rail.1.1) ci
  have az := u.src ctx jh ci
  have eq (a b c) := ctx.stages.agreement Z ctx.ord jh _ rail.1.1 _ _ _ _ a b c ci rail.1 u.1
  exact ⟨(eq _ _ _ (oa.transitive _ za _ rail.2.1) (oa.transitive _ az _ u.2.1)
    rail.2.2.2.1 u.2.2.2.1).1,(eq _ _ _ za az rail.2.2.2.2 u.2.2.2.2).1⟩

theoremₛ through (u : Rail_d U i x' z' j y' w n) : z = z' ∧ Equal_d D z m n := by
  obtain ⟨_,_,ci,za⟩ := rail.2.2.1
  exact ctx.stages.agreement Z ctx.ord jh _ rail.1.1 _ _ _ _ _ _ _
    ci rail.1 u.1 za (u.src ctx jh ci) rail.2.2.2.2 u.2.2.2.2

theoremₛ carry (leg : Leg_d D x z e) : ∃ r, Rung_d D U i x z e j y w r := by
  obtain ⟨_,_,ci,za⟩ := rail.2.2.1
  obtain ⟨_,_,cj⟩ := ctx.stages.1.cell jh
  have em := (ctx.stages.row jh cj).map ci rail.1
  obtain ⟨r,l,s,_⟩ := em.fn.image (.inr za) rail.2.2.2.1 rail.2.2.2.2 leg
  exact ⟨r,leg,l,m,rail,s⟩

end Rail_d

end InfinitaryCombinatorics.Jensen.MorassTwo
