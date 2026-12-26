import MorassTwoProjectTable
import MorassTwoInitialMaps

/-! # Products and common factors in the projected table

The projection loses the endpoint and the two lower actions.
All lifting here is existential. A level graph need not determine
an upper embedding.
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


structure Projection (Z : M.Models ZF) (D N U V H : M.Domain) : Prop where
  low : Stage Z D N
  ord : M.IsOrdinal H
  up : Stages_d D U H
  bound : NarrowLevels_d U H N
  view : Projects_d U V H

namespace Projection
variable (ctx : Projection Z D N U V H)
include ctx

theoremₛ cell (jh : M.mem j H) (cv : Cell_d V j b C) : ∃ B, Cell_d U j b B := by
  obtain ⟨_,_,q⟩ := ctx.up.1.cell jh
  obtain ⟨_,r⟩ := ctx.view.2.1 _ jh _ _ q
  obtain ⟨rfl,_⟩ := ctx.view.1.eq jh cv r
  exact ⟨_,q⟩

theoremₛ row (jh : M.mem j H) (cv : Cell_d V j b C) : Transition_d D U j b := by
  obtain ⟨_,q⟩ := ctx.cell jh cv
  exact ctx.up.row jh q

theoremₛ read (jh : M.mem j H) (ij : M.mem i j) (ci : Cell_d U i a A)
    (cv : Cell_d V j b C) :
    Rd_entry_d i f C ↔ ∃ m, Leg_d U i j m ∧ LevelMap_d a b m f := by
  obtain ⟨_,cj⟩ := ctx.cell jh cv
  apply Iff.trans _ (ctx.view.2.2 _ jh _ ij _ _ _ _ ci cj f)
  refine ⟨fun e => ⟨ij,_,_,cv,e⟩,?_⟩
  rintro ⟨_,_,_,t,m⟩
  exact (ctx.view.1.eq jh t cv).2 ▸ m

theoremₛ put (jh : M.mem j H) (ci : Cell_d U i a A)
    (cv : Cell_d V j b C) (p : Leg_d U i j m) :
    ∃ f, Rd_entry_d i f C ∧ LevelMap_d a b m f := by
  obtain ⟨_,cj⟩ := ctx.cell jh cv
  obtain ⟨f,l⟩ := ((ctx.up.row jh cj).map ci p).level_map Z
    (ctx.up.ord (ctx.ord.transitive _ jh _ p.1) ci) (ctx.up.ord jh cj)
  exact ⟨f,(ctx.read jh p.1 ci cv).mpr ⟨m,p,l⟩,l⟩

theoremₛ triangle (kh : M.mem k H) (ij : M.mem i j) (jk : M.mem j k)
    (vj : Cell_d V j b B) (vk : Cell_d V k c C) : Triangle_d i j B C := by
  have jh := ctx.ord.transitive _ kh _ jk
  have ik := (ctx.ord.mem kh).transitive _ jk _ ij
  obtain ⟨_,_,ci⟩ := ctx.up.1.cell (ctx.ord.transitive _ kh _ ik)
  obtain ⟨_,cj⟩ := ctx.cell jh vj
  have row := ctx.row kh vk
  have t := row.triple ij jk ci
  constructor
  · intro f g e d
    obtain ⟨l,p,u⟩ := (ctx.read jh ij ci vj).mp e
    obtain ⟨m,q,v⟩ := (ctx.read kh jk cj vk).mp d
    obtain ⟨n,r,s⟩ := t.1 _ _ p q
    obtain ⟨h,a,w⟩ := ctx.put kh ci vk r
    exact ⟨h,a,u.product v w (row.map ci r) s⟩
  intro h a
  obtain ⟨n,r,w⟩ := (ctx.read kh ik ci vk).mp a
  obtain ⟨l,m,p,q,s⟩ := t.2 _ r
  obtain ⟨f,e,u⟩ := ctx.put jh ci vj p
  obtain ⟨g,d,v⟩ := ctx.put kh cj vk q
  exact ⟨f,g,e,d,u.product v w (row.map ci r) s⟩

theoremₛ directed (kh : M.mem k H) (lim : M.IsLimitOrdinal k)
    (ik : M.mem i k) (vk : Cell_d V k c C) (e : Rd_entry_d i f C)
    (d : Rd_entry_d i g C) : Morass.Join_d V i k C f g := by
  obtain ⟨_,_,ci⟩ := ctx.up.1.cell (ctx.ord.transitive _ kh _ ik)
  obtain ⟨l,s,u⟩ := (ctx.read kh ik ci vk).mp e
  obtain ⟨m,t,v⟩ := (ctx.read kh ik ci vk).mp d
  have row := ctx.row kh vk
  obtain ⟨j,jk,ij,n,p,q,r,a,b,h,h'⟩ :=
    (row.limit lim).1 _ ik _ _ _ _ ci s t
  have jh := ctx.ord.transitive _ kh _ jk
  obtain ⟨_,_,cj⟩ := ctx.up.1.cell jh
  obtain ⟨_,vj⟩ := ctx.view.2.1 _ jh _ _ cj
  obtain ⟨_,x,w⟩ := ctx.put kh cj vk r
  obtain ⟨_,y,u'⟩ := ctx.put jh ci vj a
  obtain ⟨_,z,v'⟩ := ctx.put jh ci vj b
  exact ⟨j,jk,ij,_,_,_,_,_,vj,x,y,z,u'.product w u (row.map ci s) h,
    v'.product w v (row.map ci t) h'⟩

end Projection

end InfinitaryCombinatorics.Jensen.MorassTwo
