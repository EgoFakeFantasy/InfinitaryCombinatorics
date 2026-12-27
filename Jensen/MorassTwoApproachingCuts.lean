import MorassTwoLateChoice

/-! # Locating a split above an arbitrary earlier coordinate

A lower arrow ending at the limit has a representative at some
earlier stage. Factor it through a later stage. Agreement at the
right coordinate puts its source in the strict prefix of every
corresponding level map.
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

set_predicate InPrefix_d / morassTwoInPrefix_m (m z c) in M :=
  ⟪∃ b ∈ z, Level_d(m,b,c)⟫

set_predicate BeforeRails_d / morassTwoBeforeRails_m (U k ξ i c) in M :=
  ⟪∀ j x z y m, i ∈ j → Rail_d(U,j,x,z,k,y,ξ,m) → InPrefix_d(m,z,c)⟫

theoremₛ Rung_d.before_rails (origin : Rung_d D U i x z e k c ξ d)
    (ctx : UpperDiagram Z D N U H) (kh : M.mem k H) : BeforeRails_d U k ξ i c := by
  intro j _ _ _ m ij rail
  obtain ⟨_,_,_,_,out⟩ := origin.factor ctx kh ij rail.1.1
  obtain ⟨_,other,_⟩ := out.2.2
  obtain ⟨rfl,eq⟩ := other.through ctx kh rail
  exact ⟨_,other.2.1,eq.1 _ _ (.inr other.2.1) other.2.2.2.1⟩

theoremₛ UpperDiagram.before_rails (ctx : UpperDiagram Z D N U H) (kh : M.mem k H)
    (lim : M.IsLimitOrdinal k) (pt : Pt_d U k ξ) (lt : M.mem c ξ) :
    ∃ i, M.mem i k ∧ BeforeRails_d U k ξ i c := by
  obtain ⟨_,_,ck,t⟩ := id pt
  have xn := ctx.low.down (ctx.bound _ kh _ _ ck) t
  obtain ⟨_,_,cx⟩ := ctx.low.cell xn
  obtain ⟨_,v⟩ := (ctx.low.row xn cx).2.1
  obtain ⟨_,_,a,_⟩ := ctx.low.reaches xn _ lt _ ⟨_,_,cx,v⟩
  obtain ⟨_,_,_,_,r⟩ := ctx.rung_origin kh lim pt a
  obtain ⟨_,rail,_⟩ := r.2.2
  exact ⟨_,rail.1.1,r.before_rails ctx kh⟩

theoremₛ SplitRail_d.above (split : SplitRail_d U i x z j y w r)
    (ctx : UpperDiagram Z D N U H) (kh : M.mem k H) (rail : Rail_d U j y w k b ξ m)
    (before : BeforeRails_d U k ξ l c) (li : M.mem l i)
    (rw' : M.mem r w) (rv : Level_d m r v) : M.mem c v := by
  obtain ⟨n,p,bound⟩ := split
  obtain ⟨_,_,ci,za⟩ := p.2.2.1
  obtain ⟨_,_,cj,wa⟩ := rail.2.2.1
  obtain ⟨_,_,ck⟩ := ctx.stages.1.cell kh
  have jh := ctx.ord.transitive _ kh _ rail.1.1
  have ih := ctx.ord.transitive _ jh _ p.1.1
  have oa := ctx.stages.ord ih ci
  have row := ctx.stages.row kh ck
  obtain ⟨t,a,q⟩ := (row.triple p.1.1 rail.1.1 ci).1 _ _ p.1 rail.1
  have both : Rail_d U i x z k b ξ t :=
    ⟨a,p.2.1,p.2.2.1,
      q.1 _ _ _ (.inr (oa.transitive _ za _ p.2.1)) p.2.2.2.1 rail.2.2.2.1,
      q.1 _ _ _ (.inr za) p.2.2.2.2 rail.2.2.2.2⟩
  obtain ⟨_,uz,uc⟩ := before _ _ _ _ _ li both
  obtain ⟨_,_,uh,hc⟩ := q.level ((ctx.stages.row jh cj).map ci p.1) (row.map cj rail.1)
    (row.map ci a) (.inr (oa.transitive _ za _ uz)) uc
  exact (row.map cj rail.1).2.1.2.1 _ _ _ _ (bound _ uz _ uh)
    (.inr ((ctx.stages.ord jh cj).transitive _ wa _ rw')) hc rv

end InfinitaryCombinatorics.Jensen.MorassTwo
