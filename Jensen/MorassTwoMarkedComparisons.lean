import MorassTwoProgressChain

/-! # From pairwise comparisons to one coherent family

The product of two comparisons is a comparison. Uniqueness at
the target gives the exact graph required by the transport law.
The missing points of any prior comparison are below the next cut.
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

namespace Comparisons
variable (ctx : Comparisons Z D θ i X Q S R)
include ctx

theoremₛ transport : Transport Z D θ S R := by
  refine ⟨ctx.toLimit,?_,?_,?_,?_,?_⟩
  · intro a m
    obtain ⟨_,r⟩ := (ctx.marks a).mp m
    exact (ctx.at_mark r).1
  · intro l lt
    obtain ⟨_,_,la,r⟩ := ctx.high _ lt
    exact ⟨_,ctx.mark r,la⟩
  · intro a b ma mb ab
    obtain ⟨_,u⟩ := (ctx.marks a).mp ma
    obtain ⟨_,v⟩ := (ctx.marks b).mp mb
    exact ctx.comparison u v ab
  · intro a b f ma mb m
    obtain ⟨_,u⟩ := (ctx.marks a).mp ma
    obtain ⟨_,v⟩ := (ctx.marks b).mp mb
    exact ((ctx.read u v).mp m).leg
  intro a b c f g h ma mb mc fg gh fh
  obtain ⟨_,u⟩ := (ctx.marks a).mp ma
  obtain ⟨_,v⟩ := (ctx.marks b).mp mb
  obtain ⟨_,w⟩ := (ctx.marks c).mp mc
  exact ((ctx.read u v).mp fg).product ((ctx.read v w).mp gh) ((ctx.read u w).mp fh)
    ctx.toStage (ctx.at_mark w).1 ctx.labels (ctx.at_mark w).2.2.2

theoremₛ freeze : FrozenGaps_d S R := by
  intro a ma b mb c mc f g u v
  obtain ⟨_,p⟩ := (ctx.marks a).mp ma
  obtain ⟨_,q⟩ := (ctx.marks b).mp mb
  obtain ⟨_,r⟩ := (ctx.marks c).mp mc
  exact ((ctx.read p q).mp u).freezes ctx.toStage (ctx.at_mark q).1 ctx.labels
    (ctx.at_mark q).2.2.2 ((ctx.read q r).mp v)

theoremₛ row_bounds : RowBounds_d D S R := by
  intro a ma
  obtain ⟨_,p⟩ := (ctx.marks a).mp ma
  obtain ⟨b,_,ab,q⟩ := ctx.high _ (ctx.at_mark p).1
  obtain ⟨f,m⟩ := ctx.comparison p q ab
  obtain ⟨z,h,t⟩ := ((ctx.read p q).mp m).bounded
  exact ⟨b,ctx.mark q,f,z,m,h,t⟩

end Comparisons

end InfinitaryCombinatorics.Jensen.MorassTwo
