import MorassTwoMarkedTable

/-! # The common order guides the whole transport

Commuting squares propagate marks and their pullback clause
reflects them. The exact physical gap calculation ensures that
the marks include every discontinuity.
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

namespace MarkLine
variable (ctx : MarkLine Z D N U H J P A δ S R) (labels : MarkLabels_d P A G)
include ctx labels

theoremₛ guide (od : M.IsOrdinal δ) : OrderGuide_d D S R δ G := by
  refine ⟨od,?_,?_,?_,?_⟩
  · intro x a z u h
    obtain ⟨_,_,_,_,p⟩ := ctx.site a
    obtain ⟨_,⟨_,_,c,af⟩,ab⟩ := ctx.data p
    obtain ⟨_,e,d⟩ := (labels _ _ _ _ _ p _ _).mp h
    exact ⟨(ab.fn.bound_l e).2,_,_,c,(af.fn.bound_l d).2⟩
  · intro x a z u l v h r
    obtain ⟨_,_,_,_,p⟩ := ctx.site a
    obtain ⟨_,⟨_,_,_,af⟩,ab⟩ := ctx.data p
    obtain ⟨_,e,d⟩ := (labels _ _ _ _ _ p _ _).mp h
    obtain ⟨_,o,t⟩ := (labels _ _ _ _ _ p _ _).mp r
    exact (ab.strict e o).symm.trans (af.strict d t)
  · intro x a y b f m z u v c uv
    obtain ⟨_,_,_,_,p⟩ := ctx.site a
    obtain ⟨_,_,_,_,q⟩ := ctx.site b
    obtain ⟨_,at',mul,_,step⟩ := ctx.step p q m
    obtain ⟨_,dz,du⟩ := (labels _ _ _ _ _ p _ _).mp c
    obtain ⟨_,dl⟩ := at'.get ((ctx.data p).2.2.fn.bound_l dz).1
    obtain ⟨_,e⟩ := (ctx.data q).2.2.get (at'.fn.bound_l dl).2
    obtain rfl := (ctx.data p).2.2.eq dz (mul _ _ _ dl e)
    exact (labels _ _ _ _ _ q _ _).mpr ⟨_,e,step.1 _ _ _ _ du dl uv⟩
  intro x a y b f m u gap
  obtain ⟨_,_,_,_,p⟩ := ctx.site a
  obtain ⟨_,_,_,_,q⟩ := ctx.site b
  obtain ⟨_,at',_,_,step⟩ := ctx.step p q m
  obtain ⟨_,du,_,de,_⟩ := step.2.2.2 _ gap
  obtain ⟨_,e⟩ := (ctx.data p).2.2.get (at'.fn.bound_l de).1
  exact ⟨_,(labels _ _ _ _ _ p _ _).mpr ⟨_,e,du⟩⟩

theoremₛ pullback : PullbackMarks_d S R G := by
  intro x a y b f m z u v uv r
  obtain ⟨_,_,_,_,p⟩ := ctx.site a
  obtain ⟨_,_,_,_,q⟩ := ctx.site b
  obtain ⟨_,_,mul,_,step⟩ := ctx.step p q m
  obtain ⟨_,lz,lv⟩ := (labels _ _ _ _ _ q _ _).mp r
  obtain ⟨_,du,dl⟩ := step.2.1 _ _ _ uv lv
  exact (labels _ _ _ _ _ p _ _).mpr ⟨_,mul _ _ _ dl lz,du⟩

theoremₛ used : UsedMarks_d S G δ := by
  intro z
  constructor
  · intro m
    obtain ⟨_,_,_,_,_,_,p,dz⟩ := ctx.cone.2.2.2.2.2 _ m
    obtain ⟨_,⟨_,_,_,af⟩,ab⟩ := ctx.data p
    obtain ⟨_,du⟩ := af.get (ab.fn.bound_l dz).1
    exact ⟨_,ctx.mark p,_,(labels _ _ _ _ _ p _ _).mpr ⟨_,dz,du⟩⟩
  rintro ⟨_,a,_,r⟩
  obtain ⟨_,_,_,_,p⟩ := ctx.site a
  obtain ⟨_,dz,_⟩ := (labels _ _ _ _ _ p _ _).mp r
  exact ((ctx.data p).2.2.fn.bound_l dz).2

end MarkLine

end InfinitaryCombinatorics.Jensen.MorassTwo
