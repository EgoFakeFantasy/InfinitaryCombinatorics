import MorassTwoSliceTable

/-! # Continuity of collapsed initial sections

An element of a limit section already arrived strictly before the limit. Its two
ranks at those times give the required entry in the comparison graph.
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

namespace SliceTable

variable (ctx : SliceTable Z δ r Γ B)
include ctx

theoremₛ covers (jg : M.mem j Γ) (lim : M.IsLimitOrdinal j)
    (cj : Cell_d B j b C) (zb : M.mem z b) :
    ∃ i t d, Map_d B i j t ∧ Rd_entry_d d z t := by
  obtain ⟨_,_,p⟩ := (ctx.read _ jg _ _ cj).1
  obtain ⟨x,e⟩ := p.2.2.onto _ zb
  obtain ⟨xd,y,yj,xy⟩ := (p.1 _).mp (p.2.2.function.bound_l e).1
  obtain ⟨i,ij,yi⟩ := lim.2.2 _ yj
  obtain ⟨_,m⟩ := ctx.leg jg ij
  obtain ⟨_,_,_,q⟩ := RankSlice_d.make Z ctx.od r i
  obtain ⟨_,_,u⟩ := q.2.2.function.2.1 _ ((q.1 _).mpr ⟨xd,y,yi,xy⟩)
  have c := ((ctx.maps jg ij).mp m).read Z q p
  exact ⟨_,_,_,m,(c.2 _ _).mpr ⟨x,u,e⟩⟩

theoremₛ plan (sub : M.MemberSubset Γ θ) (n : NarrowLevels_d B Γ θ) :
    OrdinalPlan_d θ Γ B := by
  refine ⟨ctx.ord,sub,ctx.rows,n,fun _ jg _ => ctx.leg jg,?_,?_,?_,
    fun _ k lim _ _ c _ => ctx.covers k lim c⟩
  · intro j jg i t s p q
    exact ((ctx.maps jg p.1).mp p).unique Z ((ctx.maps jg q.1).mp q)
  · intro j jg i _ _ _ _ _ ci cj p
    obtain ⟨_,_,x⟩ := (ctx.read _ (ctx.ord.transitive _ jg _ p.1) _ _ ci).1
    obtain ⟨_,_,y⟩ := (ctx.read _ jg _ _ cj).1
    exact ((ctx.maps jg p.1).mp p).arrow Z x y
  intro k kg i j t s u p q v
  have jg := ctx.ord.transitive _ kg _ q.1
  exact ((ctx.maps jg p.1).mp p).product Z ((ctx.maps kg q.1).mp q) ((ctx.maps kg v.1).mp v)

theoremₛ below (ok : M.IsOrdinal κ) (kg : M.mem κ Γ) :
    SliceTable Z δ r κ B :=
  ⟨ctx.od,ok,⟨fun _ j => ctx.rows.cell (ctx.ord.transitive _ kg _ j),
    fun _ j _ _ _ _ => ctx.rows.eq (ctx.ord.transitive _ kg _ j)⟩,
    fun _ j => ctx.read _ (ctx.ord.transitive _ kg _ j)⟩

end SliceTable

end InfinitaryCombinatorics.Jensen.MorassTwo
