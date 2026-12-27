import MorassTwoMarkedCover

/-! # Bounds and gaps on the selected terminal maps

Every terminal range is bounded, since the first transition into
a later marked row already has a bound. Gaps transfer in both
directions through the old marking.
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
variable (ctx : MarkLine Z D N U H J P A δ S R)
  (out : CompletedTransport Z D N S R F C K)
include ctx out

theoremₛ end_bound (p₀ : MarkSite_d P A i x σ f b) (r : Rd_entry_d x m K) :
    RangeBound_d F N m := by
  obtain ⟨_,y,_,_,_,d,q,s⟩ := ctx.later p₀
  obtain ⟨_,_,_,⟨_,⟨_,_,c,z⟩,bound⟩,_⟩ := ctx.step p₀ q s
  obtain ⟨_,e⟩ := out.arrows.1 _ (ctx.mark q)
  have w : RangeBound_d F y d :=
    ⟨_,⟨_,_,(out.keep _ (ctx.line.sub _ (ctx.mark q)) _ _).mpr c,z⟩,bound⟩
  exact w.after out.front out.tj (out.earlier_map (ctx.mark p₀) (ctx.mark q) s)
    (out.last e) (out.last r) (out.arrows.2.2.2.1 _ _ _ _ _ s e r)

theoremₛ end_gap (p₀ : MarkSite_d P A i x σ f b) (r : Rd_entry_d x m K)
    (gap : ArrowGap_d m u) : ∃ d, Rd_entry_d d u f ∧ ArrowGap_d b d := by
  obtain ⟨_,a,_,s,l⟩ := (out.gap_iff r).mp gap
  obtain ⟨_,_,_,_,q⟩ := ctx.site a
  obtain ⟨_,at',mul,_,e⟩ := ctx.step p₀ q s
  obtain ⟨_,du,jump⟩ := e.2.2.2 _ l
  exact ⟨_,du,jump.lift_first at' (ctx.data q).2.2 (ctx.data p₀).2.2 (ctx.data q).1 mul⟩

theoremₛ end_change (od : M.IsOrdinal δ) (labels : MarkLabels_d P A G)
    (front : GuideFront_d F N S R G K δ h)
    (p₀ : MarkSite_d P A i x σ f b) (r : Rd_entry_d x m K) :
    MarkChange_d b f h m := by
  have l := labels _ _ _ _ _ p₀
  refine ⟨?_,?_,fun _ _ du gap => (out.gap_iff r).mpr (ctx.earlier_gap od p₀ du gap),
    fun _ => ctx.end_gap out p₀ r⟩
  · intro d u z y du dz uy
    exact (front.2.2.1 _ _).mpr ⟨x,m,u,r,(l _ _).mpr ⟨d,dz,du⟩,uy⟩
  intro u z y uy zy
  obtain ⟨d,dz,du⟩ := (l _ _).mp
    (front.2.2.2.2 (ctx.pullback labels) _ _ r _ _ _ uy zy)
  exact ⟨d,du,dz⟩

end MarkLine

end InfinitaryCombinatorics.Jensen.MorassTwo
