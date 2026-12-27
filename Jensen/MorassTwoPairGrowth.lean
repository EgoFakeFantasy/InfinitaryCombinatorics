import MorassTwoPairLaw
import MorassTwoCrownLaw

/-! # Reusing both tracks across the change of size bound

The two chosen marks and the map tables do not depend on the new bound.
Only the size and root certificates in the earlier states have to change.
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

theoremₛ PairRun.above (ctx : PairRun Z κ B C P Γ)
    (ot : M.IsOrdinal θ) (kt : M.mem κ θ) : PairRun Z θ B C P Γ := by
  refine ⟨ctx.seq,?_⟩
  intro h hg
  obtain ⟨D,U,i,_,_,_,_,e,⟨⟨s,rt,p⟩,w⟩,past⟩ := ctx.atPair _ hg
  have ok := ot.mem kt
  exact ⟨_,_,_,_,_,_,_,e,⟨⟨s.above ot kt,
    (Keeps_d.ident D U i).1.rooted rt Z ok (s.small ok) ot,p⟩,w⟩,past⟩

theoremₛ PairIndex.above (ctx : PairIndex Z κ B C P Γ R S X Y H E N T J L W)
    (ot : M.IsOrdinal θ) (kt : M.mem κ θ) :
    PairIndex Z θ B C P Γ R S X Y H E N T J L W := by
  have l := ctx.first.above ot kt
  have r := ctx.second.above ot kt
  exact ⟨⟨⟨⟨ctx.toPairRun.above ot kt,ctx.fst,ctx.snd,ctx.left,ctx.right⟩,
    ctx.firstWidth,ctx.secondWidth⟩,l.toSiteUnion⟩,l,r⟩

theoremₛ PairTable_d.index (tab : PairTable_d (pairs Z) κ κ B C P E T)
    (base : Base Z ω κ) (run : PairRun Z κ B C P κ)
    (one : OrdinalPlan_d κ κ B) (two : OrdinalPlan_d κ κ C) :
    ∃ R S X Y J L W, PairIndex Z κ B C P κ R S X Y κ E κ T J L W := by
  obtain ⟨R,S,X,Y,tracks⟩ := run.schedule one two (fun _ m => m)
  obtain ⟨H,clock,_⟩ := tracks.firstRun.clock base.ord base.lim
  have eq := clock.full rfl
  subst H
  have old : SiteUnion Z κ X R κ κ E κ T := by
    refine ⟨clock,base.ord,base.ord,tab.1.2.2.2.1,tab.1.2.2.2.2.1,?_⟩
    intro l D U i x f p
    obtain ⟨_,_,s⟩ := (tracks.left _ _ _ _ _ _).mp p
    exact (tab.2.1.1 _ _ _ _ _ _ _ _ s).1
  have joint : PairUnion Z κ B C P κ R S X Y κ E κ T := ⟨tracks,old⟩
  exact ⟨R,S,X,Y,joint.index⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
