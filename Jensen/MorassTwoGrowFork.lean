import MorassTwoFullShift

/-! # An actual reset carries the least pending request

The comparison is the very same fork graph used in the
simultaneous tower step. It is already bounded before the new
endpoint, and it consumes just the selected request.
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

theoremₛ PaddedMove_d.growing
    (move : PaddedMove_d (pairs Z) κ D N U H j a i s q E K T L b t)
    (src : Tower_d (pairs Z) κ D N U H j a) (leg : Map_d D i a s)
    (labels : EntranceLabels_d D i X) (safe : Within_d X s)
    (first : NextGap_d X s q) (two : TwoLevels_d a) :
    Within_d X t ∧ ∃ f, GrowingMap_d E i X a b s t f := by
  obtain ⟨⟨_,_,_,_,z,_,_,_,step⟩,_,dst,_,_,_,r,f,ca,qp,_,ra,_,m,fix,pu,g,pr,push,_⟩ := move
  obtain ⟨⟨_,_,kb,ok,d,cp,_,_,em,rt,_⟩,_⟩ := step
  have st : Stage Z E K := ⟨ok,d⟩
  have bk := kb.predecessor_mem
  have rb := rt.space_after em Z (ok.mem bk) z two ra
  have an' := src.2.1.predecessor_mem
  have in' := (Le_d.pred Z src.2.1).mpr (.inr leg.1)
  have labs : EntranceLabels_d E i X := by
    intro x h
    obtain ⟨_,_,c,l⟩ := labels _ h
    exact ⟨_,_,(cp _ in' _ _).mpr c,l⟩
  exact ⟨push.within safe first.1.1,f,growingMap_iff.mpr
    (shift_tail_growing st bk (cp.leg an' leg) dst labs first ra rb ca qp m fix pu g pr push)⟩

theoremₛ Tower_d.grow_gap (src : Tower_d (pairs Z) κ D N U H j a)
    (base : Base Z ω κ) (leg : Map_d D i a s) (labels : EntranceLabels_d D i X)
    (safe : Within_d X s) (more : ∃ x, Pending_d X s x)
    (two : TwoLevels_d a) (next : M.SuccessorOf L H) :
    ∃ E K T b t f, Tower_d (pairs Z) κ E K T L H b ∧ Keeps_d D U j E T ∧
      BottomMove_d T j H ∧ Within_d X t ∧ GrowingMap_d E i X a b s t f := by
  obtain ⟨q,h⟩ := next_gap Z more
  obtain ⟨E,K,T,b,t,m⟩ := src.pad_move base leg (labels _ h.1.1) next
  obtain ⟨p,f,u⟩ := m.growing src leg labels safe h two
  exact ⟨E,K,T,b,t,f,m.tower,m.keeps src,m.bottom_move src,p,u⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
