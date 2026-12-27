import MorassTwoDelayedGaps
import MorassTwoPairNext

/-! # A successor with the transported horizontal mark

Use the auxiliary upper mark only to arrange the new gaps. The upper
mark retained in the recursion is the composite with the new horizontal
map. Both marks are now compared using the same ordinal diagram.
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

theoremₛ TwinBridge_d.anchor_step (step :
    TwinBridge_d (pairs Z) κ D U i a x z f p β τ s t F W k y w g q)
    (ok : M.IsOrdinal κ) (plan : OrdinalPlan_d κ Γ B)
    (hg : M.mem h Γ) (ctx : PairRun Z κ B B P h) (hl : M.SuccessorOf h l)
    (old : PairAt_d P l D U i x f z p) (ci : Cell_d U i a A)
    (cl : Cell_d B l σ C) (ch : Cell_d B h β G) (m : Map_d B l h s)
    (win : TwinWindow_d F W i k x y z w f p) (anch : AnchorLeg_d b r D U i x z e)
    (fe : Product_d f e p) (carry : Rung_d F W i x z e k y w d) (gaps : OpensGaps_d s g d) :
    ∃ v, PairRule_d (pairs Z) κ B B b P h F W k y g w v ∧
      AnchorState_d B b r h F W k y g w v := by
  obtain ⟨_,_,_,top,keep,⟨_,_,ck,wc⟩,_,new,_,change⟩ := id step
  have src := (ctx.state old).1
  obtain ⟨_,_,orig,_⟩ := src.1.1.top ci
  obtain ⟨_,_,dst,_⟩ := top.top ck
  have up := dst.upper ok
  have kh := dst.2.2.2.2.2.1.predecessor_mem
  have wn := up.low.down (up.bound _ kh _ _ ck) wc
  obtain ⟨v,next,mul⟩ := new.along up.low wn carry.2.1
  have cp := keep.copies orig
  have before := orig.upper ok
  have za := (src.2.2.1 : Pt_d U i z)
  obtain ⟨_,_,cz,zlt⟩ := za
  have ih := orig.2.2.2.2.2.1.predecessor_mem
  have zn := before.low.down (before.bound _ ih _ _ cz) zlt
  have xn := before.low.down zn src.2.1
  have first := (src.1.2.2.2 _ _ cl).copy cp.1 xn
  have high := (src.2.2.2 _ _ cl).copy cp.1 zn
  have arc := ((change.arc up kh).square up kh).remark up kh carry first new high next fe mul
  have leg := (anch.copy before ih zn cp.1 cp.2).advance up kh carry
  refine ⟨v,step.next_mark ok plan plan hg ctx hl old ci ch ch m m win next arc,_,leg,mul,?_⟩
  intro _ _ pred leg'
  obtain rfl := hl.predecessor_eq Z.1 (ctx.seq.1.mem hl.predecessor_mem) pred
  obtain rfl := plan.unique hg m leg'
  exact gaps

end InfinitaryCombinatorics.Jensen.MorassTwo
