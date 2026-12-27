import MorassTwoPairSchedule

/-! # The two schedules have one and the same tower union

Construct the union once from the first projection. Transfer the
height cut, all prefixes, and the set of chosen times to the other
projection without a second choice of union.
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

structure PairUnion (Z : M.Models ZF) (κ B C P Γ R S X Y H E N T : M.Domain) : Prop
    extends PairSchedule Z κ B C P Γ R S X Y where
  fstUnion : SiteUnion Z κ X R Γ H E N T

namespace PairUnion
variable (ctx : PairUnion Z κ B C P Γ R S X Y H E N T)
include ctx

theoremₛ sndUnion : SiteUnion Z κ Y S Γ H E N T := by
  have a := ctx.fstUnion
  refine ⟨⟨ctx.secondRun,a.lim,?_⟩,a.ok,a.lower,a.spans,a.cof,?_⟩
  · intro k
    refine (a.height _).trans ?_
    constructor
    · rintro ⟨_,l,_,_,_,_,_,p,ki⟩
      obtain ⟨_,_,t⟩ := (ctx.left _ _ _ _ _ _).mp p
      exact ⟨_,l,_,_,_,_,_,ctx.upper t,ki⟩
    rintro ⟨_,l,_,_,_,_,_,p,ki⟩
    obtain ⟨_,_,t⟩ := (ctx.right _ _ _ _ _ _).mp p
    exact ⟨_,l,_,_,_,_,_,ctx.lower t,ki⟩
  intro _ _ _ _ _ _ p
  obtain ⟨_,_,t⟩ := (ctx.right _ _ _ _ _ _).mp p
  exact a.keeps (ctx.lower t)

theoremₛ keeps (s : PairAt_d P l D U i x f z p) : Keeps_d D U i E T :=
  ctx.fstUnion.keeps (ctx.lower s)

theoremₛ record (s : PairAt_d P l D U i x f z p)
    (t : PairAt_d P h F V j y g w q)
    (b : Map_d B l h u) (c : Map_d C l h v) :
    TwinArc_d E T i j x y z w f g p q u v := by
  obtain ⟨_,_,_,a,_⟩ := (ctx.state t).1.1.1
  have cp := (ctx.keeps t).copies a
  exact ((ctx.link s t b.1).2.2.2.2 _ _ b c).copy (a.upper ctx.fstUnion.ok)
    a.2.2.2.2.2.1.predecessor_mem cp.1 cp.2

theoremₛ window (s : PairAt_d P l D U i x f z p)
    (t : PairAt_d P h F V j y g w q)
    (hl : M.SuccessorOf h l) : TwinWindow_d E T i j x y z w f p := by
  obtain ⟨_,_,_,a,_⟩ := (ctx.state t).1.1.1
  have cp := (ctx.keeps t).copies a
  exact ((ctx.link s t hl.predecessor_mem).2.2.2.1 hl).2.copy (a.upper ctx.fstUnion.ok)
    a.2.2.2.2.2.1.predecessor_mem cp.1 cp.2

end PairUnion

end InfinitaryCombinatorics.Jensen.MorassTwo
