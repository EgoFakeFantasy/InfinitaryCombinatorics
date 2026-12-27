import MorassTwoSameProduct

/-! # Gaps of the common entrance

Taking a limit neither loses marked gaps nor inserts new ones. A gap of a
terminal comparison is already visible in one of its proper factors.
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

set_predicate GapUnion_d / morassTwoGapUnion_m (Q t) in M :=
  ⟪∀ x, ArrowGap_d(t,x) ↔ ∃ a s, rd_entry0_sat_l(a,s,Q) ∧ ArrowGap_d(s,x)⟫

namespace Assembled
variable (ctx : Assembled Z D θ i X Q S R F J U)
include ctx

theoremₛ union_iff (leg : Map_d F i θ t) (all : CommonProduct_d Q U t) :
    GapUnion_d Q t := by
  intro x
  constructor
  · intro e
    obtain ⟨_,lt⟩ := ctx.lim.2.1
    obtain ⟨a,s,_,p⟩ := ctx.high _ lt
    obtain ⟨f,r⟩ := ctx.at_row p
    rcases (ctx.out.incoming_gaps r (ctx.at_mark p).2.1 leg (all _ _ _ p r)).mp e with
      h|⟨y,xy,b,mb,g,m,h⟩
    · exact ⟨a,s,p,h⟩
    obtain ⟨d,q⟩ := (ctx.marks b).mp mb
    have v := (ctx.read p q).mp m
    have at' := (ctx.at_mark p).1
    have bt := (ctx.at_mark q).1
    obtain ⟨_,_,ci⟩ := ctx.cell (ctx.down at' v.src.1)
    obtain ⟨_,_,ca⟩ := ctx.cell at'
    obtain ⟨_,_,cb⟩ := ctx.cell bt
    exact ⟨b,d,q,h.lift_last (ctx.arrow at' ci ca v.src) (ctx.arrow bt ca cb v.leg)
      (ctx.arrow bt ci cb v.dst) v.mul xy⟩
  rintro ⟨_,_,p,h⟩
  obtain ⟨_,r⟩ := ctx.at_row p
  exact (ctx.out.incoming_gaps r (ctx.at_mark p).2.1 leg (all _ _ _ p r)).mpr (.inl h)

theoremₛ within (leg : Map_d F i θ t) (all : CommonProduct_d Q U t) :
    Within_d X t := by
  intro x e
  obtain ⟨_,_,p,h⟩ := (ctx.union_iff leg all x).mp e
  exact (ctx.at_mark p).2.2.1 x h

end Assembled

end InfinitaryCombinatorics.Jensen.MorassTwo
