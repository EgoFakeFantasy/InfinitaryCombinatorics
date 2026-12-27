import MorassTwoMarkedGap

/-! # Registration of all the marked terminal actions at once

Every earlier site learns its comparison into the very same marking
of the new horizontal level. The arrows are the actions of upper
legs in the extended diagram, including at countable cofinality.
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

set_predicate EndMarks_d / morassTwoEndMarks_m (P A F T H N δ h) in M :=
  ⟪RowMark_d(F,N,δ,h) ∧ ∀ i x σ f b, MarkSite_d(P,A,i,x,σ,f,b) →
    Change_d(F,T,i,x,f,H,N,h,b)⟫

theoremₛ ShiftTest_d.line (s₀ : ShiftTest_d (pairs Z) κ D N U H J P L V θ X K p S R)
    (cone : MarkCone_d D N U H J P A δ) : MarkLine Z D N U H J P A δ S R := by
  have ctx := (projectionAt_iff Z).mp s₀.1.1.1
  exact ⟨⟨ctx.low,ctx.ord,ctx.up,ctx.bound⟩,cone,s₀.2.1,(transport_iff Z).mp s₀.2.2.1.1⟩

theoremₛ ShiftTest_d.marks (s₀ : ShiftTest_d (pairs Z) κ D N U H J P L V θ X K p S R)
    (ok : M.IsOrdinal κ) (od : M.IsOrdinal δ)
    (cone : MarkCone_d D N U H J P A δ)
    (lift : SmallLift_d (pairs Z) κ D U V H θ G L Q E A' F T)
    (row : LinkedRow_d κ D U p N J S R C F Q W) :
    ∃ h, EndMarks_d P A F T H N δ h := by
  have ctx := s₀.line cone
  obtain ⟨Y,labels⟩ := ctx.labels
  obtain ⟨B,h,front⟩ := row.1.2 _ _ (ctx.guide labels od)
  obtain rfl : B = δ := Z.1.eq_of_same_members B δ fun z =>
    (front.1 z).trans (ctx.used labels z).symm
  have out := row.1.1.completed ctx.line
  refine ⟨h,front.2.1,?_⟩
  intro i x σ f b site
  obtain ⟨m,r⟩ := out.arrows.1 _ (ctx.mark site)
  exact ⟨m,s₀.action ok cone.shift lift row site.1 r,ctx.end_bound out site r,
    ctx.end_change out od labels front site r⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
