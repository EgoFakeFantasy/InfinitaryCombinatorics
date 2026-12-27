import MorassTwoBranchStep

/-! # A shared middle level for both comparisons

Factor both horizontal maps through a single upper factorization.
The middle rows agree by functionality. A hit in the last factor
then reflects the first difference to the earlier factor.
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

namespace Through
variable (tr : Through D a b c m l n)
include tr

theoremₛ difference_hit (last : GapFrame Z D N b c n)
    (prev : TracksDifference_d D a l) (ja : M.mem j a)
    (p : SquareLeg_d D a m i j u v f g) (q : SquareLeg_d D a m i j u v e r)
    (first : FirstDifference_d g r t)
    (hit : ∀ x y d h, M.mem y b → SquareLeg_d D b n x y u v d g →
      SquareLeg_d D b n x y u v h r → DifferenceHit_d D n x t) :
    DifferenceHit_d D m i t := by
  obtain ⟨_,_,_,p₀,p₁⟩ := tr.split_leg p
  obtain ⟨_,_,_,q₀,q₁⟩ := tr.split_leg q
  have ia : Le_d i a := .inr (tr.ord.transitive _ ja _ p.2.1.1)
  obtain rfl := tr.first.level_eq ia p₀.2.2.1 q₀.2.2.1
  obtain rfl := tr.first.level_eq p.1 p₀.2.2.2.1 q₀.2.2.2.1
  obtain ⟨_,lab,pt⟩ := hit _ _ _ _ (tr.first.lt ja p₀.2.2.2.1) p₁ q₁
  obtain ⟨_,old,lift⟩ := prev _ ja _ _ _ _ _ _ _ _ p₀ q₀ (last.before p₁ q₁ first lab pt)
  exact ⟨_,old,tr.eq.2.1 _ _ _ _ _ ia old p₀.2.2.1 lift pt⟩

theoremₛ tracks_difference (last : GapFrame Z D N b c n)
    (prev : TracksDifference_d D a l) (tail : TracksDifference_d D b n) :
    TracksDifference_d D a m := by
  intro _ ja _ _ _ _ _ _ _ _ p q first
  exact tr.difference_hit last prev ja p q first fun _ _ _ _ yb s h =>
    tail _ yb _ _ _ _ _ _ _ _ s h first

end Through

end InfinitaryCombinatorics.Jensen.MorassTwo
