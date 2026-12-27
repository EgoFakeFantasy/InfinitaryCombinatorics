import InfinitaryCombinatorics.Constructible.MorassTwoAnchorBuild
import InfinitaryCombinatorics.Constructible.MorassTwoRailLaw
import MorassTwoLateGapLaw

/-! # Recurrence and permanent gaps over every terminal plan

Construct the final tower once. Its anchor leg, late factorizations
and internal cofinalities refer to the same two rows of that tower.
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

variable {Γ : M.Domain}

theoremₛ TerminalPlan_d.anchor_late (plan : TerminalPlan_d κ θ γ Γ B)
    (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ) :
    ∃ F V ξ g q d, LateDiagram_d (pairs Z) κ θ B F V ξ g q d := by
  have next := (base.next ht).2
  obtain ⟨a,r,P,_,_,seq,tab,old,fresh⟩ := plan.2.1.anchor_run_late base
  obtain ⟨F,V,ξ,g,q,cap⟩ := plan.finish_pair plan base ht seq tab
  obtain ⟨_,leg,path⟩ := cap.anchor_path_leg base next plan seq.run old
  obtain ⟨_,book⟩ := cap.rungs ht.1 base.lim plan plan seq.run
  have fin : AnchorEnd Z κ θ B a r P κ Γ F V κ κ g ξ q :=
    ⟨base.ord,next.ord,plan.2.2.1,⟨κ,seq.run,fun _ m => m⟩,old,plan.1.predecessor_mem,
      cap.2.2.2.1,cap.2.2.2.2⟩
  have recurring := fin.recurrence next base.lim fresh leg
  exact ⟨_,_,_,_,_,_,⟨_,_,_,_,_,_,seq,tab,old,cap,book,path⟩,recurring,
    fin.long_marks base.lim base.reg path.2.1 recurring⟩

theoremₛ late_top_iff (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (og : M.IsOrdinal γ) :
    M.mem γ θ ↔ ∃ F V ξ g q d, LateTop_d (pairs Z) κ θ γ F V ξ g q d := by
  constructor
  · intro gt
    obtain ⟨_,_,plan⟩ := terminal_plan base ht gt
    obtain ⟨_,_,_,_,_,_,p⟩ := plan.anchor_late base ht
    exact ⟨_,_,_,_,_,_,p.top plan⟩
  rintro ⟨_,_,_,_,_,_,h⟩
  exact (h.1.1.small (base.next ht).2 og og).1

end InfinitaryCombinatorics.Jensen.MorassTwo
