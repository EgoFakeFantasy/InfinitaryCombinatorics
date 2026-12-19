import MorassTrackFactor
import MorassRowRecord
import MorassOrdinaryRow

/-! # Agreement, composition, and the bounds on sources
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

namespace Network
variable (net : Network Z ω κ θ d T A D G)
include net

theoremₛ agreement (h : M.Domain) : NodeAgreement_d G h := by
  intro i _ f g x z y m n e u
  obtain ⟨_,_,_,p,l⟩ := net.at_edge m e
  obtain ⟨_,_,_,q,r⟩ := net.at_edge n u
  obtain rfl := p.target.injective Z q.target
  obtain rfl := p.crossing.unique net.arc.hierarchy q.crossing
  obtain rfl := p.visit.unique net.arc q.visit
  obtain rfl := p.source.unique Z q.source
  exact ⟨rfl,fun _ a _ b => (r _ a _).mpr ((l _ a _).mp b)⟩

theoremₛ laws (h : M.Domain) : NodeLaws_d G h := by
  constructor
  · intro i _ f x y m e a ax
    obtain ⟨_,_,_,tr,l⟩ := net.at_edge m e
    obtain ⟨b,p,by'⟩ := tr.back net.toSelection ax
    exact ⟨⟨b,by',(l _ ax _).mpr p⟩,
      fun _ k => (tr.strict net.toSelection ((l _ ax _).mp k) ax).1⟩
  rintro i _ j ji v x y ⟨f,m,e⟩ ⟨g,n,u⟩
  obtain ⟨_,_,_,p,_⟩ := net.at_edge m e
  obtain ⟨_,_,_,q,_⟩ := net.at_edge n u
  obtain rfl := p.target.injective Z q.source
  have r := net.raw q.target.selected
  exact net.incoming p.source q.target ((q.visit.factor net.arc r.sm (net.wh r) ji).mpr p.visit)

theoremₛ sources (read : ∀ h, M.mem h κ → ∀ w, Rd_entry_d h w B ↔ RowWidth_d D h w) :
    Sources_d κ B G := by
  rintro i ik x h y ⟨f,m,e⟩
  obtain ⟨_,_,_,tr,_⟩ := net.at_edge m e
  exact ⟨tr.visit.2.1,fun w n => tr.source.bound Z ((read i ik w).mp n)⟩

end Network

end InfinitaryCombinatorics.Jensen.Morass
