import MorassTwoAnchorLeg

/-! # A mark on the horizontal map and gaps at the next site

The upper mark is the composite of the lower mark with the anchored
map. At a successor demand a horizontal gap at the new image of every
old input. No such extra condition is imposed at limit sites.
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

set_predicate DelayedGaps_d / morassTwoDelayedGaps_m (B h g e) in M :=
  ⟪∀ l s, Formula.satisfies_isSuccessor_iff(h,l) → Map_d(B,l,h,s) →
    ∀ u v t, rd_entry0_sat_l(u,v,s) → rd_entry0_sat_l(v,t,g) → ArrowGap_d(e,t)⟫

set_predicate AnchorState_d / morassTwoAnchorState_m (B a r h D U i x f z p) in M :=
  ⟪∃ e, AnchorLeg_d(a,r,D,U,i,x,z,e) ∧ Product_d(f,e,p) ∧ DelayedGaps_d(B,h,f,e)⟫

set_predicate AnchorSites_d / morassTwoAnchorSites_m (B a r P) in M :=
  ⟪∀ h D U i x f z p, PairAt_d(P,h,D,U,i,x,f,z,p) →
    AnchorState_d(B,a,r,h,D,U,i,x,f,z,p)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate NextAnchor_d / morassTwoNextAnchor_m (κ B a r P b) in M using I :=
  ⟪∃ h E V j y g w q, Formula.satisfies_isDomain_iff(h,P) ∧ PairCode_d(b,E,V,j,y,g,w,q) ∧
    PairRule_d(κ,B,B,a,P,h,E,V,j,y,g,w,q) ∧ AnchorState_d(B,a,r,h,E,V,j,y,g,w,q)⟫

theoremₛ AnchorState_d.copy (a₀ : AnchorState_d B a r h D U i x f z p)
    (ok : M.IsOrdinal κ) (s : PairState_d (pairs Z) κ B B h D U i x f z p)
    (keep : Keeps_d D U i E V) : AnchorState_d B a r h E V i x f z p := by
  obtain ⟨_,_,ci,za⟩ := s.2.2.1
  obtain ⟨_,_,src,_⟩ := s.1.1.top ci
  have cp := keep.copies src
  have up := src.upper ok
  obtain ⟨_,v,mul,gaps⟩ := a₀
  exact ⟨_,v.copy up src.2.2.2.2.2.1.predecessor_mem
    (up.low.down src.2.1.predecessor_mem za) cp.1 cp.2,mul,gaps⟩

theoremₛ AnchorState_d.place (a₀ : AnchorState_d B a r h D U i x f z p)
    (ctx : UpperDiagram Z D N U H) (ih : M.mem i H)
    (e₀ : AnchorLeg_d a r D U i x z e) : Product_d f e p ∧ DelayedGaps_d B h f e := by
  obtain ⟨_,v,t⟩ := a₀
  exact v.unique ctx ih e₀ ▸ t

end InfinitaryCombinatorics.Jensen.MorassTwo
