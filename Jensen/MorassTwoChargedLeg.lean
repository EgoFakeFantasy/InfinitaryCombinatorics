import MorassTwoIntervalVisit
import MorassTwoReadInterval
import MorassTwoChangeMarks

/-! # Detecting uninterrupted intervals on horizontal arrows

A jump strictly below w must have some marker between its image
and w. This includes exact changes of markings. At w itself we
require continuity, only on the chosen horizontal arrow.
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

set_predicate ChargedLeg_d / morassTwoChargedLeg_m (G i e w) in M :=
  ⟪(∃ s, ReadsCut_d(e,s,w)) ∧
    ∀ r z, rd_entry0_sat_l(r,z,e) → z ∈ w → ArrowGap_d(e,r) →
      ∃ l v, Cell_d(G,i,l,v) ∧ Le_d(z,v) ∧ v ∈ w⟫

theoremₛ ChargedLeg_d.source (charge : ChargedLeg_d G i e w)
    (ctx : LimitProjection Z D N U V H L θ)
    (sq : Rect_d V i a b H x y) (leg : Leg_d D a b e) : IntervalSource_d D V H G x y i w := by
  have bn := ctx.original sq.right
  have an' := ctx.low.down bn leg.1
  obtain ⟨_,_,ca⟩ := ctx.low.cell an'
  obtain ⟨_,_,cb⟩ := ctx.low.cell bn
  have oa := (ctx.low.row an' ca).1
  have ob := (ctx.low.row bn cb).1
  have ae := ctx.low.arrow bn ca cb leg
  obtain ⟨⟨s,sw,no⟩,gaps⟩ := charge
  refine ⟨a,b,sq,?_⟩
  intro u uw clear
  have ow := ob.mem (ae.fn.bound_l sw).2
  obtain ⟨t,tu,_⟩ := read_interval Z ae oa ob sw (.inr uw) (by
    intro r z rz rs uz gap
    rcases rs with rfl|rs
    · exact no gap
    obtain ⟨_,_,c,zv,vw⟩ := gaps _ _ rz ((ae.strict rz sw).mp rs) gap
    exact (uz.trans zv (ow.mem vw)).not_lt Z (ow.mem vw) (clear _ _ c vw))
  exact ⟨e,t,s,leg,tu,sw⟩

theoremₛ MarkChange_d.charge (change : MarkChange_d t f g e) (Z : M.Models ZF)
    (os : M.IsOrdinal σ) (af : Arrow_d σ A f) (at' : Arrow_d σ β t)
    (ag : Arrow_d β B g) (ae : Arrow_d A B e)
    (marks : ∀ l v, Rd_entry_d l v g → ∃ n, Cell_d G i n v)
    (cut : ReadsCut_d t j k) (kw : Rd_entry_d k w g) : ChargedLeg_d G i e w := by
  obtain ⟨s,js⟩ := af.get (at'.fn.bound_l cut.1).1
  obtain ⟨_,sw⟩ := ae.get (af.fn.bound_l js).2
  obtain rfl := ag.eq (change.1 _ _ _ _ js cut.1 sw) kw
  refine ⟨⟨s,sw,?_⟩,?_⟩
  · intro gap
    obtain ⟨_,m,bad⟩ := change.2.2.2 _ gap
    exact cut.2 (af.inj Z os m js ▸ bad)
  intro r z rz zw gap
  obtain ⟨_,b,jump⟩ := change.2.2.2 _ gap
  obtain ⟨_,h,_⟩ := jump
  obtain ⟨l,c⟩ := marks _ _ (change.1 _ _ _ _ b h rz)
  exact ⟨l,z,c,.inl rfl,zw⟩

theoremₛ source_of_dense_marks (Z : M.Models ZF) (sq : Rect_d V i a b H x y)
    (dense : ∀ u, M.mem u w → ∃ l v, Cell_d G i l v ∧ Le_d u v ∧ M.mem v w)
    (ow : M.IsOrdinal w) : IntervalSource_d D V H G x y i w := by
  refine ⟨_,_,sq,?_⟩
  intro u uw clear
  obtain ⟨_,_,c,uv,vw⟩ := dense _ uw
  exact (uv.not_lt Z (ow.mem vw) (clear _ _ c vw)).elim

end InfinitaryCombinatorics.Jensen.MorassTwo
