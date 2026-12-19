import MorassTrack

/-! # Reading and restricting a numbered crossing

The ranks of strict pairs are read by the actual collapse on the
whole hull. Restricting at an edge gives a new track whose entire
graph is contained in the original graph.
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

theoremₛ TraceType_d.value (ty : TraceType_d α X γ)
    (Z : M.Models ZF) (iso : Mc_iso_d X P j) (tp : M.TransitiveSet P)
    (o : M.IsOrdinal α) (ax : M.mem α X) : Rd_entry_d α γ j := by
  obtain ⟨v,_,e⟩ := iso.function.2.1 _ ax
  have ov := Transitions.ordinal_image (ZF.modelsKP Z) iso tp e o
  obtain rfl := ty.unique Z ((member_trace iso tp e).to_type Z iso ov)
  exact e

namespace Track_d
variable (tr : Track_d (pairs Z) ω A D i δ x h β y X)
include tr

theoremₛ classify (win : SpanChart Z ω T A h β U L X P S j i δ)
    (p : TracePair_d D i h β X a b) :
    (a = x ∧ b = y) ∨ (M.mem a x ∧ M.mem b y ∧
      ∃ α γ, RankAt_d D h α b ∧ RankAt_d D i γ a ∧ M.mem α β ∧ Rd_entry_d α γ j) := by
  obtain ⟨α,γ,r,s,t,k⟩ := p
  rcases k with rfl|⟨ab,ax⟩
  · obtain rfl := t.unique Z tr.2.2.2.2.2
    exact .inl ⟨s.unique Z tr.source,r.unique Z tr.target⟩
  have e := t.value Z win.chart.iso win.chart.vt (win.bo.mem ab) ax
  exact .inr ⟨(s.lt Z tr.source).mp ((win.tr.2 _ _ e).mp ab),(r.lt Z tr.target).mp ab,
    α,γ,r,s,ab,e⟩

theoremₛ strict (ctx : Selection Z ω κ θ d T A D)
    (p : TracePair_d D i h β X a b) (ax : M.mem a x) :
    M.mem b y ∧ ∃ α, RankAt_d D h α b ∧ M.mem α β ∧ M.mem α X := by
  obtain ⟨_,_,_,_,_,win⟩ := tr.chart ctx
  rcases tr.classify win p with ⟨rfl,_⟩|⟨_,m,α,_,r,_,ab,e⟩
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ ax).elim
  exact ⟨m,α,r,ab,win.chart.src e⟩

theoremₛ single (ctx : Selection Z ω κ θ d T A D)
    (p : TracePair_d D i h β X a b) (q : TracePair_d D i h β X a c) : b = c := by
  obtain ⟨_,_,_,_,_,win⟩ := tr.chart ctx
  rcases tr.classify win p with ⟨ax,by'⟩|⟨m,_,α,γ,r,s,_,e⟩ <;>
    rcases tr.classify win q with ⟨ax',cy⟩|⟨n,_,ν,ξ,u,v,_,k⟩
  · exact by'.trans cy.symm
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) x (ax ▸ n)).elim
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) x (ax' ▸ m)).elim
  obtain rfl := s.injective Z v
  obtain rfl := win.chart.iso.injective _ _ _ e k
  exact r.unique Z u

theoremₛ restrict (ctx : Selection Z ω κ θ d T A D)
    (p : TracePair_d D i h β X a b) :
    ∃ γ α Y, Track_d (pairs Z) ω A D i γ a h α b Y ∧
      ∀ t z, TracePair_d D i h α Y t z → TracePair_d D i h β X t z := by
  obtain ⟨α,γ,r,s,ty,k⟩ := p
  rcases k with rfl|⟨ab,ax⟩
  · exact ⟨γ,_,X,⟨s,r,tr.visit.1,tr.visit.2.1,tr.crossing,ty⟩,fun _ _ n => n⟩
  have bo := (ctx.raw tr.target.selected).sm.2.1
  obtain ⟨Y,k,eq⟩ := tr.crossing.restrict_trace ctx.arc bo ab ax (ctx.raw r.selected).sm
  have ao := bo.mem ab
  refine ⟨γ,α,Y,⟨s,r,tr.visit.1,tr.visit.2.1,k,ty.change fun z =>
    ⟨fun m => ⟨(eq z m.2).mp m.1,m.2⟩,fun m => ⟨(eq z m.2).mpr m.1,m.2⟩⟩⟩,?_⟩
  rintro t z ⟨ν,ξ,u,v,g,w⟩
  have sub := or_sub ao (w.imp_right And.left)
  refine ⟨ν,ξ,u,v,g.change fun l =>
    ⟨fun m => ⟨(eq l (sub _ m.2)).mpr m.1,m.2⟩,
      fun m => ⟨(eq l (sub _ m.2)).mp m.1,m.2⟩⟩,.inr ?_⟩
  rcases w with rfl|⟨n,m⟩
  · exact ⟨ab,ax⟩
  exact ⟨bo.transitive _ ab _ n,(eq _ n).mpr m⟩

end Track_d

end InfinitaryCombinatorics.Jensen.Morass
