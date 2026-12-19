import MorassLastHit

/-! # A crossing in row coordinates

A track identifies the two endpoints and one crossing. Its edge
predicate numbers every earlier selected label seen by the hull.
The intermediate collapse occurs only in the proof, so it does not
have to be chosen uniformly across the diagram.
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

set_predicate TracePair_d / tracePairMorass_m (D i h β X a b) in M :=
  ⟪∃ α γ, RankAt_d(D,h,α,b) ∧ RankAt_d(D,i,γ,a) ∧ TraceType_d(α,X,γ) ∧
    (Same_d(α,β) ∨ (α ∈ β ∧ α ∈ X))⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Track_d / trackMorass_m (ω A D i δ x h β y X) in M using I :=
  ⟪RankAt_d(D,i,δ,x) ∧ RankAt_d(D,h,β,y) ∧ i ∈ h ∧
    Formula.satisfies_isLimitOrdinal_iff(i) ∧ Crossing_d(ω,A,h,β,i,X) ∧ TraceType_d(β,X,δ)⟫

set_predicate Traces_d / tracesMorass_m (D i h β X f) in M :=
  ⟪∀ a b, rd_entry0_sat_l(a,b,f) ↔ TracePair_d(D,i,h,β,X,a,b)⟫

namespace Track_d
variable (tr : Track_d (pairs Z) ω A D i δ x h β y X)
include tr

theoremₛ source : RankAt_d D i δ x := tr.1

theoremₛ target : RankAt_d D h β y := tr.2.1

theoremₛ crossing : Crossing_d (pairs Z) ω A h β i X := tr.2.2.2.2.1

theoremₛ visit : Descends_d (pairs Z) ω A i δ h β :=
  ⟨tr.2.2.1,tr.2.2.2.1,X,tr.crossing,tr.2.2.2.2.2⟩

theoremₛ end_pair : TracePair_d D i h β X x y :=
  ⟨β,δ,tr.target,tr.source,tr.2.2.2.2.2,.inl rfl⟩

theoremₛ chart (ctx : Selection Z ω κ θ d T A D) :
    ∃ U L P S j, SpanChart Z ω T A h β U L X P S j i δ := by
  have r := ctx.raw tr.target.selected
  obtain ⟨_,_,_,_,_,_,win,s,_⟩ := tr.crossing.project ctx.arc r.sm (ctx.wh r)
    tr.visit.1 tr.visit.2.1
  obtain rfl := tr.2.2.2.2.2.unique Z (win.tr.to_type Z win.chart.iso s.2.1)
  exact ⟨_,_,_,_,_,win⟩

theoremₛ prior (ctx : Selection Z ω κ θ d T A D)
    (win : SpanChart Z ω T A h β U L X P S j i δ)
    (r : RankAt_d D h α b) (s : RankAt_d D i γ a)
    (ab : M.mem α β) (e : Rd_entry_d α γ j) :
    TracePair_d D i h β X a b ∧ M.mem a x ∧ M.mem b y := by
  have gd := (win.tr.2 _ _ e).mp ab
  have c := win.chart
  have od := (ctx.raw tr.source.selected).sm.2.1
  exact ⟨⟨α,γ,r,s,(member_trace c.iso c.vt e).to_type Z c.iso (od.mem gd),
    .inr ⟨ab,c.src e⟩⟩,(s.lt Z tr.source).mp gd,(r.lt Z tr.target).mp ab⟩

theoremₛ back (ctx : Selection Z ω κ θ d T A D)
    (ax : M.mem a x) : ∃ b, TracePair_d D i h β X a b ∧ M.mem b y := by
  obtain ⟨γ,gd,s⟩ := tr.source.earlier ax
  obtain ⟨_,_,_,_,_,win⟩ := tr.chart ctx
  obtain ⟨α,ab,_,e⟩ := win.tr.back win.chart.iso gd
  have sm := (win.label tr.crossing.1.1 ab e).mpr (ctx.raw s.selected).sm
  obtain ⟨b,r⟩ := ctx.rank (ctx.down tr.target.selected ab sm)
  have p := tr.prior ctx win r s ab e
  exact ⟨b,p.1,p.2.2⟩

theoremₛ forward (ctx : Selection Z ω κ θ d T A D)
    (r : RankAt_d D h α b) (ab : M.mem α β) (ax : M.mem α X) :
    ∃ a, M.mem a x ∧ TracePair_d D i h β X a b := by
  obtain ⟨_,_,_,_,_,win⟩ := tr.chart ctx
  obtain ⟨γ,gd,e⟩ := win.tr.forward win.chart.iso ab ax
  have sm := (win.label tr.crossing.1.1 ab e).mp (ctx.raw r.selected).sm
  obtain ⟨a,s⟩ := ctx.rank (ctx.down tr.source.selected gd sm)
  have p := tr.prior ctx win r s ab e
  exact ⟨a,p.2.1,p.1⟩

end Track_d

end InfinitaryCombinatorics.Jensen.Morass
