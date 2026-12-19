import MorassStall

/-! # Anchors for a continuous limit predecessor

Fix an incoming comparison g from x to y. For each intermediate row
suppose that some strict predecessor still has no new hit there.
Every strict predecessor has a prescribed cofinal thread. A projection
is straight at one still unhit anchor and reads its thread.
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

set_predicate Delayed_d / delayedMorass_m (G h i g x) in M :=
  ⟪∀ s ∈ h, ∃ t ∈ x, ∃ z, rd_entry0_sat_l(t,z,g) ∧ NoHit_d(G,i,h,z,s)⟫

set_predicate ContinuousEnd_d / continuousEnd_m (g x y) in M :=
  ⟪∀ z ∈ y, ∃ t ∈ x, ∃ b ∈ y, rd_entry0_sat_l(t,b,g) ∧ z ∈ b⟫

set_predicate AnchorAt_d / anchorAtMorass_m (G D h S i k g s t z d p v) in M :=
  ⟪rd_entry0_sat_l(t,z,g) ∧ Located_d(S,i,t,k,d) ∧
    Thread_d(G,D,h,S,z,p) ∧ rd_entry0_sat_l(s,v,p)⟫

set_predicate Projection_d / projectionMorass_m (G D h S i k g x s f) in M :=
  ⟪Map_d(D,k,s,f) ∧ ∃ t ∈ x, ∃ z d p v,
    AnchorAt_d(G,D,h,S,i,k,g,s,t,z,d,p,v) ∧
    NoHit_d(G,i,h,z,s) ∧ rd_entry0_sat_l(d,v,f) ∧ Straight_d(f,v)⟫

structure Fan (Z : M.Models ZF) (G D h S y Q i k g x a : M.Domain) : Prop
    extends ThreadLine Z G D h S y Q where
  law : NodeLaws_d G h
  old : StallBelow_d G D h S
  straight : Straighten_d D h
  ih : M.mem i h
  recd : Recorded_d G i h g
  xy : Rd_entry_d x y g
  ka : Located_d S i x k a
  single : SingleValued_d g
  xo : M.IsOrdinal x
  cofinal : ContinuousEnd_d g x y
  delays : Delayed_d G h i g x

namespace Fan
variable (fan : Fan Z G D h S y Q i k g x a)
include fan

theoremₛ kh : M.mem k h := (fan.prep.1.place fan.ih fan.ka).1

theoremₛ zy (tx : M.mem t x) (tz : Rd_entry_d t z g) : M.mem z y :=
  (fan.law.1 _ fan.ih _ _ _ fan.recd fan.xy _ tx).2 _ tz

theoremₛ locate (tz : Rd_entry_d t z g) :
    ∃ d, Located_d S i t k d := by
  obtain ⟨l,d,u⟩ := fan.prep.2.2.2 _ fan.ih _ _ ⟨g,fan.recd,tz⟩
  obtain rfl := (fan.prep.1.rows fan.ih fan.ih fan.ka u).2.mp rfl
  exact ⟨d,u⟩

theoremₛ anchor (tx : M.mem t x) (tz : Rd_entry_d t z g) (sh : M.mem s h) :
    ∃ d p v, AnchorAt_d G D h S i k g s t z d p v := by
  obtain ⟨d,kd⟩ := fan.locate tz
  obtain ⟨p,_,p₀⟩ := fan.get (fan.zy tx tz)
  obtain ⟨v,sv⟩ := p₀.1.get sh
  exact ⟨d,p,v,tz,kd,p₀,sv⟩

theoremₛ project (sh : M.mem s h) (ks : M.mem k s) :
    ∃ f, Projection_d G D h S i k g x s f := by
  obtain ⟨t,tx,z,tz,n⟩ := fan.delays s sh
  obtain ⟨d,p,v,e⟩ := fan.anchor tx tz sh
  have kp := e.2.2.1.2 _ _ ⟨i,fan.ih,t,⟨g,fan.recd,tz⟩,e.2.1⟩
  obtain ⟨f,m,dv,r⟩ := fan.straight _ sh _ _ _ (e.2.2.1.1.edge ks kp e.2.2.2)
  exact ⟨f,m,t,tx,z,d,p,v,e,n,dv,r⟩

theoremₛ pins_ray (tx : M.mem t x) (ut : M.mem u t)
    (m : AnchorAt_d G D h S i k g s u w c r l)
    (b : AnchorAt_d G D h S i k g s t z d p v) : Ray_d D r p k c d := by
  have zy := fan.zy tx b.1
  exact fan.prep.ray fan.toStage (fan.nodes.2.2 _ zy).1 m.2.2.1 b.2.2.1
    fan.ih fan.recd b.1 ut m.1 m.2.1 b.2.1

end Fan

end InfinitaryCombinatorics.Jensen.Morass
