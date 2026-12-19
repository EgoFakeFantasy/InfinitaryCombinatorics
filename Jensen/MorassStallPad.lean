import MorassStallCut

/-! # Interval filling survives the two padding steps

An edge to an unchanged mark factors through that mark. An edge
to the isolated maximum factors through the cut.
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

namespace Padded
variable (pad : Padded Z D E h r j n u v w d f)
include pad

theoremₛ copies : Copies D E r := pad.old

theoremₛ descend (sh : M.mem s h) (e : Edge_d E s a j b) (t : Edge_d E h c j b) :
    Edge_d D s a h c := by
  obtain ⟨g,m,ac⟩ := pad.branch pad.finalStep.predecessor_mem sh e t
  exact ⟨g,pad.copies.back pad.pad.predecessor_mem m,ac⟩

theoremₛ through_old (st : Straighten_d E n) (bu : M.mem b u) :
    Edge_d E h b j b := by
  obtain ⟨A,c⟩ := pad.before
  obtain ⟨t,m,e⟩ := pad.fixed_map (pad.straight_includes st)
    pad.finalStep.predecessor_mem pad.move.1 c
  exact ⟨t,m,e _ bu⟩

theoremₛ in_pad (sh : M.mem s h) : M.mem s r :=
  pad.earlier (pad.down pad.finalStep.predecessor_mem pad.split.predecessor_mem)
    pad.pad.predecessor_mem sh

theoremₛ retain_stall (st : Straighten_d E n)
    (rank : Arrow_d y u F) (stall : StallInto_d G D h S h F) :
    StallInto_d G E h S j F := by
  intro i ih g x t l z k a c b m xt lx lz ka kc tb s sh ks no p o mp ao so'
  have e := pad.descend sh so' (pad.through_old st (rank.fn.bound_l tb).2)
  exact stall _ ih _ _ _ _ _ _ _ _ _ m xt lx lz ka kc tb _ sh ks no _ _
    (pad.copies.back (pad.in_pad sh) mp) ao e

theoremₛ place_stall (st : Straighten_d E n)
    (rank : Arrow_d y u F) (stall : StallInto_d G D h S h F)
    (cut : StallCut_d G D h S y d) (add : AddsMark_d F y v H) :
    StallInto_d G E h S j H := by
  intro i ih g x t l z k a c b m xt lx lz ka kc tb s sh ks no p o mp ao so'
  rcases (add _ _).mp tb with a'|⟨rfl,rfl⟩
  · exact pad.retain_stall st rank stall _ ih _ _ _ _ _ _ _ _ _ m xt lx lz ka kc a'
      _ sh ks no _ _ mp ao so'
  exact cut _ ih _ _ _ _ m xt ka _ lx _ _ lz kc _ sh ks no _ _
    (pad.copies.back (pad.in_pad sh) mp) ao (pad.descend sh so' ⟨f,pad.move,pad.jump⟩)

end Padded

theoremₛ Fan.choose (fan : Fan Z G D h S y Q i k g x a)
    (lim : M.IsLimitOrdinal h) (base : Base Z ω κ) (hk : M.mem h κ)
    (width : NarrowLevels_d D h κ) (sites : SplitSites_d G D h S)
    (rigid : RigidSites_d G D h S) (gaps : ComparisonGaps_d G D h S)
    (agree : NodeAgreement_d G h) (src : LastSource_d G h y i x g)
    (s : M.SuccessorOf r h) :
    ∃ E w A F d, Append_d D h E w A ∧ Stage Z E r ∧ NarrowLevels_d E r κ ∧
      Straighten_d E r ∧ Arrow_d y w F ∧ LiftsInto_d G E S h h F ∧ StallInto_d G E h S h F ∧
      M.mem d w ∧ ReadyCut_d G E S h F y d ∧ StallCut_d G E h S y d := by
  obtain ⟨p,vp⟩ := fan.virtual_path lim
  obtain ⟨P,T,w,sub,mp,ext,wk,room⟩ := fan.virtual_extension lim vp base hk width sites rigid gaps
  obtain ⟨E,A,app,stage,narrow,st,_,_,_,read⟩ := ext.preserve room fan.straight s width wk
  obtain ⟨F,ranks⟩ := fan.rank ext.toNumbered sub
  obtain ⟨d,pd⟩ := ext.image mp
  have cut := fan.virtual_cut vp ranks pd room app read
  have one := fan.virtual_stall vp ext.toNumbered pd app read
  have prep := app.copies.prepared fan.prep
  have hr := s.predecessor_mem
  have ready := cut.ready stage hr prep (app.copies.gaps fan.prep.1 gaps) fan.law agree src fan.ka
  obtain ⟨t,mt,ad,_⟩ := cut
  exact ⟨E,w,A,F,d,app,stage,narrow,st,ranks.rank.1,ranks.lifts fan.law gaps room app read,
    ranks.stall fan.law fan.old app read,ext.level pd,ready,one.all stage hr prep
      (app.copies.stall lim.1 fan.prep.1 fan.old) fan.law agree src fan.ka ⟨t,mt,ad⟩⟩

end InfinitaryCombinatorics.Jensen.Morass
