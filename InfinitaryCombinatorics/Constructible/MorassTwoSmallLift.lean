import InfinitaryCombinatorics.Constructible.MorassTwoTrimEnd

/-! # Small lifts ready for another successor

The upper family now consists of actual selected codes. The
ordinary projection is unchanged. The output tower can be fed
directly to the successor construction with any prescribed leg.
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


namespace SmallStart_d
variable (start : SmallStart_d (pairs Z) κ D N U V H L θ)
include start

theoremₛ end_over (base : Base Z ω κ) (jt : M.SuccessorOf J θ) (gh : M.SuccessorOf G H)
    (h : InducedLimit_d D U V H θ R E A) (d : Diagram_d F J) (cp : Copies_d θ E F)
    (n : NarrowLevels_d F J κ) : ∃ T, SmallEnd_d (pairs Z) κ F U V H θ J G A T := by
  obtain ⟨o,r,hk,tk,_,old⟩ := start
  exact (((projectionAt_iff Z).mp o).over h jt d cp).small_end base r jt gh hk tk n old

theoremₛ lift_of_induced (base : Base Z ω κ) (jt : M.SuccessorOf J θ) (gh : M.SuccessorOf G H)
    (h : InducedLimit_d D U V H θ R E A) :
    ∃ F T, SmallLift_d (pairs Z) κ D U V H θ J G R E A F T := by
  have c := (projectionAt_iff Z).mp start.1
  have v : PanelLimit Z D N U V H L θ R E := ⟨⟨c,h.1⟩,h.2.1⟩
  obtain ⟨_,r,hk,tk,n,_⟩ := id start
  obtain ⟨F,t,s,m⟩ := v.narrow_union base n hk tk r jt
  obtain ⟨T,u⟩ := start.end_over base jt gh h s.diag (t.copy Z c.target).same m
  exact ⟨F,T,h,t,u⟩

theoremₛ lift_iff (base : Base Z ω κ) (jt : M.SuccessorOf J θ) (gh : M.SuccessorOf G H) :
    (∃ R E A F T, SmallLift_d (pairs Z) κ D U V H θ J G R E A F T) ↔ AllMin_d D U V H θ := by
  rw [← ((projectionAt_iff Z).mp start.1).induce_iff]
  refine ⟨fun ⟨_,_,_,_,_,h,_⟩ => ⟨_,_,_,h⟩,?_⟩
  rintro ⟨_,_,_,h⟩
  exact ⟨_,_,_,start.lift_of_induced base jt gh h⟩

theoremₛ lift_bounded (base : Base Z ω κ) (jt : M.SuccessorOf J θ) (gh : M.SuccessorOf G H)
    (bound : BoundedOmega_d ω H) :
    ∃ R E A F T, SmallLift_d (pairs Z) κ D U V H θ J G R E A F T := by
  obtain ⟨_,_,_,h⟩ := ((projectionAt_iff Z).mp start.1).induce_bounded base.choice base.hw bound
  exact ⟨_,_,_,start.lift_of_induced base jt gh h⟩

end SmallStart_d

theoremₛ SmallLift_d.step (h : SmallLift_d (pairs Z) κ D U V H θ J G R E A F T)
    (base : Base Z ω κ) (l : Map_d F i θ t) :
    ∃ B K S M' b m, TowerStep_d (pairs Z) κ F J T G H θ i t B K S M' b m :=
  h.2.2.2.2.step base l

theoremₛ smallLiftLaw_models (h : M.Models ZFC) : M.SatisfiesSentence smallLiftLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoSmallLiftLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ D N U V H L θ J G hw wk reg p jt gh
  have base : Base Z ω κ := ⟨h,hw,wk,reg⟩
  exact ⟨p.lift_iff base jt gh,p.lift_bounded base jt gh,fun _ _ _ _ => p.end_over base jt gh⟩

theoremₛ smallLiftLaw_derives : Derives ZFC smallLiftLaw :=
  of_models (.zf .extensionality) fun _ => smallLiftLaw_models

theoremₛ smallLiftLaw_in_L_derives : Derives ZF (inL smallLiftLaw) :=
  in_L _ fun _ h => smallLiftLaw_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
