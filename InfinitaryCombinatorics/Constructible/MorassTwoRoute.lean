import InfinitaryCombinatorics.Constructible.MorassTwoSmallLift
import MorassTwoRouteLimit

/-! # A projection of length κ or a countable-cofinality obstruction

The recursion uses the prescribed ordinary diagram and the same
entrance table throughout. If it cannot finish, a genuine jump in
that diagram carries a first ill-founded column over a compatible
prefix. This is not a claim that a failed choice precludes other runs.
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


theoremₛ route (base : Base Z ω κ) (st : Stage Z V κ)
    (n : NarrowLevels_d V κ κ) (r : ResetsThrough_d V κ) (plan : SplitPlan_d κ V P) :
    (∃ E T, Routed_d (pairs Z) κ V P E T) ∨
      ∃ D N U H θ, BlockedRoute_d (pairs Z) ω κ V P D N U H θ := by
  by_cases bad : ∃ D N U H θ, BlockedRoute_d (pairs Z) ω κ V P D N U H θ
  · exact .inr bad
  left
  suffices ∃ R, Aligned Z κ V P R κ by
    obtain ⟨_,s⟩ := this
    exact s.finish base st
  apply Aligned.recursion base st plan
  intro H R hk lim ctx
  obtain ⟨D,U,N,θ,past,openT,start⟩ := ctx.problem base st n r hk lim
  have cof := openT.2.2.2.2.2.2.2.2.1
  have proj := (projectionAt_iff Z).mp start.1
  have good : AllMin_d D U V H θ := by
    apply Classical.byContradiction
    intro failed
    exact bad ⟨D,N,U,H,θ,openT,start,ctx.follows past base.ord,
      proj.failure base.choice base.hw cof failed⟩
  obtain ⟨_,_,jt⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) proj.target
  obtain ⟨_,_,gh⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) lim.1
  obtain ⟨_,_,_,F,T,h⟩ := (start.lift_iff base jt gh).mpr good
  exact ⟨F,T,ctx.resume past cof proj h⟩

theoremₛ route_continuous (base : Base Z ω κ) (st : Stage Z V κ)
    (n : NarrowLevels_d V κ κ) (r : ResetsThrough_d V κ) (plan : SplitPlan_d κ V P)
    (cont : ContinuousAtOmega_d ω κ V) : ∃ E T, Routed_d (pairs Z) κ V P E T := by
  rcases route base st n r plan with h|⟨_,_,_,_,_,failed⟩
  · exact h
  exact (failed.discontinuous cont).elim

theoremₛ routeLaw_models (h : M.Models ZFC) : M.SatisfiesSentence routeLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoRouteLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ V P hw wk reg d n r p
  have base : Base Z ω κ := ⟨h,hw,wk,reg⟩
  have st : Stage Z V κ := ⟨base.ord,d⟩
  exact ⟨route base st n r p,route_continuous base st n r p⟩

theoremₛ routeLaw_derives : Derives ZFC routeLaw :=
  of_models (.zf .extensionality) fun _ => routeLaw_models

theoremₛ routeLaw_in_L_derives : Derives ZF (inL routeLaw) :=
  in_L _ fun _ h => routeLaw_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
