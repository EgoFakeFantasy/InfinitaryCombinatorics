import InfinitaryCombinatorics.Constructible.MorassTwoRoute
import InfinitaryCombinatorics.Constructible.MorassTwoResetLift
import MorassTwoDirectSystem

/-! # Lifting a prescribed gap-one projection through the top row

The recursion does not require continuity at countable cofinalities.
It delivers an actual system with direct terminal width κ⁺ and admits
a new upper terminal row over every extension of the same proper lower
rows. Getting a width κ⁺⁺ extension requires further work.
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


theoremₛ free_route (base : Base Z ω κ) (st : Stage Z V κ)
    (n : NarrowLevels_d V κ κ) (r : ResetsThrough_d V κ) (R : M.Domain) :
    ∃ P D U, FreeRoute_d (pairs Z) κ V R P D U := by
  obtain ⟨P,plan⟩ := zero_plan st ⟨_,base.wk⟩ n R
  rcases route base st n r plan.1 with ⟨D,U,t⟩|⟨_,_,_,_,_,failed⟩
  · exact ⟨P,D,U,plan,t,plan.good (t.projection base.ord) (fun _ h => h) t.2.2⟩
  exact (plan.unblocked st failed).elim

theoremₛ freeRouteLaw_models (h : M.Models ZFC) : M.SatisfiesSentence freeRouteLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoFreeRouteLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ V hw wk reg d n r
  have base : Base Z ω κ := ⟨h,hw,wk,reg⟩
  exact free_route base ⟨base.ord,d⟩ n r

theoremₛ freeRouteLaw_derives : Derives ZFC freeRouteLaw :=
  of_models (.zf .extensionality) fun _ => freeRouteLaw_models

theoremₛ freeRouteLaw_in_L_derives : Derives ZF (inL freeRouteLaw) :=
  in_L _ fun _ h => freeRouteLaw_models (js_zfc_l (lZF h) (h.2 _ .constructible))

theoremₛ direct_systems (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (v : Simplified_d (pairs Z) κ θ V) (resets : ResetsThrough_d V κ) :
    DirectSystems_d (pairs Z) κ θ V := by
  obtain ⟨st,n⟩ := proper_part base v
  obtain ⟨⟨G,gk,vg⟩,_,_,c⟩ := v
  obtain ⟨J,_,jt⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) ht.1
  have rs : ResetsAt_d V κ := resets κ (.inl rfl) base.lim
  intro R
  obtain ⟨P,D,U,t⟩ := free_route base st n resets R
  have ctx := t.2.1.top base.lim gk vg c
  obtain ⟨X,E,A,h⟩ := ctx.induce_iff.mpr (ctx.good_min base.lim t.2.2)
  obtain ⟨F,T,lift⟩ := ctx.reset_lift rs jt gk h
  refine ⟨P,D,U,J,G,X,E,A,F,T,t,jt,gk,(openProjection_iff Z).mpr ctx,
    lift,ctx.direct base ht jt gk lift,?_⟩
  intro Y y cp
  obtain ⟨S,p⟩ := ctx.reset_end rs jt gk h y cp
  exact ⟨S,p,ctx.upper gk p⟩

theoremₛ directSystemLaw_models (h : M.Models ZFC) : M.SatisfiesSentence directSystemLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoDirectSystemLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ θ V hw wk reg ht v r
  exact direct_systems ⟨h,hw,wk,reg⟩ ht v r

theoremₛ directSystemLaw_derives : Derives ZFC directSystemLaw :=
  of_models (.zf .extensionality) fun _ => directSystemLaw_models

theoremₛ directSystemLaw_in_L_derives : Derives ZF (inL directSystemLaw) :=
  in_L _ fun _ h => directSystemLaw_models (js_zfc_l (lZF h) (h.2 _ .constructible))

theoremₛ direct_construction (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (all : ∀ x : M.Domain, L_d x) :
    ∃ V, Simplified_d (pairs Z) κ θ V ∧ Pattern_d V κ ∧ DirectSystems_d (pairs Z) κ θ V := by
  obtain ⟨_,V,_,_,v,r,_⟩ := patterned_seed base ht all
  exact ⟨V,v,r,direct_systems base ht v r.2⟩

theoremₛ directConstruction_models (H : M.Models ZFL) : M.SatisfiesSentence directConstruction := by
  let Z := lZF H
  have vl := H.2 _ .constructible
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  have all := (vl_sat_l (ZF.modelsKP Z) f).mp
    ((Structure.satisfiesSentence_iff M Axioms.vl_axiom).mp vl f)
  apply (directConstruction_iff Z).mpr
  intro ω κ θ hw wk reg ht
  exact direct_construction ⟨js_zfc_l Z vl,hw,wk,reg⟩ ht all

theoremₛ directConstruction_derives : Derives ZFL directConstruction :=
  of_models (.zf .extensionality) fun _ => directConstruction_models

theoremₛ directConstruction_in_L_derives : Derives ZF (inL directConstruction) :=
  in_L _ fun _ => directConstruction_models

end InfinitaryCombinatorics.Jensen.MorassTwo
