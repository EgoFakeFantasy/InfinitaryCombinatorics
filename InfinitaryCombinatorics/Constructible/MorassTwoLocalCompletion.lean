import InfinitaryCombinatorics.Constructible.MorassTwoRankCompletion
import InfinitaryCombinatorics.Constructible.MorassTwoDirectSystem
import MorassTwoFirstBoundary

/-! # Testing individual ranks against any ordinary morass

The constructible model supplies both an ordinary comparison diagram
at θ and an open projection at κ. These two facts already realize all
ranks below θ. The mark test at the second successor is still required.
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


theoremₛ initialRanks_models (h : M.Models ZFL) : M.SatisfiesSentence initialRanks := by
  let Z := lZF h
  apply (initialRanks_iff Z).mpr
  intro ω κ θ hw wk reg ht β m
  have base : Base Z ω κ := ⟨js_zfc_l Z (h.2 _ .constructible),hw,wk,reg⟩
  obtain ⟨V,_,_,a⟩ := (directConstruction_iff Z).mp (directConstruction_models h)
    _ _ _ hw wk reg ht
  obtain ⟨_,_,_,_,_,_,_,_,_,_,t⟩ := a κ
  exact ((openProjection_iff Z).mp t.2.2.2.1).initial base ht m

theoremₛ initialRanks_derives : Derives ZFL initialRanks :=
  of_models (.zf .extensionality) fun _ => initialRanks_models

theoremₛ initialRanks_in_L_derives : Derives ZF (inL initialRanks) :=
  in_L _ fun _ => initialRanks_models

theoremₛ localSuccess_iff (h : M.Models ZFL) (base : Base (lZF h) ω κ)
    (ht : M.IsHartogsNumber (pairs (lZF h)) θ κ) (hu : M.IsHartogsNumber (pairs (lZF h)) μ θ) :
    LocalSuccess_d (pairs (lZF h)) κ θ μ ↔ UnboundedRanks_d (pairs (lZF h)) κ θ μ := by
  constructor
  · rintro ⟨_,_,s,g,t⟩
    exact (referenceTests_iff base ht s g).mp t
  intro all
  obtain ⟨G,g⟩ := reference_in_L h (base.next ht).2 hu
  have stat := oc_stationary_self_l (base.next ht).2.lim
  exact ⟨θ,G,stat,g,(referenceTests_iff base ht stat g).mpr all⟩

theoremₛ localCriterion_models (h : M.Models ZFL) : M.SatisfiesSentence localCriterion := by
  let Z := lZF h
  have vl := h.2 _ .constructible
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoLocalCriterion_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ θ μ hw wk reg ht hu
  have base : Base Z ω κ := ⟨js_zfc_l Z vl,hw,wk,reg⟩
  have e := localSuccess_iff h base ht hu
  exact ⟨reference_in_L h (base.next ht).2 hu,e,fun a =>
    (rank_conclusion base ht hu (small_power_of_constructible base ht vl)).2 (e.mp a)⟩

theoremₛ localCriterion_derives : Derives ZFL localCriterion :=
  of_models (.zf .extensionality) fun _ => localCriterion_models

theoremₛ localCriterion_in_L_derives : Derives ZF (inL localCriterion) :=
  in_L _ fun _ => localCriterion_models

theoremₛ local_rank_goals (h : M.Models ZFL) :
    M.SatisfiesSentence localGoal ↔ M.SatisfiesSentence rankGoal := by
  rw [localGoal_iff (lZF h),rankGoal_iff (lZF h)]
  have choice := js_zfc_l (lZF h) (h.2 _ .constructible)
  exact ⟨fun a ω κ θ μ hw wk reg ht hu =>
    (localSuccess_iff h (ω := ω) ⟨choice,hw,wk,reg⟩ ht hu).mp (a ω κ θ μ hw wk reg ht hu),
    fun a ω κ θ μ hw wk reg ht hu =>
    (localSuccess_iff h (ω := ω) ⟨choice,hw,wk,reg⟩ ht hu).mpr (a ω κ θ μ hw wk reg ht hu)⟩

theoremₛ local_rank_in_L_derives_iff :
    Derives ZF (inL localGoal) ↔ Derives ZF (inL rankGoal) := by
  constructor
  · intro a
    apply of_models .extensionality
    intro M h
    exact (rel_iff h rankGoal).mpr ((local_rank_goals (l_model_zfl_l h)).mp
      ((rel_iff h localGoal).mp (FirstOrderSemantics.sound_l h a)))
  intro a
  apply of_models .extensionality
  intro M h
  exact (rel_iff h localGoal).mpr ((local_rank_goals (l_model_zfl_l h)).mpr
    ((rel_iff h rankGoal).mp (FirstOrderSemantics.sound_l h a)))

theoremₛ local_goal_in_L_derives (d : Derives ZF (inL localGoal)) :
    Derives ZF (inL statement) :=
  ranks_in_L_derives (local_rank_in_L_derives_iff.mp d)

end InfinitaryCombinatorics.Jensen.MorassTwo
