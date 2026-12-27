import InfinitaryCombinatorics.Constructible.MorassTwoBothRows
import MorassTwoRankLaw

/-! # Completing a system from unbounded individual ranks

Concentration fixes the proper diagrams before either final row is
appended. The only cardinal arithmetic required in ZFC is the local
power bound. Inside L this follows from the constructible power bound.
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


theoremₛ rank_conclusion (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (hu : M.IsHartogsNumber (pairs Z) μ θ) (small : SmallPower_d (pairs Z) κ θ) :
    RankConclusion_d (pairs Z) κ θ μ := by
  refine ⟨ranks_iff base ht hu small,?_⟩
  intro h
  obtain ⟨Q,_,U,_,_,_,E,A,_,_,a⟩ := h.collect base ht hu small
  exact (large_iff base ht hu).mp ⟨E,U,A,Q,a⟩

theoremₛ rankLaw_models (h : M.Models ZFC) : M.SatisfiesSentence rankLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoRankLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ θ μ hw wk reg ht hu
  exact rank_conclusion (Z := Z) (ω := ω) ⟨h,hw,wk,reg⟩ ht hu

theoremₛ rankCriterion_models (h : M.Models ZFL) : M.SatisfiesSentence rankCriterion := by
  let Z := lZF h
  have vl := h.2 _ .constructible
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoRankCriterion_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ θ μ hw wk reg ht hu
  have base : Base Z ω κ := ⟨js_zfc_l Z vl,hw,wk,reg⟩
  exact rank_conclusion base ht hu (small_power_of_constructible base ht vl)

theoremₛ rankLaw_derives : Derives ZFC rankLaw :=
  of_models (.zf .extensionality) fun _ => rankLaw_models

theoremₛ rankCriterion_derives : Derives ZFL rankCriterion :=
  of_models (.zf .extensionality) fun _ => rankCriterion_models

theoremₛ rankCriterion_in_L_derives : Derives ZF (inL rankCriterion) :=
  in_L _ fun _ => rankCriterion_models

theoremₛ of_unbounded_ranks (h : M.Models ZFL) (p : M.SatisfiesSentence rankGoal) :
    M.SatisfiesSentence statement := by
  let Z := lZF h
  have vl := h.2 _ .constructible
  apply (statement_iff Z).mpr
  intro ω κ θ μ hw unc reg ht hu
  have base : Base Z ω κ := ⟨js_zfc_l Z vl,hw,unc.2,reg⟩
  exact (rank_conclusion base ht hu (small_power_of_constructible base ht vl)).2
    ((rankGoal_iff Z).mp p _ _ _ _ hw unc.2 reg ht hu)

theoremₛ ranks_in_L_derives (d : Derives ZF (inL rankGoal)) : Derives ZF (inL statement) := by
  apply of_models .extensionality
  intro M h
  exact (rel_iff h statement).mpr (of_unbounded_ranks (l_model_zfl_l h)
    ((rel_iff h rankGoal).mp (FirstOrderSemantics.sound_l h d)))

end InfinitaryCombinatorics.Jensen.MorassTwo
