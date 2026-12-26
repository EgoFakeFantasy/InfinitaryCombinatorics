import MorassTwoMarkLaw
import InfinitaryCombinatorics.Constructible.MorassTwoBothRows

/-! # From the old arrow test to a two-gap system

The copy clause for the lower rows runs through the intermediate
panel table. Both append clauses specify the actual terminal rows.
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


theoremₛ AtTop.complete (ctx : AtTop Z κ θ D U V L) (base : Base Z ω κ)
    (ht : M.IsHartogsNumber (pairs Z) θ κ) (hu : M.IsHartogsNumber (pairs Z) μ θ)
    (m : ManyMarks_d (pairs Z) D U V κ θ) :
    ∃ R E A F B T C, InducedLimit_d D U V κ θ R E A ∧
      Append_d E θ F μ B ∧ Append_d U κ T θ C ∧ Copies_d κ D F ∧
      System_d (pairs Z) κ θ μ F T := by
  obtain ⟨R,E,A,Q,t,large⟩ := ctx.large base m
  have c : PanelLimit Z D κ U V κ L θ R E := ⟨⟨ctx.toLimitProjection,t.1⟩,t.2.1⟩
  obtain ⟨F,B,T,C,l,u,s⟩ := large.complete base ht hu
  refine ⟨R,E,A,F,B,T,C,t,l,u,?_,s⟩
  intro i ik w W
  exact (l.1 _ (ht.1.transitive _ (base.next ht).1 _ ik) _ _).trans (c.copies ctx.cofinal _ ik _ _)

theoremₛ markedCompletion_models (h : M.Models ZFC) : M.SatisfiesSentence markedCompletion := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoMarkedCompletion_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ θ μ D U V L hw wk r ht hu a m
  exact ((openProjection_iff Z).mp a).complete ⟨h,hw,wk,r⟩ ht hu m

theoremₛ markedCompletion_derives : Derives ZFC markedCompletion :=
  of_models (.zf .extensionality) fun _ => markedCompletion_models

theoremₛ markedCompletion_in_L_derives : Derives ZF (inL markedCompletion) :=
  in_L _ fun _ h => markedCompletion_models (js_zfc_l (lZF h) (h.2 _ .constructible))

theoremₛ of_marked (h : M.Models ZFC) (p : M.SatisfiesSentence markedConstruction) :
    M.SatisfiesSentence statement := by
  let Z := ZFC.models_zf_l h
  apply (statement_iff Z).mpr
  intro ω κ θ μ hw unc reg ht hu
  obtain ⟨_,_,_,_,a,m⟩ := (markedConstruction_iff Z).mp p _ _ _ hw unc.2 reg ht
  obtain ⟨_,_,_,F,_,T,_,_,_,_,_,s⟩ :=
    ((openProjection_iff Z).mp a).complete ⟨h,hw,unc.2,reg⟩ ht hu m
  exact ⟨F,T,s⟩

theoremₛ marked_in_L_derives (d : Derives ZF (inL markedConstruction)) :
    Derives ZF (inL statement) := by
  apply of_models .extensionality
  intro M h
  have z := l_model_zfl_l h
  exact (rel_iff h statement).mpr (of_marked (js_zfc_l (lZF z) (z.2 _ .constructible))
    ((rel_iff h markedConstruction).mp (FirstOrderSemantics.sound_l h d)))

end InfinitaryCombinatorics.Jensen.MorassTwo
