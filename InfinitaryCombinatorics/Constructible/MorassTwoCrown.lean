import InfinitaryCombinatorics.Constructible.MorassTwoSiteRun
import MorassTwoCrownLaw

/-! # Realizing an arbitrary ordinal below κ⁺ at the critical row

The old tower and all of its comparisons survive passage to the new size bound.
The ordinal being prescribed is embedded in a row, not its path rank.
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

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

variable {Γ : M.Domain}

theoremₛ TerminalPlan_d.finish (plan : TerminalPlan_d κ θ δ Γ B) (base : Base Z ω κ)
    (ht : M.IsHartogsNumber (pairs Z) θ κ) (seq : SiteSequence_d (pairs Z) κ B D U i x f κ P)
    (tab : SiteTable_d (pairs Z) κ B P E T J Y) :
    ∃ L F W g, Crown_d (pairs Z) κ θ δ B P E T J Y L F W g := by
  obtain ⟨kt,next⟩ := base.next ht
  have idx := (tab.index base seq.run).above ht.1 kt
  have op := tab.1.openAbove base.lim ht.1 kt
  obtain ⟨_,c⟩ := plan.2.2.2
  obtain ⟨L,s⟩ := idx.graph plan.2.2.1 plan.1.predecessor_mem
  obtain ⟨F,W,g,v⟩ := op.change_limit next tab.2.1 tab.2.2.1 (ht.1.mem plan.small)
    (idx.cone plan.2.2.1 plan.1.predecessor_mem c s)
  exact ⟨L,F,W,g,⟨_,_,_,_,_,seq⟩,tab,s,v⟩

theoremₛ TerminalPlan_d.build (plan : TerminalPlan_d κ θ δ Γ B) (base : Base Z ω κ)
    (ht : M.IsHartogsNumber (pairs Z) θ κ) :
    ∃ P E T J Y L F W g, Crown_d (pairs Z) κ θ δ B P E T J Y L F W g := by
  obtain ⟨_,_,_,_,_,start⟩ := (plan.2.1.forest Z).initial base
  obtain ⟨P,seq⟩ := plan.2.1.realize base start
  obtain ⟨E,T,J,Y,tab⟩ := seq.run.complete base plan.2.1
  exact ⟨P,E,T,J,Y,plan.finish base ht seq tab⟩

theoremₛ mark_at_kappa_iff (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (od : M.IsOrdinal δ) :
    M.mem δ θ ↔ ∃ F W g, MarkAtKappa_d (pairs Z) κ θ δ F W g := by
  constructor
  · intro dt
    obtain ⟨_,_,plan⟩ := terminal_plan base ht dt
    obtain ⟨_,_,_,_,_,_,_,_,_,v⟩ := plan.build base ht
    exact ⟨_,_,_,v.mark⟩
  rintro ⟨_,_,_,v⟩
  exact v.small (base.next ht).2 od

theoremₛ crownLaw_models (h : M.Models ZFC) : M.SatisfiesSentence crownLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoCrownLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ θ hw wk reg ht
  have base : Base Z ω κ := ⟨h,hw,wk,reg⟩
  refine ⟨fun δ od => ⟨mark_at_kappa_iff base ht od,terminal_plan base ht⟩,?_⟩
  intro δ Γ B plan
  refine ⟨plan.build base ht,?_⟩
  intro D U i x a P E T J Y seq tab
  obtain ⟨_,_,_,_,v⟩ := plan.finish base ht seq tab
  exact ⟨_,_,_,_,v,v.rule plan base ht.1 (base.next ht).1⟩

theoremₛ crownLaw_derives : Derives ZFC crownLaw :=
  of_models (.zf .extensionality) fun _ => crownLaw_models

theoremₛ crownLaw_in_L_derives : Derives ZF (inL crownLaw) :=
  in_L _ fun _ h => crownLaw_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
