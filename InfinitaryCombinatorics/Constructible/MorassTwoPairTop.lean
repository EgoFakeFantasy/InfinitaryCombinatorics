import InfinitaryCombinatorics.Constructible.MorassTwoPairRun
import MorassTwoPairTopLaw

/-! # Closing two prescribed cones at stage κ

Work over the actual pair of proper tables, with the identical earlier
index and labels. Raising the size bound permits both terminal widths,
while the earlier tower still satisfies the stronger κ bounds.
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

variable {Γ Λ : M.Domain}

theoremₛ TerminalPlan_d.finish_pair (one : TerminalPlan_d κ θ δ Γ B)
    (two : TerminalPlan_d κ θ γ Λ C) (base : Base Z ω κ)
    (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (seq : PairSequence_d (pairs Z) κ B C a κ P)
    (tab : PairTable_d (pairs Z) κ κ B C P E T) :
    ∃ F V ξ g q, PairCap_d (pairs Z) κ θ B C P E T F V ξ g q := by
  have eq : Γ = Λ := Z.1.eq_of_same_members _ _ fun l => (one.1 l).trans (two.1 l).symm
  subst Λ
  obtain ⟨kt,next⟩ := base.next ht
  obtain ⟨_,_,_,_,_,_,_,idx⟩ := tab.index base seq.run one.2.1 two.2.1
  have w := idx.above ht.1 kt
  have op := tab.1.openAbove base.lim ht.1 kt
  have kg := one.1.predecessor_mem
  obtain ⟨_,c⟩ := one.2.2.2
  obtain ⟨_,d⟩ := two.2.2.2
  obtain ⟨_,s⟩ := w.first.plan_graph one.2.2.1 kg
  obtain ⟨_,t⟩ := w.second.plan_graph two.2.2.1 kg
  obtain ⟨marked,l,r⟩ := w.marked one.2.2.1 two.2.2.1 kg c d s t
  obtain ⟨F,V,ξ,g,q,out⟩ := op.twin_limit next w.first.root w.first.moves marked l r
  have step := w.close_limit (a := a) one.2.2.1 two.2.2.1 kg c d s t out
  have low := out.2.2.2.1
  have up := out.2.2.2.2.1
  refine ⟨F,V,ξ,g,q,low,up,seq.run.record base.ord ?_,step.1,step.2.1⟩
  exact fun _ _ _ _ _ _ _ _ v => idx.first.preserve (idx.lower v) low up

theoremₛ TerminalPlan_d.build_pair (one : TerminalPlan_d κ θ δ Γ B)
    (two : TerminalPlan_d κ θ γ Λ C) (base : Base Z ω κ)
    (ht : M.IsHartogsNumber (pairs Z) θ κ) :
    ∃ a P E T F V ξ g q, PairSequence_d (pairs Z) κ B C a κ P ∧
      PairTable_d (pairs Z) κ κ B C P E T ∧
      PairCap_d (pairs Z) κ θ B C P E T F V ξ g q := by
  obtain ⟨_,_,_,_,seq,tab⟩ := one.2.1.build_pair two.2.1 base
  obtain ⟨_,_,_,_,_,cap⟩ := one.finish_pair two base ht seq tab
  exact ⟨_,_,_,_,_,_,_,_,_,seq,tab,cap⟩

theoremₛ pair_top_iff (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (od : M.IsOrdinal δ) (og : M.IsOrdinal γ) :
    (M.mem δ θ ∧ M.mem γ θ) ↔ ∃ F V ξ g q, PairTop_d (pairs Z) κ θ δ γ F V ξ g q := by
  constructor
  · rintro ⟨dt,gt⟩
    obtain ⟨_,_,one⟩ := terminal_plan base ht dt
    obtain ⟨_,_,two⟩ := terminal_plan base ht gt
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,cap⟩ := one.build_pair two base ht
    exact ⟨_,_,_,_,_,cap.top one two⟩
  rintro ⟨_,_,_,_,_,p⟩
  exact p.small (base.next ht).2 od og

theoremₛ pairTopLaw_models (h : M.Models ZFC) : M.SatisfiesSentence pairTopLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoPairTopLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ θ hw wk reg ht
  have base : Base Z ω κ := ⟨h,hw,wk,reg⟩
  refine ⟨fun _ _ => pair_top_iff base ht,?_⟩
  intro δ γ Γ Λ B C one two
  exact ⟨one.build_pair two base ht,fun _ _ _ _ => one.finish_pair two base ht⟩

theoremₛ pairTopLaw_derives : Derives ZFC pairTopLaw :=
  of_models (.zf .extensionality) fun _ => pairTopLaw_models

theoremₛ pairTopLaw_in_L_derives : Derives ZF (inL pairTopLaw) :=
  in_L _ fun _ h => pairTopLaw_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
