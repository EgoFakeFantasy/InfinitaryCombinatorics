import MorassStallPad

/-! # Realizing a continuous last comparison on the same narrow row

First insert the ranks and the cut, then split at the cut. The new
location map realizes all incoming comparisons, including the old
cofinal part, and satisfies the interval condition for the next row.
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

set_predicate RowPlacement_d / rowPlacement_m (G D E h S j z H w) in M :=
  ⟪(∀ i ∈ h, ∀ a B, Cell_d(E,i,a,B) ↔ Cell_d(D,i,a,B)) ∧
    (∃ C, Cell_d(E,j,w,C)) ∧ Arrow_d(z,w,H) ∧
    LiftsInto_d(G,E,S,h,j,H) ∧ StallInto_d(G,E,h,S,j,H)⟫

theoremₛ Fan.place (fan : Fan Z G D h S y Q i k g x a)
    (lim : M.IsLimitOrdinal h) (base : Base Z ω κ) (hk : M.mem h κ)
    (width : NarrowLevels_d D h κ) (sites : SplitSites_d G D h S)
    (rigid : RigidSites_d G D h S) (gaps : ComparisonGaps_d G D h S)
    (agree : NodeAgreement_d G h) (src : LastSource_d G h y i x g)
    (p : M.SuccessorOf r h) (s : M.SuccessorOf j r) (t : M.SuccessorOf n j)
    (sy : M.SuccessorOf z y) :
    ∃ E H v w u A, Stage Z E n ∧ NarrowLevels_d E n κ ∧ Straighten_d E n ∧
      RowPlacement_d G D E h S j z H w ∧ Rd_entry_d y v H ∧ JumpSite_d E h j v ∧
      Cell_d E h u A ∧ RigidPause_d E h r u := by
  obtain ⟨B,u,A,F,d,app,stage,narrow,st,rank,lift,stall,du,ready,cut⟩ :=
    fan.choose lim base hk width sites rigid gaps agree src p
  obtain ⟨E,H,v,w,_,pad,size,straight,arr,add,all⟩ := ready.place stage base p s t narrow st
    (app.copies.addresses fan.prep.1) app.last du fan.nodes.1 sy rank lift
  refine ⟨E,H,v,w,u,A,pad.toStage,size,straight,⟨?_,pad.after,arr,all,
    pad.place_stall straight rank stall cut add⟩,(add _ _).mpr (.inr ⟨rfl,rfl⟩),
    pad.site,(pad.old _ p.predecessor_mem _ _).mpr app.last,pad.rigid⟩
  intro l lh a C
  exact (pad.old _ (pad.in_pad lh) _ _).trans (app.1 _ lh _ _)

variable (I : kpair_convention_l.Interpretation M) in
set_predicate ContinuousRow_d / continuousRow_m () in M using I :=
  ⟪∀ ω κ G D h S y i g x r j n z,
    Formula.satisfies_isOmega_iff(ω) → ω ∈ κ → Formula.satisfies_isRegularCardinal_iff(κ) →
    Formula.satisfies_isLimitOrdinal_iff(h) → h ∈ κ → Diagram_d(D,h) →
    NarrowLevels_d(D,h,κ) → Straighten_d(D,h) →
    NodeLaws_d(G,h) → NodeAgreement_d(G,h) → Prepared_d(G,D,h,S) → NodeLine_d(G,h,y) →
    StallBelow_d(G,D,h,S) → SplitSites_d(G,D,h,S) → RigidSites_d(G,D,h,S) →
    ComparisonGaps_d(G,D,h,S) → LastSource_d(G,h,y,i,x,g) → SingleValued_d(g) →
    Formula.satisfies_isOrdinal_iff(x) → ContinuousEnd_d(g,x,y) → Delayed_d(G,h,i,g,x) →
    Formula.satisfies_isSuccessor_iff(r,h) → Formula.satisfies_isSuccessor_iff(j,r) →
    Formula.satisfies_isSuccessor_iff(n,j) → Formula.satisfies_isSuccessor_iff(z,y) →
    ∃ E H v w u A, Diagram_d(E,n) ∧ NarrowLevels_d(E,n,κ) ∧ Straighten_d(E,n) ∧
      RowPlacement_d(G,D,E,h,S,j,z,H,w) ∧ rd_entry0_sat_l(y,v,H) ∧ JumpSite_d(E,h,j,v) ∧
      Cell_d(E,h,u,A) ∧ RigidPause_d(E,h,r,u)⟫

def continuousRow : Sentence := ⟨continuousRow_m,continuousRow_m_freeClosed⟩

theoremₛ continuousRow_models (H : M.Models ZFC) : M.SatisfiesSentence continuousRow := by
  let Z := ZFC.models_zf_l H
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (continuousRow_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ G D h S y i g x r j n z hw wk reg lim hk diag width st law agree prep nodes
    old sites rigid gaps src fn xo cof delay p s t sy
  obtain ⟨Q,read⟩ := threads_ex Z G D h S y
  obtain ⟨k,a,ka⟩ := prep.2.2.2 _ src.1 _ _ ⟨g,src.2.1,src.2.2.1⟩
  have fan : Fan Z G D h S y Q i k g x a :=
    ⟨⟨⟨lim.1,diag⟩,prep,nodes,read⟩,law,old,st,src.1,src.2.1,src.2.2.1,ka,fn,xo,cof,delay⟩
  obtain ⟨E,H',v,w,u,A,stage,a'⟩ :=
    fan.place lim ⟨H,hw,wk,reg⟩ hk width sites rigid gaps agree src p s t sy
  exact ⟨E,H',v,w,u,A,stage.diag,a'⟩

theoremₛ continuousRow_derives : Derives ZFC continuousRow :=
  of_models (.zf .extensionality) fun _ => continuousRow_models

theoremₛ continuousRow_in_L_derives : Derives ZF (inL continuousRow) :=
  in_L _ fun _ h => continuousRow_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.Morass
