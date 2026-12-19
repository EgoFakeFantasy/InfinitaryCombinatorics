import MorassCutCases

/-! # The split step when the strict prefix already has a realization

The last predecessor may be absent, be the first point, have an
immediate predecessor, or admit a comparison with the same strict
prefix into an earlier mark. These are sufficient alternatives.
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

set_predicate DirectCut_d / directCutMorass_m (G h y) in M :=
  ⟪(¬ ∃ i ∈ h, ∃ x, Incoming_d(G,i,x,h,y)) ∨
    ∃ i x g, LastSource_d(G,h,y,i,x,g) ∧ SingleValued_d(g) ∧
      (Formula.satisfies_isEmpty_iff(x) ∨ (∃ t, Formula.satisfies_isSuccessor_iff(x,t)) ∨
        Companion_d(G,h,i,g,x,y))⟫

theoremₛ DirectCut_d.choose (cut : DirectCut_d G h y)
    (ctx : Stage Z D r) (hr : M.mem h r) (st : Straighten_d D r)
    (prep : Prepared_d G D h S) (gaps : ComparisonGaps_d G D h S)
    (law : NodeLaws_d G h) (agree : NodeAgreement_d G h)
    (c : Cell_d D h u A) (o : M.IsOrdinal y)
    (rank : Arrow_d y u F) (lift : LiftsInto_d G D S h h F) :
    ∃ d, M.mem d u ∧ ReadyCut_d G D S h F y d := by
  rcases cut with nil|⟨i,x,g,src,fn,cases⟩
  · obtain ⟨d,du⟩ := (ctx.row hr c).2.1
    refine ⟨d,du,?_⟩
    intro i ih f x _ _ m e
    exact (nil ⟨i,ih,x,f,m,e⟩).elim
  have ih := src.1
  have m := src.2.1
  have xy := src.2.2.1
  obtain ⟨k,a,ka⟩ := prep.2.2.2 i ih x y ⟨g,m,xy⟩
  have one : ∃ d, M.mem d u ∧ CutLift_d D S F h i k g x y a d := by
    rcases cases with z|⟨t,s⟩|b
    · exact ctx.first_cut hr (ctx.straight_includes st) prep.1 c ih ka z F g y
    · exact ctx.next_cut hr st prep law c ih ka m xy fn rank lift s
    exact b.cut o rank lift ih ka
  obtain ⟨d,du,l⟩ := one
  exact ⟨d,du,l.ready ctx hr prep gaps law agree src ka⟩

theoremₛ ReadyCut_d.place (cut : ReadyCut_d G D S h F y d)
    (ctx : Stage Z D r) (base : Base Z ω κ)
    (p : M.SuccessorOf r h) (s : M.SuccessorOf j r) (t : M.SuccessorOf n j)
    (width : NarrowLevels_d D r κ) (st : Straighten_d D r)
    (layout : Addresses_d D h S) (c : Cell_d D h u A) (du : M.mem d u)
    (o : M.IsOrdinal y) (sy : M.SuccessorOf z y)
    (rank : Arrow_d y u F) (lift : LiftsInto_d G D S h h F) :
    ∃ E H v w f, Padded Z D E h r j n u v w d f ∧ NarrowLevels_d E n κ ∧
      Straighten_d E n ∧ Arrow_d z w H ∧ AddsMark_d F y v H ∧ LiftsInto_d G E S h j H := by
  obtain ⟨E,v,w,f,pad,b,e⟩ := ctx.pad base p s t width st c du
  obtain ⟨H,a⟩ := pad.place e layout lift cut o sy rank
  exact ⟨E,H,v,w,f,pad,b,e,a⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate SplitRow_d / splitRowMorass_m () in M using I :=
  ⟪∀ ω κ G D S h r j n y z u A F,
    Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) →
    Formula.satisfies_isOrdinal_iff(r) → Formula.satisfies_isSuccessor_iff(r,h) →
    Formula.satisfies_isSuccessor_iff(j,r) → Formula.satisfies_isSuccessor_iff(n,j) →
    Diagram_d(D,r) → NarrowLevels_d(D,r,κ) → Straighten_d(D,r) →
    Cell_d(D,h,u,A) → Formula.satisfies_isOrdinal_iff(y) →
    Formula.satisfies_isSuccessor_iff(z,y) → Arrow_d(y,u,F) → LiftsInto_d(G,D,S,h,h,F) →
    Prepared_d(G,D,h,S) → ComparisonGaps_d(G,D,h,S) →
    NodeLaws_d(G,h) → NodeAgreement_d(G,h) → DirectCut_d(G,h,y) →
    ∃ E H v w, Diagram_d(E,n) ∧ NarrowLevels_d(E,n,κ) ∧ Straighten_d(E,n) ∧
      (∀ i ∈ r, ∀ a B, Cell_d(E,i,a,B) ↔ Cell_d(D,i,a,B)) ∧
      (∃ C, Cell_d(E,j,w,C)) ∧ JumpSite_d(E,h,j,v) ∧ RigidPause_d(E,h,r,u) ∧
      Arrow_d(z,w,H) ∧ AddsMark_d(F,y,v,H) ∧ LiftsInto_d(G,E,S,h,j,H)⟫

def splitRow : Sentence := ⟨splitRowMorass_m,splitRowMorass_m_freeClosed⟩

theoremₛ splitRow_models (H : M.Models ZFC) : M.SatisfiesSentence splitRow := by
  let Z := ZFC.models_zf_l H
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (splitRowMorass_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ G D S h r j n y z u A F hw wk reg ro p s t b width st c yo sy rank lift
    prep gaps law agree direct
  have ctx : Stage Z D r := ⟨ro,b⟩
  obtain ⟨d,du,cut⟩ := direct.choose ctx p.predecessor_mem st prep gaps law agree c yo rank lift
  obtain ⟨E,H',v,w,_,pad,narrow,e,a⟩ := cut.place ctx ⟨H,hw,wk,reg⟩ p s t width st
    prep.1 c du yo sy rank lift
  exact ⟨E,H',v,w,pad.diag,narrow,e,pad.old,pad.after,pad.site,pad.rigid,a⟩

theoremₛ splitRow_derives : Derives ZFC splitRow :=
  of_models (.zf .extensionality) fun _ => splitRow_models

theoremₛ splitRow_in_L_derives : Derives ZF (inL splitRow) :=
  in_L _ fun _ h => splitRow_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.Morass
