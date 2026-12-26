import MorassTwoProjectRows
import MorassTwoLongTowers
import MorassTwoWidthGap

/-! # Level projections of proper towers and full systems

The row theorem uses ZF. In ZFC it gives a third, ordinary table
on the same proper stages as the prescribed run. For any normalized
full system the projection is a simplified gap-one morass at κ.
In particular the strict width comparison applies to this very
projection, without selecting another gap-one morass.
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


theoremₛ Stages_d.project (s : Stages_d D U H) (low : Stage Z D N)
    (oh : M.IsOrdinal H) (n : NarrowLevels_d U H N) (root : Rooted_d U H) :
    ∃ V, Projects_d U V H ∧ Diagram_d V H := by
  obtain ⟨V,v⟩ := project_table Z oh low.ord s.1 n
  have ctx : Projection Z D N U V H := ⟨low,oh,s,n,v⟩
  exact ⟨V,v,ctx.diagram root⟩

set_predicate ProjectionLaw_d / morassTwoProjectionLaw_m () in M :=
  ⟪∀ D N U H, Formula.satisfies_isOrdinal_iff(N) → Diagram_d(D,N) →
    Formula.satisfies_isOrdinal_iff(H) → Stages_d(D,U,H) → NarrowLevels_d(U,H,N) →
    Rooted_d(U,H) → ∃ V, Projects_d(U,V,H) ∧ Diagram_d(V,H)⟫

def projectionLaw : Sentence := ⟨morassTwoProjectionLaw_m,morassTwoProjectionLaw_m_freeClosed⟩

theoremₛ projectionLaw_models (Z : M.Models ZF) : M.SatisfiesSentence projectionLaw := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoProjectionLaw_sat_l Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  exact fun _ _ _ _ o d oh s => s.project (show Stage Z _ _ from ⟨o,d⟩) oh

theoremₛ projectionLaw_derives : Derives ZF projectionLaw :=
  of_models .extensionality fun _ => projectionLaw_models

theoremₛ projectionLaw_in_L_derives : Derives ZF (inL projectionLaw) :=
  in_L _ fun _ h => projectionLaw_models (lZF h)

theoremₛ projected_towers (base : Base Z ω κ) (P : M.Domain) :
    ∃ D U V, ProperTables_d (pairs Z) κ D U ∧
      (∀ j, M.mem j κ → Respects_d P D U j) ∧ Rooted_d U κ ∧
      Projects_d U V κ ∧ Diagram_d V κ := by
  obtain ⟨D,U,h,⟨e,L,A,zero,s,c⟩,r⟩ := long_towers_initial base P
  have ⟨d,_,t,_,n,_⟩ := h
  have root : Rooted_d U κ := by
    intro i ik b B ci empty
    obtain rfl : i = e := Z.1.eq_of_same_members _ _
      fun _ => ⟨fun m => (empty _ m).elim,fun m => (zero _ m).elim⟩
    obtain ⟨rfl,_⟩ := t.1.eq ik ci c
    exact ⟨_,zero,s⟩
  obtain ⟨V,v⟩ := t.project (show Stage Z D κ from ⟨base.ord,d⟩) base.ord n.1 root
  exact ⟨D,U,V,h,fun _ l => (r _ l).2,root,v⟩

theoremₛ System_d.project (sys : System_d (pairs Z) κ θ μ D U) (base : Base Z ω κ)
    (kt : M.mem κ θ) (ot : M.IsOrdinal θ) (hs : M.SuccessorOf H κ) (root : Rooted_d U H) :
    ∃ V, Projects_d U V H ∧ Simplified_d (pairs Z) κ θ V ∧ WidthGap_d κ D V := by
  obtain ⟨⟨N,ns,d⟩,_⟩ := sys.1
  obtain ⟨⟨L,ls,s⟩,up,_,A,ca⟩ := sys.2.2
  obtain rfl := same_successor Z hs ls
  have oh := KP.successor_isOrdinal (ZF.modelsKP Z) base.ord hs
  have on' := KP.successor_isOrdinal (ZF.modelsKP Z) ot ns
  have kh := hs.predecessor_mem
  have kn := on'.transitive _ ns.predecessor_mem _ kt
  have n : NarrowLevels_d U H N := by
    intro j jh b B cb
    rcases pred_cases Z hs jh with rfl|jk
    · exact (s.1.eq kh ca cb).1 ▸ ns.predecessor_mem
    exact on'.transitive _ kn _ (up _ jk _ _ cb)
  have low : Stage Z D N := ⟨on',d⟩
  obtain ⟨V,v,diag⟩ := s.project low oh n root
  have ctx : Projection Z D N U V H := ⟨low,oh,s,n,v⟩
  have simp : Simplified_d (pairs Z) κ θ V := by
    refine (frame_iff base).mp ⟨⟨H,hs,diag⟩,?_,v.2.1 _ kh _ _ ca⟩
    intro j jk b B cb
    obtain ⟨_,c⟩ := ctx.cell (oh.transitive _ kh _ jk) cb
    exact up _ jk _ _ c
  exact ⟨V,v,simp,sys.width_gap base kt ot simp⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate LevelProjectionLaw_d / morassTwoLevelProjectionLaw_m () in M using I :=
  ⟪∀ ω κ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ → Formula.satisfies_isRegularCardinal_iff(κ) →
    (∀ P, ∃ D U V, ProperTables_d(κ,D,U) ∧ (∀ j ∈ κ, Respects_d(P,D,U,j)) ∧
      Rooted_d(U,κ) ∧ Projects_d(U,V,κ) ∧ Diagram_d(V,κ)) ∧
    (∀ θ μ D U H, κ ∈ θ → Formula.satisfies_isOrdinal_iff(θ) →
      System_d(κ,θ,μ,D,U) → Formula.satisfies_isSuccessor_iff(H,κ) → Rooted_d(U,H) →
      ∃ V, Projects_d(U,V,H) ∧ Simplified_d(κ,θ,V) ∧ WidthGap_d(κ,D,V))⟫

def levelProjection : Sentence :=
  ⟨morassTwoLevelProjectionLaw_m,morassTwoLevelProjectionLaw_m_freeClosed⟩

theoremₛ levelProjection_models (h : M.Models ZFC) : M.SatisfiesSentence levelProjection := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoLevelProjectionLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ hw wk reg
  have base : Base Z ω κ := ⟨h,hw,wk,reg⟩
  exact ⟨projected_towers base,fun _ _ _ _ _ kt ot sys => sys.project base kt ot⟩

theoremₛ levelProjection_derives : Derives ZFC levelProjection :=
  of_models (.zf .extensionality) fun _ => levelProjection_models

theoremₛ levelProjection_in_L_derives : Derives ZF (inL levelProjection) :=
  in_L _ fun _ h => levelProjection_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
