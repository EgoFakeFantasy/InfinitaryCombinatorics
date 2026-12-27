import MorassTwoCapSpectrum

/-! # Two uses of the endpoint lift

An ordinary simplified morass gives an open projection whose induced
diagram realizes precisely the ranks through θ, in a single diagram.
Lifting through the last stage also gives an actual system with final
width θ+1. The successor here is ordinal, not cardinal.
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

set_predicate CapLift_d / morassTwoCapLift_m (D N U V H) in M :=
  ⟪TipTable_d(D,N) ∧ Diagram_d(D,N) ∧ Stages_d(D,U,H) ∧
    NarrowLevels_d(U,H,N) ∧ Projects_d(U,V,H) ∧
    ∃ W K, CapTable_d(U,V,H,W,K) ∧
      ∀ j ∈ H, ∀ i a A b B f t, Cell_d(V,i,a,A) → Cell_d(V,j,b,B) →
        Map_d(V,i,j,f) → Cap_d(a,b,f,t) →
        ∃ m, Leg_d(U,i,j,m) ∧ CapCode_d(W,a,b,f,t,m)⟫

theoremₛ CapRows.lifted (ctx : CapRows Z D N U V H W K) : CapLift_d D N U V H := by
  refine ⟨ctx.rows.table,ctx.rows.diagram,ctx.stages,ctx.upper_bound,ctx.projection,W,K,ctx.table,?_⟩
  intro j jh i a A b B f t ci cj p q
  obtain ⟨_,mk,c⟩ := ctx.pool.cap_code Z a b f t
  exact ⟨_,(ctx.leg jh cj).mpr ⟨mk,_,_,_,_,ci,p,q,c⟩,c⟩

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate EndpointDiagram_d / morassTwoEndpointDiagram_m (κ θ V D U L R E A p) in M using I :=
  ⟪CapLift_d(D,κ,U,V,κ) ∧ OpenProjection_d(κ,θ,D,U,V,L) ∧
    InducedLimit_d(D,U,V,κ,θ,R,E,A) ∧
    (∀ x ∈ θ, ∀ w B, Cell_d(E,x,w,B) → Formula.satisfies_isSuccessor_iff(w,x)) ∧
    Position_d(E,θ,p,θ) ∧ (∀ i ∈ θ, rd_entry0_sat_l(i,i,p)) ∧
    ∀ β, (∃ q, Position_d(E,θ,q,β)) ↔ Le_d(β,θ)⟫

set_predicate EndpointSystem_d / morassTwoEndpointSystem_m (κ θ V J G F T) in M using I :=
  ⟪Formula.satisfies_isSuccessor_iff(J,θ) ∧ Formula.satisfies_isSuccessor_iff(G,κ) ∧
    CapLift_d(F,J,T,V,G) ∧ System_d(κ,θ,J,F,T)⟫

end

theoremₛ endpoint_diagram (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (s : Simplified_d (pairs Z) κ θ V) :
    ∃ D U L R E A p, EndpointDiagram_d (pairs Z) κ θ V D U L R E A p := by
  obtain ⟨pd,small⟩ := reference_levels s base.ord
  have st : Stage Z V κ := ⟨base.ord,pd⟩
  obtain ⟨D,U,W,K,lift₀⟩ := cap_rows st base.ord small
  obtain ⟨⟨L,sk,d⟩,_,c⟩ := s
  have top : AtTop Z κ θ D U V L :=
    ⟨⟨lift₀.as_projection,base.lim,⟨KP.successor_isOrdinal (ZF.modelsKP Z) base.ord sk,d⟩,
      sk.predecessor_mem,c⟩,lift₀.rows.low base.lim,
      fun _ jk => lift₀.lights base (fun _ e => e) small jk⟩
  obtain ⟨R,E,A,g⟩ := top.induce_regular base
  have pan : CapPanel Z D κ U V κ L θ R E W K :=
    ⟨⟨⟨top.toLimitProjection,g.1⟩,g.2.1⟩,lift₀⟩
  have b := (base.next ht).2
  obtain ⟨_,h,e⟩ := pan.endpoint_path b
  exact ⟨D,U,L,R,E,A,_,lift₀.lifted,(openProjection_iff Z).mpr top,g,
    fun _ xt _ _ => pan.width xt,h,e,fun _ => pan.spectrum b⟩

theoremₛ endpoint_system (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (s : Simplified_d (pairs Z) κ θ V) (sj : M.SuccessorOf J θ) :
    ∃ G F T, EndpointSystem_d (pairs Z) κ θ V J G F T := by
  obtain ⟨kt,t⟩ := base.next ht
  obtain ⟨⟨G,sg,d⟩,low,_,last⟩ := s
  have st : Stage Z V G := ⟨KP.successor_isOrdinal (ZF.modelsKP Z) base.ord sg,d⟩
  have oj := KP.successor_isOrdinal (ZF.modelsKP Z) ht.1 sj
  have tj := sj.predecessor_mem
  have kg := sg.predecessor_mem
  have n : NarrowLevels_d V G J := by
    intro i ig a A c
    rcases pred_cases Z sg ig with eq|ik
    · subst i
      exact (d.1.eq kg last c).1 ▸ tj
    exact oj.transitive _ tj _ (ht.1.transitive _ kt _ (low _ ik _ _ c).1)
  obtain ⟨F,T,_,_,ctx⟩ := cap_rows st oj n
  have lowV : Low_d κ V := fun _ ik _ _ c => (low _ ik _ _ c).1
  have lowT : Low_d κ T := by
    intro i ik a A c
    obtain ⟨_,v⟩ := ctx.old (st.down kg ik) c
    exact lowV _ ik _ _ v
  have lowF : Low_d θ F := fun _ it _ _ c =>
    below_limit Z t.lim it (ctx.rows.row (oj.transitive _ tj _ it) c).1
  have kj := oj.transitive _ tj _ kt
  have lowK : Low_d κ F := fun _ ik _ _ c =>
    below_limit Z base.lim ik (ctx.rows.row (oj.transitive _ kj _ ik) c).1
  obtain ⟨_,B,cf⟩ := ctx.rows.cell tj
  obtain ⟨_,ct⟩ := ctx.cell kg last
  have cf' := same_successor Z (ctx.rows.row tj cf).1 sj
  refine ⟨G,F,T,sj,sg,ctx.lifted,ctx.rows.diagram.simplified (A := B) t sj lowF ?_,lowK,
    ⟨G,sg,ctx.stages⟩,lowT,fun _ ik => ctx.lights base (st.ord.transitive _ kg) lowV ik,_,ct⟩
  exact cf' ▸ cf

theoremₛ EndpointDiagram_d.reachable (s : EndpointDiagram_d (pairs Z) κ θ V D U L R E A p)
    (l : Le_d β θ) : Reachable_d (pairs Z) κ θ β := by
  obtain ⟨_,b,g,_,_,_,all⟩ := s
  obtain ⟨_,k⟩ := (all _).mpr l
  exact ⟨D,U,V,L,R,E,A,_,b,g,k⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
