import MorassClosedVisits

/-! # Row choices from ordinary morass conditions

Closed predecessor levels give a last source at a noncofinal node.
At a limit source use the companion in the bounded case. In the
continuous case the common-level axiom rules out a uniform bound on
the visits of the strict prefix.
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

set_predicate PrefixLimits_d / prefixLimits_m (G h) in M :=
  ⟪∀ i ∈ h, ∀ x y g, Recorded_d(G,i,h,g) → rd_entry0_sat_l(x,y,g) →
    SingleValued_d(g) ∧ Formula.satisfies_isOrdinal_iff(x) ∧
    (Formula.satisfies_isLimitOrdinal_iff(x) →
      (¬ ContinuousEnd_d(g,x,y) → Companion_d(G,h,i,g,x,y)) ∧
      (ContinuousEnd_d(g,x,y) → ∀ j ∈ h, i ∈ j → CommonVisit_d(G,h,g,x,j) →
        VisitsAt_d(G,h,y,j)))⟫

set_predicate OrdinaryRow_d / ordinaryRow_m (G h z) in M :=
  ⟪Formula.satisfies_isOrdinal_iff(z) ∧ ClosedVisits_d(G,h) ∧ PrefixLimits_d(G,h) ∧
    (∀ y ∈ z, ∀ t ∈ y, CofinalNode_d(G,h,t)) ∧
    ∀ y ∈ z, CofinalNode_d(G,h,y) → ∀ t ∈ y, JointNode_d(G,h,t,y)⟫

theoremₛ ClosedVisits_d.last_source (closed : ClosedVisits_d G h)
    (Z : M.Models ZF) (o : M.IsOrdinal h) (iso : ¬ CofinalNode_d G h y)
    (ne : ∃ i, M.mem i h ∧ ∃ x, Incoming_d G i x h y) :
    ∃ i x g, LastSource_d G h y i x g := by
  have bounded : ∃ s, M.mem s h ∧ ∀ l, M.mem l h → VisitsAt_d G h y l → Until_d l s := by
    apply Classical.byContradiction
    intro none
    apply iso
    intro s sh
    apply Classical.byContradiction
    intro no
    refine none ⟨s,sh,?_⟩
    intro i ih hit
    rcases o.compare_eq_l Z.1 ih sh with e|l|l
    · exact .inl e
    · exact .inr l
    exact (no ⟨i,ih,l,hit⟩).elim
  obtain ⟨s,sh,b⟩ := bounded
  obtain ⟨j,jh,e⟩ := ne
  obtain ⟨i,ih,_,⟨x,g,m,xy⟩,max⟩ := closed _ _ sh _ jh (b _ jh e) e
  exact ⟨i,x,g,ih,m,xy,fun l lh t lt => max _ lh (b _ lh ⟨t,lt⟩) ⟨t,lt⟩⟩

theoremₛ LastSource_d.cases (src : LastSource_d G h y i x g)
    (Z : M.Models ZF) (o : M.IsOrdinal h) (law : NodeLaws_d G h)
    (branch : Branching_d G h) (closed : ClosedVisits_d G h) (pref : PrefixLimits_d G h) :
    DirectCut_d G h y ∨ DelayCase_d G h y := by
  have ih := src.1
  have m := src.2.1
  have xy := src.2.2.1
  obtain ⟨fn,xo,cases⟩ := pref _ ih _ _ _ m xy
  by_cases ne : ∃ t, M.mem t x
  · obtain ⟨t,tx⟩ := ne
    rcases limit_or_next Z xo tx with lim|step
    · obtain ⟨bound,continuous⟩ := cases lim
      by_cases co : ContinuousEnd_d g x y
      · obtain ⟨z,zy,_⟩ := (law.1 _ ih _ _ _ m xy _ tx).1
        refine .inr ⟨⟨z,zy⟩,i,x,g,src,fn,xo,co,?_⟩
        apply Classical.byContradiction
        intro no
        obtain ⟨j,jh,ij,e⟩ := closed.synchronize Z o xo ⟨t,tx⟩ law branch ih m xy fn no
        obtain ⟨a,ay⟩ := continuous co _ jh ij e
        rcases src.2.2.2 _ jh _ ay with rfl|ji
        · exact KP.mem_irrefl_d (ZF.modelsKP Z) _ ij
        exact KP.mem_irrefl_d (ZF.modelsKP Z) _ ((o.mem ih).transitive _ ji _ ij)
      exact .inl (.inr ⟨i,x,g,src,fn,.inr (.inr (bound co))⟩)
    exact .inl (.inr ⟨i,x,g,src,fn,.inr (.inl step)⟩)
  exact .inl (.inr ⟨i,x,g,src,fn,.inl (fun t tx => ne ⟨t,tx⟩)⟩)

theoremₛ OrdinaryRow_d.demand (row : OrdinaryRow_d G h z)
    (Z : M.Models ZF) (o : M.IsOrdinal h) (law : NodeLaws_d G h) (branch : Branching_d G h) :
    RowDemand_d G h z := by
  obtain ⟨zo,closed,pref,lower,joint⟩ := row
  by_cases iso : ∃ y, M.mem y z ∧ ¬ CofinalNode_d G h y
  · obtain ⟨y,yz,no⟩ := iso
    rcases limit_or_next Z zo yz with lim|⟨t,sy⟩
    · obtain ⟨t,tz,yt⟩ := lim.2.2 _ yz
      exact (no (lower _ tz _ yt)).elim
    rcases pred_cases Z sy yz with rfl|yt
    · have live : LivePart_d G h y := by
        refine ⟨zo.mem yz,?_⟩
        intro u uy
        have co := lower _ yz _ uy
        exact ⟨co,joint _ (zo.transitive _ yz _ uy) co⟩
      refine .inr ⟨y,sy,live,?_⟩
      by_cases ne : ∃ i, M.mem i h ∧ ∃ x, Incoming_d G i x h y
      · obtain ⟨i,x,g,src⟩ := closed.last_source Z o no ne
        exact src.cases Z o law branch closed pref
      exact .inl (.inl ne)
    exact (no (lower _ sy.predecessor_mem _ yt)).elim
  refine .inl ⟨zo,?_⟩
  intro y yz
  have co : CofinalNode_d G h y := Classical.byContradiction fun no => iso ⟨y,yz,no⟩
  exact ⟨co,joint _ yz co⟩

end InfinitaryCombinatorics.Jensen.Morass
