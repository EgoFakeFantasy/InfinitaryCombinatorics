import MorassMarkLengths
import MorassAssembly

/-! # The only extra test on a marked row

Apply it only at the last mark, only if its predecessors are bounded,
and only if it has a predecessor at all. A nonempty source of successor
order type needs no limit comparison.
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

set_predicate EndRule_d / endRuleMorass_m (G h y) in M :=
  ⟪(∃ i ∈ h, ∃ x, Incoming_d(G,i,x,h,y)) →
    ∃ i x g, LastSource_d(G,h,y,i,x,g) ∧
      (Formula.satisfies_isLimitOrdinal_iff(x) →
        Companion_d(G,h,i,g,x,y) ∨ (ContinuousEnd_d(g,x,y) ∧ Delayed_d(G,h,i,g,x)))⟫

set_predicate LastMarkRule_d / lastMarkRule_m (D G h) in M :=
  ⟪∀ y, rd_entry0_sat_l(h,y,D) → (∀ t, rd_entry0_sat_l(h,t,D) → ¬ y ∈ t) →
    ¬ CofinalNode_d(G,h,y) → EndRule_d(G,h,y)⟫

theoremₛ EndRule_d.cut (rule : EndRule_d G h y)
    (rows : NodeRows Z κ θ D) (tab : SegmentTable_d (pairs Z) ω κ θ D G)
    (law : NodeLaws_d G h) : DirectCut_d G h y ∨ DelayCase_d G h y := by
  by_cases visits : ∃ i, M.mem i h ∧ ∃ x, Incoming_d G i x h y
  · obtain ⟨i,x,g,src,test⟩ := rule visits
    have m := src.2.1
    have e := src.2.2.1
    have fn := tab.function m
    have xo := rows.ko.mem (rows.small (tab.restrict rows m e).1)
    by_cases ne : ∃ a, M.mem a x
    · obtain ⟨a,ax⟩ := ne
      rcases limit_or_next Z xo ax with lim|s
      · rcases test lim with r|⟨co,late⟩
        · exact .inl (.inr ⟨i,x,g,src,fn,.inr (.inr r)⟩)
        obtain ⟨b,bh,_⟩ := (law.1 _ src.1 _ _ _ m e _ ax).1
        exact .inr ⟨⟨b,bh⟩,i,x,g,src,fn,xo,co,late⟩
      exact .inl (.inr ⟨i,x,g,src,fn,.inr (.inl s)⟩)
    exact .inl (.inr ⟨i,x,g,src,fn,.inl (fun t tx => ne ⟨t,tx⟩)⟩)
  exact .inl (.inl visits)

theoremₛ SegmentTable_d.live_part (tab : SegmentTable_d (pairs Z) ω κ θ D G)
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal h) (o : M.IsOrdinal z)
    (freq : ∀ y, M.mem y z → Rd_entry_d h y D ∧ Frequent_d (pairs Z) ω D h y) :
    LivePart_d G h z := by
  refine ⟨o,?_⟩
  intro y yz
  exact (tab.node_line hw lim o ⟨y,yz⟩ (fun t tz =>
    ⟨.inr (freq t tz).1,(freq t tz).2⟩)).2.2 _ yz

theoremₛ SegmentTable_d.frequent (tab : SegmentTable_d (pairs Z) ω κ θ D G)
    (rows : NodeRows Z κ θ D) (co : CofinalNode_d G h y) :
    Frequent_d (pairs Z) ω D h y := by
  intro l lh
  obtain ⟨i,ih,li,x,f,m,e⟩ := co _ lh
  obtain ⟨n,_,r,s,_⟩ := tab.restrict rows m e
  exact ⟨i,ih,li,x,r,n,s⟩

end InfinitaryCombinatorics.Jensen.Morass
