import MorassDirectStall
import MorassUnmarkedLimit

/-! # The cofinal part of a row, including the empty case

Use the union diagram when there are no marks. Otherwise use the
same enumeration and gates as in the cofinal-row theorem, retaining
the interval condition needed by later rows.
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

set_predicate LivePart_d / livePart_m (G h u) in M :=
  ⟪Formula.satisfies_isOrdinal_iff(u) ∧
    ∀ y ∈ u, CofinalNode_d(G,h,y) ∧ ∀ t ∈ y, JointNode_d(G,h,t,y)⟫

structure RowBase (Z : M.Models ZF) (ω κ G D h S : M.Domain) : Prop extends Limit Z D h where
  base : Base Z ω κ
  hk : M.mem h κ
  width : NarrowLevels_d D h κ
  st : Straighten_d D h
  prep : Prepared_d G D h S
  law : NodeLaws_d G h
  agreeAt : NodeAgreement_d G h
  sites : SplitSites_d G D h S
  rigid : RigidSites_d G D h S
  gaps : ComparisonGaps_d G D h S
  old : StallBelow_d G D h S

theoremₛ Arrow_d.empty (zero : ∀ t, ¬ M.mem t y) (w : M.Domain) : Arrow_d y w y := by
  have fn : Fn0_d y w y :=
    ⟨fun _ t => (zero _ t).elim,fun _ t => (zero _ t).elim,fun _ t => (zero _ t).elim⟩
  exact ⟨fn,fun _ _ _ _ e => (zero _ (fn.bound_l e).1).elim⟩

theoremₛ Arrow_d.weaken (rank : Arrow_d y u F) (o : M.IsOrdinal w) (uw : M.mem u w) :
    Arrow_d y w F := by
  have fn : Fn0_d y w F := by
    constructor
    · intro t m
      obtain ⟨x,xy,b,bu,e⟩ := rank.fn.1 _ m
      exact ⟨x,xy,b,o.transitive _ uw _ bu,e⟩
    refine ⟨?_,fun _ _ _ _ _ _ e d => rank.eq e d⟩
    intro x xy
    obtain ⟨b,m,e⟩ := rank.fn.2.1 _ xy
    exact ⟨b,o.transitive _ uw _ m,e⟩
  exact ⟨fn,rank.2⟩

theoremₛ RowBase.line_step (row : RowBase Z ω κ G D h S)
    (p : M.SuccessorOf r h) (live : LivePart_d G h y) (yk : M.mem y κ) :
    ∃ B u A F, Append_d D h B u A ∧ Stage Z B r ∧ NarrowLevels_d B r κ ∧
      Straighten_d B r ∧ Arrow_d y u F ∧ LiftsInto_d G B S h h F ∧ StallInto_d G B h S h F := by
  by_cases ne : ∃ t, M.mem t y
  · obtain ⟨Q,b⟩ := threads_ex Z G D h S y
    have line : ThreadLine Z G D h S y Q := ⟨row.toStage,row.prep,⟨live.1,ne,live.2⟩,b⟩
    obtain ⟨B,u,A,F,_,_,app,stage,narrow,st,_,ranks,lift,read⟩ :=
      line.realize_with_gates row.base row.lim row.hk yk p row.width row.st row.law row.sites row.gaps
    exact ⟨B,u,A,F,app,stage,narrow,st,ranks.rank.1,lift,ranks.stall row.law row.old app read⟩
  obtain ⟨B,u,A,app,stage,narrow,st,_⟩ := row.unmarked row.base row.hk row.width row.st p
  have rank := Arrow_d.empty (fun t m => ne ⟨t,m⟩) u
  have no {t b} (e : Rd_entry_d t b y) : False := ne ⟨t,(rank.fn.bound_l e).1⟩
  refine ⟨B,u,A,y,app,stage,narrow,st,rank,?_,?_⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ e
    exact (no e).elim
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e
  exact (no e).elim

end InfinitaryCombinatorics.Jensen.Morass
