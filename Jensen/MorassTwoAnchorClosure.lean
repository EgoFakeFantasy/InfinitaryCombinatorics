import MorassTwoAnchorStep

/-! # A single horizontal map with gaps along the full diagram

The same terminal map has representatives on every old site. On
successor sites all inputs from the predecessor have gaps. At every
limit site all the marked inputs have gaps. The witnesses lie in the
actual final tower, not just in separate preliminary diagrams.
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

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

set_predicate AnchorPath_d / morassTwoAnchorPath_m (B P F V κ ξ g q d) in M :=
  ⟪Leg_d(F,κ,ξ,d) ∧ Product_d(g,d,q) ∧ MarkGaps_d(g,d) ∧
    ∀ l D U i x f z p, PairAt_d(P,l,D,U,i,x,f,z,p) → ∃ e,
      Rung_d(F,V,i,x,z,e,κ,κ,ξ,d) ∧ Product_d(f,e,p) ∧ DelayedGaps_d(B,l,f,e) ∧
      (Formula.satisfies_isLimitOrdinal_iff(l) → MarkGaps_d(f,e))⟫

theoremₛ AnchorSites_d.limit_gaps (old : AnchorSites_d B a r P)
    (base : Base Z ω κ) (plan : OrdinalPlan_d κ κ B) (run : PairRun Z κ B B P κ)
    (site : PairAt_d P l D U i x f z p) (lim : M.IsLimitOrdinal l)
    (leg : AnchorLeg_d a r F V i x z e) (keep : Keeps_d D U i F V)
    (ctx : UpperDiagram Z F N V H) (ih : M.mem i H) : MarkGaps_d f e := by
  have lk := site.index run.seq
  obtain ⟨state,past⟩ := run.state site
  have fin : AnchorEnd Z κ κ B a r P l κ D U i x f z p :=
    ⟨base.ord,base.ord,plan,⟨κ,run,base.ord.transitive _ lk⟩,old,lk,state,past⟩
  obtain ⟨_,u⟩ := fin.leg lim.2.1
  obtain ⟨_,_,ci,za⟩ := state.2.2.1
  obtain ⟨_,_,top,_⟩ := state.1.1.top ci
  have cp := keep.copies top
  have src := top.upper base.ord
  have zn := src.low.down top.2.1.predecessor_mem za
  have v := u.copy src top.2.2.2.2.2.1.predecessor_mem zn cp.1 cp.2
  exact v.unique ctx ih leg ▸ fin.all_gaps lim base u

theoremₛ PairCap_d.anchor_path_leg (cap : PairCap_d (pairs Z) κ θ B B P E T F V ξ g q)
    (base : Base Z ω κ) (next : Base Z ω θ) (plan : TerminalPlan_d κ θ γ Γ B)
    (run : PairRun Z κ B B P κ) (old : AnchorSites_d B a r P) :
    ∃ d, AnchorLeg_d a r F V κ κ ξ d ∧ AnchorPath_d B P F V κ ξ g q d := by
  have fin : AnchorEnd Z κ θ B a r P κ Γ F V κ κ g ξ q :=
    ⟨base.ord,next.ord,plan.2.2.1,⟨κ,run,fun _ m => m⟩,old,plan.1.predecessor_mem,
      cap.2.2.2.1,cap.2.2.2.2⟩
  obtain ⟨_,d⟩ := fin.leg base.lim.2.1
  refine ⟨_,d,d.1,fin.product base.lim d,fin.all_gaps base.lim next d,?_⟩
  intro _ _ _ _ _ _ _ _ site
  have lk := site.index run.seq
  obtain ⟨_,s⟩ := plan.2.2.1.leg plan.1.predecessor_mem lk
  obtain ⟨_,p,mul,gaps,carry⟩ := fin.compare site s d
  have step := fin.past.1 _ lk _ _ _ _ _ _ _ site
  obtain ⟨_,_,_,top,_⟩ := fin.top.1.1
  have ctx := top.upper next.ord
  have ih := ctx.ord.transitive _ top.2.2.2.2.2.1.predecessor_mem _ step.1
  exact ⟨_,carry,mul,gaps,fun lim => old.limit_gaps base plan.2.1 run site lim p step.2.1 ctx ih⟩


theoremₛ PairCap_d.anchor_path (cap : PairCap_d (pairs Z) κ θ B B P E T F V ξ g q)
    (base : Base Z ω κ) (next : Base Z ω θ) (plan : TerminalPlan_d κ θ γ Γ B)
    (run : PairRun Z κ B B P κ) (old : AnchorSites_d B a r P) :
    ∃ d, AnchorPath_d B P F V κ ξ g q d := by
  obtain ⟨_,_,path⟩ := cap.anchor_path_leg base next plan run old
  exact ⟨_,path⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
