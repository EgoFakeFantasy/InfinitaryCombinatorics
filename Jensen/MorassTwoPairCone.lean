import MorassTwoPairIndex
import MorassTwoClosedMarks

/-! # The vertical cone of one projected schedule

Reintroduce the original diagram at a limit. Its comparisons are
realized by point graphs, and continuity supplies every target
label. This argument applies independently to the two label orders.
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

theoremₛ SiteIndex.vertical_cone (ctx : SiteIndex Z κ X P Γ H E N T J Y)
    (width : WidthProfile B X Γ) (plan : OrdinalPlan_d κ Λ B) (gl : M.mem Γ Λ)
    (cg : Cell_d B Γ δ C) (s : SiteGraph_d P B Γ Y L)
    (act : ∀ l D U i x f h F V j y g t, SiteAt_d P l D U i x f → SiteAt_d P h F V j y g →
      Map_d B l h t → VerticalArc_d E T i x f j y g t) :
    VerticalMarks_d E T J Y L δ ∧ MarksOnto_d Y L δ := by
  refine ⟨⟨ctx.ok.mem (plan.small gl cg),s.1,?_,?_,?_⟩,?_⟩
  · intro i ij
    obtain ⟨_,_,_,_,_,v⟩ := (ctx.selected _).mp ij
    have lg := v.index ctx.seq
    obtain ⟨_,_,c⟩ := plan.rows.cell (plan.1.transitive _ gl _ lg)
    obtain ⟨_,m⟩ := plan.leg gl lg
    exact ⟨_,_,_,_,(s.2 _ _ _ _ _).mpr ⟨_,_,_,_,v,c,m⟩⟩
  · intro _ _ _ _ _ p
    obtain ⟨_,_,_,_,e,c,m⟩ := (s.2 _ _ _ _ _).mp p
    obtain ⟨_,d⟩ := (width.same _ m.1 _).mpr ⟨_,c⟩
    exact ⟨ctx.ok.mem (plan.small (plan.1.transitive _ gl _ m.1) c),
      ctx.mark e d,plan.arrow gl c cg m⟩
  · intro _ _ _ _ _ _ _ _ _ _ p q ij
    obtain ⟨_,_,_,_,e,c,m⟩ := (s.2 _ _ _ _ _).mp p
    obtain ⟨_,_,_,_,v,d,n⟩ := (s.2 _ _ _ _ _).mp q
    have hl := plan.1.transitive _ gl _ n.1
    obtain ⟨_,t,mul⟩ := (plan.forest Z).factor gl m n ((ctx.strict e v).mpr ij)
    exact ⟨_,plan.arrow hl c d t,mul,act _ _ _ _ _ _ _ _ _ _ _ _ _ e v t⟩
  intro z zd
  obtain ⟨_,_,_,m,dz⟩ := plan.covers gl ctx.lim cg zd
  obtain ⟨_,_,_,_,_,p,_⟩ := ctx.atSite _ m.1
  obtain ⟨_,_,c⟩ := plan.rows.cell (plan.1.transitive _ gl _ m.1)
  exact ⟨_,_,_,_,_,_,(s.2 _ _ _ _ _).mpr ⟨_,_,_,_,p,c,m⟩,dz⟩

namespace PairIndex
variable (ctx : PairIndex Z κ B C P Γ R S X Y H E N T J L W)
include ctx

theoremₛ cones (one : OrdinalPlan_d κ Λ B) (two : OrdinalPlan_d κ Λ C)
    (gl : M.mem Γ Λ) (cg : Cell_d B Γ δ A) (dg : Cell_d C Γ γ F)
    (s : SiteGraph_d R B Γ L G) (t : SiteGraph_d S C Γ W K) :
    (VerticalMarks_d E T J L G δ ∧ MarksOnto_d L G δ) ∧
    (VerticalMarks_d E T J W K γ ∧ MarksOnto_d W K γ) := by
  refine ⟨ctx.first.vertical_cone ctx.firstWidth one gl cg s ?_,
    ctx.second.vertical_cone ctx.secondWidth two gl dg t ?_⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ v u a
    obtain ⟨_,_,p⟩ := (ctx.left _ _ _ _ _ _).mp v
    obtain ⟨_,_,q⟩ := (ctx.left _ _ _ _ _ _).mp u
    obtain ⟨_,b⟩ := two.leg (two.1.transitive _ gl _ (q.index ctx.seq)) a.1
    exact (ctx.record p q a b).actions.1
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ v u b
  obtain ⟨_,_,p⟩ := (ctx.right _ _ _ _ _ _).mp v
  obtain ⟨_,_,q⟩ := (ctx.right _ _ _ _ _ _).mp u
  obtain ⟨_,a⟩ := one.leg (one.1.transitive _ gl _ (q.index ctx.seq)) b.1
  exact (ctx.record p q a b).actions.2

end PairIndex

end InfinitaryCombinatorics.Jensen.MorassTwo
