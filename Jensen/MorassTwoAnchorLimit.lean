import MorassTwoAnchorPast

/-! # All marks acquire horizontal gaps at a limit

Each terminal input already occurs at some earlier level. Pass once
to its successor to obtain a gap, then apply the first difference
theorem from that successor to the limit. The construction uses no
bound on the cofinality other than that the index is a limit.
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

set_predicate MarkGaps_d / morassTwoMarkGaps_m (g d) in M :=
  ⟪∀ u x, rd_entry0_sat_l(u,x,g) → ArrowGap_d(d,x)⟫

namespace AnchorEnd
variable (ctx : AnchorEnd Z κ θ B a r P Γ Λ F V j y g w q)
include ctx

theoremₛ product (lim : M.IsLimitOrdinal Γ) (leg : AnchorLeg_d a r F V j y w d) :
    Product_d g d q := by
  obtain ⟨_,_,c⟩ := ctx.plan.rows.cell ctx.last
  obtain ⟨_,_,_,tower,_⟩ := ctx.top.1.1
  have mk := ctx.top.1.2.2.2 _ _ c
  intro v l t vl lt
  obtain ⟨_,_,_,ag⟩ := id mk
  obtain ⟨_,_,_,s,uv⟩ := ctx.plan.covers ctx.last lim c (ag.fn.bound_l vl).1
  obtain ⟨_,run,sub⟩ := ctx.run
  obtain ⟨_,_,_,_,_,_,_,p,_⟩ := run.atPair _ (sub _ s.1)
  obtain ⟨_,_,mul,_,carry⟩ := ctx.compare p s leg
  obtain ⟨_,row,arc⟩ := ctx.read p s
  have hg := ctx.plan.1.transitive _ ctx.last _ s.1
  obtain ⟨_,_,ch⟩ := ctx.plan.rows.cell hg
  have up := tower.upper ctx.ot
  have jh := tower.2.2.2.2.2.1.predecessor_mem
  exact (arc.square up jh).product_at up jh carry (row _ _ ch) mk
    (ctx.plan.arrow ctx.last ch c s) mul uv vl lt

theoremₛ all_gaps (lim : M.IsLimitOrdinal Γ) (base : Base Z ω θ)
    (leg : AnchorLeg_d a r F V j y w d) : MarkGaps_d g d := by
  obtain ⟨_,_,c⟩ := ctx.plan.rows.cell ctx.last
  obtain ⟨_,_,_,tower,_⟩ := ctx.top.1.1
  obtain ⟨_,_,_,ag⟩ := ctx.top.1.2.2.2 _ _ c
  have up := tower.upper ctx.ot
  have jh := tower.2.2.2.2.2.1.predecessor_mem
  intro v l vl
  obtain ⟨i,_,_,s,uv⟩ := ctx.plan.covers ctx.last lim c (ag.fn.bound_l vl).1
  obtain ⟨h,_,hi⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (lim.1.mem s.1)
  have hg := below_limit Z lim s.1 hi
  have hl := ctx.plan.1.transitive _ ctx.last _ hg
  obtain ⟨_,first⟩ := ctx.plan.leg hl hi.predecessor_mem
  obtain ⟨_,next⟩ := ctx.plan.leg ctx.last hg
  obtain ⟨_,_,ch⟩ := ctx.plan.rows.cell hl
  obtain ⟨_,_,ci⟩ := ctx.plan.rows.cell (ctx.plan.1.transitive _ ctx.last _ s.1)
  obtain ⟨_,ut,tv⟩ := (ctx.plan.product ctx.last first next s).middle
    (ctx.plan.arrow hl ci ch first).fn (ctx.plan.arrow ctx.last ch c next).fn
    (ctx.plan.arrow ctx.last ci c s).fn uv
  obtain ⟨_,run,sub⟩ := ctx.run
  obtain ⟨_,_,_,_,_,_,_,p,_⟩ := run.atPair _ (sub _ hg)
  obtain ⟨_,_,_,gaps,carry⟩ := ctx.compare p next leg
  obtain ⟨_,row,arc⟩ := ctx.read p next
  obtain ⟨_,_,cx,af⟩ := row _ _ ch
  obtain ⟨_,tu⟩ := af.get ((ctx.plan.arrow ctx.last ch c next).fn.bound_l tv).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rail,_,_,lower,pg,_,pull,_⟩ := arc.square up jh
  have lab : Label_d F _ _ := ⟨_,_,cx,(af.fn.bound_l tu).2⟩
  obtain ⟨_,_,cj,wa⟩ := rail.target up jh
  have wn := up.low.down (up.bound _ jh _ _ cj) wa
  obtain ⟨_,ul⟩ := up.low.get (up.low.down wn carry.2.1.1) lower lab
  obtain rfl := ag.eq (pull.1 _ _ _ _ tu tv ul) vl
  exact (ctx.top.1.1.branch_action base _ _ _ _ _ _ _ _ rail carry).2 _ _
    (pg.2.1 _ _ lab ul) (gaps _ _ hi first _ _ _ ut tu)

theoremₛ at_limit (lim : M.IsLimitOrdinal Γ) : AnchorState_d B a r Γ F V j y g w q := by
  obtain ⟨_,s⟩ := ctx.leg lim.2.1
  exact ⟨_,s,ctx.product lim s,fun _ _ h => (Fine.no_succ Z lim h).elim⟩

end AnchorEnd

end InfinitaryCombinatorics.Jensen.MorassTwo
