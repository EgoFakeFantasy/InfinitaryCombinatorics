import MorassTwoSplitRail

/-! # Opening horizontal gaps at all old marks

The second move has a cut at each transported old mark. Its point
map is the last factor of the new horizontal map, so each of those
cuts is already a horizontal gap at the new first column.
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

set_predicate OpensGaps_d / morassTwoOpensGaps_m (s g e) in M :=
  ⟪∀ a b x, rd_entry0_sat_l(a,b,s) → rd_entry0_sat_l(b,x,g) → ArrowGap_d(e,x)⟫

theoremₛ TwinStart_d.opens_after (first : TwinStart_d D U i j x y z r f g p h s)
    (ctx : UpperDiagram Z D N U H) (kh : M.mem k H)
    (leg : Leg_d D x z e) (old : RowMark_d D x σ f) (new : RowMark_d D y β g)
    (as' : Arrow_d σ β s) (fe : Product_d f e p) (last : Change_d D U j r h k w q t)
    (all : ∀ a, M.mem a σ → ArrowGap_d t a) :
    ∃ d, Rung_d D U i x z e k y w d ∧ OpensGaps_d s g d ∧ FreshGaps_d D U i x z k y w d s g := by
  obtain ⟨_,act,_,ch⟩ := last
  obtain ⟨_,step⟩ := act.witness ctx kh
  obtain ⟨_,one,eq⟩ := first.horizontal ctx (ctx.ord.transitive _ kh _ step.1.1)
    leg old new as' fe
  obtain ⟨_,two,mul⟩ := step.post ctx kh one.2.1
  have wn := act.dest ctx kh
  have rn := ctx.low.down wn act.2.1.1
  obtain ⟨_,_,cy⟩ := ctx.low.cell (ctx.low.down rn one.2.1.1)
  obtain ⟨_,_,cr⟩ := ctx.low.cell rn
  obtain ⟨_,_,cw⟩ := ctx.low.cell wn
  refine ⟨_,one.compose two ctx kh,?_,?_⟩
  · intro _ _ _ ab bx
    obtain ⟨_,ay,xy⟩ := eq _ _ _ ab bx
    have gap := ch.2.2.1 _ _ ay (all _ (as'.fn.bound_l ab).1)
    exact gap.lift_last (ctx.low.arrow rn cy cr one.2.1) (ctx.low.arrow wn cr cw act.2.1)
      (ctx.low.arrow wn cy cw two.2.1) mul xy
  obtain ⟨_,rail,_⟩ := one.2.2
  refine ⟨_,_,_,rail.before_split step ctx kh,⟨one.2.1,act.2.1,mul⟩,?_⟩
  intro _ _ _ _ ab bx xy
  obtain ⟨_,ay,xv⟩ := eq _ _ _ ab bx
  exact (ctx.low.value rn one.2.1 xv xy) ▸ ch.2.2.1 _ _ ay (all _ (as'.fn.bound_l ab).1)

theoremₛ TwinStart_d.opens (first : TwinStart_d D U i j x y z r f g p h s)
    (ctx : UpperDiagram Z D N U H) (kh : M.mem k H)
    (leg : Leg_d D x z e) (old : RowMark_d D x σ f) (new : RowMark_d D y β g)
    (as' : Arrow_d σ β s) (fe : Product_d f e p) (last : Change_d D U j r h k w q t)
    (all : ∀ a, M.mem a σ → ArrowGap_d t a) :
    ∃ d, Rung_d D U i x z e k y w d ∧ OpensGaps_d s g d := by
  obtain ⟨d,carry,gaps,_⟩ := first.opens_after ctx kh leg old new as' fe last all
  exact ⟨d,carry,gaps⟩

theoremₛ MarkedSquare_d.remark (sq : MarkedSquare_d D U i j x y z w f g p q s t)
    (ctx : UpperDiagram Z D N U H) (jh : M.mem j H)
    (carry : Rung_d D U i x z e j y w r)
    (old : RowMark_d D x σ f) (new : RowMark_d D y β g)
    (high : RowMark_d D z σ p) (next : RowMark_d D w β h)
    (fe : Product_d f e p) (gr : Product_d g r h) :
    TwinArc_d D U i j x y z w f g p h s s := by
  obtain ⟨_,_,_,_,_,_,_,_,ci,cj,rail,lev,gap,d,pg,pn,lower,_,all⟩ := sq
  obtain ⟨_,step,_,pull⟩ := all _ carry.1
  obtain rfl := step.unique ctx jh carry
  obtain ⟨za,wb,_⟩ := rail.bounds ctx jh ci cj
  have zn := ctx.low.down (ctx.bound _ (ctx.ord.transitive _ jh _ rail.1.1) _ _ ci) za
  have wn := ctx.low.down (ctx.bound _ jh _ _ cj) wb
  have yn := ctx.low.down wn carry.2.1.1
  obtain ⟨_,_,cx,af⟩ := old
  obtain ⟨_,_,cy,ag⟩ := new
  obtain ⟨_,_,cz,ap⟩ := high
  obtain ⟨_,_,cw,ah⟩ := next
  exact ⟨_,_,_,_,_,_,ci,cj,rail.1,lev,gap,⟨_,pg,lower⟩,_,pn,
    lower.paste pull af ag (ctx.low.arrow yn cx cy d) (ctx.low.arrow zn cx cz carry.1)
      (ctx.low.arrow wn cy cw carry.2.1) ap ah fe gr⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
