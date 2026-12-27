import MorassTwoShiftCompose

/-! # Identifying the action on every terminal arrow

The terminal horizontal registry covers every label arbitrarily
late. Factoring through one such occurrence and using uniqueness of
ancestors forces the upper shift to act by the very same arrow.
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

theoremₛ LimitArrows_d.shift_action (a : LimitArrows_d F N S R K)
    (ctx : UpperDiagram Z F G T L) (hl : M.mem H L)
    (r : Rd_entry_d x f K)
    (last : ShiftLeg_d T i H x N)
    (later : ∀ y, M.mem y S → M.mem x y → ∃ j g,
      Map_d R x y g ∧ ShiftAction_d F T i x j y g ∧ ShiftLeg_d T j H y N) :
    ShiftAction_d F T i x H N f := by
  have m := (a.2.1 _ _ r).2
  obtain ⟨e,t⟩ := last.action ctx hl m.1
  have ng := t.dest ctx hl
  have xn := m.1
  have xg := ctx.low.down ng xn
  obtain ⟨_,_,cx⟩ := ctx.low.cell xg
  obtain ⟨_,_,cn⟩ := ctx.low.cell ng
  suffices e = f from this ▸ t
  apply graph_eq Z (ctx.low.arrow ng cx cn t.2.1).fn (ctx.low.arrow ng cx cn m).fn
  intro u v w uv uw
  obtain ⟨y,b,xy,d,z,q,zv⟩ := a.2.2.2.2 _ (ctx.low.bounds ng t.2.1 uv).2 _ xn
  obtain ⟨_,_,p,l,s⟩ := later _ b xy
  have n := (a.2.1 _ _ q).2
  obtain ⟨_,k⟩ := s.action ctx hl n.1
  have mul := l.product k t ctx hl
  obtain ⟨_,ua,av⟩ := ctx.low.mid ng l.2.1 k.2.1 t.2.1 mul uv
  obtain rfl := ctx.low.uniq ng ⟨_,k.2.1,av⟩ ⟨_,n,zv⟩
  exact ctx.low.value ng m (a.2.2.2.1 _ _ _ _ _ p q r _ _ _ ua zv) uw
theoremₛ ShiftFront_d.last (s₀ : ShiftFront_d (pairs Z) κ D N U H J P L V θ X K p)
    (e : ProjectedEnd_d F U V A H θ G L T) (hl : M.mem H L)
    (b : M.mem i J) (ix : Rd_entry_d i x P) : ShiftLeg_d T i H x N := by
  obtain ⟨f,r⟩ := s₀.2.1.1 _ b
  have m := (s₀.2.1.2.1 _ _ r).2
  obtain ⟨_,_,ci⟩ := e.2.1.1.cell
    (((projectionAt_iff Z).mp s₀.1.1).top.down hl m.1)
  obtain ⟨_,_,ch⟩ := e.2.1.1.cell hl
  obtain ⟨_,l,t⟩ := (e.2.2.2.1.2.2 _ hl _ m.1 _ _ _ _ ci ch f).mp m
  exact ⟨_,_,_,_,_,f,ci,ch,l,t,s₀.2.2.2.2.2.2.2 _ b _ _ r ix⟩

theoremₛ ShiftTest_d.action (s₀ : ShiftTest_d (pairs Z) κ D N U H J P L V θ X K p S R)
    (ok : M.IsOrdinal κ) (shift : Shift_d U H N J P)
    (lift : SmallLift_d (pairs Z) κ D U V H θ G L Q E A F T)
    (row : LinkedRow_d κ D U p N J S R C F Q W)
    (ix : Rd_entry_d i x P) (xf : Rd_entry_d x f W) : ShiftAction_d F T i x H N f := by
  have top := lift.2.2.2.2
  have hl := top.2.2.2.2.2.1.predecessor_mem
  have e := lift.2.2.1
  have ctx := (projectionAt_iff Z).mp s₀.1.1.1
  have up : UpperDiagram Z D N U H := ⟨ctx.low,ctx.ord,ctx.up,ctx.bound⟩
  have chain : Fold Z D N U V H p J S R :=
    ⟨ctx.along s₀.1.2.2.2.2.2.1,s₀.2.2.1⟩
  have xs := (s₀.2.1.1 _).mpr ⟨i,ix⟩
  apply row.1.1.2.1.shift_action (top.upper ok) hl xf
    (s₀.1.last e hl (shift.1.1.fn.bound_l ix).1 ix)
  intro y b xy
  obtain ⟨j,jy⟩ := (s₀.2.1.1 _).mp b
  obtain ⟨g,m⟩ := chain.line.pick xs b xy
  have a := (shift.1.1.fn.bound_l jy).1
  obtain ⟨_,add⟩ := e.1
  exact ⟨j,g,m,(shift.acts up s₀.2.1 ix jy m).copy up (shift.1.2.1 _ a)
    row.1.1.1.2.2.1 add.1,s₀.1.last e hl a jy⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
