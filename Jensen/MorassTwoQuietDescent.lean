import MorassTwoQuietLimit

/-! # A late continuous reading lowers the bad row

Descent is applied inside a separated set of columns which have some
reading after the fixed stage. No external sequence of witnesses is
chosen. The support can be raised to fit the reading produced by a drop.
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


set_predicate LateReading_d / morassTwoLateReading_m (D V H B w z t r) in M :=
  ⟪∃ i, t ∈ i ∧ ReadingAt_d(D,V,H,B,w,z,i,r)⟫

namespace Quiet
variable (ctx : Quiet Z D N U V H L z p B t w)
include ctx

theoremₛ above (we : M.mem w e) (oz : M.IsOrdinal z) :
    Quiet Z D N U V H L z p B t e := by
  refine ⟨ctx.toEndpointCut,?_⟩
  intro i b u ti eb floor rec'
  have le := rec'.support ctx.top ctx.hl
  exact ctx.quiet ti ((le.ord oz).transitive _ eb _ we) floor rec'

theoremₛ lower_read (aq : Ancestors_d V H w q) (cr : Column_d D U q r)
    (h : LateReading_d D V H B w z t r) :
    ∃ y, Column_d D U q y ∧ LateReading_d D V H B w z t y ∧ ColumnLt_d y r := by
  obtain ⟨i,ti,d,x,f,s,u,rect,leg,se,cut,floor⟩ := h
  obtain ⟨a,A,ci,_⟩ := ctx.coordinate (ctx.anc.hit ctx.top ctx.hl rect.right)
  have start : ReadingStart Z D N U V H L z p B t w i a A d x f s u :=
    ⟨ctx,ti,rect,ci,floor,cut⟩
  obtain ⟨y,cy,lt,k,ik,hk⟩ := ctx.descend_later ctx.ln ctx.top ctx.hl ctx.anc
    aq cr ci rect leg se cut floor fun _ => start.through
  have kh : M.mem k H := by
    obtain ⟨_,_,_,_,_,r',_⟩ := hk
    exact r'.right.lt
  exact ⟨y,cy,⟨k,(ctx.ord.mem kh).transitive _ ik _ ti,hk⟩,lt⟩

theoremₛ read_bad (ti : M.mem t i) (rect : Rect_d V i d x H w z)
    (leg : Leg_d D d x f) (cut : ReadsCut_d f s u) (h : RowFloor_d B i u) :
    BadColumn_d D U V H w := by
  obtain ⟨q,aq⟩ := Ancestors_d.make ctx.top ctx.hl (ctx.top.pts ctx.hl rect.left).2
  have along : Along Z D N U V H q := ⟨ctx.toProjection,ctx.lim,aq.1⟩
  have ix := ctx.anc.hit ctx.top ctx.hl rect.right
  have id' := aq.hit ctx.top ctx.hl rect.left
  obtain ⟨r,cr,e⟩ := along.column ⟨_,id',(ctx.low.bounds (ctx.inside ix) leg cut.1).1⟩
  obtain ⟨Y,col⟩ := along.column_set
  obtainₛ X, test := ⟪r ∈ Y | LateReading_d(D,V,H,B,w,z,t,r)⟫
  refine ⟨q,aq,?_⟩
  intro min
  obtain ⟨b,bx,least⟩ := min X (fun _ m => (col _).mp ((test _).mp m).1)
    ⟨r,(test _).mpr ⟨(col _).mpr cr,i,ti,d,x,f,s,u,rect,leg,e,cut,h⟩⟩
  obtain ⟨by',read⟩ := (test _).mp bx
  obtain ⟨y,cy,a,lt⟩ := ctx.lower_read aq ((col _).mp by') read
  exact least y ((test _).mpr ⟨(col _).mpr cy,a⟩) lt

theoremₛ lower_bad (ti : M.mem t i) (rect : Rect_d V i d x H w z)
    (wz : M.mem w z) (read : ReadFloor_d D B i x) :
    ∃ e, M.mem e z ∧ BadColumn_d D U V H e := by
  obtain ⟨a,f,s,u,leg,cut,h⟩ := read
  have xn := ctx.inside (ctx.anc.hit ctx.top ctx.hl rect.right)
  have dx := (ctx.top.rect_le ctx.hl rect).mpr wz
  rcases (ctx.low.ord.mem xn).compare_eq_l Z.1 dx leg.1 with rfl|da|ad
  · exact ⟨_,wz,ctx.read_bad ti rect leg cut h⟩
  · obtain ⟨e,we,r⟩ := ctx.frame_label rect da (.inr leg.1)
    have ez := (ctx.top.rect_le ctx.hl r).mp leg.1
    obtain ⟨_,_,cell,zl⟩ := (ctx.top.pts ctx.hl rect.right).2
    have oz := (ctx.top.row ctx.hl cell).1.mem zl
    exact ⟨e,ez,(ctx.above we oz).read_bad ti r leg cut h⟩
  obtain ⟨_,_,g,cut'⟩ := cut.raise ctx.low xn leg ad dx
  exact ⟨w,wz,ctx.read_bad ti rect g cut' h⟩

end Quiet

end InfinitaryCombinatorics.Jensen.MorassTwo
