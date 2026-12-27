import MorassTwoGapRecord

/-! # Reading floors on an interval without entrance gaps

The starting arrow and the projected support are fixed. The assertion
at a later row ranges over every leg out of the source and the actual
image of that arrow. There is no global continuity requirement on
entrances.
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


theoremₛ EndpointCut.hit_floor (ctx : EndpointCut Z D N U V H L z p B)
    (ix : Rd_entry_d i x p) (ky : Rd_entry_d k y p)
    (ci : Cell_d U i a A) (ck : Cell_d U k c C)
    (l : Leg_d U i k m) (xy : Level_d m x y)
    (f : RowFloor_d B k v) (hit : HitPoint_d D a m y v) :
    ∃ u, RowFloor_d B i u ∧ Point_d m x u v := by
  obtain ⟨_,_,ci',xa⟩ := ctx.coordinate ix
  obtain ⟨rfl,_⟩ := ctx.up.1.eq (ctx.path.idx ix) ci ci'
  obtain ⟨u,ul,uv⟩ := (ctx.frame (ctx.path.idx ky) ci ck l).read_point (.inr xa) xy hit
  have step : Rise_d D U p i u k v := ⟨x,y,m,ix,ky,l,xy,ul,uv⟩
  refine ⟨u,⟨(ctx.moves step).mpr f.1,?_⟩,uv⟩
  intro d du h
  obtain ⟨e,r⟩ := ctx.rise (ctx.site h) l.1 (ctx.path.idx ky)
  exact f.2 _ (ctx.rise_lt r step du) ((ctx.moves r).mp h)

namespace Quiet
variable (ctx : Quiet Z D N U V H L z p B t w)
include ctx

theoremₛ one (ti : M.mem t i) (rect : Rect_d V i d x H w z)
    (ci : Cell_d U i a A) (ck : Cell_d U k c C)
    (suc : M.SuccessorOf k i) (ky : Rd_entry_d k y p) (l : Leg_d U i k m)
    (q : SquareLeg_d D a m d x b y f g)
    (h : RowFloor_d B i u) (cut : ReadsCut_d f s u)
    (h' : RowFloor_d B k v) : ∃ r, ReadsCut_d g r v := by
  have ix := ctx.anc.hit ctx.top ctx.hl rect.right
  have kh := ctx.path.idx ky
  obtain ⟨_,_,ci',xa⟩ := ctx.coordinate ix
  obtain ⟨rfl,_⟩ := ctx.up.1.eq (ctx.path.idx ix) ci ci'
  have branch := (ctx.up.row kh ck).branch (ctx.up.ord (ctx.path.idx ix) ci) suc ci l
  apply (ctx.frame kh ci ck l).read_successor q xa branch cut
    (ctx.interval h h' ix ky l q.2.2.2.1)
  intro a' right da ax gap
  obtain ⟨e,we,q'⟩ := ctx.frame_label rect da ax
  exact ctx.quiet ti we h ⟨k,kh,_,_,_,_,_,_,_,_,suc,ci,ck,l,right,ix,ky,q.2.2.2.1,ax,q',gap⟩

end Quiet

structure ReadingStart (Z : M.Models ZF) (D N U V H L z p B t w i a A d x f s u : M.Domain) :
    Prop extends Quiet Z D N U V H L z p B t w where
  late : M.mem t i
  rect : Rect_d V i d x H w z
  cell : Cell_d U i a A
  start : RowFloor_d B i u
  cut : ReadsCut_d f s u

namespace ReadingStart
variable (ctx : ReadingStart Z D N U V H L z p B t w i a A d x f s u)
include ctx

theoremₛ ix : Rd_entry_d i x p := ctx.anc.hit ctx.top ctx.hl ctx.rect.right

theoremₛ through_next (suc : M.SuccessorOf k j)
    (prev : ∀ j, M.mem j k → M.mem i j → ReadsThrough_d D U p B i a d x f j) :
    ReadsThrough_d D U p B i a d x f k := by
  intro m b y g v ky l q floor
  have kh := ctx.path.idx ky
  obtain ⟨c,C,ck⟩ := ctx.up.1.cell kh
  rcases pred_cases Z suc l.1 with rfl|ij
  · exact ctx.one ctx.late ctx.rect ctx.cell ck suc ky l q ctx.start ctx.cut floor
  have jk := suc.predecessor_mem
  have jh := ctx.ord.transitive _ kh _ jk
  obtain ⟨e,E,cj⟩ := ctx.up.1.cell jh
  have row := ctx.up.row kh ck
  obtain ⟨r,n,h₁,h₂,comp⟩ := (row.triple ij jk ctx.cell).2 _ l
  have tr : Through D a e c m r n := ⟨ctx.up.ord (ctx.path.idx ctx.ix) ctx.cell,
    (ctx.up.row jh cj).map ctx.cell h₁,row.map cj h₂,row.map ctx.cell l,comp⟩
  obtain ⟨_,_,_,left,right⟩ := tr.split_leg q
  have jx := ctx.middle ctx.ix ky ctx.cell cj tr.first left.2.2.2.1 h₂ right.2.2.2.1
  have newRect := ctx.carry ctx.rect q.2.1.1 jx h₁ left.2.2.1 left.2.2.2.1
  obtain ⟨_,step⟩ := ctx.rise (ctx.site ctx.start.1) ij jh
  obtain ⟨_,h⟩ := ctx.floor ((ctx.moves step).mp ctx.start.1)
  obtain ⟨_,read⟩ := prev _ jk ij _ _ _ _ _ jx h₁ left h
  exact ctx.one ((ctx.ord.mem jh).transitive _ ij _ ctx.late) newRect cj ck suc
    ky h₂ right h read floor

end ReadingStart

end InfinitaryCombinatorics.Jensen.MorassTwo
