import MorassTwoQuietDescent

/-! # A first drop at the split records a genuine jump

At a first drop the new floor is missed. If the path lies exactly
at the split, the missed point witnesses a gap of the old entrance.
If it lies above the split, an old arrow continuously reads the new
floor. The other branches cannot cause a first drop.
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


theoremₛ FirstDrop.split_gap (drop : FirstDrop Z D N U V H p B i u k v o)
    (ij : Le_d i j) (jx : Rd_entry_d j x p) (ky : Rd_entry_d k y p)
    (l : Leg_d U j k m) (xy : Level_d m x y) (r : Right_d D a b x m)
    (an' : M.mem a N) :
    ∃ s, RowFloor_d B j s ∧ EntranceGap_d D a m x x s := by
  obtain ⟨s,h,step⟩ := drop.before ij l.1
  obtain ⟨d,leg,first⟩ := r.2.2.2.1
  have sl := drop.label h.1 jx
  obtain ⟨w,sw⟩ := drop.low.get an' leg sl
  have pt := first _ _ sl sw
  obtain rfl := drop.rise_eq step (w := w) ⟨x,y,m,jx,ky,l,xy,sl,pt⟩
  refine ⟨s,h,d,s,leg,first,⟨_,sw,v,drop.strict,?_⟩,.inl ⟨rfl,rfl⟩⟩
  intro t ts e te
  exact (drop.interval h drop.last jx ky l xy).2 _ ts _
    (first _ _ (drop.low.bounds an' leg te).1 te)

namespace Quiet
variable (ctx : Quiet Z D N U V H L z p B t w)
include ctx

theoremₛ read_after (drop : FirstDrop Z D N U V H p B i u k v o)
    (ti : M.mem t i) (wz : M.mem w z) (ky : Rd_entry_d k y p) : ReadFloor_d D B k y := by
  obtain ⟨j,suc⟩ := drop.successor
  have ij := (Le_d.pred Z suc).mp drop.riseTo.lt
  have kh := ctx.path.idx ky
  have jk := suc.predecessor_mem
  have jh := ctx.ord.transitive _ kh _ jk
  have tj := ij.below (ctx.ord.mem jh) ti
  obtain ⟨x,jx⟩ := ctx.path.get jh
  obtain ⟨a,A,cj,xa⟩ := ctx.coordinate jx
  obtain ⟨b,C,ck,_⟩ := ctx.coordinate ky
  obtain ⟨m,l,xy⟩ := ctx.lift jx ky jk
  have oa := ctx.up.ord jh cj
  have row := ctx.up.row kh ck
  rcases row.branch oa suc cj l with fix|⟨c,r⟩
  · exact (drop.not_fixed ij jx ky l xy (fix.2.1 _ xa)).elim
  have an' := ctx.bound _ jh _ _ cj
  rcases oa.compare_eq_l Z.1 r.1 xa with eq|cx|xc
  · subst c
    obtain ⟨s,h,gap⟩ := drop.split_gap ij jx ky l xy r an'
    obtain ⟨f,map,xz⟩ := ctx.anc.2 _ _ jx
    exact (ctx.quiet tj wz h ⟨k,kh,a,A,b,C,x,x,y,m,suc,cj,ck,l,r,jx,ky,xy,.inl rfl,
      ⟨f,map,xz,xz⟩,gap⟩).elim
  · exact drop.read_above_split ctx.ln ij jx ky xa an' (ctx.bound _ kh _ _ ck)
      cx l xy (row.map cj l) r
  exact (drop.not_fixed ij jx ky l xy (r.2.1.2.1 _ xc)).elim

theoremₛ bad_below (th : M.mem t H) (wz : M.mem w z) :
    ∃ e, M.mem e z ∧ BadColumn_d D U V H e := by
  obtain ⟨_,rb⟩ := ctx.ne
  obtain ⟨_,_,entry⟩ := (ctx.col rb).2.1
  have ih := ctx.site_idx ((ctx.col rb).site entry)
  obtain ⟨a,ah,ia,ta⟩ := higher Z ctx.lim ih th
  obtain ⟨_,ae⟩ := ctx.later (ctx.col rb) entry ia ah
  obtain ⟨_,ix⟩ := ctx.path.get ih
  obtain ⟨_,_,cell,zl⟩ := (ctx.top.pts ctx.hl (ctx.anc.2 _ _ ix)).2
  have wl : Pt_d V H w := ⟨_,_,cell,(ctx.top.row ctx.hl cell).1.transitive _ zl _ wz⟩
  obtain ⟨j,aj,_,_,rect⟩ := Ancestors_d.common ctx.top ctx.hl ctx.lim ah wl ⟨_,_,cell,zl⟩
  obtain ⟨_,je⟩ := ctx.later (ctx.col rb) ae aj rect.right.lt
  have tj := (ctx.ord.mem rect.right.lt).transitive _ aj _ ta
  obtain ⟨u,h⟩ := ctx.floor ⟨_,rb,je⟩
  obtain ⟨k,kh,⟨v,o,last,rise,vo⟩,first⟩ := ctx.first_drop h.1
  have drop : FirstDrop Z D N U V H p B j u k v o :=
    ⟨ctx.toFinalCut,h,last,rise,vo,first⟩
  obtain ⟨_,_,_,r⟩ := ctx.top.rect_chain ctx.hl rise.lt kh rect
  have ky := ctx.anc.hit ctx.top ctx.hl r.right
  exact ctx.lower_bad ((ctx.ord.mem kh).transitive _ rise.lt _ tj) r wz
    (ctx.read_after drop tj wz ky)

end Quiet

theoremₛ EndpointCut.cofinal (ctx : EndpointCut Z D N U V H L z p B)
    (minimal : ∀ e, M.mem e z → ¬ BadColumn_d D U V H e)
    (th : M.mem t H) (wz : M.mem w z) :
    ∃ i e u, M.mem t i ∧ M.mem w e ∧ RowFloor_d B i u ∧ GapRecord_d D U V H p z i e u := by
  apply Classical.byContradiction
  intro no
  have quiet : Quiet Z D N U V H L z p B t w :=
    ⟨ctx,fun ti we h rec' => no ⟨_,_,_,ti,we,h,rec'⟩⟩
  obtain ⟨e,ez,bad⟩ := quiet.bad_below th wz
  exact minimal e ez bad

end InfinitaryCombinatorics.Jensen.MorassTwo
