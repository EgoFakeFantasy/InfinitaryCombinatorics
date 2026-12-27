import MorassTwoReadSuccessor
import MorassTwoMinimum

/-! # A gap record on the ancestors of a projected point

The recorded support is a coordinate in the projected diagram, not an
ordinal external to the model. It is computed using the same map as
the endpoint. Right branches which miss the path do not contribute.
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


set_predicate GapRecord_d / morassTwoGapRecord_m (D U V H p z i e u) in M :=
  ⟪∃ k ∈ H, ∃ a A b C c x y m, Formula.satisfies_isSuccessor_iff(k,i) ∧
    Cell_d(U,i,a,A) ∧ Cell_d(U,k,b,C) ∧ Leg_d(U,i,k,m) ∧ Right_d(D,a,b,c,m) ∧
    rd_entry0_sat_l(i,x,p) ∧ rd_entry0_sat_l(k,y,p) ∧ Level_d(m,x,y) ∧
    Le_d(c,x) ∧ Rect_d(V,i,c,x,H,e,z) ∧ EntranceGap_d(D,a,m,c,x,u)⟫

theoremₛ GapRecord_d.support (r : GapRecord_d D U V H p z i e u)
    (st : Stage Z V L) (hl : M.mem H L) : Le_d e z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cx,rect,_⟩ := r
  rcases cx with rfl|lt
  · obtain ⟨_,map,h,g⟩ := rect
    exact .inl (st.value hl map h g)
  exact .inr ((st.rect_le hl rect).mp lt)

theoremₛ GapRecord_d.site (r : GapRecord_d D U V H p z i e u)
    (ctx : Along Z D N U V H p) : FibrePoint_d D p i u := by
  obtain ⟨k,kh,a,A,b,C,c,x,y,m,_,ci,_,l,_,ix,_,_,_,_,d,r,leg,_,gap,tail⟩ := r
  refine ⟨x,ix,?_⟩
  rcases tail with ⟨rfl,rfl⟩|⟨_,h,cut⟩
  · obtain ⟨_,v,_⟩ := gap
    exact (ctx.low.bounds (ctx.bound _ (ctx.ord.transitive _ kh _ l.1) _ _ ci) leg v).1
  exact (ctx.low.bounds (ctx.inside ix) h cut.1).2

structure EndpointCut (Z : M.Models ZF) (D N U V H L z p B : M.Domain) : Prop
    extends FinalCut Z D N U V H p B where
  ln : M.IsLimitOrdinal N
  top : Stage Z V L
  hl : M.mem H L
  anc : Ancestors_d V H z p

structure Quiet (Z : M.Models ZF) (D N U V H L z p B t w : M.Domain) : Prop
    extends EndpointCut Z D N U V H L z p B where
  quiet : ∀ {i e u}, M.mem t i → M.mem w e → RowFloor_d B i u →
    ¬ GapRecord_d D U V H p z i e u

theoremₛ Along.middle (ctx : Along Z D N U V H p)
    (ix : Rd_entry_d i x p) (ky : Rd_entry_d k y p)
    (ci : Cell_d U i a A) (cj : Cell_d U j b C)
    (first : Embedding_d D a b f) (jx : Level_d f x d)
    (l : Leg_d U j k m) (dy : Level_d m d y) : Rd_entry_d j d p := by
  have kh := ctx.path.idx ky
  have jh := ctx.ord.transitive _ kh _ l.1
  obtain ⟨_,_,ci',xa⟩ := ctx.coordinate ix
  obtain ⟨rfl,_⟩ := ctx.up.1.eq (ctx.path.idx ix) ci ci'
  obtain ⟨_,jz⟩ := ctx.path.get jh
  obtain ⟨_,_,cj',zb⟩ := ctx.coordinate jz
  obtain ⟨rfl,_⟩ := ctx.up.1.eq jh cj cj'
  obtain ⟨_,n,zy⟩ := ctx.lift jz ky l.1
  have eq := (ctx.up.agreement Z ctx.ord kh _ l.1 _ _ _ _ _ _ _ cj l n
    (first.lt xa jx) zb dy zy).1
  exact eq.symm ▸ jz

namespace EndpointCut
variable (ctx : EndpointCut Z D N U V H L z p B)
include ctx

theoremₛ frame (jh : M.mem j H) (ci : Cell_d U i a A) (cj : Cell_d U j b C)
    (m₀ : Leg_d U i j m) : GapFrame Z D N a b m :=
  ⟨ctx.low,ctx.ln,ctx.bound _ (ctx.ord.transitive _ jh _ m₀.1) _ _ ci,
    ctx.bound _ jh _ _ cj,(ctx.up.row jh cj).map ci m₀⟩

theoremₛ carry (rect : Rect_d V i d x H w z) (dx : M.mem d x)
    (jy : Rd_entry_d j y p) (m₀ : Leg_d U i j m)
    (db : Level_d m d b) (xy : Level_d m x y) : Rect_d V j b y H w z := by
  have jh := ctx.path.idx jy
  have ix := ctx.anc.hit ctx.top ctx.hl rect.right
  obtain ⟨_,_,⟨_,l,h,g⟩,q⟩ := ctx.top.rect_chain ctx.hl m₀.1 jh rect
  obtain rfl := ctx.top.uniq ctx.hl q.right (ctx.anc.2 _ _ jy)
  obtain ⟨_,_,ci,xa⟩ := ctx.coordinate ix
  obtain ⟨_,_,cj,_⟩ := ctx.coordinate jy
  obtain ⟨_,n,t⟩ := (ctx.view.2.2 _ jh _ m₀.1 _ _ _ _ ci cj _).mp l
  have eq := ctx.agree ix jy m₀ xy n (t.level g)
  obtain rfl := (ctx.emb ix jy n (t.level g)).level_eq (.inr dx)
    (eq.1 _ _ (.inr dx) db) (t.level h)
  exact q

theoremₛ frame_label (rect : Rect_d V i d x H w z)
    (dc : M.mem d c) (cx : Le_d c x) :
    ∃ e, M.mem w e ∧ Rect_d V i c x H e z := by
  obtain ⟨f,g,dw,xz⟩ := rect
  obtain ⟨_,_,ci,xa⟩ := (ctx.top.bounds ctx.hl g xz).1
  have oa := (ctx.top.row (ctx.top.down ctx.hl g.1) ci).1
  obtain ⟨e,ce⟩ := ctx.top.get ctx.hl g ⟨_,_,ci,cx.inside oa xa⟩
  exact ⟨e,(ctx.top.strict ctx.hl g dw ce).mp dc,f,g,ce,xz⟩

end EndpointCut

end InfinitaryCombinatorics.Jensen.MorassTwo
