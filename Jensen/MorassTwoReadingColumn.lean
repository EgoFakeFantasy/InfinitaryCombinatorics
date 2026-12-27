import MorassTwoReadDrop

/-! # Reading a final segment on a lower column

Start above any fixed ancestor of a smaller point. All further ancestors
are then positive. At the first strict drop there is a continuous reading,
so there is a smaller top coordinate whose columns can record this cut.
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


set_predicate ReadingColumn_d / morassTwoReadingColumn_m (D V H B w z r) in M :=
  ⟪∃ i d x f s u, Rect_d(V,i,d,x,H,w,z) ∧ Leg_d(D,d,x,f) ∧
    rd_entry0_sat_l(i,s,r) ∧ ReadsCut_d(f,s,u) ∧ RowFloor_d(B,i,u)⟫

namespace FinalCut
variable (ctx : FinalCut Z D N U V H p B)
include ctx

theoremₛ reads_above (ln : M.IsLimitOrdinal N) (good : GoodEntrances_d D U H)
    (ix : Rd_entry_d i x p) (pos : M.mem t x) (f : RowFloor_d B i u) :
    ∃ k y, Rd_entry_d k y p ∧ ReadFloor_d D B k y := by
  obtain ⟨k,kh,⟨v,w,a,b,l⟩,first⟩ := ctx.first_drop f.1
  have drop : FirstDrop Z D N U V H p B i u k v w := ⟨ctx,f,a,b,l,first⟩
  obtain ⟨j,s⟩ := drop.successor
  obtain ⟨y,ky⟩ := ctx.path.get kh
  rcases (Le_d.pred Z s).mp b.lt with rfl|ij
  · exact ⟨_,_,ky,drop.read_step ln good s ix ky pos⟩
  obtain ⟨r,jr⟩ := ctx.path.get (ctx.ord.transitive _ kh _ s.predecessor_mem)
  obtain ⟨_,leg,h⟩ := ctx.lift ix jr ij
  have em := ctx.emb ix jr leg h
  obtain ⟨_,_,te,_⟩ := em.fn.level (.inr pos)
  exact ⟨_,_,ky,drop.read_step ln good s jr ky (em.lt pos te)⟩

theoremₛ reading (ln : M.IsLimitOrdinal N) (good : GoodEntrances_d D U H)
    (st : Stage Z V L) (hl : M.mem H L) (ap : Ancestors_d V H z p) (pos : M.mem t z) :
    ∃ w, M.mem w z ∧ ∀ q, Ancestors_d V H w q →
      ∃ r, Column_d D U q r ∧ ReadingColumn_d D V H B w z r := by
  obtain ⟨_,rb⟩ := ctx.ne
  obtain ⟨_,_,entry⟩ := (ctx.col rb).2.1
  have ih := ctx.site_idx ((ctx.col rb).site entry)
  obtain ⟨_,ix⟩ := ctx.path.get ih
  have zl := (st.pts hl (ap.2 _ _ ix)).2
  obtain ⟨_,_,cell,zw⟩ := zl
  have tl : Pt_d V H t := ⟨_,_,cell,(st.row hl cell).1.transitive _ zw _ pos⟩
  obtain ⟨j,ij,_,_,rect⟩ := Ancestors_d.common st hl ctx.lim ih tl ⟨_,_,cell,zw⟩
  obtain ⟨_,jr⟩ := ctx.later (ctx.col rb) entry ij rect.right.lt
  obtain ⟨_,floor⟩ := ctx.floor ⟨_,rb,jr⟩
  obtain ⟨k,y,ky,d,f,s,u,leg,cut,floor'⟩ := ctx.reads_above ln good
    (ap.hit st hl rect.right) ((st.rect_le hl rect).mpr pos) floor
  obtain ⟨g,map,yz⟩ := ap.2 _ _ ky
  obtain ⟨_,_,ck,ya⟩ := (st.bounds hl map yz).1
  have dl : Pt_d V k d := ⟨_,_,ck,(st.row (st.down hl map.1) ck).1.transitive _ ya _ leg.1⟩
  obtain ⟨w,dw⟩ := st.get hl map dl
  refine ⟨w,(st.strict hl map dw yz).mp leg.1,?_⟩
  intro q aq
  have along : Along Z D N U V H q := ⟨ctx.toProjection,ctx.lim,aq.1⟩
  have kd := aq.hit st hl ⟨_,map,dw⟩
  obtain ⟨r,cr,e⟩ := along.column ⟨_,kd,(ctx.low.bounds (ctx.inside ky) leg cut.1).1⟩
  exact ⟨r,cr,k,d,y,f,s,u,⟨g,map,dw,yz⟩,leg,e,cut,floor'⟩

end FinalCut

end InfinitaryCombinatorics.Jensen.MorassTwo
