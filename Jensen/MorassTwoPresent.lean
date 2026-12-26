import MorassTwoMarks

/-! # Visible arrows

Products are read in one common enlargement. At a successor it
suffices to read the value of an arrow at the unique splitting point.
These facts are internal to an arbitrary model of ZF.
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


set_predicate VisibleArrow_d / morassTwoVisibleArrow_m (D U V κ θ i j t) in M :=
  ⟪∃ l ∈ κ, ∃ x p u e, Piece_d(D,U,V,θ,l,x,j,p) ∧
    Leg_d(D,u,x,e) ∧ Level_d(p,u,i) ∧ Image_d(p,u,x,e,t)⟫

set_predicate VisibleRow_d / morassTwoVisibleRow_m (D U V κ θ j) in M :=
  ⟪∀ i t, Leg_d(D,i,j,t) → VisibleArrow_d(D,U,V,κ,θ,i,j,t)⟫

theoremₛ VisibleArrow_d.piece (u : VisibleArrow_d D U V κ θ i j t) :
    ∃ p : Piece D U V κ θ, p.seesArrow i j t := by
  obtain ⟨l,m,x,p,u,e,s,r,a,b⟩ := u
  exact ⟨⟨l,x,j,p,m,s⟩,u,x,e,.inl rfl,a,s.2.2.2.2.1.1,r,b⟩

namespace Piece
variable {p : Piece D U V κ θ} (ctx : Panels Z D U V κ θ)
include ctx

theoremₛ visible (jt : M.mem j θ) (h : p.seesArrow i j t) :
    VisibleArrow_d D U V κ θ i j t := by
  obtain ⟨x,y,e,l,m,n,a,b⟩ := h
  exact ⟨p.i,p.mem,y,p.code,x,e,p.slice ctx l n jt,a,m,b⟩

theoremₛ same (l : Le_d x p.x) (h : Le_d y p.x)
    (a : Level_d p.code x i) (b : Level_d p.code y i) : x = y := by
  have ir := KP.mem_irrefl_d (ZF.modelsKP Z) i
  rcases ctx.stage.ord.compare_eq_l Z.1 (p.earlier ctx l) (p.earlier ctx h) with e|u|u
  · exact e
  · exact (ir (p.emb.2.1.2.1 _ _ _ _ u h a b)).elim
  exact (ir (p.emb.2.1.2.1 _ _ _ _ u l b a)).elim

theoremₛ product (kt : M.mem k θ) (u : p.seesArrow i j f)
    (v : p.seesArrow j k g) (leg : Map_d D i k h) (prod : Product_d f g h) :
    p.seesArrow i k h := by
  obtain ⟨x,y,r,l,a,b,c,d⟩ := u
  obtain ⟨y',z,s,m,b',e,q,w⟩ := v
  have co := ctx.stage.ord.mem (p.small ctx)
  obtain rfl := same ctx l (.inr (m.below co q.1)) b b'
  obtain ⟨t,mt,pr⟩ := ctx.stage.compose (p.earlier ctx m) c q
  obtain ⟨r',n,ir,_⟩ := p.emb.fn.image m a e mt
  have law := p.emb.2.2.1 _ _ _ _ _ _ _ _ _ m c q mt pr d w ir
  have f' := p.emb.leg l a b c d
  have g' := p.emb.leg m b e q w
  have st := ctx.stage
  obtain ⟨_,_,kc⟩ := st.cell kt
  obtain ⟨_,_,jc⟩ := st.cell (st.down kt g'.1)
  obtain ⟨_,_,ic⟩ := st.cell (st.down kt leg.1)
  have eq := prod.unique Z law (st.arrow (st.down kt g'.1) ic jc f')
    (st.arrow kt jc kc g') (st.arrow kt ic kc leg) (st.arrow kt ic kc n)
  exact ⟨x,z,t,m,a,e,mt,eq.symm ▸ ir⟩

end Piece

theoremₛ VisibleArrow_d.comp (a : VisibleArrow_d D U V κ θ i j f)
    (b : VisibleArrow_d D U V κ θ j k g) (ctx : Panels Z D U V κ θ)
    (kt : M.mem k θ) (leg : Map_d D i k h) (prod : Product_d f g h) :
    VisibleArrow_d D U V κ θ i k h := by
  obtain ⟨p,u⟩ := a.piece
  obtain ⟨q,v⟩ := b.piece
  obtain ⟨r,c,d⟩ := ctx.joint p q
  exact Piece.visible ctx kt (Piece.product ctx kt (c.arrow u) (d.arrow v) leg prod)

namespace Panels
variable (ctx : Panels Z D U V κ θ)
include ctx

theoremₛ adjacent (mark : Marked_d D θ) (jt : M.mem j θ)
    (h : M.SuccessorOf j i) (r : Map_d D i j t) :
    VisibleArrow_d D U V κ θ i j t := by
  have st := ctx.stage
  have it := st.down jt h.predecessor_mem
  obtain ⟨_,_,c⟩ := st.cell it
  obtain ⟨_,_,b⟩ := st.cell jt
  obtain ⟨a,f,ma,fix,mf,⟨d,dw,_,y,v,out⟩,cases⟩ := (st.row jt b).fork h c
  obtain ⟨z,e⟩ := st.get jt r ⟨_,_,c,dw⟩
  obtain ⟨p,l⟩ := ctx.level it
  obtain ⟨q,u⟩ := ctx.point mark jt (st.bounds jt r e).2
  obtain ⟨s,w,n⟩ := ctx.joint p q
  obtain ⟨g,m,o,k,_⟩ := Piece.pull ctx jt ⟨t,r,e⟩ (w.level l) (n.point u)
  have eq : t = g := by
    rcases cases _ (st.entry jt b r) with rfl|rfl <;>
      rcases cases _ (st.entry jt b m) with rfl|rfl
    · rfl
    · exact (out (((st.value jt r (fix _ dw) e).trans (st.value jt m o v)) ▸ dw)).elim
    · exact (out (((st.value jt m (fix _ dw) o).trans (st.value jt r e v)) ▸ dw)).elim
    rfl
  exact eq.symm ▸ Piece.visible ctx jt k

end Panels
end InfinitaryCombinatorics.Jensen.MorassTwo
