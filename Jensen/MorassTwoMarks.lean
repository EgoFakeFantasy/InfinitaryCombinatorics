import MorassTwoPieces
import MorassRecordOrder

/-! # Recording lower points at later splitting levels

In a marked diagram every lower point lies below some later critical
point in the lower morass tree. Seeing only the three relevant levels
then suffices to recover the point in a directed family of pieces.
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


set_predicate Marked_d / morassTwoMarked_m (D θ) in M :=
  ⟪∀ x ∈ θ, ∀ u, Label_d(D,x,u) →
    ∃ y ∈ θ, ∃ v, Critical_d(D,y,v) ∧ Edge_d(D,x,u,y,v)⟫

theoremₛ critical_ex (st : Stage Z D θ) (lim : M.IsLimitOrdinal θ)
    (m : M.mem i θ) : ∃ x, Critical_d D i x := by
  obtain ⟨j,_,s⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (st.ord.mem m)
  have n := below_limit Z lim m s
  obtain ⟨_,_,b⟩ := st.cell n
  obtain ⟨_,_,a⟩ := st.cell m
  obtain ⟨_,g,_,_,r,⟨x,l,h,y,e,o⟩,_⟩ := (st.row n b).fork s a
  exact ⟨x,j,_,_,g,y,s,a,l,⟨s.predecessor_mem,_,_,b,r⟩,h,e,o⟩

theoremₛ Critical_d.unique (c : Critical_d D i x) (d : Critical_d D i y)
    (st : Stage Z D θ) (lim : M.IsLimitOrdinal θ) (m : M.mem i θ) : x = y := by
  obtain ⟨j,u,A,p,s,a,b,l,r,h,e,o⟩ := c
  obtain ⟨k,w,B,q,t,g,f,n,v,z,m',o'⟩ := d
  obtain ⟨rfl,rfl⟩ := st.diag.1.eq m b f
  obtain rfl := same_successor Z a g
  have jt := below_limit Z lim m a
  obtain ⟨_,_,jcell⟩ := st.cell jt
  obtain ⟨_,_,_,fix,_,_,cases⟩ := (st.row jt jcell).fork a b
  have eq : p = q := by
    rcases cases _ (st.entry jt jcell r) with rfl|rfl
    · exact (o ((st.value jt r (fix _ l) e) ▸ l)).elim
    rcases cases _ (st.entry jt jcell v) with rfl|rfl
    · exact (o' ((st.value jt v (fix _ n) m') ▸ n)).elim
    rfl
  subst q
  rcases (st.row m b).1.compare_eq_l Z.1 l n with eq|lt|lt
  · exact eq
  · exact (o ((st.value jt r (z _ lt) e) ▸ l)).elim
  exact (o' ((st.value jt v (h _ lt) m') ▸ n)).elim

namespace Piece
variable {p : Piece D U V κ θ} (ctx : Panels Z D U V κ θ)
include ctx

theoremₛ reflects (l : Le_d x p.x) (h : Le_d y p.x)
    (a : Level_d p.code x i) (b : Level_d p.code y j) (m : M.mem i j) : M.mem x y := by
  have ir := KP.mem_irrefl_d (ZF.modelsKP Z)
  rcases ctx.stage.ord.compare_eq_l Z.1 (p.earlier ctx l) (p.earlier ctx h) with rfl|u|u
  · exact (ir _ ((p.emb.level_eq l a b) ▸ m)).elim
  · exact u
  have ji := p.emb.2.1.2.1 _ _ _ _ u l b a
  have jo : M.IsOrdinal j := by
    rcases p.emb.le h b with e|e
    · exact e.symm ▸ ctx.stage.ord.mem p.piece.1
    exact (ctx.stage.ord.mem p.piece.1).mem e
  exact (ir _ (jo.transitive _ m _ ji)).elim

theoremₛ critical (it : M.mem i θ) (c : Critical_d D i v)
    (s : p.sees i) (h : p.sees j) (ij : M.mem i j) : p.seesPoint i v := by
  obtain ⟨x,l,a⟩ := s
  obtain ⟨y,m,b⟩ := h
  have xp := m.below (ctx.stage.ord.mem (p.small ctx)) (reflects ctx l m a b ij)
  obtain ⟨u,t⟩ := critical_ex ctx.stage ctx.lim (p.earlier ctx l)
  obtain ⟨w,_,pw,_⟩ := p.emb.fn.point l a t.label
  have d := p.emb.2.1.2.2.2 _ _ _ _ xp t a pw
  exact ⟨x,u,l,a,t.label,(d.unique c ctx.stage ctx.lim it) ▸ pw⟩

theoremₛ pull (jt : M.mem j θ) (edge : Edge_d D i u j v)
    (s : p.sees i) (h : p.seesPoint j v) :
    ∃ e, Map_d D i j e ∧ Rd_entry_d u v e ∧ p.seesArrow i j e ∧ p.seesPoint i u := by
  obtain ⟨x,l,a⟩ := s
  obtain ⟨y,t,m,b,n,w⟩ := h
  have xy := reflects ctx l m a b edge.lt
  obtain ⟨z,_,r,d⟩ := ctx.stage.reaches (p.earlier ctx m) _ xy _ n
  obtain ⟨f,g,k,_⟩ := p.emb.fn.image m a b r
  have label := (ctx.stage.bounds (p.earlier ctx m) r d).1
  obtain ⟨z',_,e,_⟩ := p.emb.fn.point l a label
  have st := p.emb.2.2.2 _ _ _ _ _ _ _ _ m r d k e w
  obtain rfl := ctx.stage.uniq jt edge ⟨f,g,st⟩
  exact ⟨f,g,st,⟨x,y,_,m,a,b,r,k⟩,x,z,l,a,label,e⟩

end Piece

theoremₛ Panels.point (ctx : Panels Z D U V κ θ) (mark : Marked_d D θ)
    (it : M.mem i θ) (lab : Label_d D i u) :
    ∃ p : Piece D U V κ θ, p.seesPoint i u := by
  obtain ⟨j,jt,v,c,e⟩ := mark _ it _ lab
  obtain ⟨k,kt,jk⟩ := ctx.lim.2.2 _ jt
  obtain ⟨p,a⟩ := ctx.level it
  obtain ⟨q,b⟩ := ctx.level jt
  obtain ⟨r,d⟩ := ctx.level kt
  obtain ⟨s,f,g⟩ := ctx.joint p q
  obtain ⟨t,h,l⟩ := ctx.joint s r
  obtain ⟨_,_,_,_,z⟩ := Piece.pull ctx jt e (h.level (f.level a))
    (Piece.critical ctx jt c (h.level (g.level b)) (l.level d) jk)
  exact ⟨t,z⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
