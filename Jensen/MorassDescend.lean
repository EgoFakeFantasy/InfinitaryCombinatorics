import MorassEdges

/-! # Ancestors and simultaneous restriction

Coverage at one earlier row and factorization yield coverage from
every earlier row. Rectangles allow us to restrict a chosen edge
without changing any coordinate below its endpoint.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate Reaches_d / reaches_m (D j) in M :=
  ⟪∀ i ∈ j, ∀ y, Pt_d(D,j,y) → ∃ x, Edge_d(D,i,x,j,y)⟫

theoremₛ Edge_d.lt (e : Edge_d D i x j y) : M.mem i j := by
  obtain ⟨_,m,_⟩ := e
  exact m.1

theoremₛ Rect_d.left (e : Rect_d D i x a j y b) : Edge_d D i x j y := by
  obtain ⟨_,m,h,_⟩ := e
  exact ⟨_,m,h⟩

theoremₛ Rect_d.right (e : Rect_d D i x a j y b) : Edge_d D i a j b := by
  obtain ⟨_,m,_,h⟩ := e
  exact ⟨_,m,h⟩

namespace Stage
variable (ctx : Stage Z D h)
include ctx

theoremₛ pts (jh : M.mem j h) (e : Edge_d D i x j y) : Pt_d D i x ∧ Pt_d D j y := by
  obtain ⟨_,m,r⟩ := e
  exact ctx.bounds jh m r

theoremₛ uniq (jh : M.mem j h) (e : Edge_d D i x j z) (a : Edge_d D i y j z) :
    x = y := by
  obtain ⟨_,p,m⟩ := e
  obtain ⟨_,q,n⟩ := a
  exact (ctx.agree jh p q m n).1

theoremₛ join (kh : M.mem k h) (p : Edge_d D i x j y) (q : Edge_d D j y k z) :
    Edge_d D i x k z := by
  obtain ⟨_,f,m⟩ := p
  obtain ⟨_,g,n⟩ := q
  obtain ⟨_,l,t⟩ := ctx.compose kh f g
  exact ⟨_,l,t _ _ _ m n⟩

theoremₛ chain (kh : M.mem k h) (ij : M.mem i j) (jk : M.mem j k) (e : Edge_d D i x k z) :
    ∃ y, Edge_d D i x j y ∧ Edge_d D j y k z := by
  obtain ⟨_,m,n⟩ := e
  obtain ⟨_,_,p,q,t⟩ := ctx.factor kh ij jk m
  obtain ⟨y,a,b⟩ := ctx.mid kh p q m t n
  exact ⟨y,⟨_,p,a⟩,_,q,b⟩

theoremₛ branch (kh : M.mem k h) (ij : M.mem i j) (e : Edge_d D i x k z)
    (a : Edge_d D j y k z) : Edge_d D i x j y := by
  obtain ⟨_,b,c⟩ := ctx.chain kh ij a.lt e
  exact ctx.uniq kh c a ▸ b

theoremₛ reaches (jh : M.mem j h) : Reaches_d D j := by
  obtainₛ X, read := ⟪a ∈ h | ¬ Reaches_d(D,a)⟫
  apply Classical.byContradiction
  intro fail
  obtain ⟨a,m,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨j,(read _).mpr ⟨jh,fail⟩⟩
  obtain ⟨ah,bad⟩ := (read _).mp m
  apply bad
  intro i ia y p
  obtain ⟨w,A,c,yw⟩ := p
  obtain ⟨k,ka,f,x,mf,xy⟩ := (ctx.row ah c).cover ia yw
  have e : Edge_d D k x a y := ⟨f,⟨ka,w,A,c,mf⟩,xy⟩
  rcases (ctx.ord.mem ah).compare_eq_l Z.1 ia ka with rfl|ik|ki
  · exact ⟨_,e⟩
  · have r : Reaches_d D k := Classical.byContradiction fun n =>
      min _ ((read _).mpr ⟨ctx.down ah ka,n⟩) ka
    obtain ⟨_,t⟩ := r _ ik x (ctx.pts ah e).1
    exact ⟨_,ctx.join ah t e⟩
  obtain ⟨_,_,q⟩ := ctx.chain ah ki ia e
  exact ⟨_,q⟩

theoremₛ rect_le (jh : M.mem j h) (r : Rect_d D i x a j y b) :
    M.mem x a ↔ M.mem y b := by
  obtain ⟨_,m,s,t⟩ := r
  exact ctx.strict jh m s t

theoremₛ match_at (jh : M.mem j h) (r : Rect_d D i x a j y b)
    (xa : M.mem x a) (m : Map_d D i j f) (p : Rd_entry_d a b f) : Rd_entry_d x y f := by
  obtain ⟨_,n,s,t⟩ := r
  exact (ctx.agree jh n m t p).2 _ xa _ s

theoremₛ rect_join (kh : M.mem k h) (p : Rect_d D i x a j y b)
    (q : Rect_d D j y b k z c) : Rect_d D i x a k z c := by
  obtain ⟨_,f,m,n⟩ := p
  obtain ⟨_,g,r,s⟩ := q
  obtain ⟨_,l,t⟩ := ctx.compose kh f g
  exact ⟨_,l,t _ _ _ m r,t _ _ _ n s⟩

theoremₛ rect_chain (kh : M.mem k h) (ij : M.mem i j) (jk : M.mem j k)
    (e : Rect_d D i x a k z c) :
    ∃ y b, Rect_d D i x a j y b ∧ Rect_d D j y b k z c := by
  obtain ⟨_,m,n,r⟩ := e
  obtain ⟨_,_,p,q,t⟩ := ctx.factor kh ij jk m
  obtain ⟨y,u,v⟩ := ctx.mid kh p q m t n
  obtain ⟨b,s,l⟩ := ctx.mid kh p q m t r
  exact ⟨y,b,⟨_,p,u,s⟩,_,q,v,l⟩

end Stage

end InfinitaryCombinatorics.Jensen.Morass
