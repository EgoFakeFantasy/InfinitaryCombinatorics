import MorassTwoProjectTriangles
import MorassTwoAgreement
import MorassTwoCompose

/-! # Point transport along one path of the level projection

At an upper limit take a path through the proper levels of the
projection. There is no assumed embedding into a new row. Lifts
between two of its points need not be unique, but their actions
through the given coordinates are, by upper agreement.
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


set_predicate FibrePoint_d / morassTwoFibrePoint_m (D p i u) in M :=
  ⟪∃ x, rd_entry0_sat_l(i,x,p) ∧ Label_d(D,x,u)⟫

set_predicate Rise_d / morassTwoRise_m (D U p i u j v) in M :=
  ⟪∃ x y m, rd_entry0_sat_l(i,x,p) ∧ rd_entry0_sat_l(j,y,p) ∧ Leg_d(U,i,j,m) ∧
    Level_d(m,x,y) ∧ Label_d(D,x,u) ∧ Point_d(m,x,u,v)⟫

structure Along (Z : M.Models ZF) (D N U V H p : M.Domain) : Prop
    extends Projection Z D N U V H where
  lim : M.IsLimitOrdinal H
  path : Path_d V H p

namespace Along
variable (ctx : Along Z D N U V H p)
include ctx

theoremₛ coordinate (ix : Rd_entry_d i x p) :
    ∃ a A, Cell_d U i a A ∧ M.mem x a := by
  obtain ⟨_,_,c,t⟩ := ctx.path.point ix
  obtain ⟨_,s⟩ := ctx.cell (ctx.path.idx ix) c
  exact ⟨_,_,s,t⟩

theoremₛ inside (ix : Rd_entry_d i x p) : M.mem x N := by
  obtain ⟨_,_,c,l⟩ := ctx.coordinate ix
  exact ctx.low.down (ctx.bound _ (ctx.path.idx ix) _ _ c) l

theoremₛ lift (ix : Rd_entry_d i x p) (jy : Rd_entry_d j y p) (ij : M.mem i j) :
    ∃ m, Leg_d U i j m ∧ Level_d m x y := by
  obtain ⟨_,_,c,_⟩ := ctx.coordinate ix
  obtain ⟨_,_,d,_⟩ := ctx.coordinate jy
  obtain ⟨f,w,t⟩ := ctx.path.edge ij ix jy
  obtain ⟨m,l,r⟩ := (ctx.view.2.2 _ (ctx.path.idx jy) _ ij _ _ _ _ c d _).mp w
  exact ⟨m,l,r.level t⟩

theoremₛ emb (ix : Rd_entry_d i x p) (jy : Rd_entry_d j y p)
    (l : Leg_d U i j m) (t : Level_d m x y) : Embedding_d D x y m := by
  obtain ⟨_,_,c,u⟩ := ctx.coordinate ix
  obtain ⟨_,_,d,_⟩ := ctx.coordinate jy
  exact ((ctx.up.row (ctx.path.idx jy) d).map c l).cut
    (ctx.up.ord (ctx.path.idx ix) c) (.inr u) t

theoremₛ agree (ix : Rd_entry_d i x p) (jy : Rd_entry_d j y p)
    (l : Leg_d U i j m) (t : Level_d m x y)
    (l' : Leg_d U i j n) (t' : Level_d n x y) : Equal_d D x m n := by
  obtain ⟨_,_,c,u⟩ := ctx.coordinate ix
  exact (ctx.up.agreement Z ctx.ord (ctx.path.idx jy) _ l.1 _ _ _ _ _ _ _ c l l' u u t t').2

theoremₛ site_idx (h : FibrePoint_d D p i u) : M.mem i H := by
  obtain ⟨_,a,_⟩ := h
  exact ctx.path.idx a

theoremₛ compare (a₁ : FibrePoint_d D p i u) (a₂ : FibrePoint_d D p i v) :
    u = v ∨ M.mem u v ∨ M.mem v u := by
  obtain ⟨x,t,_,_,c,l⟩ := a₁
  obtain ⟨_,r,s⟩ := a₂
  obtain rfl := ctx.path.eq t r
  have xn := ctx.inside t
  exact (ctx.low.row xn c).1.compare_eq_l Z.1 l (ctx.low.point xn c s)

theoremₛ rise (a₁ : FibrePoint_d D p i u) (ij : M.mem i j) (jh : M.mem j H) :
    ∃ v, Rise_d D U p i u j v := by
  obtain ⟨x,t,h⟩ := a₁
  obtain ⟨y,r⟩ := ctx.path.get jh
  obtain ⟨m,l,s⟩ := ctx.lift t r ij
  obtain ⟨v,_,e,_⟩ := (ctx.emb t r l s).fn.point (.inl rfl) s h
  exact ⟨v,x,y,m,t,r,l,s,h,e⟩

theoremₛ dest (a₁ : Rise_d D U p i u j v) : FibrePoint_d D p j v := by
  obtain ⟨x,y,m,t,r,l,s,h,e⟩ := a₁
  exact ⟨y,r,(ctx.emb t r l s).label (.inl rfl) s h e⟩

theoremₛ compose (a₁ : Rise_d D U p i u j v) (a₂ : Rise_d D U p j v k w) :
    Rise_d D U p i u k w := by
  obtain ⟨x,y,m,t,r,l,s,h,e⟩ := a₁
  obtain ⟨_,z,n,t',r',l',s',_,e'⟩ := a₂
  obtain rfl := ctx.path.eq r t'
  obtain ⟨_,_,c,xa⟩ := ctx.coordinate t
  obtain ⟨_,_,d,_⟩ := ctx.coordinate r'
  obtain ⟨f,b,g⟩ :=
    ((ctx.up.row (ctx.path.idx r') d).triple l.1 l'.1 c).1 _ _ l l'
  exact ⟨x,z,f,t,r',b,g.1 _ _ _ (.inr xa) s s',h,
    g.2.1 _ _ _ _ _ (.inr xa) h s e e'⟩

theoremₛ rise_eq (a₁ : Rise_d D U p i u j v) (a₂ : Rise_d D U p i u j w) : v = w := by
  obtain ⟨_,_,_,t,r,l,s,h,e⟩ := a₁
  obtain ⟨_,_,_,t',r',l',s',_,e'⟩ := a₂
  obtain rfl := ctx.path.eq t t'
  obtain rfl := ctx.path.eq r r'
  exact (ctx.emb t r l' s').point_eq (.inl rfl) h
    ((ctx.agree t r l s l' s').2.1 _ _ _ (.inl rfl) h e) e'

theoremₛ rise_lt (a₁ : Rise_d D U p i u j v) (a₂ : Rise_d D U p i a j b)
    (l₀ : M.mem u a) : M.mem v b := by
  obtain ⟨_,_,_,t,r,l,s,h,e⟩ := a₁
  obtain ⟨_,_,_,t',r',l',s',h',e'⟩ := a₂
  obtain rfl := ctx.path.eq t t'
  obtain rfl := ctx.path.eq r r'
  exact (ctx.emb t r l' s').2.1.2.2.1 _ _ _ _ _ (.inl rfl) h h' l₀
    ((ctx.agree t r l s l' s').2.1 _ _ _ (.inl rfl) h e) e'

end Along

theoremₛ Rise_d.src (h : Rise_d D U p i u j v) : FibrePoint_d D p i u := by
  obtain ⟨_,_,_,e,_,_,_,t,_⟩ := h
  exact ⟨_,e,t⟩

theoremₛ Rise_d.lt (h : Rise_d D U p i u j v) : M.mem i j := by
  obtain ⟨_,_,_,_,_,e,_⟩ := h
  exact e.1

end InfinitaryCombinatorics.Jensen.MorassTwo
