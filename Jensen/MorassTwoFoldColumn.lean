import MorassTwoFoldRows

/-! # Matching columns with carried paths

A column and a path match as soon as their representatives agree once
on the selected chain with the path already following the chain.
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

theoremₛ LinkedColumn_d.carried (h : LinkedColumn_d D U p N J S R r q) :
    Carried_d D N S R q := by
  obtain ⟨_,_,_,_,_,_,_,s,_⟩ := h
  exact ⟨_,s⟩

namespace Fold
variable (chain : Fold Z D N U V H p J S R)
include chain

theoremₛ from_column (a : Column_d D U p r) :
    ∃ q, LinkedColumn_d D U p N J S R r q := by
  obtain ⟨_,_,m⟩ := a.2.1
  obtain ⟨i,l,b⟩ := chain.rows.2.2.1 _ (chain.col.site_idx (a.site m))
  obtain ⟨u,iu⟩ := chain.col.later a m b (chain.sub l)
  obtain ⟨x,ix,t⟩ := a.site iu
  obtain ⟨_,s,d⟩ := chain.line.carried (chain.mark l ix) t
  exact ⟨_,a,i,l,x,u,ix,iu,s,d⟩

theoremₛ from_path (h : Carried_d D N S R q) :
    ∃ r, LinkedColumn_d D U p N J S R r q := by
  obtain ⟨_,d⟩ := h
  obtain ⟨i,m,x,ix,l⟩ := chain.rows.2.2.2.2.1 _ (chain.line.sub _ d.2.1)
  obtain ⟨u,xu⟩ := d.1.get (chain.col.inside ix)
  obtain ⟨_,r,iu⟩ := chain.col.column ⟨x,ix,d.1.point xu⟩
  exact ⟨_,r,i,m,x,u,ix,iu,d.later chain.line (chain.mark m ix) l,xu⟩

theoremₛ later (a : Column_d D U p r) (l : M.mem i J) (ix : Rd_entry_d i x p)
    (iu : Rd_entry_d i u r) (s : Rider_d D N S R x q) (xu : Rd_entry_d x u q)
    (m : M.mem j J) (ij : M.mem i j) (jy : Rd_entry_d j y p) :
    ∃ v, Rd_entry_d j v r ∧ Rider_d D N S R y q ∧ Rd_entry_d y v q := by
  obtain ⟨v,yv⟩ := s.1.get (chain.col.inside jy)
  obtain ⟨t,step⟩ := chain.follow l m ij ix jy s xu yv
  exact ⟨v,(a.read iu).mpr (chain.col.after step),t,yv⟩

theoremₛ common (a : LinkedColumn_d D U p N J S R r q)
    (b : LinkedColumn_d D U p N J S R s t) :
    ∃ k z v w, Rd_entry_d k v r ∧ Rd_entry_d k w s ∧
      Rider_d D N S R z q ∧ Rider_d D N S R z t ∧ Rd_entry_d z v q ∧ Rd_entry_d z w t := by
  obtain ⟨d,_,l,_,_,ix,iu,s₁,xu⟩ := a
  obtain ⟨e,_,m,_,_,jy,jv,s₂,yv⟩ := b
  obtain ⟨k,h,ik,jk⟩ := chain.pair l m
  obtain ⟨z,kz⟩ := chain.col.path.get (chain.sub h)
  obtain ⟨_,va,a',v⟩ := chain.later d l ix iu s₁ xu h ik kz
  obtain ⟨_,wb,b',w⟩ := chain.later e m jy jv s₂ yv h jk kz
  exact ⟨k,z,_,_,va,wb,a',b',v,w⟩

end Fold

end InfinitaryCombinatorics.Jensen.MorassTwo
