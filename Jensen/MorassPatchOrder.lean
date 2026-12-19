import MorassLabelTraces

/-! # Comparing labels without an order on the label set

A common refinement places two labels on one row. Its ordinal
order determines the orientation of all future comparisons.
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

namespace Patches_d
variable (patches : Patches_d D h R S) (ctx : Stage Z D h)
include patches ctx

theoremₛ apart (a : LabelTrace_d R t A) (b : LabelTrace_d R u B)
    (e : Rd_entry_d i F R) (m : Rd_entry_d x t F) (n : Rd_entry_d y u F)
    (xy : M.mem x y) : Apart_d D h A B := by
  refine ⟨i,x,y,(a.read Z).mpr ⟨F,e,m⟩,(b.read Z).mpr ⟨F,e,n⟩,xy,?_⟩
  intro l lh
  obtain ⟨j,G,lj,w,f,r,c⟩ := patches.higher_patch ctx e lh
  obtain ⟨z,xz,p⟩ := c _ _ m
  obtain ⟨v,yv,q⟩ := c _ _ n
  exact ⟨j,z,v,lj,(a.read Z).mpr ⟨G,w,p⟩,(b.read Z).mpr ⟨G,w,q⟩,f,r,xz,yv⟩

theoremₛ compare_labels (mt : M.mem t S) (mu : M.mem u S)
    (a : LabelTrace_d R t A) (b : LabelTrace_d R u B) :
    t = u ∨ Apart_d D h A B ∨ Apart_d D h B A := by
  obtain ⟨_,_,_,p,m⟩ := patches.1 _ mt
  obtain ⟨_,_,_,q,n⟩ := patches.1 _ mu
  obtain ⟨_,_,e,⟨_,l,c⟩,_,r,d⟩ := patches.2.2.2 _ _ _ _ p q
  obtain ⟨_,v,s⟩ := c _ _ m
  obtain ⟨_,w,f⟩ := d _ _ n
  obtain ⟨kh,inj⟩ := patches.2.2.1 _ _ e
  obtain ⟨_,_,cell⟩ := ctx.cell kh
  have ex := ctx.point kh cell (ctx.bounds kh l v).2
  have ey := ctx.point kh cell (ctx.bounds kh r w).2
  rcases (ctx.row kh cell).1.compare_eq_l Z.1 ex ey with eq|xy|yx
  · exact .inl ((inj _ _ _ _ s f).mp eq)
  · exact .inr (.inl (patches.apart ctx a b e s f xy))
  exact .inr (.inr (patches.apart ctx b a e f s yx))

end Patches_d

end InfinitaryCombinatorics.Jensen.Morass
