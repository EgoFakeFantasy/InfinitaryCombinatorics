import MorassCofinal

/-! # Directed partial labellings of the lower rows

An entry (i,F) assigns arbitrary labels to some points at row i.
Labels carry no given ordering. In a common refinement, both
labellings must be transported by maps of the old diagram.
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

set_predicate Places_d / places_m (R t i x) in M :=
  ⟪∃ F, rd_entry0_sat_l(i,F,R) ∧ rd_entry0_sat_l(x,t,F)⟫

set_predicate Refines_d / refinesPatch_m (D i F j G) in M :=
  ⟪∃ f, Map_d(D,i,j,f) ∧ ∀ x t, rd_entry0_sat_l(x,t,F) →
    ∃ y, rd_entry0_sat_l(x,y,f) ∧ rd_entry0_sat_l(y,t,G)⟫

set_predicate Patches_d / patches_m (D h R S) in M :=
  ⟪(∀ t ∈ S, ∃ i x, Places_d(R,t,i,x)) ∧
    (∀ l ∈ h, ∃ i F, l ∈ i ∧ rd_entry0_sat_l(i,F,R)) ∧
    (∀ i F, rd_entry0_sat_l(i,F,R) → i ∈ h ∧
      ∀ x y t u, rd_entry0_sat_l(x,t,F) → rd_entry0_sat_l(y,u,F) →
        (Same_d(x,y) ↔ Same_d(t,u))) ∧
    ∀ i F j G, rd_entry0_sat_l(i,F,R) → rd_entry0_sat_l(j,G,R) →
      ∃ k H, rd_entry0_sat_l(k,H,R) ∧ Refines_d(D,i,F,k,H) ∧ Refines_d(D,j,G,k,H)⟫

namespace Patches_d
variable (patches : Patches_d D h R S)
include patches

theoremₛ source (ctx : Stage Z D h) (p : Places_d R t i x) :
    M.mem i h ∧ Pt_d D i x := by
  obtain ⟨F,e,a⟩ := p
  obtain ⟨_,_,m,⟨_,g,l⟩,_⟩ := patches.2.2.2 _ _ _ _ e e
  obtain ⟨_,b,_⟩ := l _ _ a
  exact ⟨(patches.2.2.1 _ _ e).1,(ctx.bounds (patches.2.2.1 _ _ m).1 g b).1⟩

theoremₛ higher_patch (ctx : Stage Z D h) (e : Rd_entry_d i F R) (lh : M.mem l h) :
    ∃ j G, M.mem l j ∧ Rd_entry_d j G R ∧ Refines_d D i F j G := by
  obtain ⟨_,_,lk,n⟩ := patches.2.1 l lh
  obtain ⟨j,G,m,u,_,g,_⟩ := patches.2.2.2 _ _ _ _ e n
  exact ⟨j,G,ctx.earlier (patches.2.2.1 _ _ m).1 g.1 lk,m,u⟩

theoremₛ linked (ctx : Stage Z D h) (ij : M.mem i j)
    (p : Places_d R t i x) (q : Places_d R t j y) : Edge_d D i x j y := by
  obtain ⟨_,e,a⟩ := p
  obtain ⟨_,m,b⟩ := q
  obtain ⟨_,_,n,⟨_,g,l⟩,_,f,c⟩ := patches.2.2.2 _ _ _ _ e m
  obtain ⟨_,xz,d⟩ := l _ _ a
  obtain ⟨_,yw,v⟩ := c _ _ b
  obtain ⟨kh,u⟩ := patches.2.2.1 _ _ n
  obtain rfl := (u _ _ _ _ d v).mpr rfl
  exact ctx.branch kh ij ⟨_,g,xz⟩ ⟨_,f,yw⟩

end Patches_d

end InfinitaryCombinatorics.Jensen.Morass
