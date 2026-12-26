import MorassTwoPanelPieces

/-! # The lifted atlas gives the whole lower diagram

Directedness holds above every earlier stage. The enlarged lower
diagram follows from the source-atlas theorem, which also covers
limit targets seen at a successor in a proper stage.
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


namespace PanelLimit
variable (ctx : PanelLimit Z D N U V H L θ R E)
include ctx

theoremₛ directed (family : PanelPieces_d D U V H R E A) : DirectedPieces_d E U A H θ := by
  intro i _ j _ o oh a x b y p q s t
  obtain ⟨_,l⟩ := ctx.read_piece family s
  obtain ⟨_,r⟩ := ctx.read_piece family t
  obtain ⟨k,kh,ok,h,_,_,w,u,v,d,e⟩ := ctx.factor_above oh l.ordinary r.ordinary
  obtain ⟨_,_,cx⟩ := ctx.top.mid ctx.hl u w l.ordinary d l.hit
  obtain ⟨_,_,cy⟩ := ctx.top.mid ctx.hl v w r.ordinary e r.hit
  have common : ∃ c z, Rd_entry_d c z h ∧ Le_d x z ∧ Le_d y z := by
    rcases ctx.target.compare_eq_l Z.1 s.1 t.1 with rfl|m|m
    · exact ⟨_,_,cx,.inl rfl,.inl rfl⟩
    · exact ⟨_,_,cy,.inr m,.inl rfl⟩
    exact ⟨_,_,cx,.inl rfl,.inr m⟩
  obtain ⟨c,z,g,xz,yz⟩ := common
  obtain ⟨m,pc,both⟩ := ctx.present family w g
  obtain ⟨_,u',f⟩ := l.fits both u d xz
  obtain ⟨_,v',g'⟩ := r.fits both v e yz
  exact ⟨k,kh,u.1,v.1,ok,c,z,m,_,_,pc,u',v',f,g'⟩

theoremₛ atlas (family : PanelPieces_d D U V H R E A) : Atlas_d E U A H θ :=
  ⟨ctx.old_upper,ctx.directed family,ctx.piece_union family⟩

theoremₛ diagram : Diagram_d E θ := by
  obtain ⟨_,family⟩ := ctx.pieces
  exact ctx.diagram_of_atlas (ctx.atlas family)

theoremₛ stage : Stage Z E θ := ⟨ctx.target,ctx.diagram⟩

end PanelLimit

namespace RankedLimit
variable (ctx : RankedLimit Z D N U V H L θ R)
include ctx

theoremₛ realize : ∃ E A, PanelTable_d D U V H θ R E ∧ PanelPieces_d D U V H R E A ∧
    Diagram_d E θ ∧ Atlas_d E U A H θ := by
  obtain ⟨E,t⟩ := ctx.build_table
  have r : PanelLimit Z D N U V H L θ R E := ⟨ctx,t⟩
  obtain ⟨A,p⟩ := r.pieces
  have a := r.atlas p
  exact ⟨E,A,t,p,r.diagram_of_atlas a,a⟩

end RankedLimit

end InfinitaryCombinatorics.Jensen.MorassTwo
