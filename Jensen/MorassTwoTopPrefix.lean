import MorassTwoCommonPaths
import MorassTwoAncestorChain

/-! # Recovering a point below a represented top path

A path which lies below an ancestor path is itself an ancestor path.
The same two-point tests on proper rows therefore determine the ordering
of paths and all initial segments realized by a last row.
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


theoremₛ proper_stage (st : Stage Z V L) (hl : M.mem H L) : Stage Z V H := by
  have sub := st.ord.transitive _ hl
  exact ⟨st.ord.mem hl,⟨fun _ m => st.diag.1.1 _ (sub _ m),
    fun _ m => st.diag.1.2 _ (sub _ m)⟩,fun _ m => st.diag.2 _ (sub _ m)⟩

theoremₛ Ancestors_d.prefix_image (aq : Ancestors_d V H y q) (st : Stage Z V L)
    (hl : M.mem H L) (lim : M.IsLimitOrdinal H)
    (hp : Path_d V H p) (ray : Ray_d V p q i a b) :
    ∃ x, M.mem x y ∧ Ancestors_d V H x p ∧ Rect_d V i a b H x y := by
  obtain ⟨g,map,by'⟩ := aq.2 _ _ ray.2.1
  obtain ⟨x,ax⟩ := st.get hl map (hp.point ray.1)
  have xy := (st.strict hl map ax by').mp ray.lt
  obtain ⟨r,ar⟩ := Ancestors_d.make st hl (st.bounds hl map ax).2
  have rect : Rect_d V i a b H x y := ⟨g,map,ax,by'⟩
  obtain rfl := ray.unique (ar.ray aq st hl xy rect) (proper_stage st hl) lim hp ar.1 aq.1
  exact ⟨x,xy,ar,rect⟩

theoremₛ Ancestors_d.rect_of_ray (aq : Ancestors_d V H y q) (ap : Ancestors_d V H x p)
    (st : Stage Z V L) (hl : M.mem H L) (lim : M.IsLimitOrdinal H)
    (ray : Ray_d V p q i a b) : Rect_d V i a b H x y := by
  obtain ⟨c,_,ar,rect⟩ := aq.prefix_image st hl lim ap.1 ray
  obtain ⟨_,_,ct⟩ := st.cell hl
  have t := (st.pts hl (ap.2 _ _ ray.1)).2
  obtain rfl := ar.inj ap st hl lim (st.row hl ct).1 (st.point hl ct (st.pts hl rect.left).2)
    (st.point hl ct t)
  exact rect

set_predicate SameRects_d / morassTwoSameRects_m (V W H) in M :=
  ⟪∀ j ∈ H, ∀ i a b x y, Rect_d(V,i,a,b,j,x,y) ↔ Rect_d(W,i,a,b,j,x,y)⟫

namespace SameRects_d
variable (same : SameRects_d V W H)
include same

theoremₛ symm : SameRects_d W V H := fun _ m _ _ _ _ _ => (same _ m _ _ _ _ _).symm

theoremₛ edge (jh : M.mem j H) (r : Edge_d V i a j x) : Edge_d W i a j x := by
  obtain ⟨f,map,ax⟩ := r
  exact ((same _ jh _ _ _ _ _).mp ⟨f,map,ax,ax⟩).left

theoremₛ paths (st : Stage Z W H) (lim : M.IsLimitOrdinal H)
    (p₀ : Path_d V H p) : Path_d W H p := by
  refine ⟨p₀.1,?_,fun _ _ _ _ ij ix jy => same.edge (p₀.idx jy) (p₀.edge ij ix jy)⟩
  intro i x ix
  obtain ⟨j,jh,ij,_⟩ := higher Z lim (p₀.idx ix) (p₀.idx ix)
  obtain ⟨_,jy⟩ := p₀.get jh
  exact (st.pts jh (same.edge jh (p₀.edge ij ix jy))).1

theoremₛ ray (hp : Path_d V H p) (r : Ray_d V p q i a b) : Ray_d W p q i a b :=
  ⟨r.1,r.2.1,r.lt,fun _ _ _ ij jx jy =>
    (same _ (hp.idx jx) _ _ _ _ _).mp (r.2.2.2 _ _ _ ij jx jy)⟩

theoremₛ below (hp : Path_d V H p) (b : Below_d V p q) : Below_d W p q := by
  obtain ⟨_,_,_,r⟩ := b
  exact (same.ray hp r).below

end SameRects_d

end InfinitaryCombinatorics.Jensen.MorassTwo
