import MorassTwoPathBook

/-! # Rigidity of the full enumeration

A comparison is eventually witnessed by strict pointwise inequality.
A reverse comparison in a different diagram therefore contradicts the
two *same* functions at any common later stage. The two diagrams may
use different families of maps even when their paths agree.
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

theoremₛ compare_across (base : Base Z ω θ) (src : Stage Z E θ) (dst : Stage Z F θ)
    (a : Path_d E θ p) (b : Path_d E θ q) (c : Path_d F θ p) (d : Path_d F θ q)
    (h : Below_d E p q) : Below_d F p q := by
  rcases compare_paths base dst.diag c d with e|f|f
  · exact (a.ne h Z e).elim
  · exact f
  obtain ⟨i,_,_,r⟩ := h
  obtain ⟨j,_,_,s⟩ := f
  obtain ⟨k,kt,ik,jk⟩ := higher Z base.lim (a.idx r.1) (d.idx s.1)
  obtain ⟨x,u⟩ := a.get kt
  obtain ⟨y,v⟩ := b.get kt
  obtain ⟨_,_,w⟩ := src.cell kt
  have xy : Le_d x y := .inr (r.later src a b ik u v).lt
  exact (xy.not_lt Z ((src.row kt w).1.mem (src.point kt w (b.point v)))
    (s.later dst d c jk v u).lt).elim

theoremₛ PathBook_d.transfer (book : PathBook_d E θ P T w) (base : Base Z ω θ)
    (src : Stage Z E θ) (dst : Stage Z F θ) (same : ∀ p, Path_d E θ p ↔ Path_d F θ p) :
    PathBook_d F θ P T w := by
  refine ⟨fun p => (book.1 p).trans (same p),book.2.1,book.2.2.1,book.2.2.2.1,
    book.2.2.2.2.1,?_⟩
  intro p q x y u v
  have a := (book.listing Z).col u
  have b := (book.listing Z).col v
  have c := (same _).mp a
  have d := (same _).mp b
  exact Iff.trans ⟨compare_across base dst src c d a b,compare_across base src dst a b c d⟩
    ((book.listing Z).lt u v)

theoremₛ SharedSteps.position (same : SharedSteps Z κ θ D U V L D' U' V' L')
    (src : PanelLimit Z D κ U V κ L θ R E) (dst : PanelLimit Z D' κ U' V' κ L' θ R' E')
    (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (h : Position_d E θ p β) : Position_d E' θ p β := by
  obtain ⟨_,_,_,book,m⟩ := h
  exact ⟨_,_,_,book.transfer (base.next ht).2 src.stage dst.stage
    (fun _ => same.path_iff src dst base),m⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
