import MorassTwoMarkSurplus
import MorassTwoShiftAction

/-! # The point component at any level

The point action at a later level is an increasing function. Only the first
moved level is known to give a map of the horizontal diagram.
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

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

set_predicate PointGraph_d / morassTwoPointGraph_m (D x y m f) in M :=
  ⟪Level_d(m,x,y) ∧ First_d(D,x,f,m) ∧
    ∃ u A v B, Cell_d(D,x,u,A) ∧ Cell_d(D,y,v,B) ∧ Arrow_d(u,v,f)⟫

theoremₛ Embedding_d.point_graph (em : Embedding_d D a b m) (st : Stage Z D N)
    (xn : M.mem x N) (yn : M.mem y N) (xa : Le_d x a) (e : Level_d m x y) :
    ∃ f, PointGraph_d D x y m f := by
  obtain ⟨u,A,c⟩ := st.cell xn
  obtain ⟨v,B,d⟩ := st.cell yn
  let I := pairs Z
  obtainₛ (point) f, fn, read := ⟪z ∈ u ↦ w ∈ v | Point_d(m,x,z,w)⟫ using I
  case value =>
    intro z zu
    obtain ⟨w,l,p,_⟩ := em.fn.point xa e ⟨u,A,c,zu⟩
    exact ⟨w,st.point yn d l,p,fun _ => em.point_eq xa ⟨_,_,c,zu⟩ p⟩
  refine ⟨f,e,fun _ _ _ k => ((read _ _).mp k).2,u,A,v,B,c,d,
    fn0_of_function_l (ZF.modelsKP Z) fn,?_⟩
  intro i j t s it js
  obtain ⟨iu,p⟩ := (read _ _).mp it
  obtain ⟨ju,q⟩ := (read _ _).mp js
  have strict := em.2.1.2.2.1
  have li : Label_d D x i := ⟨u,A,c,iu⟩
  have lj : Label_d D x j := ⟨u,A,c,ju⟩
  refine ⟨fun ij => strict _ _ _ _ _ xa li lj ij p q,?_⟩
  intro ts
  have ir := KP.mem_irrefl_d (ZF.modelsKP Z) t
  rcases (st.row xn c).1.compare_eq_l Z.1 iu ju with rfl|ij|ji
  · exact (ir ((em.point_eq xa li q p) ▸ ts)).elim
  · exact ij
  have tv := st.point yn d (em.label xa e li p)
  exact (ir (((st.row yn d).1.mem tv).transitive _ (strict _ _ _ _ _ xa lj li ji q p) _ ts)).elim

theoremₛ PointGraph_d.arrow (p : PointGraph_d D x y m f) (st : Stage Z D N)
    (xn : M.mem x N) (yn : M.mem y N) (c : Cell_d D x u A) (d : Cell_d D y v B) :
    Arrow_d u v f := by
  obtain ⟨_,_,_,_,_,_,c',d',a⟩ := p
  obtain ⟨rfl,_⟩ := st.diag.1.eq xn c' c
  obtain ⟨rfl,_⟩ := st.diag.1.eq yn d' d
  exact a

theoremₛ PointGraph_d.copy (p : PointGraph_d D x y m f) (q : Copies_d N D E)
    (xn : M.mem x N) (yn : M.mem y N) : PointGraph_d E x y m f := by
  obtain ⟨e,r,_,_,_,_,c,d,a⟩ := p
  refine ⟨e,?_,_,_,_,_,(q _ xn _ _).mpr c,(q _ yn _ _).mpr d,a⟩
  rintro i j ⟨_,_,s,t⟩ ij
  exact r _ _ ⟨_,_,(q _ xn _ _).mp s,t⟩ ij

end InfinitaryCombinatorics.Jensen.MorassTwo
