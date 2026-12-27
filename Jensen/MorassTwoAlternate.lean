import MorassTwoTrackLaw

/-! # An alternative arrow at a gap

At a gap x of f we can agree with f below x and fit the *entire*
source row below f(x). First verify that this property survives
postcomposition and holds at the moving branch of a fork.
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

set_predicate Alternate_d / morassTwoAlternate_m (f g x) in M :=
  ⟪∃ y, rd_entry0_sat_l(x,y,f) ∧
    (∀ u ∈ x, ∀ v, rd_entry0_sat_l(u,v,f) → rd_entry0_sat_l(u,v,g)) ∧
    ∀ u v, rd_entry0_sat_l(u,v,g) → v ∈ y⟫

set_predicate Alternatives_d / morassTwoAlternatives_m (D j) in M :=
  ⟪∀ i f x, Map_d(D,i,j,f) → ArrowGap_d(f,x) →
    ∃ g, Map_d(D,i,j,g) ∧ Alternate_d(f,g,x)⟫

theoremₛ Alternate_d.post (alt : Alternate_d p q x) (st : Stage Z D N) (jn : M.mem j N)
    (u : Map_d D i k p) (v : Map_d D i k q) (w : Map_d D k j h)
    (a : Map_d D i j f) (b : Map_d D i j g) (m : Product_d p h f) (n : Product_d q h g) :
    Alternate_d f g x := by
  obtain ⟨y,xy,agree,below⟩ := alt
  obtain ⟨z,yz⟩ := st.get jn w (st.bounds (st.down jn w.1) u xy).2
  refine ⟨z,m _ _ _ xy yz,?_,?_⟩
  · intro d dx e de
    obtain ⟨_,ds,se⟩ := st.mid jn u w a m de
    exact n _ _ _ (agree _ dx _ ds) se
  intro d e de
  obtain ⟨_,ds,se⟩ := st.mid jn v w b n de
  exact (st.strict jn w se yz).mp (below _ _ ds)

theoremₛ ArrowGap_d.opposite (gap : ArrowGap_d f x) (st : Stage Z D N)
    (jn : M.mem j N) (ji : M.SuccessorOf j i) (m : Map_d D i j f) :
    ∃ g, Map_d D i j g ∧ Alternate_d f g x := by
  obtain ⟨u,_,ci⟩ := st.cell (st.down jn m.1)
  obtain ⟨_,_,cj⟩ := st.cell jn
  obtain ⟨_,p⟩ := split_index st jn ji ci
  obtain ⟨_,_,r⟩ := p.branches st jn ji ci cj
  rcases r.only _ m with rfl|rfl
  · exact (gap.not_fixed Z (st.arrow jn ci cj m) r.shift.oa r.fix).elim
  obtain rfl := (r.shift.gap_iff Z).mp gap
  obtain ⟨y,e,l⟩ := r.shift.move
  refine ⟨_,r.left,y,e,?_,?_⟩
  · intro d dx b db
    obtain rfl := r.shift.arr.eq (r.shift.fix _ dx) db
    exact r.fix _ (r.shift.oa.transitive _ r.shift.ca _ dx)
  intro d b db
  have du := st.point (st.down jn m.1) ci (st.bounds jn r.left db).1
  obtain rfl := st.value jn r.left (r.fix _ du) db
  rcases r.shift.ob.compare_eq_l Z.1 r.shift.ab (r.shift.arr.fn.bound_l e).2 with rfl|uy|yu
  · exact du
  · exact (r.shift.ob.mem (r.shift.arr.fn.bound_l e).2).transitive _ uy _ du
  exact (l yu).elim

end InfinitaryCombinatorics.Jensen.MorassTwo
