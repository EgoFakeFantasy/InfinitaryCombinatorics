import MorassTwoChangeProduct

/-! # Bounded shifts between marked rows

Keep the physical bound separately from the abstract comparison.
The tail in a roomy entrance supplies a strict bound even when
the new mark set is empty.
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

set_predicate RowMark_d / morassTwoRowMark_m (D x σ f) in M :=
  ⟪∃ u A, Cell_d(D,x,u,A) ∧ Arrow_d(σ,u,f)⟫

set_predicate Change_d / morassTwoChange_m (D U i x f j y g t) in M :=
  ⟪∃ m, ShiftAction_d(D,U,i,x,j,y,m) ∧ RangeBound_d(D,y,m) ∧ MarkChange_d(t,f,g,m)⟫

theoremₛ Roomy_d.bounded (r : Roomy_d u w α m) (ne : ∃ z, M.mem z α)
    (c : Cell_d D j w B) : RangeBound_d D j m := by
  obtain ⟨_,a⟩ := ne
  obtain ⟨_,h⟩ := r.2 _ (.inl rfl)
  obtain ⟨_,b⟩ := h.1.get a
  exact ⟨_,⟨_,_,c,(h.1.fn.bound_l b).2⟩,
    fun _ _ e => .inr ((h.2 _ _ b).1 _ (r.1.fn.bound_l e).1 _ e)⟩

theoremₛ RangeBound_d.after (bound : RangeBound_d D j f)
    (st : Stage Z D H) (kh : M.mem k H) (a : Map_d D i j f) (b : Map_d D j k g)
    (c : Map_d D i k h) (mul : Product_d f g h) : RangeBound_d D k h := by
  obtain ⟨_,pt,l⟩ := bound
  obtain ⟨_,e⟩ := st.get kh b pt
  refine ⟨_,(st.bounds kh b e).2,?_⟩
  intro u w uw
  obtain ⟨_,uv,vw⟩ := st.mid kh a b c mul uw
  rcases l _ _ uv with rfl|m
  · exact .inl (st.value kh b vw e)
  exact .inr ((st.strict kh b vw e).mp m)

theoremₛ RowMark_d.copy (s₀ : RowMark_d D x σ f) (copy : Copies_d N D E)
    (xn : M.mem x N) : RowMark_d E x σ f := by
  obtain ⟨_,_,c,h⟩ := s₀
  exact ⟨_,_,(copy _ xn _ _).mpr c,h⟩

theoremₛ Change_d.copy (m : Change_d D U i x f j y g t)
    (ctx : UpperDiagram Z D N U H) (jh : M.mem j H)
    (low : Copies_d N D E) (up : Copies_d H U V) :
    Change_d E V i x f j y g t := by
  obtain ⟨_,a,⟨_,⟨_,_,c,l⟩,u⟩,d⟩ := m
  exact ⟨_,a.copy ctx jh low up,⟨_,⟨_,_,(low _ (a.dest ctx jh) _ _).mpr c,l⟩,u⟩,d⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
